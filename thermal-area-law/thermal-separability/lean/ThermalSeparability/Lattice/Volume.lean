import ThermalSeparability.Lattice.Ends
import ThermalSeparability.Geometry
import JointAreaLaws.Markov

/-! The small-volume alternative needs the logarithm of the Hilbert
dimension at the smaller end, with no temperature factor. Matrix units
bound the ordered real-time test at all times. Three-lines then bounds
both horizontal edges. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Complex.HadamardThreeLines
open JointAreaLaws.Box JointAreaLaws.Box.Window
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem cond_range (ρ : State (A × B)) :
    |S ρ - S (right ρ)| ≤ log (Fintype.card A) := by
  letI : Nonempty A := (nonempty_state ρ).map Prod.fst
  letI : Nonempty B := (nonempty_state ρ).map Prod.snd
  rw [S_eq_vn ρ,S_vn_of_mat (right ρ) (posSemidef_matPtrace1 ρ.psd) (right_mat ρ)]
  exact abs_condEntropy_le_log_card ρ.psd ρ.trace_mat

theorem entropy_dim (ρ : State A) : S ρ ≤ log (Fintype.card A) := by
  have h := cond_range (ρ.relabel (Equiv.prodUnique A Unit))
  rw [S_unit,sub_zero,S_relabel] at h
  exact (le_abs_self _).trans h

theorem mi_dim (ρ : State (A × B)) :
    mutualInfo ρ ≤ 2 * log (Fintype.card A) := by
  unfold mutualInfo
  linarith [entropy_dim (left ρ),(abs_le.mp (cond_range ρ)).1]

end

variable {D d R r : ℕ} {Λ : Box D d} {b : ℝ}

theorem log_dim_bound (Λ : Box D d) (A : Λ.Region) :
    log (Fintype.card (Λ.Basis A)) ≤ A.card * log d := by
  have h : (Fintype.card (Λ.Basis A) : ℝ) ≤ (d:ℝ)^A.card := by
    exact_mod_cast Λ.basis_card A
  exact (log_le_log (by positivity) h).trans_eq (Real.log_pow _ _)

theorem mi_volume (ρ : State Λ.Config) (A : Λ.Region) :
    Λ.mi ρ A ≤ (2*log d) * A.card := by
  apply (mi_dim (Λ.onCut A ρ)).trans
  linarith [log_dim_bound Λ A]

theorem ordered_dim (W : Λ.Window R b) {f : Window.TestFn Λ} (hf : W.Ordered f)
    {X : Op Λ.Config} (hx : ‖X‖ ≤ 1) :
    ‖f X‖ ≤ (Fintype.card (Λ.Basis W.A) : ℝ)^2 := by
  let e := Λ.split W.A
  let L (p : Λ.Basis W.A × Λ.Basis W.A) := Matrix.single p.1 p.2 (1:ℂ)
  let M (p : Λ.Basis W.A × Λ.Basis W.A) :=
    X.submatrix (fun i => e (p.1,i)) (fun i => e (p.2,i))
  have he : Λ.across W.A X = ∑ p, L p ⊗ₖ M p := by
    ext ⟨a,x⟩ ⟨c,y⟩ : 1
    simp [across,Matrix.sum_apply,Fintype.sum_prod_type,L,M,e,
      kroneckerMap_apply,single_apply,ite_mul,ite_and]
  rw [joined_sum L M he,map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p : Λ.Basis W.A × Λ.Basis W.A, (1:ℝ) := by
      apply sum_le_sum
      intro p _
      have ha : W.A ⊆ W.AB := fun _ hi => mem_compl.mpr (disjoint_left.mp W.disjoint hi)
      refine hf _ _ ((show Λ.Supported W.A (Λ.alg W.A (L p)) from ⟨_,rfl⟩).mono ha)
        (show Λ.Supported W.BC (Λ.alg W.Aᶜ (M p)) from ⟨_,rfl⟩) ?_ ?_
      · rw [alg_norm]
        change opNorm _ ≤ 1
        rw [← sx_zero,show L p = _ from rfl,sx_single _ le_rfl]
      · rw [alg_norm]
        exact (slice_contract _ _ _ (fun _ _ h => congrArg Prod.snd (e.injective h))
          (fun _ _ h => congrArg Prod.snd (e.injective h))).trans hx
    _ = _ := by simp [sq]

theorem witness_dim (W : Λ.Window R b) (z : ℂ) (hl : 0 ≤ z.re) (hr : z.re ≤ 1) :
    ‖W.witness W.H.σ z‖ ≤ exp ((2*log d)*W.A.card) := by
  let t := W.H.σ
  let C := (Fintype.card (Λ.Basis W.A) : ℝ)^2
  have hC : 1 ≤ C := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have hp : t.mat.PosDef := pd_state W.H.E.faithful
  have hlft (u : ℂ) (hu : u.re = 0) : ‖W.witness t u‖ ≤ C := by
    have h : u = u.im * Complex.I := by simpa [hu] using (Complex.re_add_im u).symm
    rw [h,witness]
    exact ordered_dim _ (W.ell_ordered _ hp _) (opNorm_unitary (cp_unitary _ W.H.E.faithful _)).le
  have hrgt (u : ℂ) (hu : u.re = 1) : ‖W.witness t u‖ ≤ C := by
    have h : u = 1 + u.im * Complex.I := by simpa [hu] using (Complex.re_add_im u).symm
    rw [h]
    exact (W.vertical_one t hp _).trans hC
  have hb : BddAbove ((norm ∘ W.witness t) '' verticalClosedStrip 0 1) := by
    refine ⟨Fintype.card Λ.Config * ‖cp (W.m t) (-1)‖,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact W.ell_bound t u hu.1 hu.2 _ ((cp_ball _ hu.1).op hu.1)
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' (W.witness t)
    (z := z) ⟨hl,hr⟩ (W.witness_diff t hp).diffContOnCl hb hlft hrgt
  have hc : 0 < C := zero_lt_one.trans_le hC
  rw [← Real.rpow_add hc,sub_add_cancel,Real.rpow_one] at h
  refine h.trans ?_
  conv_lhs => rw [← exp_log hc]
  apply exp_le_exp.mpr
  rw [show C = _ from rfl,log_pow]
  push_cast
  linarith [log_dim_bound Λ W.A]

end ThermalSeparability
