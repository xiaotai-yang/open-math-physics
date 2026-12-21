import ThermalSeparability.Signals.Blocks

/-! Short real times. Use the relative modular rotation with the
entire system as the outer cut. The second factor acts off the
first register, and the first has the prescribed smaller support. -/
noncomputable section
namespace ThermalSeparability.Signals
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Powers Rotation Analysis
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
  {ρ : State (A × B)} {P Q : Powers.Site B} {L : List (Powers.Site B)} {q K H : ℝ}

theorem whole {σ : State B} (h : σ.Faithful) (P : Site B) [Subsingleton P.R] (z : ℂ) :
    liftPower P σ z = cp σ z := by
  letI : Unique P.R := uniqueOfSubsingleton (Classical.arbitrary _)
  let e := (Equiv.prodUnique P.L P.R).symm.trans P.split
  have he : (P.red σ).mat = (σ.relabel e).mat := by
    rw [Site.red_mat,restrictTo,State.relabel_mat]
    ext a b : 1
    rw [matPtrace2,Fintype.sum_unique]
    rfl
  rw [liftPower,Receivers.cp_congr_state he (P.faithful h) (faithful_relabel h _),
    ThermalSeparability.cp_relabel]
  ext x y : 1
  obtain ⟨⟨a,i⟩,rfl⟩ := P.split.surjective x
  obtain ⟨⟨b,j⟩,rfl⟩ := P.split.surjective y
  change ((cp σ z).submatrix e e ⊗ₖ (1:Op P.R)) (P.split.symm (P.split _))
    (P.split.symm (P.split _)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,kroneckerMap_apply,Subsingleton.elim i default,
    Subsingleton.elim j default,one_apply_eq,mul_one]
  rfl

theorem off_axis (h : ρ.Faithful) (Q : Site B) (L : List (Site B)) (t : ℝ) :
    ∃ V ∈ unitaryGroup B ℂ,
      sndOp A B V = β ρ Q (axis t) * undo ρ L (-t) := by
  obtain ⟨M,hm,k⟩ := undo_form h L (-t)
  refine ⟨Q.inc (cp ((Q.skip A).red ρ) (axis t)) * M,
    (unitaryGroup _ ℂ).mul_mem (embed_unitary _ (cp_unitary _ ((Q.skip A).faithful h) _)) hm,?_⟩
  rw [k,β,liftPower,Q.skip_inc,map_mul]
  rfl

theorem whole_error [Subsingleton Q.R] (h : ρ.Faithful) {t : ℝ} {V : Op B}
    (hv : sndOp A B V = β ρ Q (axis t) * undo ρ L (-t)) :
    matHsNorm ((cp ρ (axis t)-sndOp A B V * drive ρ L (-t))*ρ.eval sqrt) =
      fraction ρ Q L (-t) := by
  have hu := lp_isometry h (Q.skip A) (-t)
  have he : β ρ Q (axis (-t)) * β ρ Q (axis t) = 1 := by
    rw [β,β,lp_mul,show axis (-t)+axis t = 0 by simp [axis],lp_zero h]
  letI : Subsingleton (Q.add A).R := inferInstanceAs (Subsingleton Q.R)
  rw [←matHsNorm_mul_unitary_left hu,←Matrix.mul_assoc,hv,Matrix.mul_sub,
    ←Matrix.mul_assoc,←Matrix.mul_assoc]
  change matHsNorm ((β ρ Q (axis (-t))*cp ρ (axis t) -
    β ρ Q (axis (-t))*β ρ Q (axis t)*undo ρ L (-t)*drive ρ L (-t))*ρ.eval sqrt) = _
  rw [he,one_mul,fraction,takeOut,α,whole h,show -axis (-t) = axis t by simp [axis]]
  rfl



theorem factors [Subsingleton Q.R] (hp : ρ.Faithful) (hn : nested L) (hl : L ≠ [])
    (hk : ∀ R ∈ L, R.Before Q) (hi : ∀ R ∈ L, R.Before P)
    (hb : Powers.Budget (L.map (bare A)) (ρ.eval log) K) (hK : 0 ≤ K)
    (h₁ : Analysis.loss*bill ρ Q L ≤ H) (h₂ : 16*K ≤ H*(L.length:ℝ)^2)
    (hq : 0 < q) (hs : q ≤ 1) :
    ∃ c : ℝ → ℝ, Analysis.Budget c H ∧ ∀ t : ℝ, |t| ≤ q^2 →
      ∃ U : Op (A × B), ∃ V : Op B, U ∈ unitaryGroup _ ℂ ∧ V ∈ unitaryGroup _ ℂ ∧
        (P.add A).Contains U ∧
        matHsNorm ((cp ρ (axis t)-sndOp A B V * U)*ρ.eval sqrt)^2 ≤ q^4*c t ∧
        matHsNorm (U*ρ.eval sqrt-ρ.eval sqrt*U)^2 ≤ q^4*H := by
  have a := ((profile hp hn hl hk).budget.scale Analysis.loss_pos.le)
  refine ⟨_,⟨a.1,fun v hv => (a.2 v hv).trans h₁⟩,?_⟩
  intro t ht
  have hv : |-t| ≤ q^2 := by rwa [abs_neg]
  obtain ⟨V,hV,k⟩ := off_axis hp Q L t
  refine ⟨drive ρ L (-t),V,drive_unit hp _ _,hV,drive_inside hi _ _,?_,?_⟩
  · rw [whole_error hp k]
    apply (fraction_bounded hp hn hl hk hv (pow_le_one₀ hq.le hs)).trans_eq
    rw [reflectedCost,neg_neg]
    ring
  · apply (average_price hp hn hb hK hv).trans
    apply (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans_eq
    have n : 0 < (L.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr hl
    field_simp

end ThermalSeparability.Signals
