import JointAreaLaws.Distill.TraceWitness

/-! A signed spectral ensemble of the partial transpose and its tensor
powers. The sum of absolute weights is bounded by the trace norm. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

open Gibbs Matrix CkgGap
variable {A B L X : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype L]
  [DecidableEq L]

omit [Fintype A] [Fintype B] in
theorem power_moment (p : X → ℝ) (u : X → Vec A B) (z w : (L → A) × (L → B)) :
    moment (iid p) (fun x : L → X => bundle (u ∘ x)) z w =
    ∏ i,moment p u (z.1 i,z.2 i) (w.1 i,w.2 i) := by
  simp only [moment,iid,bundle,Function.comp_apply,Complex.ofReal_prod,star_prod,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ => X) (fun i x =>
    (p x:ℂ)*u x (z.1 i,z.2 i)*star (u x (w.1 i,w.2 i)))).symm

theorem signed_total (p : X → ℝ) (u : X → Vec A B) (h : ∀ i,mass (u i) = 1) :
    ∑ x : L → X,|iid p x| * mass (bundle (u ∘ x)) = (∑ i,|p i|)^Fintype.card L := by
  simp only [bundle_mass,Function.comp_apply,h,prod_const_one,mul_one,iid,Finset.abs_prod]
  rw [← Fintype.prod_sum (κ := fun _ => X) (fun (_ : L) i => |p i|),prod_const,card_univ]

theorem eigen_cost [DecidableEq X] (H : Energy X) : ∑ i,|H.E i| ≤ trNorm H.mat := by
  let f (i) : ℝ := if H.E i < 0 then -1 else 1
  have h (i) : |f i| ≤ 1 := by unfold f; split <;> simp
  have hh := spectral_test H f zero_le_one h
  have he (i) : H.E i * f i = |H.E i| := by
    unfold f
    split
    · rename_i hn;rw [abs_of_neg hn];ring
    rename_i hn;rw [abs_of_nonneg (le_of_not_gt hn),mul_one]
  simpa only [he,one_mul] using hh

variable [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]

theorem transpose_model (ρ : State (A × B)) :
    ∃ (p : A × B → ℝ) (u : A × B → Vec A B),
      (∀ i,mass (u i) = 1) ∧ (∑ i, |p i|) ≤ trNorm (pt ρ.mat) ∧
      ∀ a b a' b',moment p u (a,b) (a',b') = ρ.mat (a',b) (a,b') := by
  let H := Energy.ofHermitian (pt ρ.mat) (pt_hermitian ρ.psd.1)
  have he : H.mat = pt ρ.mat := Energy.ofHermitian_mat _ _
  refine ⟨H.E,column H.gibbs,norm_column _,(eigen_cost H).trans_eq (congrArg trNorm he),?_⟩
  intro a b a' b'
  change _ = pt ρ.mat (a,b) (a',b')
  rw [← he,Energy.mat,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,mul_comm (H.E i:ℂ)]
  rfl

theorem transpose_one (ρ : State (A × B)) : 1 ≤ trNorm (pt ρ.mat) := by
  have h : (pt ρ.mat).trace = 1 := ρ.trace_mat
  simpa only [sx_one,h,norm_one] using trace_le_sx (pt ρ.mat)

theorem Distills.bound {ρ : State (A × B)} {n k : ℕ} {ε : ℝ} (h : Distills ρ.mat n k ε) :
    (2:ℝ)^k * (1-ε) ≤ trNorm (pt ρ.mat)^n := by
  obtain ⟨f,hf,herr⟩ := h
  let M := present ρ (Equiv.refl _)
  have hm : M.mat = ρ.mat := present_self ρ
  let P := copies (Fin n) M
  have hp : P.mat = tensor (Fin n) ρ.mat := by rw [show P = copies _ M from rfl,copies_mat,hm]
  have hl := herr P hp
  obtain ⟨q,v,hv,hc,he⟩ := transpose_model ρ
  have ht := hf.transpose_bound P.p P.ket (iid q)
    (fun y : Fin n → A × B => bundle (v ∘ y)) (by
      intro a b a' b'
      rw [power_moment]
      change _ = P.mat _ _
      rw [hp,tensor,of_apply]
      simp only [he])
  rw [signed_total _ _ hv,Fintype.card_fin,size_str,Fintype.card_fin,Nat.cast_pow] at ht
  simp only [P.norm,Nat.cast_ofNat,mul_left_comm (P.p _) ((2:ℝ)^k),← mul_sum] at ht
  simp only [mul_sub (P.p _),mul_one,sum_sub_distrib,P.total] at ht
  unfold risk at hl
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hl (1:ℝ)) (by positivity : (0:ℝ) ≤ 2^k)).trans ?_
  exact ht.trans (pow_le_pow_left₀ (sum_nonneg fun i _ => abs_nonneg _) hc _)

end JointAreaLaws.Distill
