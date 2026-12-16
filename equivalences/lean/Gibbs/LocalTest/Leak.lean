import Gibbs.LocalTest.Weight

/-! # Bound the error of vacuum compression on the range of a second projection -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalTest
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {d R n m s k : ℕ} {Λ X Y S T I W : Region d} {z : Site d}
  {a b c u v x y t r J K L δ ε : ℝ}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {D G : Layout d} {w : Vacuum D} {A B P Q U V : Op μ}
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {l : T ⊆ Λ}
variable {F : Op μ →L[ℂ] ℂ} {C : ℝ}

lemma sandwich (p : Projection P) (q : Projection Q) (k : ‖(1-P)*Q‖ ≤ a)
    (h : P*A*P = 0) : ‖Q*A*Q‖ ≤ 2*a*‖A‖ := by
  have b : ‖Q*(1-P)‖ ≤ a := by
    have u := l2_opNorm_conjTranspose ((1-P)*Q)
    rw [conjTranspose_mul,q.herm.eq,conjTranspose_sub,conjTranspose_one,p.herm.eq] at u
    exact u.le.trans k
  have e : Q*A*Q = (Q*(1-P))*A*Q + (Q*P)*A*((1-P)*Q) := by
    have z : Q * (P*A*P) * Q = 0 := by rw [h,mul_zero,zero_mul]
    calc
      _ = Q*A*Q - Q * (P*A*P) * Q := by rw [z,sub_zero]
      _ = _ := by noncomm_ring
  rw [e]
  have v := (norm_mul_le Q P).trans (mul_le_one₀ q.bound (norm_nonneg _) p.bound)
  refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq
    (show a*‖A‖ + ‖A‖*a = 2*a*‖A‖ by ring))
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) q.bound).trans
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))))
  · exact (norm_mul_le _ _).trans
      (mul_le_mul ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) v))
        k (norm_nonneg _) (norm_nonneg _))

lemma room (g : 0 < δ) (p : δ ≤ 1) : exp (-δ) + 14*(δ/64) < 1 := by
  have u : exp (-δ) ≤ (δ+1)⁻¹ := by
    rw [exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (add_one_le_exp δ)
  have e : (δ+1)⁻¹ < 1 - 14*(δ/64) := by
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left p g.le]
  linarith

end Gibbs.LocalTest
