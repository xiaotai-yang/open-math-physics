import JointAreaLaws.Process.Gauge

/-! Uniform first order estimates for a product of exact exponential and Euler factors. -/
noncomputable section
namespace JointAreaLaws.Process
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {A : Type} [NormedRing A] [NormOneClass A]

structure Expansion (P U : A) (x : ℝ) : Prop where
  size : ‖U‖ ≤ x
  value : ‖P‖ ≤ exp x
  shift : ‖P-1‖ ≤ x * exp x
  rem : ‖P-1-U‖ ≤ x^2 * exp x

namespace Expansion

variable {P Q U V : A} {x y : ℝ}

omit [NormOneClass A] in
theorem nonneg (h : Expansion P U x) : 0 ≤ x := (norm_nonneg _).trans h.size

theorem euler (h : ‖U‖ ≤ x) : Expansion (1+U) U x := by
  refine ⟨h,(norm_add_le _ _).trans ?_,?_,?_⟩
  · rw [norm_one,add_comm]
    exact (add_le_add_left h _).trans (Real.add_one_le_exp _)
  · rw [add_sub_cancel_left]
    exact h.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h)
      (one_le_exp ((norm_nonneg _).trans h)))
  · rw [add_sub_cancel_left,sub_self,norm_zero]
    positivity

theorem identity : Expansion (1 : A) 0 0 := by
  simpa using euler (norm_zero (E := A)).le

omit [NormOneClass A] in
theorem mul (h : Expansion P U x) (g : Expansion Q V y) :
    Expansion (P*Q) (U+V) (x+y) := by
  have hx := h.nonneg
  have hy := g.nonneg
  have ht : 1 ≤ exp x := one_le_exp hx
  refine ⟨(norm_add_le _ _).trans (add_le_add h.size g.size),?_,?_,?_⟩
  · rw [exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul h.value g.value (norm_nonneg _) (exp_pos _).le)
  · rw [show P*Q-1 = (P-1)*Q + (Q-1) by noncomm_ring,exp_add]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul h.shift g.value (norm_nonneg _) (by positivity)))
        (g.shift.trans (le_mul_of_one_le_left (by positivity) ht))).trans_eq ?_)
    ring
  · rw [show P*Q-1-(U+V) = (P-1-U)*Q + U*(Q-1) + (Q-1-V) by noncomm_ring,exp_add]
    apply (norm_add_le _ _).trans
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul h.rem g.value (norm_nonneg _) (by positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul h.size g.shift (norm_nonneg _) hx))))
      g.rem).trans ?_
    have he : x*(y*exp y) + y^2*exp y ≤ 2*x*y*exp x*exp y + y^2*exp x*exp y := by
      calc
        _ ≤ exp x*(x*(y*exp y) + y^2*exp y) := le_mul_of_one_le_left (by positivity) ht
        _ ≤ _ := by nlinarith [show 0 ≤ x*y*exp x*exp y by positivity]
    linarith

omit [NormOneClass A] in
theorem distance (h : Expansion P U x) (g : Expansion Q U x) :
    ‖P-Q‖ ≤ 2*x^2 * exp x := by
  rw [show P-Q = (P-1-U)-(Q-1-U) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add h.rem g.rem).trans_eq (by ring))

variable [NormedAlgebra ℂ A] [CompleteSpace A]

theorem tail (k : ℕ) (h : ‖U‖ ≤ x) :
    ‖NormedSpace.exp U - ∑ i ∈ range k,(i.factorial : ℂ)⁻¹ • U^i‖ ≤ x^k * exp x := by
  have hx := (norm_nonneg _).trans h
  have ht := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) U
  have hr := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  rw [← Real.exp_eq_exp_ℝ] at hr
  refine (show HasSum (fun i : ℕ => ((i+k).factorial : ℂ)⁻¹ • U^(i+k))
      (NormedSpace.exp U - ∑ i ∈ range k,(i.factorial : ℂ)⁻¹ • U^i) from
    (hasSum_nat_add_iff (f := fun i => (i.factorial : ℂ)⁻¹ • U^i) k).mpr (by
      rw [sub_add_cancel];exact ht)).norm_le_of_bounded (hr.mul_left (x^k)) fun i => ?_
  simp only [norm_smul,norm_inv,Complex.norm_natCast,smul_eq_mul]
  rw [mul_left_comm (x^k),mul_comm (x^k),← pow_add]
  refine mul_le_mul ?_ ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h _))
    (norm_nonneg _) (by positivity)
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_add_right i k))

theorem exact_exp (h : ‖U‖ ≤ x) : Expansion (NormedSpace.exp U) U x := by
  refine ⟨h,?_,?_,?_⟩
  · simpa using tail 0 h
  · simpa using tail 1 h
  · simpa [sum_range_succ,← sub_sub] using tail 2 h

end Expansion


end JointAreaLaws.Process
