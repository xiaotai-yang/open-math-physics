import Gibbs.Threshold.Primitive

/-! # A polynomial derivative concentrated near a prescribed small level -/
noncomputable section
open Polynomial Finset Real Filter
namespace Gibbs.Threshold
variable {p q g h : ℝ[X]} {a b c x y z δ ε ζ L M C : ℝ}

lemma power (u : 0 < b) (v : b < 1) (w : 0 < δ) :
    ∃ n : ℕ, (1-b^2)^n ≤ δ*((1-(b/2)^2)^n*(b/2)) := by
  have d : 0 < 1-(b/2)^2 := by nlinarith
  have e : 0 ≤ (1-b^2)/(1-(b/2)^2) := div_nonneg (by nlinarith) d.le
  have l : (1-b^2)/(1-(b/2)^2) < 1 := (div_lt_one d).mpr (by nlinarith)
  obtain ⟨n,h⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one e l).eventually
    (gt_mem_nhds (show 0 < δ*(b/2) by positivity))).exists
  rw [div_pow] at h
  exact ⟨n,((div_le_iff₀ (pow_pos d n)).mp h.le).trans_eq (by ring)⟩

def bell (a : ℝ) (n : ℕ) : ℝ[X] := (1-(X-Polynomial.C a)^2)^n

lemma shape (a x : ℝ) (n : ℕ) : (bell a n).eval x = (1-(x-a)^2)^n := by
  simp only [bell,eval_pow,eval_sub,eval_one,eval_X,eval_C]

lemma unit (u : 0 < a) (v : a ≤ 1/4) (m : x ∈ Set.Icc (0:ℝ) 1) : (x-a)^2 ≤ 1 :=
  by nlinarith [m.1,m.2,show -1 ≤ x-a by linarith [m.1],show x-a ≤ 1 by linarith [m.2]]

lemma mass (u : 0 < a) (v : a ≤ 1/4) (b₁ : 0 < b) (b₂ : b < 1) {n : ℕ}
    (e : derivative p = bell a n) (k : p.eval 0 = 0) :
    (1-(b/2)^2)^n*(b/2) ≤ p.eval 1 := by
  have l : a ≤ a+b/2 := by linarith
  have r : a+b/2 ≤ 1 := by linarith
  have h : ∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ (derivative p).eval z := by
    intro z m
    rw [e,shape]
    exact pow_nonneg (sub_nonneg.mpr (unit u v m)) _
  obtain ⟨z,⟨i,j⟩,d⟩ := point p l
  rw [e,shape,add_sub_cancel_left] at d
  have t : 1-(b/2)^2 ≤ 1-(z-a)^2 := by
    apply sub_le_sub_left
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by nlinarith) t n)
    (half_pos b₁).le).trans
  rw [←d]
  linarith [growth h le_rfl u.le (l.trans r),growth h u.le l r,
    growth h (u.le.trans l) r le_rfl]

end Gibbs.Threshold
