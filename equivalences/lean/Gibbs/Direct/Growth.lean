import Gibbs.Direct.Budget

/-! # An explicit polynomial bound for the logarithm of the energy coefficient -/
noncomputable section
open Real Finset Filter
namespace Gibbs
open Iteration
namespace Direct

variable {d n r s k m N M R : ℕ} {a b c e C D J ε δ : ℝ} {F : Family d}

lemma count_bound (d : ℕ) (i : 1 ≤ s) :
    (countAt d s : ℝ) ≤ (1+15^d)*(s:ℝ)^(d+1) := by
  have j : (1:ℝ) ≤ s := Nat.one_le_cast.mpr i
  unfold countAt
  push_cast
  rw [add_mul,one_mul]
  apply add_le_add
  · rw [pow_succ]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ j)
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ j (Nat.le_succ d)) (show (0:ℝ) ≤ 15^d by positivity))
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d

lemma price_bound (d R : ℕ) (j : 0 ≤ J) (i : 1 ≤ s) (p : 0 < D) :
    weight d R J (countAt d s) * (countAt d s * D) ≤
      exp (((Rows.energyRate d R J 1+D)*(1+15^d)^2)*(s:ℝ)^((d+1)*2)) := by
  let w := Rows.energyRate d R J 1
  have g : 0 < w := Rows.energyRate_pos d R j zero_le_one
  let m := (countAt d s : ℝ)
  have t : 1 ≤ m := Nat.one_le_cast.mpr (i.trans (Nat.le_add_right _ _))
  have k : m*D ≤ exp (D*m^2) := by
    have a := mul_le_mul_of_nonneg_left (show m ≤ m^2 by nlinarith) p.le
    linarith [add_one_le_exp (D*m^2)]
  apply (mul_le_mul_of_nonneg_left k (exp_pos (w*m^2)).le).trans
  rw [←exp_add,←add_mul,exp_le_exp,mul_assoc,pow_mul,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (count_bound d i) 2)
    (add_pos g p).le

end Direct
end Gibbs
