import Gibbs.Planar.Exponential
import Gibbs.Planar.Overlap

/-! # A slowly vanishing overlap still contracts to zero -/
noncomputable section
open Real
namespace Gibbs.Planar

open Filter
variable {d R r s n j α k : ℕ} {J K C c γ ε : ℝ}

lemma progress (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ) ≤ turns k * reserve (C*k) := by
  filter_upwards [large (8*C+10),large 1] with k h x
  calc
    (k:ℝ) ≤ exp ((k:ℝ)^2 - 8*(C*k+1)) := by
      apply le_trans _ (add_one_le_exp _)
      nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k)]
    _ ≤ turns k * reserve (C*k) := by
      rw [sub_eq_add_neg,exp_add]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (exp_pos _).le

lemma residual (p : 0 ≤ C) (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (1-reserve (C*k))^(turns k) ≤ ε := by
  filter_upwards [progress C,small_exp zero_lt_one zero_lt_one e] with k h v
  have a := reserve_small (show 0 ≤ C*(k:ℝ) by positivity)
  have b : 1-reserve (C*k) ≤ exp (-(reserve (C*k))) := by
    linarith [add_one_le_exp (-(reserve (C*k)))]
  apply (pow_le_pow_left₀ (by linarith) b (turns k)).trans
  rw [←exp_nat_mul]
  rw [one_mul] at v
  exact (exp_le_exp.mpr (by linarith : (turns k:ℝ) * -reserve (C*k) ≤ -1*k)).trans v

end Gibbs.Planar
