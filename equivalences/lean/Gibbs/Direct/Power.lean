import Gibbs.Direct.Scale

/-! # Any polynomial times the stretched exponential tends to zero -/
noncomputable section
open Real Finset Filter
namespace Gibbs
open Iteration
namespace Direct

variable {d n r s k m N M R : ℕ} {a b c e C D J ε δ : ℝ} {F : Family d}

lemma power_le (d : ℕ) : power d ≤ 1 := by
  unfold power
  rw [div_le_iff₀ (log_pos (zoom_gt d)),one_mul]
  exact log_le_log (by norm_num) (by exact_mod_cast Scale.zoom_two d)

lemma stretch_le (d : ℕ) (p : 1 ≤ r) : (r:ℝ)^power d ≤ r := by
  exact (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr p) (power_le d)).trans
    (rpow_one _).le

lemma absorb_power (d n : ℕ) (q : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℕ, 1 ≤ r →
      (r:ℝ)^n * exp (-c*(r:ℝ)^power d) ≤ A * exp (-(c/2)*(r:ℝ)^power d) := by
  obtain ⟨k,u⟩ := exists_nat_gt (1/power d)
  obtain ⟨A,p,h⟩ := poly_exp (k*n) (show (0:ℝ) ≤ 1 by norm_num) q
  refine ⟨A,p,fun r i => ?_⟩
  have v : 1 ≤ power d * (k:ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (power_pos d)).mp u).le
  have a := rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr i : (1:ℝ) ≤ r) v
  rw [rpow_one,rpow_mul_natCast (by positivity)] at a
  have z := h ((r:ℝ)^power d) (by positivity)
  rw [one_mul,pow_mul] at z
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ n)
    (exp_pos _).le) z
  exact a.trans (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) k)

end Direct
end Gibbs
