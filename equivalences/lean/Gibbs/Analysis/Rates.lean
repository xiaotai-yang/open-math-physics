import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The two logarithmic scales in rapid mixing
The time offset may depend on volume. The coefficient of log(1/ε) controls the
spectral gap, independently of that offset.
-/
noncomputable section
open Real
namespace Gibbs

def mixTime (A B : ℝ) (n : ℕ) (ε : ℝ) : ℝ := A * log (2+n) + B * log ε⁻¹
def overhead (C α : ℝ) := (1 + log (2*C) / log 2) / α

lemma overhead_pos {C α : ℝ} (hC : 1 ≤ C) (ha : 0 < α) : 0 < overhead C α := by
  have h := log_pos (show (1:ℝ) < 2*C by linarith)
  have k := log_pos (show (1:ℝ) < 2 by norm_num)
  unfold overhead
  positivity

lemma mixTime_nonneg {A B ε : ℝ} (n : ℕ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : 0 < ε) (hu : ε ≤ 1) : 0 ≤ mixTime A B n ε :=
  add_nonneg (mul_nonneg ha (log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)))
    (mul_nonneg hb (by rw [log_inv]; exact neg_nonneg.mpr (log_nonpos he.le hu)))

lemma mixing_budget {C α ε t : ℝ} (n : ℕ) (hC : 1 ≤ C) (ha : 0 < α) (he : 0 < ε)
    (ht : mixTime (overhead C α) (2/α) n ε ≤ t) :
    2 * (exp (-α*t) * (C * (2+n))) ≤ ε^2 := by
  have hc : 0 < C := by linarith
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have hl := log_le_log (show (0:ℝ) < 2 by norm_num)
    (show (2:ℝ) ≤ 2+n by simp)
  have k : log (2*C) ≤ (log (2*C) / log 2) * log (2+n) := by
    calc
      _ = log (2*C) / log 2 * log 2 := (div_mul_cancel₀ _ h₂.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (div_nonneg (log_nonneg (by linarith)) h₂.le)
  have h : (1 + log (2*C) / log 2) * log (2+n) + 2 * (-log ε) ≤ α*t := by
    unfold mixTime overhead at ht
    rw [log_inv, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div] at ht
    exact (div_le_iff₀' ha).mp ht
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity), log_mul (exp_pos _).ne' (by positivity),
    log_mul hc.ne' (by positivity), log_exp, log_pow, Nat.cast_ofNat]
  rw [log_mul (by norm_num) hc.ne'] at k h
  linarith

/-- A nonzero mode cannot decay more slowly than the accuracy term in a
uniform all-accuracies estimate. No diagonalizability assumption is needed. -/
lemma signal_rate {K c T B r : ℝ} (hK : 0 < K) (hc : 0 < c) (hB : 0 < B)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1/2 →
      exp (-(T + B*log ε⁻¹)*r) * c ≤ ε*K) : B⁻¹ ≤ r := by
  by_contra! hr
  have u : 0 < 1 - B*r := by
    rw [inv_eq_one_div] at hr
    linarith [(lt_div_iff₀ hB).mp hr]
  let x := max (log 2) ((log K - log c + T*r) / (1 - B*r)) + 1
  have xl : log 2 < x := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have xr : (log K - log c + T*r) / (1 - B*r) < x :=
    lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have e : exp (-x) < 1/2 := by
    rw [exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) ((log_lt_iff_lt_exp (by norm_num)).mp xl)
  have b := log_le_log (mul_pos (exp_pos _) hc) (h _ (exp_pos _) e)
  rw [log_mul (exp_pos _).ne' hc.ne', log_exp, log_inv, log_exp,
    log_mul (exp_pos _).ne' hK.ne', log_exp] at b
  linarith [(div_lt_iff₀ u).mp xr]

end Gibbs
