import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The numbers of the local computation

All lengths of the local computation are powers of one natural number `t`. The accuracy is `e^{-E}` with
`E = log Q`, and `t` is the smallest number with `E ≤ t ^ K`. So `t ^ K ≤ 2 ^ K (E + 1)`. The lengths are at most
`t ^ e` with exponents `e` that do not depend on `K`, words have at most `t ^ (K - 1)` letters, up to constants, and
the cost of one local computation is `2 ^ (C t ^ (K - 1) (1 + log t))`. This is smaller than every power of `Q`.

* `scaleNumber`: the number `t`.
* `le_scaleNumber_pow`, `scaleNumber_pow_le`: its two bounds.
* `exists_cost_le`: the cost is at most `C' Q ^ ξ` for every `ξ > 0`.
* `exists_log_le`: logarithms of `t` are small.
-/

noncomputable section
open Real

namespace LocalExpectations

/-- The number `t` for the accuracy `E`: the smallest one with `E ≤ t ^ K`, and at least one. -/
def scaleNumber (K : ℕ) (E : ℝ) : ℕ := max 1 ⌈E ^ (1 / K : ℝ)⌉₊

theorem one_le_scaleNumber (K : ℕ) (E : ℝ) : 1 ≤ scaleNumber K E := le_max_left _ _

theorem le_scaleNumber_pow {K : ℕ} (hK : K ≠ 0) {E : ℝ} (hE : 0 ≤ E) : E ≤ (scaleNumber K E : ℝ) ^ K := by
  have h1 : E ^ (1 / K : ℝ) ≤ (scaleNumber K E : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  calc E = (E ^ (1 / K : ℝ)) ^ K := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hE, one_div, inv_mul_cancel₀ (by exact_mod_cast hK), Real.rpow_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hE _) h1 K

theorem scaleNumber_pow_le {K : ℕ} (hK : K ≠ 0) {E : ℝ} (hE : 0 ≤ E) : (scaleNumber K E : ℝ) ^ K ≤ 2 ^ K * (E + 1) := by
  have h0 : 0 ≤ E ^ (1 / K : ℝ) := Real.rpow_nonneg hE _
  have h1 : (scaleNumber K E : ℝ) ≤ 2 * (E + 1) ^ (1 / K : ℝ) := by
    have h2 : (1 : ℝ) ≤ (E + 1) ^ (1 / K : ℝ) := Real.one_le_rpow (by linarith) (by positivity)
    have h3 : E ^ (1 / K : ℝ) ≤ (E + 1) ^ (1 / K : ℝ) :=
      Real.rpow_le_rpow hE (by linarith) (by positivity)
    rw [scaleNumber, Nat.cast_max]
    refine max_le (by push_cast; linarith) ?_
    exact (Nat.ceil_lt_add_one h0).le.trans (by linarith)
  calc (scaleNumber K E : ℝ) ^ K ≤ (2 * (E + 1) ^ (1 / K : ℝ)) ^ K := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 K
    _ = 2 ^ K * (E + 1) := by
        rw [mul_pow, ← Real.rpow_natCast ((E + 1) ^ (1 / K : ℝ)), ← Real.rpow_mul (by linarith), one_div,
          inv_mul_cancel₀ (by exact_mod_cast hK), Real.rpow_one]

/-- The number `t` is large if `E` is large. -/
theorem le_scaleNumber {K : ℕ} (hK : K ≠ 0) {E : ℝ} {t₀ : ℕ} (hE : (t₀ : ℝ) ^ K ≤ E) : t₀ ≤ scaleNumber K E := by
  have hE0 : 0 ≤ E := (by positivity : (0 : ℝ) ≤ (t₀ : ℝ) ^ K).trans hE
  have h1 := hE.trans (le_scaleNumber_pow hK hE0)
  exact_mod_cast le_of_pow_le_pow_left₀ hK (Nat.cast_nonneg _) h1

/-- Logarithms are small against powers. -/
theorem log_le_two_mul_sqrt {t : ℝ} (ht : 1 ≤ t) : Real.log t ≤ 2 * √t := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < t))
  rw [Real.log_sqrt (by linarith)] at h1
  linarith

/-- **The cost of a local computation is smaller than every power of `Q = e^E`.** -/
theorem exists_cost_le {K : ℕ} (hK : 1 ≤ K) (C : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ E : ℝ, 0 ≤ E → ∀ t : ℕ, 1 ≤ t → (t : ℝ) ^ K ≤ 2 ^ K * (E + 1) →
      Real.exp (C * (t : ℝ) ^ (K - 1) * (1 + Real.log t)) ≤ C' * Real.exp (ξ * E) := by
  -- beyond the number `t₀` the exponent is at most `ξ t ^ K / 2 ^ K`
  set C₁ : ℝ := max C 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  set c : ℝ := 3 * C₁ * 2 ^ K / ξ with hc
  have hc0 : 0 ≤ c := by positivity
  set B : ℝ := C₁ * (c ^ 2) ^ (K - 1) * (3 * √(c ^ 2)) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨Real.exp (B + ξ), Real.exp_pos _, fun E hE t ht htE => ?_⟩
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 1 ≤ √(t : ℝ) := Real.one_le_sqrt.mpr ht1
  have h1 : 1 + Real.log t ≤ 3 * √(t : ℝ) := by linarith [log_le_two_mul_sqrt ht1]
  have h0 : 0 ≤ 1 + Real.log t := by linarith [Real.log_nonneg ht1]
  have h2 : C * (t : ℝ) ^ (K - 1) * (1 + Real.log t) ≤ C₁ * (t : ℝ) ^ (K - 1) * (3 * √(t : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) h1 h0 (by positivity)
  refine h2.trans ?_
  rcases le_total (t : ℝ) (c ^ 2) with h | h
  · have h3 : C₁ * (t : ℝ) ^ (K - 1) * (3 * √(t : ℝ)) ≤ B := by
      rw [hB]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le h _) hC₁0) ?_ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)
    have : 0 ≤ ξ * E := by positivity
    linarith
  · have h4 : c ≤ √(t : ℝ) := Real.le_sqrt_of_sq_le h
    have h5 : (t : ℝ) ^ K = (t : ℝ) ^ (K - 1) * (√(t : ℝ) * √(t : ℝ)) := by
      rw [Real.mul_self_sqrt ht0.le, ← pow_succ, Nat.sub_add_cancel hK]
    have h6 : C₁ * (t : ℝ) ^ (K - 1) * (3 * √(t : ℝ)) ≤ ξ / 2 ^ K * (t : ℝ) ^ K := by
      have h7 : 3 * C₁ = c * (ξ / 2 ^ K) := by rw [hc]; field_simp
      calc _ = 3 * C₁ * ((t : ℝ) ^ (K - 1) * √(t : ℝ)) := by ring
        _ = c * (ξ / 2 ^ K) * ((t : ℝ) ^ (K - 1) * √(t : ℝ)) := by rw [h7]
        _ ≤ √(t : ℝ) * (ξ / 2 ^ K) * ((t : ℝ) ^ (K - 1) * √(t : ℝ)) := by gcongr
        _ = _ := by rw [h5]; ring
    have h8 : ξ / 2 ^ K * (t : ℝ) ^ K ≤ ξ * (E + 1) := by
      calc _ ≤ ξ / 2 ^ K * (2 ^ K * (E + 1)) := mul_le_mul_of_nonneg_left htE (by positivity)
        _ = _ := by field_simp
    linarith

/-- For every power there is a number from which on `C (1 + log t) ≤ t`. -/
theorem exists_log_le (C : ℝ) : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → C * (1 + Real.log t) ≤ t := by
  set C₁ : ℝ := max C 0
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  refine ⟨max 1 ⌈(3 * C₁) ^ 2⌉₊, le_max_left _ _, fun t ht => ?_⟩
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (le_max_left _ _).trans ht
  have h1 : (3 * C₁) ^ 2 ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ht)
  have h2 : 3 * C₁ ≤ √(t : ℝ) := Real.le_sqrt_of_sq_le h1
  have h3 : 1 + Real.log t ≤ 3 * √(t : ℝ) := by
    linarith [log_le_two_mul_sqrt ht1, Real.one_le_sqrt.mpr ht1]
  have h0 : 0 ≤ 1 + Real.log t := by linarith [Real.log_nonneg ht1]
  calc C * (1 + Real.log t) ≤ C₁ * (3 * √(t : ℝ)) := mul_le_mul (le_max_left _ _) h3 h0 hC₁0
    _ = 3 * C₁ * √(t : ℝ) := by ring
    _ ≤ √(t : ℝ) * √(t : ℝ) := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    _ = t := Real.mul_self_sqrt (by linarith)

end LocalExpectations
