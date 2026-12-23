import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The numbers of the main loop

This file contains only estimates for real numbers. Let `n = L²`, let `Q = 2 n (1 + T) / ε` be the size of
the problem, and let `S = n³ (1 + T) / ε²`. `Numbers.exists_numbers_explicit` chooses

* the precision `p` of the input, with `2^p ≤ C Q²`,
* the number `2^h` of steps of the chain, a power of two with `2^h ≤ C S log Q`,
* the accuracy `η = 1 / (64 · 2^h)` of the programs of Proposition 2. Then `2^{p + 1} (2 n) / η ≤ C Q⁷`. If
  a call costs at most `C (2^{p + 1} 2 n / η)^{ξ / 14}` bit operations, the calls and the logarithms cost at
  most a factor `C Q^{ξ / 2}` each, and the total number of bit operations is at most `C S Q^ξ`.
-/

noncomputable section

namespace LocalExpectations
namespace Numbers

/-- The smallest power of two above a number `a ≥ 1`. -/
theorem two_pow_ceil {a : ℝ} (ha : 1 ≤ a) : a ≤ 2 ^ ⌈Real.logb 2 a⌉₊ ∧ (2 : ℝ) ^ ⌈Real.logb 2 a⌉₊ ≤ 2 * a :=
    by
  have h0 : 0 < a := by linarith
  have h1 : (2 : ℝ) ^ (Real.logb 2 a) = a := Real.rpow_logb two_pos (by norm_num) h0
  have h2 : 0 ≤ Real.logb 2 a := Real.logb_nonneg (by norm_num) ha
  constructor
  · calc a = (2 : ℝ) ^ (Real.logb 2 a) := h1.symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 a⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  · calc (2 : ℝ) ^ ⌈Real.logb 2 a⌉₊ = (2 : ℝ) ^ ((⌈Real.logb 2 a⌉₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 a + 1) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.ceil_lt_add_one h2).le
      _ = 2 * a := by rw [Real.rpow_add two_pos, h1, Real.rpow_one, mul_comm]

/-- An exponent of two is bounded by the logarithm. -/
theorem exponent_le {p m : ℕ} {c Q : ℝ} (hc : 1 ≤ c) (hQ : 1 ≤ Real.log Q) (hQ0 : 0 < Q)
    (h : (2 : ℝ) ^ p ≤ c * Q ^ m) :
    (p : ℝ) ≤ 2 * (Real.log c + m) * Real.log Q := by
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h3 : 0 ≤ Real.log c := Real.log_nonneg hc
  have h4 : (p : ℝ) * (1 / 2) ≤ p * Real.log 2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg p)
  have h5 : Real.log c ≤ Real.log c * Real.log Q := le_mul_of_one_le_right h3 hQ
  linarith

/-- The size `Q = 2n(1 + T)/ε` of the problem. -/
def size (n T ε : ℝ) : ℝ := 2 * n * (1 + T) / ε

/-- The number of steps without logarithms. -/
def steps (n T ε : ℝ) : ℝ := n ^ 3 * (1 + T) / ε ^ 2

section Basic
variable {n T ε : ℝ}

theorem size_eq (n T ε : ℝ) : size n T ε = 2 * (n * (1 + T)) * (1 / ε) := by rw [size]; ring

theorem steps_eq (n T ε : ℝ) : steps n T ε = n ^ 3 * (1 + T) * (1 / ε) ^ 2 := by rw [steps]; ring

theorem inv_ge (hε : 0 < ε) (hε4 : ε < 1 / 4) : 4 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith

theorem size_ge (hn : 1 ≤ n) (hT : 0 ≤ T) (hε : 0 < ε) (hε4 : ε < 1 / 4) : 8 ≤ size n T ε := by
  have h1 := inv_ge hε hε4
  have h2 : 1 ≤ n * (1 + T) := one_le_mul_of_one_le_of_one_le hn (by linarith)
  rw [size_eq]
  nlinarith

theorem log_size_ge (hn : 1 ≤ n) (hT : 0 ≤ T) (hε : 0 < ε) (hε4 : ε < 1 / 4) : 1 ≤ Real.log (size n T ε) := by
  have h1 : Real.log 8 ≤ Real.log (size n T ε) := Real.log_le_log (by norm_num) (size_ge hn hT hε hε4)
  have h2 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  linarith

theorem two_mul_le_size (hn : 1 ≤ n) (hT : 0 ≤ T) (hε : 0 < ε) (hε4 : ε < 1 / 4) : 2 * n ≤ size n T ε := by
  have h1 := inv_ge hε hε4
  have h2 : n ≤ n * (1 + T) := le_mul_of_one_le_right (by linarith) (by linarith)
  rw [size_eq]
  nlinarith

theorem le_steps (hn : 1 ≤ n) (hT : 0 ≤ T) (hε : 0 < ε) (hε4 : ε < 1 / 4) : n ≤ steps n T ε := by
  have h1 := inv_ge hε hε4
  have h2 : n ≤ n ^ 3 := le_self_pow₀ hn (by norm_num)
  have h3 : 1 ≤ (1 / ε) ^ 2 := one_le_pow₀ (by linarith)
  rw [steps_eq]
  calc n = n * 1 * 1 := by ring
    _ ≤ n ^ 3 * (1 + T) * (1 / ε) ^ 2 := by gcongr; linarith

theorem steps_le (hn : 1 ≤ n) (hT : 0 ≤ T) (hε : 0 < ε) (hε4 : ε < 1 / 4) : steps n T ε ≤ size n T ε ^ 3 := by
  have h1 := inv_ge hε hε4
  have h3 : (1 + T) ≤ (1 + T) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h4 : (1 / ε) ^ 2 ≤ (1 / ε) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [steps_eq, size_eq]
  calc n ^ 3 * (1 + T) * (1 / ε) ^ 2 ≤ n ^ 3 * (1 + T) ^ 3 * (1 / ε) ^ 3 := by gcongr
    _ ≤ 8 * (n ^ 3 * (1 + T) ^ 3 * (1 / ε) ^ 3) := by
        have : 0 ≤ n ^ 3 * (1 + T) ^ 3 * (1 / ε) ^ 3 := by positivity
        linarith
    _ = (2 * (n * (1 + T)) * (1 / ε)) ^ 3 := by ring

/-- **The precision of the input.** -/
theorem exists_precision (k : ℕ) {C : ℝ} (hC : 64 ≤ C) (hn : 1 ≤ n) (hT : 0 ≤ T) (hε : 0 < ε)
    (hε4 : ε < 1 / 4) :
    ∃ p : ℕ, 2 ^ k * (C * n ^ 2 * (1 + T) / ε) ≤ 2 ^ p ∧ (2 : ℝ) ^ p ≤ 2 ^ (k + 1) * C * size n T ε ^ 2 ∧
      2 ^ (k + 1) / 2 ^ p ≤ ε / 32 := by
  have h1 := inv_ge hε hε4
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have h1T : 1 ≤ 1 + T := by linarith
  have hae : 2 ^ k * (C * n ^ 2 * (1 + T) / ε) = 2 ^ k * C * (n ^ 2 * (1 + T) * (1 / ε)) := by ring
  have hq : 1 / ε ≤ n ^ 2 * (1 + T) * (1 / ε) := by
    calc 1 / ε = 1 * 1 * (1 / ε) := by ring
      _ ≤ n ^ 2 * (1 + T) * (1 / ε) := by gcongr; exact one_le_pow₀ hn
  have h64 : 64 ≤ 2 ^ k * C := by nlinarith
  have ha1 : 1 ≤ 2 ^ k * (C * n ^ 2 * (1 + T) / ε) := by rw [hae]; nlinarith
  obtain ⟨hp1, hp2⟩ := two_pow_ceil ha1
  refine ⟨_, hp1, hp2.trans ?_, ?_⟩
  · have h3 : n ^ 2 * (1 + T) * (1 / ε) ≤ size n T ε ^ 2 := by
      have h3 : (1 + T) ≤ (1 + T) ^ 2 := le_self_pow₀ h1T (by norm_num)
      have h4 : 1 / ε ≤ (1 / ε) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      rw [size_eq]
      calc n ^ 2 * (1 + T) * (1 / ε) ≤ n ^ 2 * (1 + T) ^ 2 * (1 / ε) ^ 2 := by gcongr
        _ ≤ 4 * (n ^ 2 * (1 + T) ^ 2 * (1 / ε) ^ 2) := by
            have : 0 ≤ n ^ 2 * (1 + T) ^ 2 * (1 / ε) ^ 2 := by positivity
            linarith
        _ = _ := by ring
    calc 2 * (2 ^ k * (C * n ^ 2 * (1 + T) / ε)) = 2 ^ (k + 1) * C * (n ^ 2 * (1 + T) * (1 / ε)) := by ring
      _ ≤ 2 ^ (k + 1) * C * size n T ε ^ 2 := by gcongr
  · rw [div_le_iff₀ (by positivity)]
    have h3 : 2 ^ k * 64 * (1 / ε) ≤ 2 ^ k * (C * n ^ 2 * (1 + T) / ε) := by rw [hae]; gcongr
    calc (2 : ℝ) ^ (k + 1) = ε / 32 * (2 ^ k * 64 * (1 / ε)) := by rw [pow_succ]; field_simp; norm_num
      _ ≤ ε / 32 * 2 ^ ⌈Real.logb 2 (2 ^ k * (C * n ^ 2 * (1 + T) / ε))⌉₊ :=
          mul_le_mul_of_nonneg_left (h3.trans hp1) (by positivity)

/-- **The number of steps.** -/
theorem exists_steps {C Λ : ℝ} (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hn : 1 ≤ n) (hT : 0 ≤ T) (hε : 0 < ε)
    (hε4 : ε < 1 / 4) :
    ∃ h : ℕ, 10000 * (Λ * n ^ 2 * (1 + T) * Real.log (2 * n) * (1 + Λ * n) + C ^ 2) / ε ^ 2 ≤ 2 ^ h ∧
      (2 : ℝ) ^ h ≤ 20000 * (2 * Λ ^ 2 + C ^ 2) * steps n T ε * Real.log (size n T ε) ∧
      1 / (64 * 2 ^ h) ≤ ε / 64 := by
  have h1 := inv_ge hε hε4
  have h1T : 1 ≤ 1 + T := by linarith
  have hl : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  have hlQ : Real.log (2 * n) ≤ Real.log (size n T ε) :=
    Real.log_le_log (by linarith) (two_mul_le_size hn hT hε hε4)
  have hlQ1 := log_size_ge hn hT hε hε4
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hΛ0 : 0 ≤ Λ := by linarith
  have hA0 : 0 ≤ Λ * n ^ 2 * (1 + T) * Real.log (2 * n) * (1 + Λ * n) := by positivity
  have he : 10000 * (Λ * n ^ 2 * (1 + T) * Real.log (2 * n) * (1 + Λ * n) + C ^ 2) / ε ^ 2 =
      10000 * (Λ * n ^ 2 * (1 + T) * Real.log (2 * n) * (1 + Λ * n) + C ^ 2) * (1 / ε) ^ 2 := by ring
  have hM : 10000 * (1 / ε) ^ 2 ≤
      10000 * (Λ * n ^ 2 * (1 + T) * Real.log (2 * n) * (1 + Λ * n) + C ^ 2) / ε ^ 2 := by
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : 1 / ε ≤ (1 / ε) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  obtain ⟨hh1, hh2⟩ := two_pow_ceil (a := 10000 *
    (Λ * n ^ 2 * (1 + T) * Real.log (2 * n) * (1 + Λ * n) + C ^ 2) / ε ^ 2) (by linarith)
  refine ⟨_, hh1, hh2.trans ?_, ?_⟩
  · have h3 : Λ * n ^ 2 * (1 + T) * Real.log (2 * n) * (1 + Λ * n) ≤
        2 * Λ ^ 2 * (n ^ 3 * (1 + T) * Real.log (size n T ε)) := by
      have h4 : 1 + Λ * n ≤ 2 * (Λ * n) := by nlinarith
      calc Λ * n ^ 2 * (1 + T) * Real.log (2 * n) * (1 + Λ * n)
          ≤ Λ * n ^ 2 * (1 + T) * Real.log (size n T ε) * (2 * (Λ * n)) := by gcongr
        _ = _ := by ring
    have h5 : 1 ≤ n ^ 3 * (1 + T) * Real.log (size n T ε) := by
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ n ^ 3 * (1 + T) * Real.log (size n T ε) := by gcongr; exact one_le_pow₀ hn
    have h6 : C ^ 2 ≤ C ^ 2 * (n ^ 3 * (1 + T) * Real.log (size n T ε)) :=
        le_mul_of_one_le_right (by linarith) h5
    rw [he, steps_eq]
    calc 2 * (10000 * (Λ * n ^ 2 * (1 + T) * Real.log (2 * n) * (1 + Λ * n) + C ^ 2) * (1 / ε) ^ 2)
        ≤ 2 * (10000 * (2 * Λ ^ 2 * (n ^ 3 * (1 + T) * Real.log (size n T ε)) +
            C ^ 2 * (n ^ 3 * (1 + T) * Real.log (size n T ε))) * (1 / ε) ^ 2) := by gcongr
      _ = _ := by ring
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h3 : 1 / ε ≤ 2 ^ ⌈Real.logb 2 (10000 *
        (Λ * n ^ 2 * (1 + T) * Real.log (2 * n) * (1 + Λ * n) + C ^ 2) / ε ^ 2)⌉₊ := by linarith
    rw [div_le_iff₀ hε] at h3
    linarith

end Basic

/-- **The cost.** Here `S` is the number of steps without logarithms, `lQ` is the logarithm of the size, and
`X` bounds the cost of a call. -/
theorem cost_le {n S lQ Y X C₁ C₅ C₇ C₈ C₉ C₁₀ cE cb conv prep query step len K : ℝ} {p h : ℕ}
    (hn : 0 ≤ n) (hnS : n ≤ S) (hS : 1 ≤ S) (hY : 1 ≤ Y) (hC₁ : 0 ≤ C₁) (hC₅ : 0 ≤ C₅) (hC₇ : 0 ≤ C₇)
    (hC₈ : 0 ≤ C₈) (hC₉ : 0 ≤ C₉) (hC₁₀ : 0 ≤ C₁₀) (hcE : 0 ≤ cE) (hcb : 0 ≤ cb) (hlY : lQ ≤ C₈ * Y)
        (hX : X ≤ C₇ * Y)
    (hp : (p : ℝ) ≤ C₉ * lQ) (hh : (h : ℝ) ≤ C₁₀ * lQ) (h2 : (2 : ℝ) ^ h ≤ C₅ * S * lQ) (hquery0 : 0 ≤ query)
    (hstep0 : 0 ≤ step) (hconv : conv ≤ cE * n * (p + cb)) (hprep : prep ≤ C₁ * n * X)
        (hquery : query ≤ C₁ * X)
    (hstep : step ≤ C₁ * X) (hlen : len ≤ C₁ * X) (hK0 : 0 ≤ K) (hK : K ≤ len + h + 2) :
    conv + (prep + (K + (2 ^ h + 1) * (query + (5 * K + 2) + step))) ≤
      (cE * (C₉ * C₈ + cb) + C₁ * C₇ + (C₁ * C₇ + C₁₀ * C₈ + 2) +
        2 * (C₅ * C₈) * (5 * (C₁ * C₇ + C₁₀ * C₈ + 2) + 2 * (C₁ * C₇) + 2)) * (S * (Y * Y)) := by
  have hS0 : 0 ≤ S := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hYY1 : Y ≤ Y * Y := le_mul_of_one_le_left hY0 hY
  have h1 : C₁ * X ≤ C₁ * C₇ * Y := by rw [mul_assoc]; gcongr
  have hpY : (p : ℝ) ≤ C₉ * C₈ * Y := hp.trans (by rw [mul_assoc]; gcongr)
  have hhY : (h : ℝ) ≤ C₁₀ * C₈ * Y := hh.trans (by rw [mul_assoc]; gcongr)
  have hKY : K ≤ (C₁ * C₇ + C₁₀ * C₈ + 2) * Y := by linarith
  have h2h : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ one_le_two
  have h2hS : (2 : ℝ) ^ h + 1 ≤ 2 * (C₅ * C₈) * (S * Y) := by
    have h3 : (2 : ℝ) ^ h ≤ C₅ * C₈ * (S * Y) := h2.trans (by
      calc C₅ * S * lQ ≤ C₅ * S * (C₈ * Y) := by gcongr
        _ = _ := by ring)
    linarith
  have e1 : conv ≤ cE * (C₉ * C₈ + cb) * (S * (Y * Y)) := by
    refine hconv.trans ?_
    have h3 : (p : ℝ) + cb ≤ (C₉ * C₈ + cb) * Y := by nlinarith
    calc cE * n * (p + cb) ≤ cE * S * ((C₉ * C₈ + cb) * (Y * Y)) := by
          have h4 : (C₉ * C₈ + cb) * Y ≤ (C₉ * C₈ + cb) * (Y * Y) := by gcongr
          have h5 : 0 ≤ (p : ℝ) + cb := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hnS hcE) (h3.trans h4) h5 (by positivity)
      _ = _ := by ring
  have e2 : prep ≤ C₁ * C₇ * (S * (Y * Y)) := by
    refine hprep.trans ?_
    have h4 : C₁ * C₇ * Y ≤ C₁ * C₇ * (Y * Y) := by gcongr
    calc C₁ * n * X = n * (C₁ * X) := by ring
      _ ≤ n * (C₁ * C₇ * (Y * Y)) := mul_le_mul_of_nonneg_left (h1.trans h4) hn
      _ ≤ S * (C₁ * C₇ * (Y * Y)) := by gcongr
      _ = _ := by ring
  have h13 : 0 ≤ C₁ * C₇ + C₁₀ * C₈ + 2 := by positivity
  have e3 : K ≤ (C₁ * C₇ + C₁₀ * C₈ + 2) * (S * (Y * Y)) := by
    refine hKY.trans (mul_le_mul_of_nonneg_left ?_ h13)
    calc Y ≤ 1 * (Y * Y) := by linarith
      _ ≤ S * (Y * Y) := by gcongr
  have e4 : query + (5 * K + 2) + step ≤ (5 * (C₁ * C₇ + C₁₀ * C₈ + 2) + 2 * (C₁ * C₇) + 2) * Y := by linarith
  have e5 : (2 ^ h + 1) * (query + (5 * K + 2) + step) ≤
      2 * (C₅ * C₈) * (5 * (C₁ * C₇ + C₁₀ * C₈ + 2) + 2 * (C₁ * C₇) + 2) * (S * (Y * Y)) := by
    calc (2 ^ h + 1) * (query + (5 * K + 2) + step)
        ≤ 2 * (C₅ * C₈) * (S * Y) * ((5 * (C₁ * C₇ + C₁₀ * C₈ + 2) + 2 * (C₁ * C₇) + 2) * Y) :=
          mul_le_mul h2hS e4 (by positivity) (by positivity)
      _ = _ := by ring
  linarith

/-- The cost of a call, in terms of the size of the problem. -/
theorem call_le {n Q ξ C₄ C₅ : ℝ} {p h : ℕ} (hξ : 0 < ξ) (hn : 0 ≤ n) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅)
    (hnQ : 2 * n ≤ Q)
    (hp : (2 : ℝ) ^ p ≤ C₄ * Q ^ 2) (hh : (2 : ℝ) ^ h ≤ C₅ * Q ^ 4) :
    (2 ^ (p + 1) * (2 * n) / (1 / (64 * 2 ^ h)) : ℝ) ^ (ξ / 14) ≤
        (128 * C₄ * C₅) ^ (ξ / 14) * Q ^ (ξ / 2) := by
  have hQ0 : 0 ≤ Q := by linarith
  have h1 : (2 ^ (p + 1) * (2 * n) / (1 / (64 * 2 ^ h)) : ℝ) ≤ 128 * C₄ * C₅ * Q ^ 7 := by
    calc (2 ^ (p + 1) * (2 * n) / (1 / (64 * 2 ^ h)) : ℝ) = 128 * 2 ^ p * (2 * n) * 2 ^ h := by
          rw [pow_succ]; field_simp; ring
      _ ≤ 128 * (C₄ * Q ^ 2) * Q * (C₅ * Q ^ 4) := by gcongr
      _ = 128 * C₄ * C₅ * Q ^ 7 := by ring
  refine (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast Q 7, ← Real.rpow_mul hQ0]
  congr 2
  push_cast
  ring

/-- The constant for the number of digits of the input. It does not depend on the temperature. -/
def digitsConst (k : ℕ) (C₂ : ℝ) : ℝ := 2 * (Real.log (2 ^ (k + 1) * max C₂ 64) + (2 : ℕ))

/-- The constant for the number of steps of the chain. -/
def stepsConst (C₁ Λ : ℝ) : ℝ := 20000 * (2 * Λ ^ 2 + C₁ ^ 2)

/-- The constant for the cost of a call: `C₁` times the size of the call to the power `ξ / 14`. -/
def callConst (k : ℕ) (ξ C₂ C₁ Λ : ℝ) : ℝ :=
  C₁ * (128 * (2 ^ (k + 1) * max C₂ 64) * stepsConst C₁ Λ) ^ (ξ / 14)

/-- The constant for the number of digits of the sum. -/
def sumConst (k : ℕ) (ξ C₂ C₁ Λ : ℝ) : ℝ :=
  callConst k ξ C₂ C₁ Λ + 2 * (Real.log (stepsConst C₁ Λ) + (4 : ℕ)) * (2 / ξ) + 2

/-- The constant for the number of bit operations. -/
def costConst (k : ℕ) (ξ C₂ cE cb C₁ Λ : ℝ) : ℝ :=
  cE * (digitsConst k C₂ * (2 / ξ) + cb) + callConst k ξ C₂ C₁ Λ + sumConst k ξ C₂ C₁ Λ +
    2 * (stepsConst C₁ Λ * (2 / ξ)) * (5 * sumConst k ξ C₂ C₁ Λ + 2 * callConst k ξ C₂ C₁ Λ + 2)

/-- **The numbers of the main loop.** Here `n = L²`, `p` is the precision of the input, and `2^h` is the
number of steps. The accuracy of the calls is `1 / (64 · 2^h)`. The last part bounds the number of bit
operations. The constant for `p` is `digitsConst k C₂`, and the constant for the number of bit operations is
`costConst k ξ C₂ cE cb C₁ Λ`. -/
theorem exists_numbers_explicit (k : ℕ) {C₁ C₂ Λ ξ cE cb n T ε : ℝ} (hξ : 0 < ξ) (hC₁ : 1 ≤ C₁) (hΛ : 1 ≤ Λ)
    (hcE : 0 ≤ cE) (hcb : 0 ≤ cb) (hn : 1 ≤ n) (hT : 0 ≤ T) (hε : 0 < ε) (hε4 : ε < 1 / 4) : ∃ p h : ℕ,
      (p : ℝ) ≤ digitsConst k C₂ * Real.log (2 * n * (1 + T) / ε) ∧
      2 ^ k * (C₂ * n ^ 2 * (1 + T) / ε) ≤ 2 ^ p ∧ 2 ^ (k + 1) / 2 ^ p ≤ ε / 32 ∧
      10000 * (Λ * n ^ 2 * (1 + T) * Real.log (2 * n) * (1 + Λ * n) + C₁ ^ 2) / ε ^ 2 ≤ 2 ^ h ∧
      1 / (64 * 2 ^ h) ≤ ε / 64 ∧
      ∀ conv prep query step len K : ℝ, 0 ≤ query → 0 ≤ step → conv ≤ cE * n * (p + cb) →
        prep ≤ C₁ * n * (2 ^ (p + 1) * (2 * n) / (1 / (64 * 2 ^ h))) ^ (ξ / 14) →
        query ≤ C₁ * (2 ^ (p + 1) * (2 * n) / (1 / (64 * 2 ^ h))) ^ (ξ / 14) →
        step ≤ C₁ * (2 ^ (p + 1) * (2 * n) / (1 / (64 * 2 ^ h))) ^ (ξ / 14) →
        len ≤ C₁ * (2 ^ (p + 1) * (2 * n) / (1 / (64 * 2 ^ h))) ^ (ξ / 14) →
        0 ≤ K → K ≤ len + h + 2 →
        conv + (prep + (K + (2 ^ h + 1) * (query + (5 * K + 2) + step))) ≤
          costConst k ξ C₂ cE cb C₁ Λ * (n ^ 3 * (1 + T) / ε ^ 2) * (2 * n * (1 + T) / ε) ^ ξ := by
  have hC₃ : 64 ≤ max C₂ 64 := le_max_right _ _
  have h2k : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ one_le_two
  obtain ⟨C₄, hC₄⟩ : ∃ C₄ : ℝ, C₄ = 2 ^ (k + 1) * max C₂ 64 := ⟨_, rfl⟩
  obtain ⟨C₅, hC₅⟩ : ∃ C₅ : ℝ, C₅ = 20000 * (2 * Λ ^ 2 + C₁ ^ 2) := ⟨_, rfl⟩
  have hC₄1 : 1 ≤ C₄ := by rw [hC₄]; nlinarith
  have hC₅1 : 1 ≤ C₅ := by rw [hC₅]; nlinarith
  obtain ⟨C₇, hC₇⟩ : ∃ C₇ : ℝ, C₇ = (128 * C₄ * C₅) ^ (ξ / 14) := ⟨_, rfl⟩
  have hC₇0 : 0 ≤ C₇ := by rw [hC₇]; positivity
  obtain ⟨C₉, hC₉⟩ : ∃ C₉ : ℝ, C₉ = 2 * (Real.log C₄ + (2 : ℕ)) := ⟨_, rfl⟩
  have hC₉0 : 0 ≤ C₉ := by have := Real.log_nonneg hC₄1; rw [hC₉]; positivity
  obtain ⟨C₁₀, hC₁₀⟩ : ∃ C₁₀ : ℝ, C₁₀ = 2 * (Real.log C₅ + (4 : ℕ)) := ⟨_, rfl⟩
  have hC₁₀0 : 0 ≤ C₁₀ := by have := Real.log_nonneg hC₅1; rw [hC₁₀]; positivity
  have hC₈0 : 0 ≤ 2 / ξ := by positivity
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hC₅0 : 0 ≤ C₅ := by linarith
  have hdigits : digitsConst k C₂ = C₉ := by rw [digitsConst, hC₉, hC₄]
  have hc : costConst k ξ C₂ cE cb C₁ Λ = cE * (C₉ * (2 / ξ) + cb) + C₁ * C₇ + (C₁ * C₇ + C₁₀ * (2 / ξ) + 2) +
      2 * (C₅ * (2 / ξ)) * (5 * (C₁ * C₇ + C₁₀ * (2 / ξ) + 2) + 2 * (C₁ * C₇) + 2) := by
    rw [costConst, sumConst, callConst, stepsConst, hdigits, hC₁₀, hC₇, hC₅, hC₄]
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_precision (C := max C₂ 64) (n := n) (T := T) (ε := ε) k hC₃ hn hT hε hε4
  obtain ⟨h, hh1, hh2, hh3⟩ := exists_steps (C := C₁) (Λ := Λ) (n := n) (T := T) (ε := ε) hC₁ hΛ hn hT hε hε4
  have hQ8 := size_ge hn hT hε hε4
  have hQ0 : 0 < size n T ε := by linarith
  have hlQ := log_size_ge hn hT hε hε4
  have hlQQ : Real.log (size n T ε) ≤ size n T ε := (Real.log_le_sub_one_of_pos hQ0).trans (by linarith)
  have hS := le_steps hn hT hε hε4
  have hS1 : 1 ≤ steps n T ε := hn.trans hS
  rw [← hC₄] at hp2
  rw [← hC₅] at hh2
  have hh4 : (2 : ℝ) ^ h ≤ C₅ * size n T ε ^ 4 := by
    refine hh2.trans ?_
    calc C₅ * steps n T ε * Real.log (size n T ε) ≤ C₅ * size n T ε ^ 3 * size n T ε := by
          gcongr
          exact steps_le hn hT hε hε4
      _ = C₅ * size n T ε ^ 4 := by ring
  have hplQ : (p : ℝ) ≤ C₉ * Real.log (size n T ε) := by rw [hC₉]; exact exponent_le hC₄1 hlQ hQ0 hp2
  have hhlQ : (h : ℝ) ≤ C₁₀ * Real.log (size n T ε) := by rw [hC₁₀]; exact exponent_le hC₅1 hlQ hQ0 hh4
  have hX := call_le hξ (by linarith) (by linarith) hC₅0 (two_mul_le_size hn hT hε hε4) hp2 hh4
  rw [← hC₇] at hX
  have hY1 : 1 ≤ size n T ε ^ (ξ / 2) := Real.one_le_rpow (by linarith) (by positivity)
  have hYY : size n T ε ^ (ξ / 2) * size n T ε ^ (ξ / 2) = size n T ε ^ ξ := by
    rw [← Real.rpow_add hQ0]; congr 1; ring
  have hlY : Real.log (size n T ε) ≤ 2 / ξ * size n T ε ^ (ξ / 2) := by
    calc Real.log (size n T ε) ≤ size n T ε ^ (ξ / 2) / (ξ / 2) := Real.log_le_rpow_div hQ0.le (by positivity)
      _ = 2 / ξ * size n T ε ^ (ξ / 2) := by field_simp
  refine ⟨p, h, by rw [hdigits]; exact hplQ, ?_, hp3, hh1, hh3, ?_⟩
  · refine le_trans ?_ hp1
    have h1T : 0 ≤ 1 + T := by linarith
    gcongr
    exact le_max_left _ _
  · intro conv prep query step len K hq0 hs0 hconv hprep hquery hstep hlen hK0 hK
    have h1 := cost_le (by linarith) hS hS1 hY1 hC₁0 hC₅0 hC₇0 hC₈0 hC₉0 hC₁₀0 hcE hcb hlY hX hplQ hhlQ hh2
      hq0 hs0 hconv hprep hquery hstep hlen hK0 hK
    rw [← hc, hYY, ← mul_assoc] at h1
    exact h1

/-- The same with one constant that is not specified. -/
theorem exists_numbers (k : ℕ) {C₁ C₂ Λ ξ cE cb : ℝ} (hξ : 0 < ξ) (hC₁ : 1 ≤ C₁) (hΛ : 1 ≤ Λ) (hcE : 0 ≤ cE)
    (hcb : 0 ≤ cb) : ∃ C : ℝ, ∀ n T ε : ℝ, 1 ≤ n → 0 ≤ T → 0 < ε → ε < 1 / 4 → ∃ p h : ℕ,
      (p : ℝ) ≤ C * Real.log (2 * n * (1 + T) / ε) ∧ 2 ^ k * (C₂ * n ^ 2 * (1 + T) / ε) ≤ 2 ^ p ∧
      2 ^ (k + 1) / 2 ^ p ≤ ε / 32 ∧
      10000 * (Λ * n ^ 2 * (1 + T) * Real.log (2 * n) * (1 + Λ * n) + C₁ ^ 2) / ε ^ 2 ≤ 2 ^ h ∧
      1 / (64 * 2 ^ h) ≤ ε / 64 ∧
      ∀ conv prep query step len K : ℝ, 0 ≤ query → 0 ≤ step → conv ≤ cE * n * (p + cb) →
        prep ≤ C₁ * n * (2 ^ (p + 1) * (2 * n) / (1 / (64 * 2 ^ h))) ^ (ξ / 14) →
        query ≤ C₁ * (2 ^ (p + 1) * (2 * n) / (1 / (64 * 2 ^ h))) ^ (ξ / 14) →
        step ≤ C₁ * (2 ^ (p + 1) * (2 * n) / (1 / (64 * 2 ^ h))) ^ (ξ / 14) →
        len ≤ C₁ * (2 ^ (p + 1) * (2 * n) / (1 / (64 * 2 ^ h))) ^ (ξ / 14) →
        0 ≤ K → K ≤ len + h + 2 →
        conv + (prep + (K + (2 ^ h + 1) * (query + (5 * K + 2) + step))) ≤
          C * (n ^ 3 * (1 + T) / ε ^ 2) * (2 * n * (1 + T) / ε) ^ ξ := by
  refine ⟨max (digitsConst k C₂) (costConst k ξ C₂ cE cb C₁ Λ), fun n T ε hn hT hε hε4 => ?_⟩
  obtain ⟨p, h, h1, h2, h3, h4, h5, h6⟩ :=
    exists_numbers_explicit k (C₂ := C₂) hξ hC₁ hΛ hcE hcb hn hT hε hε4
  have hl := log_size_ge hn hT hε hε4
  rw [size] at hl
  refine ⟨p, h, h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)), h2, h3, h4, h5,
    fun conv prep query step len K a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ =>
      (h6 conv prep query step len K a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉).trans ?_⟩
  gcongr
  exact le_max_right _ _

end Numbers
end LocalExpectations
