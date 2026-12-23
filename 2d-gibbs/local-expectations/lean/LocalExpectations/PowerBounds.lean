import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Size

/-!
# Bounds by small powers

`PowBound Q ξ j f` says that `0 ≤ f ≤ C Q^{j ξ}` for a constant `C`. Sums and products of such functions are
again of this form, and the exponents add up in products. The number of binary digits of a number that is
bounded by any power of `Q` has the bound `C Q^ξ`, for every `ξ > 0` (`PowBound.size`). With these rules the
running times of the programs can be estimated term by term.
-/

noncomputable section

namespace LocalExpectations

/-! ### Bounds by small powers -/

/-- **A bound by a power**: `0 ≤ f t ≤ C Q(t)^{j ξ}` for all `t`, with a constant `C`. The exponents add up
in products. -/
def PowBound {T : Type*} (Q : T → ℝ) (ξ : ℝ) (j : ℕ) (f : T → ℝ) : Prop :=
  ∃ C : ℝ, ∀ t, 0 ≤ f t ∧ f t ≤ C * Q t ^ (j * ξ)

namespace PowBound
variable {T : Type*} {Q : T → ℝ} {ξ : ℝ} {i j : ℕ} {f g : T → ℝ}

theorem mono_exp (hQ : ∀ t, 1 ≤ Q t) (hξ : 0 ≤ ξ) (hf : PowBound Q ξ i f) (h : i ≤ j) : PowBound Q ξ j f := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨|C|, fun t => ⟨(hC t).1, (hC t).2.trans ?_⟩⟩
  have h1 : (0 : ℝ) ≤ Q t ^ (i * ξ) := Real.rpow_nonneg (zero_le_one.trans (hQ t)) _
  have h2 : Q t ^ (i * ξ) ≤ Q t ^ (j * ξ) :=
    Real.rpow_le_rpow_of_exponent_le (hQ t) (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hξ)
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) h1).trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))

theorem of_le (hg : PowBound Q ξ j g) (h0 : ∀ t, 0 ≤ f t) (h : ∀ t, f t ≤ g t) : PowBound Q ξ j f := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, fun t => ⟨h0 t, (h t).trans (hC t).2⟩⟩

theorem const {c : ℝ} (hc : 0 ≤ c) : PowBound Q ξ 0 fun _ => c := ⟨c, fun t => ⟨hc, by simp⟩⟩

theorem mul (hQ : ∀ t, 1 ≤ Q t) (hf : PowBound Q ξ i f) (hg : PowBound Q ξ j g) :
    PowBound Q ξ (i + j) fun t => f t * g t := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C * D, fun t => ⟨mul_nonneg (hC t).1 (hD t).1, ?_⟩⟩
  have h1 : Q t ^ (((i + j : ℕ) : ℝ) * ξ) = Q t ^ (i * ξ) * Q t ^ (j * ξ) := by
    rw [← Real.rpow_add (zero_lt_one.trans_le (hQ t))]
    congr 1
    push_cast
    ring
  rw [h1]
  calc f t * g t ≤ (C * Q t ^ (i * ξ)) * (D * Q t ^ (j * ξ)) :=
        mul_le_mul (hC t).2 (hD t).2 (hD t).1 ((hC t).1.trans (hC t).2)
    _ = _ := by ring

theorem add (hQ : ∀ t, 1 ≤ Q t) (hξ : 0 ≤ ξ) (hf : PowBound Q ξ i f) (hg : PowBound Q ξ j g) :
    PowBound Q ξ (max i j) fun t => f t + g t := by
  obtain ⟨C, hC⟩ := hf.mono_exp hQ hξ (le_max_left i j)
  obtain ⟨D, hD⟩ := hg.mono_exp hQ hξ (le_max_right i j)
  refine ⟨C + D, fun t => ⟨add_nonneg (hC t).1 (hD t).1, ?_⟩⟩
  rw [add_mul]
  exact add_le_add (hC t).2 (hD t).2

theorem pow (hQ : ∀ t, 1 ≤ Q t) (hf : PowBound Q ξ i f) (n : ℕ) : PowBound Q ξ (n * i) fun t => f t ^ n := by
  induction n with
  | zero => simpa using const (Q := Q) (ξ := ξ) zero_le_one
  | succ n ih =>
    have h := ih.mul hQ hf
    rw [show (n + 1) * i = n * i + i by ring]
    simpa only [pow_succ] using h

/-- The final form of a bound. -/
theorem exists_le (hQ : ∀ t, 1 ≤ Q t) (hf : PowBound Q ξ i f) {ζ : ℝ} (h : i * ξ ≤ ζ) :
    ∃ C : ℝ, ∀ t, f t ≤ C * Q t ^ ζ := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨|C|, fun t => (hC t).2.trans ?_⟩
  have h1 : (0 : ℝ) ≤ Q t ^ (i * ξ) := Real.rpow_nonneg (zero_le_one.trans (hQ t)) _
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) h1).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hQ t) h) (abs_nonneg C))

/-- **Logarithms are small**: the number of binary digits of a number that is bounded by a power. -/
theorem size (hQ : ∀ t, 1 ≤ Q t) (hξ : 0 < ξ) {n : T → ℕ} {C c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, (n t : ℝ) ≤ C * Q t ^ c) :
    PowBound Q ξ 1 fun t => ((n t).size : ℝ) := by
  -- `2^(size - 1) ≤ n`
  set D := max C 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 + (Real.log D + c / ξ) / Real.log 2, fun t => ⟨Nat.cast_nonneg _, ?_⟩⟩
  have hQt := hQ t
  have hQ0 : 0 < Q t := zero_lt_one.trans_le hQt
  have hX : 1 ≤ Q t ^ (((1 : ℕ) : ℝ) * ξ) := Real.one_le_rpow hQt (by positivity)
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hlogQ : Real.log (Q t) ≤ Q t ^ (((1 : ℕ) : ℝ) * ξ) / ξ := by
    have := Real.log_le_rpow_div hQ0.le hξ
    simpa using this
  have h3 : ((n t).size : ℝ) ≤ 1 + (Real.log D + c * Real.log (Q t)) / Real.log 2 := by
    rcases Nat.eq_zero_or_pos (n t).size with h4 | h4
    · rw [h4, Nat.cast_zero]
      have : 0 ≤ Real.log (Q t) := Real.log_nonneg hQt
      positivity
    · have h5 : 2 ^ ((n t).size - 1) ≤ n t := Nat.lt_size.mp (Nat.sub_lt h4 one_pos)
      have h6 : (2 : ℝ) ^ ((n t).size - 1) ≤ D * Q t ^ c :=
        (show (2 : ℝ) ^ ((n t).size - 1) ≤ n t by exact_mod_cast h5).trans ((h t).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)))
      have h7 := Real.log_le_log (by positivity) h6
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_rpow hQ0] at h7
      have h8 : (((n t).size - 1 : ℕ) : ℝ) ≤ (Real.log D + c * Real.log (Q t)) / Real.log 2 := by
        rwa [le_div_iff₀ h2]
      rw [Nat.cast_sub h4, Nat.cast_one] at h8
      linarith
  refine h3.trans ?_
  have h4 : (Real.log D + c * Real.log (Q t)) / Real.log 2 ≤
      (Real.log D + c / ξ) / Real.log 2 * Q t ^ (((1 : ℕ) : ℝ) * ξ) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ h2.le
    have h5 : c * Real.log (Q t) ≤ c / ξ * Q t ^ (((1 : ℕ) : ℝ) * ξ) := by
      calc c * Real.log (Q t) ≤ c * (Q t ^ (((1 : ℕ) : ℝ) * ξ) / ξ) := mul_le_mul_of_nonneg_left hlogQ hc
        _ = _ := by ring
    have h6 : Real.log D ≤ Real.log D * Q t ^ (((1 : ℕ) : ℝ) * ξ) := le_mul_of_one_le_right hlogD hX
    rw [add_mul]
    exact add_le_add h6 h5
  rw [add_mul, one_mul]
  exact add_le_add hX h4

end PowBound

end LocalExpectations
