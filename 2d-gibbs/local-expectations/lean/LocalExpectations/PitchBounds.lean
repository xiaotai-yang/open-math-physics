import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Bounds by powers of the pitch

All numbers of the measurement are at most a power of the pitch `m` of the mesh, with an exponent that does
not depend on the temperature. `PowerLE m f` says this for a family `f i` of numbers and a family `m i` of
pitches: there is one exponent `e` with `f i ≤ (m i)^e` for all `i`. The index `i` stands for everything that
may vary, for example the temperature and the numbers of the measurement. If `2 ≤ m i` for all `i`, then this
relation is closed under sums, products and powers.
-/

namespace LocalExpectations

variable {ι : Type*} {m : ι → ℕ} {f g : ι → ℝ}

/-- `f i ≤ (m i)^e` for all `i`, with one exponent `e`. -/
def PowerLE (m : ι → ℕ) (f : ι → ℝ) : Prop := ∃ e : ℕ, ∀ i, f i ≤ (m i : ℝ) ^ e

namespace PowerLE

theorem mono (h : PowerLE m g) (hfg : ∀ i, f i ≤ g i) : PowerLE m f := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun i => (hfg i).trans (he i)⟩

/-- One exponent for two families. -/
theorem common (hm : ∀ i, 2 ≤ m i) (hf : PowerLE m f) (hg : PowerLE m g) :
    ∃ e : ℕ, ∀ i, f i ≤ (m i : ℝ) ^ e ∧ g i ≤ (m i : ℝ) ^ e := by
  obtain ⟨e₁, h₁⟩ := hf
  obtain ⟨e₂, h₂⟩ := hg
  have h : ∀ i, (1 : ℝ) ≤ m i := fun i => by exact_mod_cast (one_le_two.trans (hm i))
  exact ⟨max e₁ e₂, fun i => ⟨(h₁ i).trans (pow_le_pow_right₀ (h i) (le_max_left _ _)),
    (h₂ i).trans (pow_le_pow_right₀ (h i) (le_max_right _ _))⟩⟩

theorem const (hm : ∀ i, 2 ≤ m i) (c : ℝ) : PowerLE m fun _ => c := by
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt c (one_lt_two (α := ℝ))
  refine ⟨e, fun i => he.le.trans (pow_le_pow_left₀ (by norm_num) ?_ e)⟩
  exact_mod_cast hm i

theorem self : PowerLE m fun i => (m i : ℝ) := ⟨1, fun i => (pow_one _).ge⟩

theorem power (e : ℕ) : PowerLE m fun i => (m i : ℝ) ^ e := ⟨e, fun _ => le_rfl⟩

theorem add (hm : ∀ i, 2 ≤ m i) (hf : PowerLE m f) (hg : PowerLE m g) : PowerLE m fun i => f i + g i := by
  obtain ⟨e, he⟩ := hf.common hm hg
  refine ⟨e + 1, fun i => ?_⟩
  have h2 : (2 : ℝ) ≤ m i := by exact_mod_cast hm i
  have h0 : (0 : ℝ) ≤ (m i : ℝ) ^ e := by positivity
  rw [pow_succ]
  nlinarith [(he i).1, (he i).2]

theorem mul (hf : PowerLE m f) (hg : PowerLE m g) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i) :
    PowerLE m fun i => f i * g i := by
  obtain ⟨e₁, h₁⟩ := hf
  obtain ⟨e₂, h₂⟩ := hg
  refine ⟨e₁ + e₂, fun i => ?_⟩
  rw [pow_add]
  exact mul_le_mul (h₁ i) (h₂ i) (hg0 i) ((hf0 i).trans (h₁ i))

theorem pow (hf : PowerLE m f) (hf0 : ∀ i, 0 ≤ f i) (n : ℕ) : PowerLE m fun i => f i ^ n := by
  obtain ⟨e, he⟩ := hf
  exact ⟨e * n, fun i => (pow_le_pow_left₀ (hf0 i) (he i) n).trans_eq (pow_mul _ _ _).symm⟩

theorem max (hm : ∀ i, 2 ≤ m i) (hf : PowerLE m f) (hg : PowerLE m g) :
    PowerLE m fun i => max (f i) (g i) := by
  obtain ⟨e, he⟩ := hf.common hm hg
  exact ⟨e, fun i => max_le (he i).1 (he i).2⟩

theorem const_mul (hm : ∀ i, 2 ≤ m i) (c : ℝ) (hf : PowerLE m f) (hf0 : ∀ i, 0 ≤ f i) :
    PowerLE m fun i => c * f i :=
  ((const hm |c|).mul hf (fun _ => abs_nonneg c) hf0).mono fun i =>
    mul_le_mul_of_nonneg_right (le_abs_self c) (hf0 i)

/-- Rounding up. -/
theorem ceil (hm : ∀ i, 2 ≤ m i) (hf : PowerLE m f) (hf0 : ∀ i, 0 ≤ f i) : PowerLE m fun i => (⌈f i⌉₊ : ℝ) :=
  (hf.add hm (const hm 1)).mono fun i => (Nat.ceil_lt_add_one (hf0 i)).le

end PowerLE

/-- If `log m ≤ C (1 + b)^4`, then a power of `m` is at most `exp (e C (1 + b)^4)`. -/
theorem pow_le_exp_of_log {n : ℕ} {C x : ℝ} (hn : 0 < n) (h : Real.log n ≤ C * x) (e : ℕ) :
    (n : ℝ) ^ e ≤ Real.exp (e * C * x) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.exp_log hn', ← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg e)

end LocalExpectations
