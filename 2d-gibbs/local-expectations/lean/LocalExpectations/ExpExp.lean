import LocalExpectations.ExplicitStatements
import LocalExpectations.InputFamily
import LocalExpectations.PitchBounds

/-!
# Calculation with constants of the form `exp (exp (C (1 + b)⁴))`

All constants of Theorem 1 that depend on the temperature are at most `expExp C b = exp (exp (C (1 + b)⁴))`,
where `C` does not depend on `b`. This file collects the rules that keep this form. For `0 ≤ b`:

* `expExp C b` is at least `1`, and it increases with `C`;
* powers, products and sums: `expExp_pow_le`, `expExp_rpow_le`, `expExp_mul_le`, `expExp_add_le`;
* numbers and powers of `1 + b`: `le_expExp`, `mul_one_add_pow_le_expExp`;
* a bounded change of the temperature: `expExp_add_one_le` for `b + 1`, and `expExp_inputBound_le` for the
  bound `inputBound R b` of the Hamiltonians that are given by digits.

`ExpExpLE b f` says this for a family `f i` of numbers and a family `b i` of temperatures: there is one `C`
with `f i ≤ expExp C (b i)` for all `i`. The index `i` stands for everything that may vary. This relation is
closed under all these operations, and nobody has to name the constants. `ExpExpLE.exp_of_powerLE` is the
connection with the powers of the pitch (PitchBounds.lean).
-/

noncomputable section

namespace LocalExpectations

section Rules
variable {C D b b' : ℝ}

theorem expExp_pos (C b : ℝ) : 0 < expExp C b := Real.exp_pos _

theorem one_le_expExp (C b : ℝ) : 1 ≤ expExp C b := Real.one_le_exp (Real.exp_pos _).le

theorem one_le_one_add_pow (hb : 0 ≤ b) (n : ℕ) : 1 ≤ (1 + b) ^ n := one_le_pow₀ (by linarith)

theorem expExp_mono (h : C ≤ D) (b : ℝ) : expExp C b ≤ expExp D b :=
  Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity)))

/-- Double exponentials of a number `a (1 + b)⁴ + c`. -/
theorem exp_exp_le_expExp (hb : 0 ≤ b) {x a c : ℝ} (hx : x ≤ Real.exp (a * (1 + b) ^ 4 + c)) (hc : 0 ≤ c) :
    Real.exp x ≤ expExp (a + c) b := by
  refine Real.exp_le_exp.mpr (hx.trans (Real.exp_le_exp.mpr ?_))
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right hc (one_le_one_add_pow hb 4))

/-- **Real powers.** -/
theorem expExp_rpow_le (hb : 0 ≤ b) (C : ℝ) {s : ℝ} (hs : 0 ≤ s) : expExp C b ^ s ≤ expExp (C + s) b := by
  rw [expExp, ← Real.exp_mul]
  refine exp_exp_le_expExp hb ?_ hs
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp s]) (Real.exp_pos _).le

/-- **Powers.** -/
theorem expExp_pow_le (hb : 0 ≤ b) (C : ℝ) (n : ℕ) : expExp C b ^ n ≤ expExp (C + n) b := by
  rw [← Real.rpow_natCast]
  exact expExp_rpow_le hb C (Nat.cast_nonneg n)

/-- **Products.** -/
theorem expExp_mul_le (hb : 0 ≤ b) (C D : ℝ) : expExp C b * expExp D b ≤ expExp (max C D + 2) b := by
  calc expExp C b * expExp D b ≤ expExp (max C D) b * expExp (max C D) b :=
        mul_le_mul (expExp_mono (le_max_left _ _) b) (expExp_mono (le_max_right _ _) b) (expExp_pos _ _).le
          (expExp_pos _ _).le
    _ = expExp (max C D) b ^ 2 := (sq _).symm
    _ ≤ _ := by exact_mod_cast expExp_pow_le hb (max C D) 2

/-- **Numbers.** -/
theorem le_expExp (hb : 0 ≤ b) (c : ℝ) : c ≤ expExp c b := by
  rcases le_total c 0 with hc | hc
  · exact hc.trans (expExp_pos _ _).le
  · calc c ≤ c * (1 + b) ^ 4 := le_mul_of_one_le_right hc (one_le_one_add_pow hb 4)
      _ ≤ Real.exp (c * (1 + b) ^ 4) := by linarith [Real.add_one_le_exp (c * (1 + b) ^ 4)]
      _ ≤ _ := by rw [expExp]; linarith [Real.add_one_le_exp (Real.exp (c * (1 + b) ^ 4))]

/-- **Sums.** -/
theorem expExp_add_le (hb : 0 ≤ b) (C D : ℝ) : expExp C b + expExp D b ≤ expExp (max (max C D) 2 + 2) b := by
  have h1 := expExp_mono (le_max_left C D) b
  have h2 := expExp_mono (le_max_right C D) b
  calc expExp C b + expExp D b ≤ expExp (max C D) b * 2 := by linarith
    _ ≤ expExp (max C D) b * expExp 2 b := mul_le_mul_of_nonneg_left (le_expExp hb 2) (expExp_pos _ _).le
    _ ≤ _ := expExp_mul_le hb _ _

/-- One exponential is smaller than two. -/
theorem exp_le_expExp (C b : ℝ) : Real.exp (C * (1 + b) ^ 4) ≤ expExp C b := by
  rw [expExp]; linarith [Real.add_one_le_exp (Real.exp (C * (1 + b) ^ 4))]

/-- **Powers of `1 + b`.** -/
theorem mul_one_add_pow_le_expExp (hb : 0 ≤ b) (C : ℝ) (j : ℕ) : C * (1 + b) ^ j ≤ expExp (|C| + j) b := by
  obtain ⟨y, hy⟩ : ∃ y, y = (1 + b) ^ 4 := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := hy ▸ one_le_one_add_pow hb 4
  have h1 : (1 + b) ^ j ≤ Real.exp (j * y) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by linarith) ?_ j
    calc 1 + b ≤ y := hy ▸ le_self_pow₀ (by linarith) (by norm_num)
      _ ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h2 : |C| ≤ Real.exp (|C| * y) := by
    have := le_mul_of_one_le_right (abs_nonneg C) hy1
    linarith [Real.add_one_le_exp (|C| * y)]
  calc C * (1 + b) ^ j ≤ |C| * (1 + b) ^ j := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ Real.exp (|C| * y) * Real.exp (j * y) := mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((|C| + j) * (1 + b) ^ 4) := by rw [← Real.exp_add, ← hy]; ring_nf
    _ ≤ _ := exp_le_expExp _ _

/-- **A bounded change of the temperature** only changes the constant. -/
theorem expExp_le_of_le {K : ℝ} (hb' : 0 ≤ 1 + b') (h : 1 + b' ≤ K * (1 + b)) (C : ℝ) :
    expExp C b' ≤ expExp (|C| * K ^ 4) b := by
  refine Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ?_)
  calc C * (1 + b') ^ 4 ≤ |C| * (1 + b') ^ 4 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (K * (1 + b)) ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb' h 4) (abs_nonneg C)
    _ = _ := by ring

theorem expExp_add_one_le (hb : 0 ≤ b) (C : ℝ) : expExp C (b + 1) ≤ expExp (|C| * 2 ^ 4) b :=
  expExp_le_of_le (by linarith) (by linarith) C

theorem inputBound_nonneg (R : ℕ) (b : ℝ) : 0 ≤ inputBound R b := by rw [inputBound]; positivity

theorem one_add_inputBound_le (hb : 0 ≤ b) (R : ℕ) :
    1 + inputBound R b ≤ (1 + inputBound R 1) * (1 + b) := by
  have h1 : (0 : ℝ) < 2 ^ ballCard R := by positivity
  have h2 : (0 : ℝ) < 2 ^ (ballCard R + 1) := by positivity
  rw [inputBound, inputBound, abs_of_nonneg hb, abs_one]
  nlinarith [mul_nonneg h1.le hb, mul_nonneg (mul_pos h1 h2).le hb]

theorem expExp_inputBound_le (hb : 0 ≤ b) (R : ℕ) (C : ℝ) :
    expExp C (inputBound R b) ≤ expExp (|C| * (1 + inputBound R 1) ^ 4) b :=
  expExp_le_of_le (by linarith [inputBound_nonneg R b]) (one_add_inputBound_le hb R) C

end Rules

/-! ### Families of constants -/

/-- `f i ≤ exp (exp (C (1 + b i)⁴))` for all `i`, with one constant `C`. -/
def ExpExpLE {ι : Type*} (b f : ι → ℝ) : Prop := ∃ C : ℝ, ∀ i, f i ≤ expExp C (b i)

namespace ExpExpLE
variable {ι : Type*} {b b' f g : ι → ℝ}

theorem mono (h : ExpExpLE b g) (hfg : ∀ i, f i ≤ g i) : ExpExpLE b f := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun i => (hfg i).trans (hC i)⟩

theorem self (C : ℝ) : ExpExpLE b fun i => expExp C (b i) := ⟨C, fun _ => le_rfl⟩

/-- One constant for two families, and it is at least any given number. -/
theorem common (hf : ExpExpLE b f) (hg : ExpExpLE b g) (c : ℝ) :
    ∃ C : ℝ, c ≤ C ∧ ∀ i, f i ≤ expExp C (b i) ∧ g i ≤ expExp C (b i) := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  exact ⟨max (max C₁ C₂) c, le_max_right _ _, fun i =>
    ⟨(h₁ i).trans (expExp_mono ((le_max_left _ _).trans (le_max_left _ _)) _),
      (h₂ i).trans (expExp_mono ((le_max_right _ _).trans (le_max_left _ _)) _)⟩⟩

/-- The constant can be taken as large as needed. -/
theorem exists_ge (hf : ExpExpLE b f) (c : ℝ) : ∃ C : ℝ, c ≤ C ∧ ∀ i, f i ≤ expExp C (b i) := by
  obtain ⟨C, h, hC⟩ := hf.common hf c
  exact ⟨C, h, fun i => (hC i).1⟩

theorem const (hb : ∀ i, 0 ≤ b i) (c : ℝ) : ExpExpLE b fun _ => c := ⟨c, fun i => le_expExp (hb i) c⟩

theorem add (hb : ∀ i, 0 ≤ b i) (hf : ExpExpLE b f) (hg : ExpExpLE b g) : ExpExpLE b fun i => f i + g i := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  exact ⟨_, fun i => (add_le_add (h₁ i) (h₂ i)).trans (expExp_add_le (hb i) C₁ C₂)⟩

theorem mul (hb : ∀ i, 0 ≤ b i) (hf : ExpExpLE b f) (hg : ExpExpLE b g) (hg0 : ∀ i, 0 ≤ g i) :
    ExpExpLE b fun i => f i * g i := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  exact ⟨_, fun i => (mul_le_mul (h₁ i) (h₂ i) (hg0 i) (expExp_pos _ _).le).trans
    (expExp_mul_le (hb i) C₁ C₂)⟩

theorem const_mul (hb : ∀ i, 0 ≤ b i) (c : ℝ) (hf : ExpExpLE b f) (hf0 : ∀ i, 0 ≤ f i) :
    ExpExpLE b fun i => c * f i := (const hb c).mul hb hf hf0

theorem rpow (hb : ∀ i, 0 ≤ b i) (hf : ExpExpLE b f) (hf0 : ∀ i, 0 ≤ f i) {s : ℝ} (hs : 0 ≤ s) :
    ExpExpLE b fun i => f i ^ s := by
  obtain ⟨C, h⟩ := hf
  exact ⟨_, fun i => (Real.rpow_le_rpow (hf0 i) (h i) hs).trans (expExp_rpow_le (hb i) C hs)⟩

theorem pow (hb : ∀ i, 0 ≤ b i) (hf : ExpExpLE b f) (hf0 : ∀ i, 0 ≤ f i) (n : ℕ) :
    ExpExpLE b fun i => f i ^ n := by
  obtain ⟨C, h⟩ := hf
  exact ⟨_, fun i => (pow_le_pow_left₀ (hf0 i) (h i) n).trans (expExp_pow_le (hb i) C n)⟩

theorem max (hf : ExpExpLE b f) (hg : ExpExpLE b g) : ExpExpLE b fun i => max (f i) (g i) := by
  obtain ⟨C, -, h⟩ := hf.common hg 0
  exact ⟨C, fun i => max_le (h i).1 (h i).2⟩

theorem log (hf : ExpExpLE b f) (hf0 : ∀ i, 0 ≤ f i) : ExpExpLE b fun i => Real.log (f i) :=
  hf.mono fun i => Real.log_le_self (hf0 i)

/-- Powers of `1 + b`, with a factor. -/
theorem one_add_pow (hb : ∀ i, 0 ≤ b i) (c : ℝ) (j : ℕ) : ExpExpLE b fun i => c * (1 + b i) ^ j :=
  ⟨_, fun i => mul_one_add_pow_le_expExp (hb i) c j⟩

/-- Rounding up. -/
theorem ceil (hb : ∀ i, 0 ≤ b i) (hf : ExpExpLE b f) (hf0 : ∀ i, 0 ≤ f i) :
    ExpExpLE b fun i => (⌈f i⌉₊ : ℝ) :=
  (hf.add hb (const hb 1)).mono fun i => (Nat.ceil_lt_add_one (hf0 i)).le

theorem temperature (hb : ∀ i, 0 ≤ b i) : ExpExpLE b b :=
  (one_add_pow hb 1 1).mono fun i => by rw [one_mul, pow_one]; linarith

/-- **A bounded change of the temperature.** -/
theorem of_le {K : ℝ} (hb' : ∀ i, 0 ≤ b' i) (h : ∀ i, 1 + b' i ≤ K * (1 + b i)) (hf : ExpExpLE b' f) :
    ExpExpLE b f := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨_, fun i => (hC i).trans (expExp_le_of_le (by linarith [hb' i]) (h i) C)⟩

theorem of_add_one (hb : ∀ i, 0 ≤ b i) (hf : ExpExpLE (fun i => b i + 1) f) : ExpExpLE b f :=
  hf.of_le (K := 2) (fun i => by linarith [hb i]) fun i => by linarith [hb i]

theorem of_inputBound (hb : ∀ i, 0 ≤ b i) {R : ℕ} (hf : ExpExpLE (fun i => inputBound R (b i)) f) :
    ExpExpLE b f :=
  hf.of_le (fun i => inputBound_nonneg R (b i)) fun i => one_add_inputBound_le (hb i) R

/-- **Exponentials of powers of the pitch.** If `log m ≤ C (1 + b)⁴`, then `exp (f)` has the form of the
constant of Theorem 1 for every `f` that is at most a power of `m`. -/
theorem exp_of_powerLE {m : ι → ℕ} {C : ℝ} (hm : ∀ i, 0 < m i)
    (h : ∀ i, Real.log (m i) ≤ C * (1 + b i) ^ 4) (hf : PowerLE m f) :
    ExpExpLE b fun i => Real.exp (f i) := by
  obtain ⟨e, he⟩ := hf
  exact ⟨e * C, fun i => Real.exp_le_exp.mpr ((he i).trans (pow_le_exp_of_log (hm i) (h i) e))⟩

/-- Powers of the pitch. -/
theorem of_powerLE {m : ι → ℕ} {C : ℝ} (hm : ∀ i, 0 < m i) (h : ∀ i, Real.log (m i) ≤ C * (1 + b i) ^ 4)
    (hf : PowerLE m f) : ExpExpLE b f :=
  (exp_of_powerLE hm h hf).mono fun i => by linarith [Real.add_one_le_exp (f i)]

end ExpExpLE

end LocalExpectations
