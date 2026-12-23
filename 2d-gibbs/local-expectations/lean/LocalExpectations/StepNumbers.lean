import LocalExpectations.CorrectionWords

/-!
# The numbers in the word sums of the steps

The word sums of `StepWords.lean` have free parameters: the degrees of the quadrature rules, the lengths at
which the Dyson series are cut off, and the cut-off for the real times. Here all of them are fixed powers of
one large number `Y`, which bounds all quantities of the problem.

* `WordNumerics`: the bounds for the errors. A rule of degree `Y ^ 9` beats a function that grows like `exp
  (Y ^ 8)`, and so on. The numbers of the nodes stay polynomial in `Y`.
* `exists_stepWords`: **the result.** The word sums `StepWords` exist for all steps with fewer than `X ≤ Y`
  terms, with the error `exp (-Y ^ 4 / 4)`. The weight that counts the words is at most `Y ^ 39 μ ^ 2`. The
  weight of the coefficients is proportional to the bound `η` for the residuals.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

section Numbers

open BlockFrame

/-! ### Numbers: all quantities are bounded by powers of one large number `Y` -/

namespace WordNumerics
variable {Y : ℕ}

theorem pow_step (hY : 1000 ≤ Y) (i k : ℕ) (h : i + 1 = k) : 1000 * (Y : ℝ) ^ i ≤ (Y : ℝ) ^ k := by
  rw [← h, pow_succ']
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hY) (by positivity)

theorem pow_mono (hY : 1000 ≤ Y) {i k : ℕ} (h : i ≤ k) : (Y : ℝ) ^ i ≤ (Y : ℝ) ^ k :=
  pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Y)) h

theorem le_exp (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]

/-- `1 + a e^x ≤ e^(a + x)` for nonnegative numbers. -/
theorem one_add_mul_exp_le {a x : ℝ} (hx : 0 ≤ x) : 1 + a * Real.exp x ≤ Real.exp (a + x) := by
  rw [Real.exp_add]
  have h1 := Real.one_le_exp hx
  have h2 := Real.add_one_le_exp a
  nlinarith [Real.exp_pos x]

theorem mul_exp_le {a x : ℝ} : a * Real.exp x ≤ Real.exp (a + x) := by
  rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right (le_exp a) (Real.exp_pos x).le

/-- The error of a truncated Dyson series with a quadrature rule. -/
theorem propError_le {K N : ℕ} {δ δ' M ℓ : ℝ} (hM : 0 ≤ M) (hMℓ : M ≤ Real.exp ℓ) :
    propError K N δ δ' M ≤ K ^ 2 * δ + 2 * K ^ 3 * δ' + Real.exp (4 * K + K * (ℓ + 1) - N / 2) +
      2 * Real.exp (-(K / 2)) := by
  have h1 : (4 : ℝ) * K ^ 2 ≤ Real.exp (4 * K) := by
    have h2 := le_exp (2 * (K : ℝ))
    calc (4 : ℝ) * K ^ 2 = (2 * K) ^ 2 := by ring
      _ ≤ Real.exp (2 * K) ^ 2 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : (2 * M) ^ K ≤ Real.exp (K * (ℓ + 1)) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ K
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul hMℓ two_le_exp_one zero_le_two (Real.exp_pos _).le
  have h3 := ThermalBlocks.half_pow_le N
  have h4 := ThermalBlocks.half_pow_le K
  have h5 : 4 * (K : ℝ) ^ 2 * ((2 * M) ^ K * (1 / 2) ^ N) ≤ Real.exp (4 * K + K * (ℓ + 1) - N / 2) := by
    calc _ ≤ Real.exp (4 * K) * (Real.exp (K * (ℓ + 1)) * Real.exp (-(N / 2))) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  unfold propError
  linarith

/-- The error of the word sum for the evolution. -/
theorem evoError_le (hY : 1000 ≤ Y) {L : ℕ} {𝒯 : Finset (Finset (Site L))} {b ε T : ℝ} (hb : 0 ≤ b)
    (hε : 0 ≤ ε)
    (hbY : b + ε ≤ Y) (hT0 : 0 ≤ T) (hT : T ≤ Y) (h𝒯 : (#𝒯 : ℝ) + 1 ≤ Y) :
    evoError 𝒯 b ε T (Y ^ 5) (Y ^ 9) ≤ 3 * Real.exp (-((Y : ℝ) ^ 5 / 2)) := by
  have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have h1 : 1 + T * ((#𝒯 + 1) * (32 * (Real.exp (8 * T * ((#𝒯 + 1) * (b + ε))) ^ 16 * (b + ε)))) ≤
      Real.exp (160 * (Y : ℝ) ^ 3) := by
    have h2 : Real.exp (8 * T * ((#𝒯 + 1) * (b + ε))) ^ 16 ≤ Real.exp (128 * (Y : ℝ) ^ 3) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      calc 16 * (8 * T * ((#𝒯 + 1) * (b + ε))) ≤ 16 * (8 * Y * (Y * Y)) := by gcongr
        _ = _ := by ring
    calc _ ≤ 1 + (Y : ℝ) * (Y * (32 * (Real.exp (128 * (Y : ℝ) ^ 3) * Y))) := by gcongr
      _ = 1 + (32 * (Y : ℝ) ^ 3) * Real.exp (128 * (Y : ℝ) ^ 3) := by ring
      _ ≤ Real.exp (32 * (Y : ℝ) ^ 3 + 128 * (Y : ℝ) ^ 3) := one_add_mul_exp_le (by positivity)
      _ = _ := by congr 1; ring
  refine (propError_le (by positivity) h1).trans ?_
  have a1 := pow_step hY 8 9 rfl
  have a2 := pow_mono hY (show 5 ≤ 8 by norm_num)
  have a0 : (0 : ℝ) ≤ (Y : ℝ) ^ 8 := by positivity
  have h3 : 4 * (((Y ^ 5 : ℕ) : ℝ)) + ((Y ^ 5 : ℕ) : ℝ) * (160 * (Y : ℝ) ^ 3 + 1) - ((Y ^ 9 : ℕ) : ℝ) / 2 ≤
      -((Y : ℝ) ^ 5 / 2) := by
    push_cast
    have e : (Y : ℝ) ^ 5 * (160 * (Y : ℝ) ^ 3 + 1) = 160 * (Y : ℝ) ^ 8 + (Y : ℝ) ^ 5 := by ring
    rw [e]; linarith
  have h4 := Real.exp_le_exp.mpr h3
  have e2 : -((((Y ^ 5 : ℕ) : ℝ)) / 2) = -((Y : ℝ) ^ 5 / 2) := by push_cast; ring
  rw [e2]
  linarith

/-- The error of the rule for the average over the real times. -/
theorem quadErr_le_exp {κ y : ℝ} {T N : ℕ} (hT : 5 * y ≤ Real.exp T)
    (hN : 2 * (y + 2 * (T + 2) + 4 * (T + 2) * κ) ≤ N) :
    ThermalBlocks.quadErr T N κ ≤ ThermalBlocks.genConst * Real.exp (-y) := by
  have hm := ThermalBlocks.mass_inv_nonneg
  have hf := flowConst_nonneg
  have h1 : ((T : ℝ) + 2) ^ 2 ≤ Real.exp (2 * (T + 2)) := by
    have h := le_exp ((T : ℝ) + 2)
    calc ((T : ℝ) + 2) ^ 2 ≤ Real.exp ((T : ℝ) + 2) ^ 2 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h2 := ThermalBlocks.half_pow_le N
  have h3 : Real.exp (-(1 / 5) * Real.exp T) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
  have h4 : 16 * Kernel.mass⁻¹ * (T + 2) ^ 2 * Real.exp (4 * (T + 2) * κ) * (1 / 2) ^ N ≤
      16 * Kernel.mass⁻¹ * Real.exp (-y) := by
    calc _ ≤ 16 * Kernel.mass⁻¹ * Real.exp (2 * (T + 2)) * Real.exp (4 * (T + 2) * κ) *
          Real.exp (-(N / 2)) := by gcongr
      _ = 16 * Kernel.mass⁻¹ * Real.exp (2 * (T + 2) + 4 * (T + 2) * κ + -(N / 2)) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          linarith
  calc ThermalBlocks.quadErr T N κ ≤ 16 * Kernel.mass⁻¹ * Real.exp (-y) + flowConst * Real.exp (-y) := by
        unfold ThermalBlocks.quadErr; gcongr
    _ = (16 * Kernel.mass⁻¹ + flowConst) * Real.exp (-y) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        unfold ThermalBlocks.genConst; linarith

/-- The tail of the Dyson series of the base step. -/
theorem baseTail_lt (hY : 1000 ≤ Y) {b g : ℝ} (hb : 0 ≤ b) (hbY : b ≤ Y) (hg : 0 ≤ g) (hgY : g ≤ Y) :
    (1 + g * b) ^ (Y ^ 5) / (Y ^ 5).factorial * Real.exp (1 + g * b) < Real.exp (-((Y : ℝ) ^ 5 / 2)) := by
  have hY1 : (1000 : ℝ) ≤ Y := by exact_mod_cast hY
  have hx : 1 + g * b ≤ 2 * (Y : ℝ) ^ 2 := by
    have h1 : g * b ≤ Y * Y := mul_le_mul hgY hbY hb (by positivity)
    nlinarith
  have hx0 : 0 ≤ 1 + g * b := by positivity
  have hk : 0 < Y ^ 5 := by positivity
  have a1 := pow_step hY 2 3 rfl
  have a2 := pow_step hY 3 4 rfl
  have a3 := pow_step hY 4 5 rfl
  have he2 : (1 / 8 : ℝ) ≤ Real.exp (-1 - 2 / 2) := by
    have h1 : Real.exp 2 ≤ 8 := by
      have h2 := Real.exp_one_lt_d9
      have h3 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]; nlinarith [Real.exp_pos 1]
    have h2 : Real.exp (-1 - 2 / 2) = (Real.exp 2)⁻¹ := by rw [← Real.exp_neg]; congr 1; norm_num
    rw [h2, one_div]
    exact inv_anti₀ (Real.exp_pos 2) h1
  have h1 := ThermalBlocks.pow_div_factorial_le (k := Y ^ 5) hk hx0 (ℓ := 2) (by
    refine le_trans ?_ he2
    rw [div_le_iff₀ (by exact_mod_cast hk)]
    push_cast
    linarith)
  calc _ ≤ Real.exp (-(((Y ^ 5 : ℕ) : ℝ) * (2 / 2))) * Real.exp (2 * (Y : ℝ) ^ 2) :=
        mul_le_mul h1 (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-(Y : ℝ) ^ 5 + 2 * (Y : ℝ) ^ 2) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    _ < _ := Real.exp_lt_exp.mpr (by nlinarith [pow_pos (by linarith : (0 : ℝ) < Y) 2])

/-- The bound for the entire approximation of the relative generator. -/
theorem interBound_le (hY : 1000 ≤ Y) {L : ℕ} {𝒯 : Finset (Finset (Site L))} {b T g : ℝ} (hb : 0 ≤ b)
    (hbY : b ≤ Y)
    (hT : T ≤ Y) (h𝒯 : (#𝒯 : ℝ) + 1 ≤ Y) (hg : 0 ≤ g) (hgY : g ≤ Y) :
    interBound 𝒯 b T g (Y ^ 5) ≤ Real.exp (300 * (Y : ℝ) ^ 8) := by
  have hY1 : (1000 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have a1 := pow_step hY 2 3 rfl
  have a5 := pow_mono hY (show 5 ≤ 8 by norm_num)
  have a3 := pow_mono hY (show 3 ≤ 8 by norm_num)
  have hY2 : (1 : ℝ) ≤ (Y : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have hps0 : 0 ≤ pathSize 𝒯 b := by unfold pathSize; positivity
  have hps : pathSize 𝒯 b ≤ 2 * (Y : ℝ) ^ 2 := by
    unfold pathSize
    calc ((#𝒯 : ℝ) + 2) * b ≤ (2 * Y) * Y := mul_le_mul (by linarith) hbY hb (by positivity)
      _ = _ := by ring
  have hbb0 : 0 ≤ baseBound 𝒯 b T g := by unfold baseBound; positivity
  have hbb : baseBound 𝒯 b T g ≤ (Y : ℝ) ^ 2 * Real.exp (128 * (Y : ℝ) ^ 3) := by
    have h1 : Real.exp (4 * T * pathSize 𝒯 b) ^ 16 ≤ Real.exp (128 * (Y : ℝ) ^ 3) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      calc 16 * (4 * T * pathSize 𝒯 b) ≤ 16 * (4 * Y * (2 * (Y : ℝ) ^ 2)) := by gcongr
        _ = _ := by ring
    unfold baseBound
    calc _ ≤ (Y : ℝ) * (Real.exp (128 * (Y : ℝ) ^ 3) * Y) := by gcongr
      _ = _ := by ring
  have h2 : 2 * (1 + baseBound 𝒯 b T g) ≤ Real.exp (130 * (Y : ℝ) ^ 3) := by
    have h3 : 1 + baseBound 𝒯 b T g ≤ Real.exp ((Y : ℝ) ^ 2 + 128 * (Y : ℝ) ^ 3) :=
      (add_le_add le_rfl hbb).trans (one_add_mul_exp_le (by positivity))
    calc _ ≤ Real.exp 1 * Real.exp ((Y : ℝ) ^ 2 + 128 * (Y : ℝ) ^ 3) :=
          mul_le_mul two_le_exp_one h3 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (1 + ((Y : ℝ) ^ 2 + 128 * (Y : ℝ) ^ 3)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have h3 : ((Y ^ 5 : ℕ) : ℝ) * (2 * (1 + baseBound 𝒯 b T g)) ^ (Y ^ 5) ≤ Real.exp (131 * (Y : ℝ) ^ 8) := by
    have h4 : (2 * (1 + baseBound 𝒯 b T g)) ^ (Y ^ 5) ≤ Real.exp (((Y ^ 5 : ℕ) : ℝ) * (130 * (Y : ℝ) ^ 3)) :=
      by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h2 _
    refine (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans
      (mul_exp_le.trans (Real.exp_le_exp.mpr ?_))
    push_cast
    have e : (Y : ℝ) ^ 5 * (130 * (Y : ℝ) ^ 3) = 130 * (Y : ℝ) ^ 8 := by ring
    rw [e]; linarith
  have h4 : g * (Real.exp (2 * T * pathSize 𝒯 b) * b) + baseBound 𝒯 b T g ≤ Real.exp (130 * (Y : ℝ) ^ 3) := by
    have h5 : Real.exp (2 * T * pathSize 𝒯 b) ≤ Real.exp (128 * (Y : ℝ) ^ 3) := by
      refine Real.exp_le_exp.mpr ?_
      calc 2 * T * pathSize 𝒯 b ≤ 2 * Y * (2 * (Y : ℝ) ^ 2) := by gcongr
        _ = 4 * (Y : ℝ) ^ 3 := by ring
        _ ≤ _ := by nlinarith [pow_nonneg hY0 3]
    calc _ ≤ (Y : ℝ) * (Real.exp (128 * (Y : ℝ) ^ 3) * Y) + (Y : ℝ) ^ 2 * Real.exp (128 * (Y : ℝ) ^ 3) := by
            gcongr
      _ = (2 * (Y : ℝ) ^ 2) * Real.exp (128 * (Y : ℝ) ^ 3) := by ring
      _ ≤ Real.exp (2 * (Y : ℝ) ^ 2 + 128 * (Y : ℝ) ^ 3) := mul_exp_le
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  unfold interBound
  have h6 : ((Y ^ 5 : ℕ) : ℝ) * (2 * (1 + baseBound 𝒯 b T g)) ^ (Y ^ 5) *
      (g * (Real.exp (2 * T * pathSize 𝒯 b) * b) + baseBound 𝒯 b T g) *
        (((Y ^ 5 : ℕ) : ℝ) * (2 * (1 + baseBound 𝒯 b T g)) ^ (Y ^ 5)) ≤
      Real.exp (262 * (Y : ℝ) ^ 8 + 130 * (Y : ℝ) ^ 3) := by
    calc _ ≤ Real.exp (131 * (Y : ℝ) ^ 8) * Real.exp (130 * (Y : ℝ) ^ 3) * Real.exp (131 * (Y : ℝ) ^ 8) := by
          gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h7 : Real.exp (262 * (Y : ℝ) ^ 8 + 130 * (Y : ℝ) ^ 3) + 1 ≤
      Real.exp 1 * Real.exp (262 * (Y : ℝ) ^ 8 + 130 * (Y : ℝ) ^ 3) := by
    have h8 := Real.one_le_exp (x := 262 * (Y : ℝ) ^ 8 + 130 * (Y : ℝ) ^ 3) (by positivity)
    nlinarith [two_le_exp_one]
  refine (add_le_add h6 le_rfl).trans (h7.trans ?_)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have a6 := pow_step hY 3 4 rfl
  have a7 := pow_mono hY (show 4 ≤ 8 by norm_num)
  have a8 : (1 : ℝ) ≤ (Y : ℝ) ^ 8 := one_le_pow₀ (by linarith)
  linarith

end WordNumerics

end Numbers

section Steps

open BlockFrame
namespace WordNumerics
variable {Y : ℕ}

/-! ### The parameters of one step -/

/-- The two errors of the relative generator are very small. -/
theorem relError_le (hY : 1000 ≤ Y) {b ε g Λ ev : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε) (hbY : b + ε ≤ Y) (hg : 0 ≤ g)
    (hgY : g ≤ Y) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Real.exp Y) (hev0 : 0 ≤ ev)
    (hev : ev ≤ 3 * Real.exp (-((Y : ℝ) ^ 5 / 2))) :
    baseSize b ε g ^ 2 * (Real.exp (-((Y : ℝ) ^ 5 / 2)) + g * (5 * ((3 * (b + ε) + 1) * Λ) * ev)) ≤
        Real.exp (-((Y : ℝ) ^ 5 / 4)) ∧
      baseSize b ε g ^ 2 * Real.exp (-((Y : ℝ) ^ 5 / 2)) + 6 * (g * b) * baseSize b ε g *
        Real.exp (-((Y : ℝ) ^ 5 / 2)) ≤ Real.exp (-((Y : ℝ) ^ 5 / 4)) := by
  have hY1 : (1000 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have a1 := pow_step hY 1 2 rfl
  have a2 := pow_step hY 2 3 rfl
  have a3 := pow_step hY 3 4 rfl
  have a4 := pow_step hY 4 5 rfl
  rw [pow_one] at a1
  have hY2 : (0 : ℝ) ≤ (Y : ℝ) ^ 2 := by positivity
  set e := Real.exp (-((Y : ℝ) ^ 5 / 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hβ1 : baseSize b ε g ≤ Real.exp (3 * (Y : ℝ) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    calc g * (3 * (b + ε)) ≤ (Y : ℝ) * (3 * Y) := by gcongr
      _ = _ := by ring
  have hβ0 : 0 ≤ baseSize b ε g := (Real.exp_pos _).le
  have hβ2 : baseSize b ε g ^ 2 ≤ Real.exp (6 * (Y : ℝ) ^ 2) := by
    calc _ ≤ Real.exp (3 * (Y : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hβ0 hβ1 2
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  constructor
  · have h1 : g * (5 * ((3 * (b + ε) + 1) * Λ) * ev) ≤ 60 * (Y : ℝ) ^ 2 * Real.exp Y * e := by
      calc _ ≤ (Y : ℝ) * (5 * ((4 * Y) * Real.exp Y) * (3 * e)) := by
            have h2 : 3 * (b + ε) + 1 ≤ 4 * (Y : ℝ) := by linarith
            gcongr
        _ = _ := by ring
    calc _ ≤ Real.exp (6 * (Y : ℝ) ^ 2) * (e + 60 * (Y : ℝ) ^ 2 * Real.exp Y * e) := by gcongr
      _ = Real.exp (6 * (Y : ℝ) ^ 2) * (1 + 60 * (Y : ℝ) ^ 2 * Real.exp Y) * e := by ring
      _ ≤ Real.exp (6 * (Y : ℝ) ^ 2) * Real.exp (60 * (Y : ℝ) ^ 2 + Y) * e := by
          gcongr; exact one_add_mul_exp_le hY0
      _ = Real.exp (6 * (Y : ℝ) ^ 2 + (60 * (Y : ℝ) ^ 2 + Y) + -((Y : ℝ) ^ 5 / 2)) := by
          rw [he, ← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have hbY' : b ≤ Y := by linarith
    calc _ ≤ Real.exp (6 * (Y : ℝ) ^ 2) * e + 6 * ((Y : ℝ) * Y) * Real.exp (3 * (Y : ℝ) ^ 2) * e := by gcongr
      _ = (Real.exp (6 * (Y : ℝ) ^ 2) + (6 * (Y : ℝ) ^ 2) * Real.exp (3 * (Y : ℝ) ^ 2)) * e := by ring
      _ ≤ (Real.exp (6 * (Y : ℝ) ^ 2) + Real.exp (6 * (Y : ℝ) ^ 2 + 3 * (Y : ℝ) ^ 2)) * e := by
          gcongr; exact mul_exp_le
      _ ≤ (Real.exp (9 * (Y : ℝ) ^ 2) + Real.exp (9 * (Y : ℝ) ^ 2)) * e := by
          gcongr <;> linarith
      _ = 2 * Real.exp (9 * (Y : ℝ) ^ 2) * e := by ring
      _ ≤ Real.exp (2 + 9 * (Y : ℝ) ^ 2) * e := by gcongr; exact mul_exp_le
      _ = Real.exp (2 + 9 * (Y : ℝ) ^ 2 + -((Y : ℝ) ^ 5 / 2)) := by rw [he, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- The error of the word sum for one step. -/
theorem stepError_le (hY : 1000 ≤ Y) {δ δ' M : ℝ} (hδ : δ ≤ Real.exp (-((Y : ℝ) ^ 5 / 4)))
    (hδ' : δ' ≤ Real.exp (-((Y : ℝ) ^ 5 / 4))) (hM0 : 0 ≤ M) (hM : M ≤ Real.exp (300 * (Y : ℝ) ^ 8)) :
    propError (Y ^ 4) (Y ^ 13) δ δ' M ≤ Real.exp (-((Y : ℝ) ^ 4 / 4)) := by
  have hY1 : (1000 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have a3 := pow_step hY 3 4 rfl
  have a4 := pow_step hY 4 5 rfl
  have a12 := pow_step hY 12 13 rfl
  have b1 := pow_mono hY (show 8 ≤ 12 by norm_num)
  have b2 := pow_mono hY (show 4 ≤ 12 by norm_num)
  have p12 : (0 : ℝ) ≤ (Y : ℝ) ^ 12 := by positivity
  have p3 : (1000 : ℝ) ≤ (Y : ℝ) ^ 3 := by
    calc (1000 : ℝ) ≤ Y := hY1
      _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
  refine (propError_le hM0 hM).trans ?_
  set e := Real.exp (-((Y : ℝ) ^ 4 / 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have h1 : (((Y ^ 4 : ℕ) : ℝ)) ^ 2 * δ + 2 * (((Y ^ 4 : ℕ) : ℝ)) ^ 3 * δ' ≤ e := by
    have h2 : (Y : ℝ) ^ 12 ≤ Real.exp (4 * (Y : ℝ) ^ 3) := by
      calc (Y : ℝ) ^ 12 = ((Y : ℝ) ^ 3) ^ 4 := by ring
        _ ≤ Real.exp ((Y : ℝ) ^ 3) ^ 4 := by gcongr; exact le_exp _
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1
    have h3 : (3 : ℝ) ≤ Real.exp 3 := le_exp 3
    push_cast
    calc _ ≤ ((Y : ℝ) ^ 4) ^ 2 * Real.exp (-((Y : ℝ) ^ 5 / 4)) +
          2 * ((Y : ℝ) ^ 4) ^ 3 * Real.exp (-((Y : ℝ) ^ 5 / 4)) := by gcongr
      _ = ((Y : ℝ) ^ 8 + 2 * (Y : ℝ) ^ 12) * Real.exp (-((Y : ℝ) ^ 5 / 4)) := by ring
      _ ≤ (3 * (Y : ℝ) ^ 12) * Real.exp (-((Y : ℝ) ^ 5 / 4)) := by gcongr; linarith
      _ ≤ (Real.exp 3 * Real.exp (4 * (Y : ℝ) ^ 3)) * Real.exp (-((Y : ℝ) ^ 5 / 4)) := by gcongr
      _ = Real.exp (3 + 4 * (Y : ℝ) ^ 3 + -((Y : ℝ) ^ 5 / 4)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ e := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (4 * ((Y ^ 4 : ℕ) : ℝ) + ((Y ^ 4 : ℕ) : ℝ) * (300 * (Y : ℝ) ^ 8 + 1) -
      ((Y ^ 13 : ℕ) : ℝ) / 2) ≤ e := by
    refine Real.exp_le_exp.mpr ?_
    push_cast
    have e1 : (Y : ℝ) ^ 4 * (300 * (Y : ℝ) ^ 8 + 1) = 300 * (Y : ℝ) ^ 12 + (Y : ℝ) ^ 4 := by ring
    rw [e1]; linarith
  have h3 : Real.exp (-(((Y ^ 4 : ℕ) : ℝ) / 2)) = e := by rw [he]; push_cast; rfl
  rw [h3]
  have h4 : 4 * e ≤ Real.exp (-((Y : ℝ) ^ 4 / 4)) := by
    calc 4 * e ≤ Real.exp (4 + -((Y : ℝ) ^ 4 / 2)) := mul_exp_le
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  linarith

end WordNumerics

open WordNumerics

section Step
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε : ℝ} (H : InputHam 𝒳 q r₀ b ε)
  {n w : ℕ} (hn : 1 ≤ n) (hw : 2 * (r₀ + w) ≤ L / n)

/-- The error of the average over the real times. -/
theorem exactGen_sub_sumGen_le {Y T : ℕ} (hY : 1000 ≤ Y) (hTY : T ≤ Y) (hT : 5 * (Y : ℝ) ^ 5 ≤ Real.exp T)
    (hbY : b ≤ Y) (hgY : ThermalBlocks.genConst ≤ Y) {𝒯 : Finset (Finset (Site L))} {Z : Finset (Site L)}
    (hZ : Z ∉ 𝒯) (h𝒯 : (#𝒯 : ℝ) + 1 ≤ Y) {m : ℕ} {τ : Fin m → ℝ} {c : Fin m → ℂ}
    (hrule : ∀ {K : Op (Site L) q} (P : Op (Site L) q) {κ : ℝ}, K.IsHermitian → ‖K‖ ≤ κ →
      ‖flowGen Kernel.nuF K P - ∑ i, c i • evo K (τ i) P‖ ≤ ‖P‖ * ThermalBlocks.quadErr T (Y ^ 7) κ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (x : 𝒳.Cfg) :
    ‖exactGen H 𝒯 Z Kernel.nuF θ x - sumGen H 𝒯 Z τ c θ x‖ ≤ Real.exp (-((Y : ℝ) ^ 5 / 2)) := by
  have hb := H.b_nonneg
  have hY1 : (1000 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have hTY' : (T : ℝ) ≤ Y := by exact_mod_cast hTY
  have hg0 := ThermalBlocks.genConst_pos
  set K := ∑ Y ∈ 𝒯, (H.H x).term Y + (θ : ℂ) • (H.H x).term Z with hKdef
  have hK : K.IsHermitian :=
    isHermitian_path (ThermalBlocks.isHermitian_sum_terms (H.H x) 𝒯) ((H.H x).hermitian Z) θ
  have hKn : ‖K‖ ≤ (Y : ℝ) ^ 2 := by
    have h1 : ‖∑ Y ∈ 𝒯, (H.H x).term Y‖ ≤ #𝒯 * b := by
      refine (norm_sum_le_of_le _ fun Y _ => H.norm_term_le x Y).trans ?_
      rw [sum_const, nsmul_eq_mul]
    have h2 : ‖(θ : ℂ) • (H.H x).term Z‖ ≤ b := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans (H.norm_term_le x Z)
    calc _ ≤ #𝒯 * b + b := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = (#𝒯 + 1) * b := by ring
      _ ≤ Y * Y := by gcongr
      _ = _ := by ring
  have h1 := hrule ((H.H x).term Z) hK hKn
  have h2 : ThermalBlocks.quadErr T (Y ^ 7) ((Y : ℝ) ^ 2) ≤
      ThermalBlocks.genConst * Real.exp (-((Y : ℝ) ^ 5)) := by
    refine quadErr_le_exp hT ?_
    push_cast
    have a5 := pow_step hY 5 6 rfl
    have a6 := pow_step hY 6 7 rfl
    have a3 := pow_mono hY (show 3 ≤ 5 by norm_num)
    have a1 := pow_mono hY (show 1 ≤ 5 by norm_num)
    have a2 := pow_mono hY (show 2 ≤ 5 by norm_num)
    have a0 : (1 : ℝ) ≤ (Y : ℝ) ^ 5 := one_le_pow₀ (by linarith)
    rw [pow_one] at a1
    have h3 : 4 * ((T : ℝ) + 2) * (Y : ℝ) ^ 2 ≤ 4 * (Y : ℝ) ^ 3 + 8 * (Y : ℝ) ^ 2 := by
      calc _ ≤ 4 * ((Y : ℝ) + 2) * (Y : ℝ) ^ 2 := by gcongr
        _ = _ := by ring
    linarith
  have h3 : exactGen H 𝒯 Z Kernel.nuF θ x - sumGen H 𝒯 Z τ c θ x = flowGen Kernel.nuF K ((H.H x).term Z) -
      ∑ i, c i • evo K (τ i) ((H.H x).term Z) := by
    rw [exactGen, stepGen, sumGen, ham_pathTerm_univ H hZ]
  rw [h3]
  refine h1.trans ?_
  have a5 := pow_step hY 2 3 rfl
  have a6 := pow_mono hY (show 3 ≤ 5 by norm_num)
  have hY2 : (0 : ℝ) ≤ (Y : ℝ) ^ 2 := by positivity
  calc _ ≤ b * (ThermalBlocks.genConst * Real.exp (-((Y : ℝ) ^ 5))) :=
        mul_le_mul (H.norm_term_le x Z) h2 (ThermalBlocks.quadErr_nonneg _ _ _) hb
    _ ≤ (Y : ℝ) * (Y * Real.exp (-((Y : ℝ) ^ 5))) := by gcongr
    _ = (Y : ℝ) ^ 2 * Real.exp (-((Y : ℝ) ^ 5)) := by ring
    _ ≤ Real.exp ((Y : ℝ) ^ 2 + -((Y : ℝ) ^ 5)) := mul_exp_le
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

omit [NeZero L] in
/-- The parameters of one step in terms of one large number. -/
theorem stepParams_of {Y m : ℕ} (hY : 1000 ≤ Y) {𝒯 : Finset (Finset (Site L))} {b ε T η g Λ₁ Λ μ ev : ℝ}
    (hb : 0 ≤ b) (hε : 0 ≤ ε) (hbY : b + ε ≤ Y) (hTY : T ≤ Y) (hg0 : 0 ≤ g) (hgY : g ≤ Y)
    (h𝒯 : (#𝒯 : ℝ) + 1 ≤ Y) (hm : (m : ℝ) ≤ 8 * (Y : ℝ) ^ 15) (hΛ1 : 1 ≤ Λ)
      (hΛ₁ : baseSize b ε g ^ 2 * Λ = Λ₁)
    (hΛ₁1 : 1 ≤ Λ₁) (hΛY : Λ₁ ≤ Real.exp Y) (hη : 0 < η) (hηΛ : (Y : ℝ) ^ 7 * (Λ₁ ^ 2 * η) ≤ 1)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hμY : (Y : ℝ) ^ 40 * μ ≤ 1) (hevd : evoError 𝒯 b ε T (Y ^ 5) (Y ^ 9) = ev)
    (hev0 : 0 ≤ ev) (hev : ev ≤ 3 * Real.exp (-((Y : ℝ) ^ 5 / 2))) :
    StepParams 𝒯 b ε T η g Λ₁ Λ μ (Real.exp (-((Y : ℝ) ^ 5 / 2))) (Real.exp (-((Y : ℝ) ^ 5 / 2)))
        ((Y : ℝ) ^ 2 * (η * Λ₁)) m (Y ^ 9) (Y ^ 5) (Y ^ 13) ∧
      2 * (g * (6 * ((3 * (b + ε) + 1) * Λ₁) * ((Y : ℝ) ^ 2 * (η * Λ₁)))) ≤
        48 * (Y : ℝ) ^ 4 * (Λ₁ ^ 2 * η) ∧
      2 * ((((Y ^ 13 : ℕ) : ℝ) + 1) * (m * (6 * (((Y ^ 9 : ℕ) : ℝ) + 1) * ((#𝒯 + 1) * μ) * μ))) ≤
        (Y : ℝ) ^ 39 * μ ^ 2 := by
  have hY1 : (1000 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  obtain ⟨r1, r2⟩ := relError_le hY hb hε hbY hg0 hgY (by linarith : 0 ≤ Λ₁) hΛY hev0 hev
  set e := Real.exp (-((Y : ℝ) ^ 5 / 2)) with he
  have a2 := pow_mono hY (show 2 ≤ 5 by norm_num)
  have hY2 : (1000 : ℝ) ≤ (Y : ℝ) ^ 2 := hY1.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hsmall : Real.exp (-((Y : ℝ) ^ 5 / 4)) ≤ 1 / 4 := by
    have h1 : Real.exp (-((Y : ℝ) ^ 5 / 4)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-2) ≤ 1 / 4 := by
      have h3 := two_le_exp_one
      have h4 : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
      rw [h4, one_div]
      exact inv_anti₀ (by norm_num) (by nlinarith)
    linarith
  have hesmall : e ≤ 1 / 4 := (Real.exp_le_exp.mpr (by linarith [pow_nonneg hY0 5])).trans hsmall
  have hηΛ0 : 0 ≤ Λ₁ ^ 2 * η := by positivity
  have hP7 : 1000 * ((Y : ℝ) ^ 4 * (Λ₁ ^ 2 * η)) ≤ 1 := by
    refine le_trans ?_ hηΛ
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hηΛ0
    exact (pow_step hY 4 5 rfl).trans (pow_mono hY (by norm_num))
  have hsize : g * (6 * ((3 * (b + ε) + 1) * Λ₁) * ((Y : ℝ) ^ 2 * (η * Λ₁))) ≤ 24 *
    ((Y : ℝ) ^ 4 * (Λ₁ ^ 2 * η)) := by
    have hC : 3 * (b + ε) + 1 ≤ 4 * (Y : ℝ) := by linarith
    calc _ ≤ (Y : ℝ) * (6 * ((4 * Y) * Λ₁) * ((Y : ℝ) ^ 2 * (η * Λ₁))) := by gcongr
      _ = _ := by ring
  have hcount1 : (((Y ^ 9 : ℕ) : ℝ) + 1) * ((#𝒯 + 1) * μ) ≤ 2 * (Y : ℝ) ^ 10 * μ := by
    have h1 : (1 : ℝ) ≤ (Y : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    push_cast
    calc _ ≤ ((Y : ℝ) ^ 9 + (Y : ℝ) ^ 9) * (Y * μ) := by gcongr
      _ = _ := by ring
  have hcount2 : (((Y ^ 13 : ℕ) : ℝ) + 1) * (m * (6 * (((Y ^ 9 : ℕ) : ℝ) + 1) * ((#𝒯 + 1) * μ) * μ)) ≤
      192 * (Y : ℝ) ^ 38 * μ ^ 2 := by
    have h1 : (1 : ℝ) ≤ (Y : ℝ) ^ 13 := one_le_pow₀ (by linarith)
    calc _ = (((Y ^ 13 : ℕ) : ℝ) + 1) * (m * (6 * ((((Y ^ 9 : ℕ) : ℝ) + 1) * ((#𝒯 + 1) * μ)) * μ)) := by ring
      _ ≤ ((Y : ℝ) ^ 13 + (Y : ℝ) ^ 13) * (8 * (Y : ℝ) ^ 15 * (6 * (2 * (Y : ℝ) ^ 10 * μ) * μ)) := by
          push_cast at hcount1 ⊢
          gcongr
      _ = _ := by ring
  have hcount3 : 192 * (Y : ℝ) ^ 38 * μ ^ 2 ≤ (Y : ℝ) ^ 39 * μ ^ 2 / 2 := by
    have h1 := pow_step hY 38 39 rfl
    have h2 : 0 ≤ (Y : ℝ) ^ 38 := by positivity
    have h3 : 192 * (Y : ℝ) ^ 38 ≤ (Y : ℝ) ^ 39 / 2 := by linarith
    calc _ ≤ (Y : ℝ) ^ 39 / 2 * μ ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring
  have hμ39 : (Y : ℝ) ^ 39 * μ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_mono hY (show 39 ≤ 40 by norm_num)) hμ).trans hμY
  have hμ2 : (Y : ℝ) ^ 39 * μ ^ 2 ≤ 1 := by
    calc (Y : ℝ) ^ 39 * μ ^ 2 = (Y : ℝ) ^ 39 * μ * μ := by ring
      _ ≤ 1 * 1 := mul_le_mul hμ39 hμ1 hμ zero_le_one
      _ = 1 := one_mul 1
  refine ⟨⟨hΛ1, hΛ₁.le, hμ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by linarith, by linarith⟩
  · calc T * ((#𝒯 + 1) * (η * Λ₁)) ≤ Y * (Y * (η * Λ₁)) := by gcongr
      _ = _ := by ring
  · have h1 : (Y : ℝ) ^ 2 * (η * Λ₁) ≤ (Y : ℝ) ^ 4 * (Λ₁ ^ 2 * η) := by
      calc (Y : ℝ) ^ 2 * (η * Λ₁) ≤ (Y : ℝ) ^ 4 * (η * (Λ₁ * Λ₁)) := by
            refine mul_le_mul (pow_mono hY (by norm_num)) ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hΛ₁1) hη.le
        _ = _ := by ring
    linarith
  · refine hcount1.trans ?_
    have h1 := pow_mono hY (show 11 ≤ 40 by norm_num)
    have h2 := pow_step hY 10 11 rfl
    have h3 : 1000 * ((Y : ℝ) ^ 10 * μ) ≤ 1 := by
      calc _ = 1000 * (Y : ℝ) ^ 10 * μ := by ring
        _ ≤ (Y : ℝ) ^ 40 * μ := mul_le_mul_of_nonneg_right (h2.trans h1) hμ
        _ ≤ 1 := hμY
    linarith
  · rw [hevd]; exact hev.trans (by linarith)
  · linarith
  · rw [hevd]; linarith
  · exact hcount2.trans (hcount3.trans (by linarith))
  · exact r2.trans (by linarith)

/-- **The word sums of all steps**, with all numbers in terms of one large number `Y`. The number `η` bounds
the residuals, `T` is the cut-off for the real times, and `Λ` is the weight of a letter after the conjugation
with the base step. -/
theorem exists_stepWords {Y X T ρ : ℕ} (hY : 1000 ≤ Y) (hXY : X ≤ Y) (hTY : T ≤ Y)
    (hT : 5 * (Y : ℝ) ^ 5 ≤ Real.exp T) (hbY : b + ε ≤ Y) (hgY : ThermalBlocks.genConst ≤ Y) {η : ℝ}
    (hgood : ∀ 𝒯 Z, Z ∉ 𝒯 → #𝒯 + 1 ≤ X → ∀ θ (hθ : |θ| ≤ 1), (pathFam H 𝒯 Z hθ).Good hn hw T η)
    {Λ Λ₁ μ A : ℝ} (hΛ1 : 1 ≤ Λ) (hΛ₁ : baseSize b ε ThermalBlocks.genConst ^ 2 * Λ = Λ₁)
      (hΛY : Λ₁ ≤ Real.exp Y)
    (hηΛ : (Y : ℝ) ^ 7 * (Λ₁ ^ 2 * η) ≤ 1) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hμY : (Y : ℝ) ^ 40 * μ ≤ 1) (hη : 0 < η)
    (hρ : r₀ + 192 * (L / n) ≤ ρ) (hA : 300 * (b + ε) ≤ A * η) (hA1 : 1 ≤ A) :
    ∃ (m : ℕ) (τ : Fin m → ℝ) (c : Fin m → ℂ),
      StepWords H hn hw τ c Kernel.nuF X (ρ + 2 * (r₀ + 96 * (L / n)))
      (A * baseSize b ε ThermalBlocks.genConst ^ 2) Λ μ
      (48 * (Y : ℝ) ^ 4 * (Λ₁ ^ 2 * η)) ((Y : ℝ) ^ 39 * μ ^ 2)
      (Real.exp (-((Y : ℝ) ^ 4 / 4))) T η ThermalBlocks.genConst := by
  have hb := H.b_nonneg
  have hε := H.ε_nonneg
  have hY1 : (1000 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have hTY' : (T : ℝ) ≤ Y := by exact_mod_cast hTY
  have hbY' : b ≤ Y := by linarith
  have hg0 := ThermalBlocks.genConst_pos
  have hβ := one_le_baseSize H hg0.le
  have hΛ₁1 : 1 ≤ Λ₁ := by rw [← hΛ₁]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) hΛ1
  obtain ⟨m, τ, c, hm, hτ, hc, hrule⟩ := ThermalBlocks.exists_rule T (Y ^ 7)
  have hc0 : ∑ i, ‖c i‖ ≤ ThermalBlocks.genConst := by
    have := hc 0; simpa only [pow_zero, mul_one] using this
  have hm' : (m : ℝ) ≤ 8 * (Y : ℝ) ^ 15 := by
    have h1 : (m : ℝ) ≤ 2 * T * ((Y : ℝ) ^ 7 + 1) ^ 2 := by exact_mod_cast hm
    have h2 : (1 : ℝ) ≤ (Y : ℝ) ^ 7 := one_le_pow₀ (by linarith)
    calc (m : ℝ) ≤ 2 * T * ((Y : ℝ) ^ 7 + 1) ^ 2 := h1
      _ ≤ 2 * Y * ((Y : ℝ) ^ 7 + (Y : ℝ) ^ 7) ^ 2 := by gcongr
      _ = _ := by ring
  have key : ∀ (𝒯 : Finset (Finset (Site L))) (Z : Finset (Site L)), Z ∉ 𝒯 → #𝒯 + 1 ≤ X → _ :=
    fun 𝒯 Z hZ hcard => by
    have h𝒯 : (#𝒯 : ℝ) + 1 ≤ Y := by exact_mod_cast hcard.trans hXY
    have hev := evoError_le hY hb hε hbY (Nat.cast_nonneg T) hTY' h𝒯
    have hev0 : 0 ≤ evoError 𝒯 b ε T (Y ^ 5) (Y ^ 9) := propError_nonneg le_rfl le_rfl (by positivity)
    obtain ⟨hparams, hPs, hMs⟩ := stepParams_of (T := T) hY hb hε hbY hTY' hg0.le hgY h𝒯 hm' hΛ1
      hΛ₁ hΛ₁1 hΛY hη hηΛ hμ hμ1 hμY rfl hev0 hev
    obtain ⟨r1, r2⟩ := relError_le hY hb hε hbY hg0.le hgY (by linarith : 0 ≤ Λ₁) hΛY hev0 hev
    have hib := interBound_le (T := T) (𝒯 := 𝒯) hY hb hbY' hTY' h𝒯 hg0.le hgY
    have hibb : 0 ≤ interBound 𝒯 b T ThermalBlocks.genConst (Y ^ 5) := by
      have h1 : 0 ≤ baseBound 𝒯 b T ThermalBlocks.genConst := by unfold baseBound; positivity
      unfold interBound; positivity
    have hw2 := exists_step_words H hn hw rapid_F hZ (hgood 𝒯 Z hZ hcard) hτ hc0
      (fun θ hθ x => exactGen_sub_sumGen_le H hY hTY hT hbY' hgY hZ h𝒯 (fun P _ hK hκ => hrule P hK hκ) hθ x)
      hρ hA hA1 hparams (baseTail_lt hY hb hbY' hg0.le hgY) (Y ^ 4)
    have herr : stepError 𝒯 b ε T ThermalBlocks.genConst Λ₁ (Real.exp (-((Y : ℝ) ^ 5 / 2)))
        (Real.exp (-((Y : ℝ) ^ 5 / 2))) (Y ^ 9) (Y ^ 5) (Y ^ 13) (Y ^ 4) (Y ^ 5) ≤
          Real.exp (-((Y : ℝ) ^ 4 / 4)) := stepError_le hY r1 r2 hibb hib
    exact And.intro (hw2.1.mono hPs hMs herr) (hw2.2.mono hPs hMs herr)
  exact ⟨m, τ, c, hτ, hc0, hgood, fun 𝒯 Z hZ h => (key 𝒯 Z hZ h).1, fun 𝒯 Z hZ h => (key 𝒯 Z hZ h).2⟩

end Step

end Steps

end LocalExpectations
