import LocalExpectations.LongGates

/-!
# The constant of the long gates as a function of the temperature

The theorem on the long gates needs a side `σ ≥ longConst r₀ M b κ (1 + log E)²` of the shortest long gates.
This file bounds the constant: it is at most `exp (C (1 + b))`, where `C` depends on the range, on `M` and on
`κ` only (`exists_longConst_le_exp`).

The bound has to be exponential. The letters of a correction are conjugated with the later steps, and this
costs a factor `exp (C b σ)`. The Lieb-Robinson bound gives a factor `exp (-c σ log σ)` for a small letter.
So `log σ` has to be at least a multiple of `1 + b`. By `not_longConst_le_pow` no power of `1 + b` bounds the
constant. This is harmless, since the cells of the measurement satisfy `log s ≥ C (1 + b)` for every `C` of
our choice, see `longConst_le_of_log_le`.
-/

noncomputable section
open GibbsDepth

namespace LocalExpectations

/-- **The constant of the long gates is at most exponential in the strength of the interaction.** -/
theorem exists_longConst_le_exp (r₀ M : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℝ, 0 ≤ b → longConst r₀ M b κ ≤ Real.exp (C * (1 + b)) := by
  have hg := ThermalBlocks.genConst_pos
  set g := ThermalBlocks.genConst with hgdef
  -- the rates are at most linear
  set A₁ : ℝ := 6 * g + 2 * g * (648 * r₀ * 1201 ^ 2) + κ + 1 with hA₁
  set mc := marginConst r₀ M with hmc
  have hmc0 : 0 ≤ mc := by rw [hmc]; unfold marginConst; positivity
  set A₂ : ℝ := (2 * A₁ + 200) * mc with hA₂
  set A₃ : ℝ := 301 + 3 * g * (2 + 2 * (2403 ^ 2 * GateBlocks.setsAt r₀)) with hA₃
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hA₃0 : 0 ≤ A₃ := by positivity
  set A₄ : ℝ := 1000 + 60 * GateBlocks.setsAt r₀ + 1 + g + A₁ + mc + A₃ +
    34 * BlockFrame.meetCount r₀ * mc with hA₄
  have hA₄0 : 0 ≤ A₄ := by positivity
  refine ⟨A₄ + (1 + A₂) + 1, by linarith, fun b hb => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + b := by linarith
  have e₁ : growthRate r₀ b κ ≤ A₁ * (1 + b) := by
    have h2 : κ ≤ κ * (1 + b) := le_mul_of_one_le_right hκ h1
    have h3 : 2 * g * (648 * r₀ * b * 1201 ^ 2) ≤ 2 * g * (648 * r₀ * 1201 ^ 2) * (1 + b) := by
      have h4 : 0 ≤ 2 * g * (648 * (r₀ : ℝ) * 1201 ^ 2) := by positivity
      nlinarith
    unfold growthRate
    rw [hA₁]
    nlinarith
  have hgr : 0 ≤ growthRate r₀ b κ := by unfold growthRate; positivity
  have e₂ : lrExponent r₀ M b κ ≤ A₂ * (1 + b) := by
    unfold lrExponent
    calc (2 * growthRate r₀ b κ + 200) * mc ≤ (2 * (A₁ * (1 + b)) + 200 * (1 + b)) * mc := by
          refine mul_le_mul_of_nonneg_right ?_ hmc0
          linarith
      _ = _ := by rw [hA₂]; ring
  have e₃ : digitRate r₀ b ≤ A₃ * (1 + b) := by
    unfold digitRate
    rw [hA₃]
    nlinarith
  have hexp : 1 ≤ Real.exp ((1 + A₂) * (1 + b)) := Real.one_le_exp (by positivity)
  have e₄ : Real.exp (1 + lrExponent r₀ M b κ) ≤ Real.exp ((1 + A₂) * (1 + b)) :=
    Real.exp_le_exp.mpr (by linarith)
  -- all summands together
  have key : longConst r₀ M b κ ≤ A₄ * (1 + b) * Real.exp ((1 + A₂) * (1 + b)) := by
    set X := Real.exp ((1 + A₂) * (1 + b)) with hX
    have hsum : 1000 + 60 * GateBlocks.setsAt r₀ + (b + 1) + g + growthRate r₀ b κ + mc + digitRate r₀ b ≤
        (1000 + 60 * GateBlocks.setsAt r₀ + 1 + g + A₁ + mc + A₃) * (1 + b) := by
      have h5 : (0 : ℝ) ≤ 60 * GateBlocks.setsAt r₀ := by positivity
      nlinarith
    have hlast : 34 * BlockFrame.meetCount r₀ * (b + 1) * mc * Real.exp (1 + lrExponent r₀ M b κ) ≤
        34 * BlockFrame.meetCount r₀ * mc * (1 + b) * X := by
      calc _ ≤ 34 * BlockFrame.meetCount r₀ * (b + 1) * mc * X := by gcongr
        _ = _ := by ring
    have hs0 : 0 ≤ (1000 + 60 * (GateBlocks.setsAt r₀ : ℝ) + 1 + g + A₁ + mc + A₃) * (1 + b) := by positivity
    have h6 := le_mul_of_one_le_right hs0 hexp
    unfold longConst
    calc _ ≤ (1000 + 60 * GateBlocks.setsAt r₀ + 1 + g + A₁ + mc + A₃) * (1 + b) * X +
          34 * BlockFrame.meetCount r₀ * mc * (1 + b) * X := add_le_add (hsum.trans h6) hlast
      _ = _ := by rw [hA₄]; ring
  refine key.trans ((WordNumerics.mul_exp_le).trans (Real.exp_le_exp.mpr ?_))
  nlinarith

/-- **The use of the bound.** A length whose logarithm is a large multiple of `1 + b` exceeds the constant. -/
theorem longConst_le_of_log_le (r₀ M : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (b : ℝ) (s : ℕ), 0 ≤ b → C * (1 + b) ≤ Real.log s → longConst r₀ M b κ ≤ s := by
  obtain ⟨C, hC, h⟩ := exists_longConst_le_exp r₀ M hκ
  refine ⟨C, hC, fun b s hb hs => (h b hb).trans ?_⟩
  have hs0 : 0 < (s : ℝ) := by
    rcases Nat.eq_zero_or_pos s with rfl | h0
    · have h1 : 0 < C * (1 + b) := by positivity
      simp at hs
      linarith
    · exact_mod_cast h0
  calc Real.exp (C * (1 + b)) ≤ Real.exp (Real.log s) := Real.exp_le_exp.mpr hs
    _ = s := Real.exp_log hs0

/-- No power of `1 + b` bounds the constant. -/
theorem not_longConst_le_pow (r₀ : ℕ) {M : ℕ} (hM : 1 ≤ M) {κ : ℝ} (hκ : 0 ≤ κ) :
    ¬ ∃ (C : ℝ) (e : ℕ), ∀ b : ℝ, 0 ≤ b → longConst r₀ M b κ ≤ C * (1 + b) ^ e := by
  rintro ⟨C, e, h⟩
  have hg := ThermalBlocks.one_le_genConst
  have hlow : ∀ b : ℝ, 0 ≤ b → Real.exp (1 + b) ≤ longConst r₀ M b κ := fun b hb => by
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hmc : 1 ≤ marginConst r₀ M := by
      unfold marginConst
      have : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
      nlinarith
    have hgr : b ≤ growthRate r₀ b κ := by
      unfold growthRate
      have h1 : 0 ≤ 2 * ThermalBlocks.genConst * (648 * (r₀ : ℝ) * b * 1201 ^ 2) := by positivity
      nlinarith
    have hlr : b ≤ lrExponent r₀ M b κ := by
      unfold lrExponent
      nlinarith
    obtain ⟨-, -, -, -, -, -, -, h8⟩ := longConst_bounds r₀ M hb hκ
    refine le_trans ?_ h8
    have hm : (1 : ℝ) ≤ BlockFrame.meetCount r₀ := by exact_mod_cast one_le_meetCount r₀
    have h1 : 1 ≤ 34 * (BlockFrame.meetCount r₀ : ℝ) * (b + 1) * marginConst r₀ M := by
      have a1 : 1 ≤ 34 * (BlockFrame.meetCount r₀ : ℝ) := by linarith
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 (by linarith)) hmc
    calc Real.exp (1 + b) ≤ Real.exp (1 + lrExponent r₀ M b κ) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le h1
  -- the exponential function grows faster than every power
  have ht := (Real.tendsto_exp_div_pow_atTop e).eventually_gt_atTop C
  obtain ⟨x, hx1, hx2⟩ := (ht.and (Filter.eventually_ge_atTop 1)).exists
  have h2 := (hlow (x - 1) (by linarith)).trans (h (x - 1) (by linarith))
  rw [show 1 + (x - 1) = x by ring] at h2
  rw [lt_div_iff₀ (by positivity)] at hx1
  linarith

end LocalExpectations
