import GibbsDepth.PolylogTheorem

/-!
# The sharp depth on large tori: the statement, and the reduction to large budgets

`SharpLargeTheorem q r₀` is the bound of Theorem 1, `exp (exp (C (1 + β J)³)) + C E / log (2 + E)` with
`E = log (2 L / ε)`, for all budgets `E ≤ L ^ c₀`. `SharpLargeEnsemble q r₀` is the same with an exact
ensemble as in Eq. (23).

* `LargeAbove q r₀ m a₀ c₀`: Proposition 2 for `E ≤ L ^ c₀`. If `log E ≥ m (1 + β J) ^ a₀`, the depth is at
  most `C E / log (2 + E)`, uniformly in the temperature.
* `ReachAbove q r₀ m a₀`: the same for all tori of side `L ≥ C₀ E / log (2 + E)`.
* `sharpLargeEnsemble_of_above`: `LargeAbove` for a mesh function with `1 ≤ m y ≤ exp (C y³)` gives
  `SharpLargeEnsemble`. The budgets with `log E < m (1 + β J) ^ a₀` are covered by `polylog_ensemble`, since
  `E ^ k ≤ exp (exp (C (1 + β J)³))` for them.
* `sharp_large_of_above`: the bound for the minimum depth.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-- **Ensembles with the sharp depth on large tori.** For fixed `q` and `r₀` there are constants `C, c₀ > 0`
such that for all `β ≥ 0` and `0 < ε < 1/2` with `E = log (2 L / ε) ≤ L ^ c₀` the Gibbs state has an exact
ensemble as in Eq. (23), with vector error `e^{-2 E}` and with circuits of depth at most
`exp (exp (C (1 + β J)³)) + C E / log (2 + E)`. The condition on `E` replaces the precision condition (5). -/
def SharpLargeEnsemble (q r₀ : ℕ) [NeZero q] : Prop :=
  ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧
    ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J),
      0 ≤ β → 0 < ε → ε < 1 / 2 → budget L ε ≤ (L : ℝ) ^ c₀ →
      ∃ D : ℕ, (D : ℝ) ≤ Real.exp (Real.exp (C * (1 + β * J) ^ 3)) + C * reach L ε ∧
        ExactEnsemble D (Real.exp (-2 * budget L ε)) (H.gibbs β)

/-- **The sharp depth on large tori.** For fixed `q` and `r₀` there are constants `C, c₀ > 0` such that for
all `β ≥ 0` and `0 < ε < 1/2` with `E = log (2 L / ε) ≤ L ^ c₀` the minimum depth is finite and
`D_ε(ρ_β) ≤ exp (exp (C (1 + β J)³)) + C E / log (2 + E)`. This is Theorem 1 with the condition `E ≤ L ^ c₀`
in place of the precision condition (5). -/
def SharpLargeTheorem (q r₀ : ℕ) [NeZero q] : Prop :=
  ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧
    ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J),
      0 ≤ β → 0 < ε → ε < 1 / 2 → budget L ε ≤ (L : ℝ) ^ c₀ →
      ∃ D : ℕ, minDepth ε (H.gibbs β) = D ∧
        (D : ℝ) ≤ Real.exp (Real.exp (C * (1 + β * J) ^ 3)) + C * reach L ε

/-- **Proposition 2 on large tori**, for a mesh function `m` of `1 + β J` and an exponent `a₀`. If
`log E ≥ m (1 + β J) ^ a₀` and `E ≤ L ^ c₀`, the depth is at most `C E / log (2 + E)`, uniformly in the
temperature. -/
def LargeAbove (q r₀ : ℕ) [NeZero q] (m : ℝ → ℝ) (a₀ c₀ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J),
      0 ≤ β → 0 < ε → ε < 1 / 2 → budget L ε ≤ (L : ℝ) ^ c₀ →
      m (1 + β * J) ^ a₀ ≤ Real.log (budget L ε) →
      ∃ D : ℕ, (D : ℝ) ≤ C * reach L ε ∧
        ExactEnsemble D (Real.exp (-2 * budget L ε)) (H.gibbs β)

/-- **Proposition 2 for all tori that are large compared with the reach**, for a mesh function `m` of
`1 + β J` and an exponent `a₀`. If `log E ≥ m (1 + β J) ^ a₀` and `L ≥ C₀ R` with `R = E / log (2 + E)`, the
depth is at most `C R`, uniformly in the temperature. This contains `LargeAbove`, and also budgets `E` that
are much larger than `L`. -/
def ReachAbove (q r₀ : ℕ) [NeZero q] (m : ℝ → ℝ) (a₀ : ℝ) : Prop :=
  ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧
    ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J),
      0 ≤ β → 0 < ε → ε < 1 / 2 → C₀ * reach L ε ≤ L →
      m (1 + β * J) ^ a₀ ≤ Real.log (budget L ε) →
      ∃ D : ℕ, (D : ℝ) ≤ C * reach L ε ∧
        ExactEnsemble D (Real.exp (-2 * budget L ε)) (H.gibbs β)

/-- An ensemble bounds the minimum depth. -/
theorem SharpLargeEnsemble.depth {q r₀ : ℕ} [NeZero q] (h : SharpLargeEnsemble q r₀) :
    SharpLargeTheorem q r₀ := by
  obtain ⟨C, c₀, hC, hc₀, h⟩ := h
  refine ⟨C, c₀, hC, hc₀, fun L _ J β ε H hβ hε hε1 hE => ?_⟩
  obtain ⟨D, hD, hens⟩ := h L J β ε H hβ hε hε1 hE
  have hle : minDepth ε (H.gibbs β) ≤ (D : ℕ∞) := (hens.preparable (exp_budget_le hε hε1)).minDepth_le
  obtain ⟨D', hD'⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.coe_ne_top D) hle)
  refine ⟨D', hD'.symm, le_trans ?_ hD⟩
  rw [← hD'] at hle
  exact_mod_cast hle

/-- For exponents that differ, the smaller one gives the stronger condition: the side is at least one. -/
theorem budget_le_rpow_mono {L : ℕ} [NeZero L] {x c c' : ℝ} (h : x ≤ (L : ℝ) ^ c) (hc : c ≤ c') :
    x ≤ (L : ℝ) ^ c' :=
  h.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast NeZero.one_le) hc)

/-- **The reduction to large budgets.** Proposition 2 on large tori and the ensembles of polylogarithmic depth
give the sharp depth. The mesh function enters only through its size, `m y ≤ exp (C y³)`. -/
theorem sharpLargeEnsemble_of_above {q r₀ : ℕ} [NeZero q] {m : ℝ → ℝ} {a₀ c₀ : ℝ} (hm : CubicMesh m)
    (ha₀ : 0 ≤ a₀) (hc₀ : 0 < c₀) (above : LargeAbove q r₀ m a₀ c₀) : SharpLargeEnsemble q r₀ := by
  obtain ⟨Cm, hCm, hm⟩ := hm
  obtain ⟨C, hC, above⟩ := above
  obtain ⟨C₁, c₁, k, hC₁, hc₁, hpoly⟩ := polylog_ensemble q r₀
  -- the constant of the exponent
  set A : ℝ := C₁ + (Real.log (1 + C₁) + k + 1) + a₀ * Cm with hA
  have hlog : 0 ≤ Real.log (1 + C₁) := Real.log_nonneg (by linarith)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have haC : 0 ≤ a₀ * Cm := mul_nonneg ha₀ hCm.le
  have hA0 : 0 < A := by positivity
  refine ⟨C + A, min c₀ c₁, by linarith, lt_min hc₀ hc₁, fun L _ J β ε H hβ hε hε1 hE => ?_⟩
  have hJ := H.strength_nonneg
  have hy : 1 ≤ 1 + β * J := by linarith [mul_nonneg hβ hJ]
  have hy3 : 1 ≤ (1 + β * J) ^ 3 := one_le_pow₀ hy
  have hR := reach_nonneg (L := L) hε hε1
  have hE0 := budget_pos (L := L) hε hε1
  rcases le_or_gt (m (1 + β * J) ^ a₀) (Real.log (budget L ε)) with h | h
  · -- large budgets
    obtain ⟨D, hD, hens⟩ := above L J β ε H hβ hε hε1 (budget_le_rpow_mono hE (min_le_left _ _)) h
    refine ⟨D, hD.trans ?_, hens⟩
    have h1 := Real.exp_pos (Real.exp ((C + A) * (1 + β * J) ^ 3))
    have h2 : C * reach L ε ≤ (C + A) * reach L ε := mul_le_mul_of_nonneg_right (by linarith) hR
    linarith
  · -- small budgets
    obtain ⟨D, hD, hens⟩ := hpoly L J β ε H hβ hε hε1 (budget_le_rpow_mono hE (min_le_right _ _))
    refine ⟨D, hD.trans ?_, hens⟩
    obtain ⟨hm1, hm2⟩ := hm _ hy
    set y := (1 + β * J) ^ 3 with hydef
    -- the budget is at most `exp (exp (a₀ Cm y))`
    have hM : m (1 + β * J) ^ a₀ ≤ Real.exp (a₀ * Cm * y) := by
      refine (Real.rpow_le_rpow (by linarith) hm2 ha₀).trans_eq ?_
      rw [← Real.exp_mul]; ring_nf
    have hEk : budget L ε ^ k ≤ Real.exp (k * Real.exp (a₀ * Cm * y)) := by
      calc budget L ε ^ k = Real.exp (Real.log (budget L ε)) ^ k := by rw [Real.exp_log hE0]
        _ = Real.exp (k * Real.log (budget L ε)) := by rw [← Real.exp_nat_mul]
        _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h.le.trans hM) hk)
    -- the sum of the two terms
    set X := Real.exp ((C₁ + a₀ * Cm) * y) with hX
    have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
    have h1 : Real.exp (C₁ * y) ≤ X := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have h2 : Real.exp (a₀ * Cm * y) ≤ X := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have h3 : Real.exp (Real.exp (C₁ * y)) ≤ Real.exp ((k + 1) * X) :=
      Real.exp_le_exp.mpr (h1.trans (by nlinarith))
    have h4 : Real.exp (k * Real.exp (a₀ * Cm * y)) ≤ Real.exp ((k + 1) * X) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h2 hk])
    have h5 : (Real.log (1 + C₁) + k + 1) * X ≤ Real.exp (A * y) := by
      have h6 : Real.log (1 + C₁) + k + 1 ≤ Real.exp ((Real.log (1 + C₁) + k + 1) * y) := by
        have h7 := Real.add_one_le_exp ((Real.log (1 + C₁) + k + 1) * y)
        nlinarith
      calc (Real.log (1 + C₁) + k + 1) * X ≤ Real.exp ((Real.log (1 + C₁) + k + 1) * y) * X :=
            mul_le_mul_of_nonneg_right h6 (by linarith)
        _ = Real.exp (A * y) := by rw [hX, ← Real.exp_add, hA]; ring_nf
    have h8 : Real.exp (A * y) ≤ Real.exp ((C + A) * y) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    calc Real.exp (Real.exp (C₁ * y)) + C₁ * budget L ε ^ k
        ≤ (1 + C₁) * Real.exp ((k + 1) * X) := by
          nlinarith [mul_le_mul_of_nonneg_left (hEk.trans h4) hC₁.le]
      _ = Real.exp (Real.log (1 + C₁) + (k + 1) * X) := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ Real.exp ((Real.log (1 + C₁) + k + 1) * X) := by
          refine Real.exp_le_exp.mpr ?_
          have h9 := le_mul_of_one_le_right hlog hX1
          rw [add_assoc, add_mul (Real.log (1 + C₁))]
          linarith
      _ ≤ Real.exp (Real.exp ((C + A) * y)) := Real.exp_le_exp.mpr (h5.trans h8)
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by linarith) hR)

/-- **The sharp depth on large tori**, from Proposition 2 on large tori. -/
theorem sharp_large_of_above {q r₀ : ℕ} [NeZero q] {m : ℝ → ℝ} {a₀ c₀ : ℝ} (hm : CubicMesh m)
    (ha₀ : 0 ≤ a₀) (hc₀ : 0 < c₀) (above : LargeAbove q r₀ m a₀ c₀) : SharpLargeTheorem q r₀ :=
  (sharpLargeEnsemble_of_above hm ha₀ hc₀ above).depth

/-- The function `exp (y³)` is a cubic mesh function. -/
theorem cubicMesh_exp : CubicMesh fun y => Real.exp (y ^ 3) :=
  ⟨1, one_pos, fun b hb => ⟨Real.one_le_exp (by positivity), by rw [one_mul]⟩⟩

end GibbsDepth
