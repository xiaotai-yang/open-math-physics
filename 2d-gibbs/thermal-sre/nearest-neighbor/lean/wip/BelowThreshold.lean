import GibbsDepth.PolylogTheorem

/-!
# Below the threshold with power slack (regime T3)

Here the precision condition (5) is replaced by `log (2 L / ε) ≤ L ^ (2 - κ)` for a fixed `κ > 0`
(`SlackPrecision`). All constants may depend on `κ`. `SlackAbove` and `SlackBelow` are Propositions 2 and 3
with this condition, for a threshold function `m` of `1 + β J` and an exponent `a₀`.

`slackBelow_of_main` proves `SlackBelow` from `SlackAbove` and from the main case `MainCaseT3`. Write
`E = log (2 L / ε)` and `M = m (1 + β J)`; below the threshold `log E < M ^ a₀`. The cases are:
1. `E ≤ L ^ c₀`: the ensemble of polylogarithmic depth, `polylog_ensemble`. Its depth is
   `exp (exp (C (1 + β J)³)) + C E ^ k`, which is at most `exp (C' M ^ k')` if `m b ≥ exp (c b³)`.
2. `L < M ^ k₀`: exact synthesis on the whole torus, `exactEnsemble_whole`, with depth `(144 q²) ^ (L²)`.
3. `exp (M ^ a₀) ≤ L ^ (2 - κ)`: Proposition 2 at the larger budget `E' = exp (M ^ a₀)`, which lies on the
   threshold. The accuracy only improves, and the depth is at most `C E'`.
4. Otherwise: `MainCaseT3`. There `M ^ k₀ ≤ L`, `L ^ c₀ < E ≤ L ^ (2 - κ)` and `L ^ (2 - κ) < exp (M ^ a₀)`,
   so every polynomial in `L` is at most `exp (poly M)`. This is the global update of the design note.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-- The precision condition with power slack, `log (2 L / ε) ≤ L ^ (2 - κ)`. -/
def SlackPrecision (κ : ℝ) (L : ℕ) (ε : ℝ) : Prop := budget L ε ≤ (L : ℝ) ^ (2 - κ)

/-- **Proposition 2 with power slack.** Above the threshold `log E ≥ m (1 + β J) ^ a₀` the depth is at most
`C R`, where `C` may depend on `κ`. -/
def SlackAbove (q r₀ : ℕ) [NeZero q] (m : ℝ → ℝ) (a₀ : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J),
      0 ≤ β → 0 < ε → ε < 1 / 2 → SlackPrecision κ L ε →
      m (1 + β * J) ^ a₀ ≤ Real.log (budget L ε) →
      ∃ D : ℕ, (D : ℝ) ≤ C * reach L ε ∧
        ExactEnsemble D (Real.exp (-2 * budget L ε)) (H.gibbs β)

/-- **Proposition 3 with power slack.** Below the threshold the depth is at most
`exp (C m (1 + β J) ^ k)`. -/
def SlackBelow (q r₀ : ℕ) [NeZero q] (m : ℝ → ℝ) (a₀ : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
    ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J),
      0 ≤ β → 0 < ε → ε < 1 / 2 → SlackPrecision κ L ε →
      Real.log (budget L ε) < m (1 + β * J) ^ a₀ →
      ∃ D : ℕ, (D : ℝ) ≤ Real.exp (C * m (1 + β * J) ^ k) ∧
        ExactEnsemble D (Real.exp (-2 * budget L ε)) (H.gibbs β)

/-- **The main case of regime T3.** Below the threshold, with `M = m (1 + β J)`, a budget above `L ^ c₀`, a
side `L ≥ M ^ k₀`, and `L ^ (2 - κ) < exp (M ^ a₀)`. The power `k₀` may be chosen after `κ` and `c₀`. -/
def MainCaseT3 (q r₀ : ℕ) [NeZero q] (m : ℝ → ℝ) (a₀ : ℝ) : Prop :=
  ∀ κ c₀ : ℝ, 0 < κ → 0 < c₀ → ∃ k₀ C k : ℝ, 0 < C ∧ 0 < k ∧
    ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J),
      0 ≤ β → 0 < ε → ε < 1 / 2 → SlackPrecision κ L ε →
      Real.log (budget L ε) < m (1 + β * J) ^ a₀ →
      m (1 + β * J) ^ k₀ ≤ L → (L : ℝ) ^ c₀ < budget L ε →
      (L : ℝ) ^ (2 - κ) < Real.exp (m (1 + β * J) ^ a₀) →
      ∃ D : ℕ, (D : ℝ) ≤ Real.exp (C * m (1 + β * J) ^ k) ∧
        ExactEnsemble D (Real.exp (-2 * budget L ε)) (H.gibbs β)

namespace BelowThreshold

variable {L q : ℕ} [NeZero L] [NeZero q]

/-- A larger vector error is also allowed. -/
theorem ensemble_mono_error {D : ℕ} {δ δ' : ℝ} {ρ : Op (Site L) q} (h : ExactEnsemble D δ ρ)
    (hδ : δ ≤ δ') : ExactEnsemble D δ' ρ := by
  obtain ⟨n, p, φ, U, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨n, p, φ, U, h1, h2, h3, h4, h5, fun z => (h6 z).imp fun θ hθ => ⟨hθ.1, hθ.2.trans hδ⟩⟩

omit [NeZero q] in
/-- The accuracy `2 L e^{-E'}` has the budget `E'`. -/
theorem budget_of_exp (E' : ℝ) : budget L (2 * L * Real.exp (-E')) = E' := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h : 2 * (L : ℝ) / (2 * L * Real.exp (-E')) = Real.exp E' := by
    rw [Real.exp_neg]
    field_simp
  rw [budget, h, Real.log_exp]

omit [NeZero q] in
/-- The accuracy is `ε = 2 L e^{-E}`. -/
theorem eps_eq {ε : ℝ} (h0 : 0 < ε) : ε = 2 * L * Real.exp (-budget L ε) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  rw [budget, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

omit [NeZero q] in
theorem reach_le_budget {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) : reach L ε ≤ budget L ε := by
  have hE := PolylogDepth.one_le_budget (L := L) h0 h1
  have h3 : 1 ≤ Real.log (2 + budget L ε) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  exact div_le_self (by linarith) h3

/-- `x ≤ exp |log x|` for `x > 0`. -/
theorem le_exp_abs_log {x : ℝ} (hx : 0 < x) : x ≤ Real.exp |Real.log x| := by
  calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ ≤ Real.exp |Real.log x| := Real.exp_le_exp.mpr (le_abs_self _)

/-- `a + b X ≤ (|a| + b) X` for `X ≥ 1`. -/
theorem add_mul_le {a b X : ℝ} (hX : 1 ≤ X) : a + b * X ≤ (|a| + b) * X := by
  have : a ≤ |a| * X := (le_abs_self a).trans (le_mul_of_one_le_right (abs_nonneg a) hX)
  linarith

end BelowThreshold

open BelowThreshold

variable {q : ℕ} [NeZero q]

/-- **Proposition 3 with power slack**, from Proposition 2 with power slack and from the main case of
regime T3. The threshold function must grow at least like `exp (c b³)`, so that the additive constant
`exp (exp (C (1 + β J)³))` of `polylog_ensemble` is at most `exp (M ^ k)`. -/
theorem slackBelow_of_main {r₀ : ℕ} {m : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hm : ∃ c : ℝ, 0 < c ∧ ∀ b : ℝ, 1 ≤ b → Real.exp (c * b ^ 3) ≤ m b)
    (above : SlackAbove q r₀ m a₀) (main : MainCaseT3 q r₀ m a₀) : SlackBelow q r₀ m a₀ := by
  obtain ⟨cm, hcm, hm⟩ := hm
  obtain ⟨C₁, c₀, k₁, hC₁, hc₀, hpoly⟩ := polylog_ensemble q r₀
  intro κ hκ
  obtain ⟨CA, hCA, habove⟩ := above κ hκ
  obtain ⟨k₀, CM, kM, hCM, hkM, hmain⟩ := main κ c₀ hκ hc₀
  have hq1 : (1 : ℝ) ≤ 144 * (q : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    nlinarith
  set k : ℝ := max (max a₀ (C₁ / cm)) (max (2 * k₀) kM) with hk
  set C : ℝ := 1 + k₁ + Real.log (1 + C₁) + Real.log (144 * q ^ 2) + |Real.log CA| + CM with hC
  have hlog1 : 0 ≤ Real.log (1 + C₁) := Real.log_nonneg (by linarith)
  have hlogq : 0 ≤ Real.log (144 * (q : ℝ) ^ 2) := Real.log_nonneg hq1
  have hk1 : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg k₁
  have habs := abs_nonneg (Real.log CA)
  have hCpos : 0 < C := by positivity
  have hka : a₀ ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨C, k, hCpos, lt_of_lt_of_le ha₀ hka, ?_⟩
  intro L _ J β ε H hβ h0 h1 hprec hlow
  have hJ := H.strength_nonneg
  set b := 1 + β * J with hb
  have hb1 : 1 ≤ b := by nlinarith [mul_nonneg hβ hJ]
  set M := m b with hM
  have hMexp : Real.exp (cm * b ^ 3) ≤ M := hm b hb1
  have hM1 : 1 ≤ M := (Real.one_le_exp (mul_nonneg hcm.le (pow_nonneg (by linarith) 3))).trans hMexp
  set X := M ^ k with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow hM1 (lt_of_lt_of_le ha₀ hka).le
  have hpow : ∀ a : ℝ, a ≤ k → M ^ a ≤ X := fun a ha => Real.rpow_le_rpow_of_exponent_le hM1 ha
  have hE0 : 0 < budget L ε := budget_pos h0 h1
  have hEX : Real.log (budget L ε) < X := lt_of_lt_of_le hlow (hpow a₀ hka)
  have hCX : ∀ y : ℝ, y ≤ C * X → Real.exp y ≤ Real.exp (C * X) := fun y hy => Real.exp_le_exp.mpr hy
  by_cases hcase1 : budget L ε ≤ (L : ℝ) ^ c₀
  · -- the ensemble of polylogarithmic depth
    obtain ⟨D, hD, hens⟩ := hpoly L J β ε H hβ h0 h1 hcase1
    refine ⟨D, hD.trans ?_, hens⟩
    have h1' : Real.exp (C₁ * b ^ 3) ≤ X := by
      have e : Real.exp (C₁ * b ^ 3) = Real.exp (cm * b ^ 3) ^ (C₁ / cm) := by
        rw [← Real.exp_mul]; congr 1; field_simp
      rw [e]
      exact (Real.rpow_le_rpow (Real.exp_pos _).le hMexp (div_nonneg hC₁.le hcm.le)).trans
        (hpow _ ((le_max_right _ _).trans (le_max_left _ _)))
    have h2' : budget L ε ^ k₁ ≤ Real.exp (k₁ * X) := by
      rw [← Real.exp_log hE0, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hEX.le hk1)
    have e1 : Real.exp (Real.exp (C₁ * b ^ 3)) ≤ Real.exp ((1 + k₁) * X) :=
      Real.exp_le_exp.mpr (h1'.trans (by nlinarith))
    have e2 : Real.exp (k₁ * X) ≤ Real.exp ((1 + k₁) * X) := Real.exp_le_exp.mpr (by nlinarith)
    have h3' : Real.exp (Real.exp (C₁ * b ^ 3)) + C₁ * budget L ε ^ k₁ ≤
        (1 + C₁) * Real.exp ((1 + k₁) * X) := by
      nlinarith [mul_le_mul_of_nonneg_left (h2'.trans e2) hC₁.le]
    refine h3'.trans ?_
    rw [← Real.exp_log (by linarith : (0 : ℝ) < 1 + C₁), ← Real.exp_add]
    refine hCX _ ?_
    have h4 := add_mul_le (a := Real.log (1 + C₁)) (b := 1 + k₁) hX1
    rw [abs_of_nonneg hlog1] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    linarith
  by_cases hcase2 : (L : ℝ) < M ^ k₀
  · -- exact synthesis on the whole torus
    obtain ⟨hρ, htr⟩ := gibbs_density H β
    refine ⟨_, ?_, PolylogDepth.exactEnsemble_whole hρ htr (Real.exp_pos _).le⟩
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hLL : (L : ℝ) * L ≤ X := by
      have h1 : (L : ℝ) * L ≤ M ^ k₀ * M ^ k₀ := mul_le_mul hcase2.le hcase2.le hL0 (by positivity)
      rw [← Real.rpow_add (by linarith), ← two_mul] at h1
      exact h1.trans (hpow _ ((le_max_left _ _).trans (le_max_right _ _)))
    have e : (((144 * q ^ 2) ^ (L * L) : ℕ) : ℝ) = Real.exp ((L : ℝ) * L * Real.log (144 * q ^ 2)) := by
      rw [show (L : ℝ) * L * Real.log (144 * q ^ 2) = Real.log (144 * q ^ 2) * ((L * L : ℕ) : ℝ) by
        push_cast; ring, Real.exp_mul, Real.exp_log (by linarith), Real.rpow_natCast]
      push_cast
      ring
    rw [e]
    refine hCX _ ?_
    calc (L : ℝ) * L * Real.log (144 * q ^ 2) ≤ X * Real.log (144 * q ^ 2) :=
          mul_le_mul_of_nonneg_right hLL hlogq
      _ ≤ C * X := by
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          linarith
  rw [not_le] at hcase1
  rw [not_lt] at hcase2
  by_cases hcase3 : Real.exp (M ^ a₀) ≤ (L : ℝ) ^ (2 - κ)
  · -- Proposition 2 at the budget `exp (M ^ a₀)`
    set E' := Real.exp (M ^ a₀) with hE'
    have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    have hEE : budget L ε < E' := by
      rw [hE', ← Real.exp_log hE0]
      exact Real.exp_lt_exp.mpr hlow
    have hε' : 2 * (L : ℝ) * Real.exp (-E') < ε := by
      conv_rhs => rw [eps_eq (L := L) h0]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by positivity)
    have hpos : 0 < 2 * (L : ℝ) * Real.exp (-E') := by positivity
    obtain ⟨D, hD, hens⟩ := habove L J β _ H hβ hpos (hε'.trans h1)
      (by rw [SlackPrecision, budget_of_exp]; exact hcase3)
      (by rw [budget_of_exp, hE', Real.log_exp])
    rw [budget_of_exp] at hens
    refine ⟨D, ?_, ensemble_mono_error hens (Real.exp_le_exp.mpr (by linarith))⟩
    have hr := reach_le_budget (L := L) hpos (hε'.trans h1)
    rw [budget_of_exp] at hr
    calc (D : ℝ) ≤ CA * E' := hD.trans (mul_le_mul_of_nonneg_left hr hCA.le)
      _ ≤ Real.exp |Real.log CA| * Real.exp (M ^ a₀) :=
          mul_le_mul_of_nonneg_right (le_exp_abs_log hCA) (Real.exp_pos _).le
      _ = Real.exp (|Real.log CA| + M ^ a₀) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (C * X) := by
          refine hCX _ ?_
          have h1 := hpow a₀ hka
          have h2 : |Real.log CA| ≤ |Real.log CA| * X := le_mul_of_one_le_right habs hX1
          have h3 : |Real.log CA| * X + X ≤ C * X := by
            rw [← add_one_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            linarith
          linarith
  · -- the main case
    rw [not_le] at hcase3
    obtain ⟨D, hD, hens⟩ := hmain L J β ε H hβ h0 h1 hprec hlow hcase2 hcase1 hcase3
    refine ⟨D, hD.trans (hCX _ ?_), hens⟩
    have h1 := hpow kM ((le_max_right _ _).trans (le_max_right _ _))
    have h2 : CM ≤ C := by linarith
    calc CM * M ^ kM ≤ CM * X := mul_le_mul_of_nonneg_left h1 hCM.le
      _ ≤ C * X := mul_le_mul_of_nonneg_right h2 (by linarith)

end GibbsDepth
