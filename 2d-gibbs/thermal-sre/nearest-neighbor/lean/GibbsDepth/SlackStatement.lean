import GibbsDepth.SharpStatement

/-!
# Theorem 1 with power slack, for all tori: the statement and the reduction to small tori

`SlackDepthTheorem q r₀` is Theorem 1 with the condition `E ≤ L ^ (2 - κ)` for any fixed `κ > 0` in place of
Eq. (5), where `E = log (2 L / ε)`. All constants may depend on `κ`. Write `R = E / log (2 + E)`.

**The cases.** Let `y = 1 + β J`. The threshold is `exp (exp (a y³))` with a constant `a = a(κ)`.
1. `E` is above the threshold and `L ≥ C₀ R`: `ReachAbove` (`SharpStatement.lean`).
2. `E` is above the threshold and `L < C₀ R`: `SmallAbove`, one global update in parallel, of depth `O(R)`.
3. `E` is below the threshold. The accuracy may be increased, and the depth may be double exponential in `y³`.
  - If the threshold is at most `L ^ (2 - κ)`, the cases 1 and 2 apply at the budget `exp (exp (a y³))`.
  - If `L ≤ exp (k₀ y³)`, exact synthesis on the whole torus is enough.
  - Otherwise `SmallBelow` applies at the largest budget `L ^ (2 - κ)`: one global update in series.

No other ensemble is needed below the threshold, in particular not `polylog_ensemble`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-- **Theorem 1 with power slack.** For fixed `q`, `r₀` and every `κ > 0` there is a constant `C > 0` such
that for all `β ≥ 0` and `0 < ε < 1/2` with `E = log (2 L / ε) ≤ L ^ (2 - κ)` the minimum depth is finite and
`D_ε(ρ_β) ≤ exp (exp (C (1 + β J)³)) + C E / log (2 + E)`. The torus can have any side `L ≥ 1`. -/
def SlackDepthTheorem (q r₀ : ℕ) [NeZero q] : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J),
      0 ≤ β → 0 < ε → ε < 1 / 2 → budget L ε ≤ (L : ℝ) ^ (2 - κ) →
      ∃ D : ℕ, minDepth ε (H.gibbs β) = D ∧
        (D : ℝ) ≤ Real.exp (Real.exp (C * (1 + β * J) ^ 3)) + C * reach L ε

/-- The same with an exact ensemble as in Eq. (23). -/
def SlackEnsemble (q r₀ : ℕ) [NeZero q] : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J),
      0 ≤ β → 0 < ε → ε < 1 / 2 → budget L ε ≤ (L : ℝ) ^ (2 - κ) →
      ∃ D : ℕ, (D : ℝ) ≤ Real.exp (Real.exp (C * (1 + β * J) ^ 3)) + C * reach L ε ∧
        ExactEnsemble D (Real.exp (-2 * budget L ε)) (H.gibbs β)

/-- **Small tori above the threshold (regime T2a).** Let `E ≤ L ^ (2 - κ)` and `L ≤ C₀ R`. If
`E ≥ exp (exp (a (1 + β J)³))`, the depth is at most `C R`. The constants `a` and `C` may depend on the slack
`κ` and on `C₀`. The budget `E` is a free parameter. -/
def SmallAbove (q r₀ : ℕ) [NeZero q] : Prop :=
  ∀ κ C₀ : ℝ, 0 < κ → κ ≤ 1 → ∃ a C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (J β E : ℝ) (H : Interaction L q r₀ J), 0 ≤ β →
      E ≤ (L : ℝ) ^ (2 - κ) → (L : ℝ) ≤ C₀ * (E / Real.log (2 + E)) →
      Real.exp (Real.exp (a * (1 + β * J) ^ 3)) ≤ E →
      ∃ D : ℕ, (D : ℝ) ≤ C * (E / Real.log (2 + E)) ∧ ExactEnsemble D (Real.exp (-2 * E)) (H.gibbs β)

/-- **Small tori below the threshold (regime T3a)**, at the largest budget `E = L ^ (2 - κ)`. For every
threshold constant `a` there are `k₀` and `C` such that for `exp (k₀ (1 + β J)³) ≤ L` and
`L ^ (2 - κ) ≤ exp (exp (a (1 + β J)³))` the depth is at most `exp (exp (C (1 + β J)³))`. -/
def SmallBelow (q r₀ : ℕ) [NeZero q] : Prop :=
  ∀ κ a : ℝ, 0 < κ → κ ≤ 1 → ∃ k₀ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (J β : ℝ) (H : Interaction L q r₀ J), 0 ≤ β →
      Real.exp (k₀ * (1 + β * J) ^ 3) ≤ L →
      (L : ℝ) ^ (2 - κ) ≤ Real.exp (Real.exp (a * (1 + β * J) ^ 3)) →
      ∃ D : ℕ, (D : ℝ) ≤ Real.exp (Real.exp (C * (1 + β * J) ^ 3)) ∧
        ExactEnsemble D (Real.exp (-2 * (L : ℝ) ^ (2 - κ))) (H.gibbs β)

/-- An ensemble bounds the minimum depth. -/
theorem SlackEnsemble.depth {q r₀ : ℕ} [NeZero q] (h : SlackEnsemble q r₀) : SlackDepthTheorem q r₀ := by
  intro κ hκ
  obtain ⟨C, hC, h⟩ := h κ hκ
  refine ⟨C, hC, fun L _ J β ε H hβ hε hε1 hE => ?_⟩
  obtain ⟨D, hD, hens⟩ := h L J β ε H hβ hε hε1 hE
  have hle : minDepth ε (H.gibbs β) ≤ (D : ℕ∞) := (hens.preparable (exp_budget_le hε hε1)).minDepth_le
  obtain ⟨D', hD'⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.coe_ne_top D) hle)
  refine ⟨D', hD'.symm, le_trans ?_ hD⟩
  rw [← hD'] at hle
  exact_mod_cast hle

namespace SlackStatement

section Aux
variable {L q : ℕ} [NeZero L] [NeZero q]

/-- A larger vector error is also allowed. -/
theorem _root_.GibbsDepth.ExactEnsemble.mono_error {D : ℕ} {δ δ' : ℝ} {ρ : Op (Site L) q}
    (h : ExactEnsemble D δ ρ) (hδ : δ ≤ δ') : ExactEnsemble D δ' ρ := by
  obtain ⟨n, p, φ, U, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨n, p, φ, U, h1, h2, h3, h4, h5, fun z => (h6 z).imp fun θ hθ => ⟨hθ.1, hθ.2.trans hδ⟩⟩

omit [NeZero q] in
/-- The accuracy `2 L e^{-E}` has the budget `E`. -/
theorem budget_of_exp (E : ℝ) : budget L (2 * L * Real.exp (-E)) = E := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h : 2 * (L : ℝ) / (2 * L * Real.exp (-E)) = Real.exp E := by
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
  refine div_le_self (by linarith) ?_
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- Additive constants are absorbed by the constant in the exponent. -/
theorem exp_add_le {a t z : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hz : 1 ≤ z) :
    Real.exp (a * z) + t ≤ Real.exp ((a + t) * z) := by
  have h1 : 1 ≤ Real.exp (a * z) := Real.one_le_exp (mul_nonneg ha (by linarith))
  have h2 := Real.add_one_le_exp (t * z)
  have h3 : t ≤ t * z := le_mul_of_one_le_right ht hz
  calc Real.exp (a * z) + t ≤ Real.exp (a * z) + Real.exp (a * z) * t := by
        linarith [le_mul_of_one_le_left ht h1]
    _ = Real.exp (a * z) * (t + 1) := by ring
    _ ≤ Real.exp (a * z) * Real.exp (t * z) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_mul]

/-- Constant factors are absorbed by the constant in the exponent. -/
theorem mul_exp_le {a t z : ℝ} (hz : 1 ≤ z) (ht : 0 ≤ t) : t * Real.exp (a * z) ≤ Real.exp ((a + t) * z) := by
  have h2 := Real.add_one_le_exp (t * z)
  have h3 : t ≤ t * z := le_mul_of_one_le_right ht hz
  calc t * Real.exp (a * z) ≤ Real.exp (t * z) * Real.exp (a * z) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_mul, add_comm]

/-- The double exponential is monotone in the constant. -/
theorem exp_exp_mono {a b z : ℝ} (hz : 0 ≤ z) (h : a ≤ b) :
    Real.exp (Real.exp (a * z)) ≤ Real.exp (Real.exp (b * z)) :=
  Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hz))

end Aux

end SlackStatement

open SlackStatement

/-- **Theorem 1 with power slack from the three regimes**, see the head of the file. -/
theorem slackEnsemble_of_cases {q r₀ : ℕ} [NeZero q] {a₀ : ℝ}
    (h₁ : ReachAbove q r₀ (fun y => Real.exp (y ^ 3)) a₀) (h₂ : SmallAbove q r₀) (h₃ : SmallBelow q r₀) :
    SlackEnsemble q r₀ := by
  intro κ₀ hκ₀
  -- a slack of at most one is enough
  obtain ⟨κ, hκ, hκ1, hκκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ κ₀ :=
    ⟨min κ₀ 1, lt_min hκ₀ one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨C₁, C₀, hC₁, hC₀, h₁⟩ := h₁
  obtain ⟨a₂, C₂, hC₂, h₂⟩ := h₂ κ C₀ hκ hκ1
  obtain ⟨a, ha0, ha₀, ha₂⟩ : ∃ a : ℝ, 0 ≤ a ∧ a₀ ≤ a ∧ a₂ ≤ a :=
    ⟨max (max a₀ a₂) 0, le_max_right _ _, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _)⟩
  obtain ⟨k₀, C₃, hC₃, h₃⟩ := h₃ κ a hκ hκ1
  obtain ⟨Cm, hCm, hCm0⟩ : ∃ Cm : ℝ, Cm = max C₁ C₂ ∧ 0 < Cm := ⟨_, rfl, lt_max_of_lt_left hC₁⟩
  -- above the threshold
  have above : ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J), 0 ≤ β → 0 < ε → ε < 1 / 2 →
      budget L ε ≤ (L : ℝ) ^ (2 - κ) → Real.exp (Real.exp (a * (1 + β * J) ^ 3)) ≤ budget L ε →
      ∃ D : ℕ, (D : ℝ) ≤ Cm * reach L ε ∧ ExactEnsemble D (Real.exp (-2 * budget L ε)) (H.gibbs β) := by
    intro L _ J β ε H hβ hε hε1 hE hhot
    have hR := reach_nonneg (L := L) hε hε1
    have hz : 0 ≤ (1 + β * J) ^ 3 := pow_nonneg (by linarith [mul_nonneg hβ H.strength_nonneg]) 3
    have hle : ∀ {C : ℝ} {D : ℕ}, C ≤ Cm → (D : ℝ) ≤ C * reach L ε → (D : ℝ) ≤ Cm * reach L ε :=
      fun hC hD => hD.trans (mul_le_mul_of_nonneg_right hC hR)
    rcases le_total (C₀ * reach L ε) L with h | h
    · obtain ⟨D, hD, hens⟩ := h₁ L J β ε H hβ hε hε1 h (by
        dsimp only
        rw [← Real.exp_mul, Real.le_log_iff_exp_le (budget_pos hε hε1), mul_comm]
        exact (exp_exp_mono hz ha₀).trans hhot)
      exact ⟨D, hle (hCm ▸ le_max_left _ _) hD, hens⟩
    · obtain ⟨D, hD, hens⟩ := h₂ L J β (budget L ε) H hβ hE h ((exp_exp_mono hz ha₂).trans hhot)
      exact ⟨D, hle (hCm ▸ le_max_right _ _) hD, hens⟩
  -- the constant
  obtain ⟨lq, hlq⟩ : ∃ lq : ℝ, lq = Real.log (144 * (q : ℝ) ^ 2) := ⟨_, rfl⟩
  have hq1 : (1 : ℝ) ≤ 144 * (q : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    linarith [one_le_pow₀ h1 (n := 2)]
  have hlq0 : 0 ≤ lq := hlq ▸ Real.log_nonneg hq1
  have habs := abs_nonneg (Real.log Cm)
  have habs' := abs_nonneg k₀
  refine ⟨Cm + (a + |Real.log Cm|) + (2 * |k₀| + lq) + C₃, by positivity, ?_⟩
  intro L _ J β ε H hβ hε hε1 hE
  obtain ⟨C, hC⟩ : ∃ C, C = Cm + (a + |Real.log Cm|) + (2 * |k₀| + lq) + C₃ := ⟨_, rfl⟩
  rw [← hC]
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  replace hE : budget L ε ≤ (L : ℝ) ^ (2 - κ) :=
    hE.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  obtain ⟨z, hz⟩ : ∃ z, z = (1 + β * J) ^ 3 := ⟨_, rfl⟩
  have hz1 : 1 ≤ z := hz ▸ one_le_pow₀ (by linarith [mul_nonneg hβ H.strength_nonneg])
  rw [← hz]
  have hR := reach_nonneg (L := L) hε hε1
  have hexp : 0 < Real.exp (Real.exp (C * z)) := Real.exp_pos _
  -- below the threshold the depth may be double exponential
  have fin : ∀ {D : ℕ} {b : ℝ}, b ≤ C → (D : ℝ) ≤ Real.exp (Real.exp (b * z)) →
      (D : ℝ) ≤ Real.exp (Real.exp (C * z)) + C * reach L ε := fun hb hD =>
    (hD.trans (exp_exp_mono (by linarith) hb)).trans (le_add_of_nonneg_right
      (mul_nonneg (by rw [hC]; positivity) hR))
  rcases le_or_gt (Real.exp (Real.exp (a * z))) (budget L ε) with hhot | hcold
  · obtain ⟨D, hD, hens⟩ := above L J β ε H hβ hε hε1 hE (hz ▸ hhot)
    refine ⟨D, hD.trans ?_, hens⟩
    have : Cm * reach L ε ≤ C * reach L ε := mul_le_mul_of_nonneg_right (by linarith) hR
    linarith
  rcases le_or_gt (Real.exp (Real.exp (a * z))) ((L : ℝ) ^ (2 - κ)) with hthr | hthr
  · -- the regimes above the threshold, at the budget of the threshold
    obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ = Real.exp (Real.exp (a * z)) := ⟨_, rfl⟩
    rw [← hE₁] at hthr hcold
    have hpos : 0 < 2 * (L : ℝ) * Real.exp (-E₁) := by positivity
    have hlt : 2 * (L : ℝ) * Real.exp (-E₁) < 1 / 2 := by
      refine lt_trans ?_ hε1
      conv_rhs => rw [eps_eq (L := L) hε]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by positivity)
    obtain ⟨D, hD, hens⟩ := above L J β _ H hβ hpos hlt (by rw [budget_of_exp]; exact hthr)
      (by rw [budget_of_exp, hE₁, hz])
    have hr := reach_le_budget (L := L) hpos hlt
    rw [budget_of_exp] at hens hr
    refine ⟨D, fin (b := a + |Real.log Cm|) (by linarith) ?_,
      hens.mono_error (Real.exp_le_exp.mpr (by linarith))⟩
    calc (D : ℝ) ≤ Cm * E₁ := hD.trans (mul_le_mul_of_nonneg_left hr hCm0.le)
      _ = Real.exp (Real.log Cm + Real.exp (a * z)) := by rw [Real.exp_add, Real.exp_log hCm0, hE₁]
      _ ≤ _ := Real.exp_le_exp.mpr (by
          have h1 := exp_add_le ha0 habs hz1
          have h2 := le_abs_self (Real.log Cm)
          linarith)
  rcases lt_or_ge (L : ℝ) (Real.exp (k₀ * z)) with hsmall | hlarge
  · -- exact synthesis on the whole torus
    obtain ⟨hρ, htr⟩ := gibbs_density H β
    refine ⟨_, fin (b := 2 * |k₀| + lq) (by linarith) ?_,
      PolylogDepth.exactEnsemble_whole hρ htr (Real.exp_pos _).le⟩
    have h1 : (L : ℝ) * L ≤ Real.exp (2 * |k₀| * z) := by
      have h2 : (L : ℝ) ≤ Real.exp (|k₀| * z) :=
        hsmall.le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self k₀) (by linarith)))
      calc (L : ℝ) * L ≤ Real.exp (|k₀| * z) * Real.exp (|k₀| * z) :=
            mul_le_mul h2 h2 hL0.le (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; ring_nf
    push_cast
    rw [← Real.exp_log (show (0 : ℝ) < 144 * q ^ 2 by linarith), ← Real.exp_nat_mul, ← hlq]
    refine Real.exp_le_exp.mpr (le_trans ?_ (mul_exp_le hz1 hlq0))
    push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h1 hlq0
  · -- the global update in series, at the largest budget
    obtain ⟨D, hD, hens⟩ := h₃ L J β H hβ (hz ▸ hlarge) (hz ▸ hthr.le)
    exact ⟨D, fin (by linarith) (hz ▸ hD), hens.mono_error (Real.exp_le_exp.mpr (by linarith))⟩

/-- **Theorem 1 with power slack**, for the minimum depth, from the three regimes. They are only needed for
`q ≥ 2`. -/
theorem slack_depth_of_cases {q r₀ : ℕ} [NeZero q]
    (h₁ : 2 ≤ q → ∃ a₀ : ℝ, ReachAbove q r₀ (fun y => Real.exp (y ^ 3)) a₀) (h₂ : 2 ≤ q → SmallAbove q r₀)
    (h₃ : 2 ≤ q → SmallBelow q r₀) : SlackDepthTheorem q r₀ := by
  refine SlackEnsemble.depth ?_
  rcases Nat.lt_or_ge q 2 with hq | hq
  · obtain rfl : q = 1 := by have := NeZero.ne q; omega
    refine fun κ _ => ⟨1, one_pos, fun L _ J β ε H _ hε hε1 _ =>
      ⟨0, ?_, PolylogDepth.exactEnsemble_one H β (Real.exp_pos _).le⟩⟩
    have := reach_nonneg (L := L) hε hε1
    rw [Nat.cast_zero, one_mul]
    positivity
  · obtain ⟨a₀, h⟩ := h₁ hq
    exact slackEnsemble_of_cases h (h₂ hq) (h₃ hq)

end GibbsDepth
