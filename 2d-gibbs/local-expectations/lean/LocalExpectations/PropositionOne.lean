import LocalExpectations.MeasurementSetup
import LocalExpectations.InstrumentComparison

/-!
# Proposition 1 at a fixed temperature

The measurement of Section 4.3 satisfies the comparison inequality (16), and correlations decay in each of
its branches.
* `exists_good`: on every large torus, for the instrument of a Hamiltonian `H'` and the frame and the Gibbs
  state of a Hamiltonian `H` close to `H'`. The programs of Proposition 2 use a rounded Hamiltonian `H'`.
* `comparisonAt`: Proposition 1. On small tori the measurement has one label and no effect.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
open LocalMeasurement

/-! ### Larger constants -/

theorem Decays.mono {L : ℕ} [NeZero L] {σ : Op (Site L) 2} {Λ Λ' : ℝ} (h : Decays σ Λ) (hΛ : 0 < Λ)
    (hΛ' : Λ ≤ Λ') : Decays σ Λ' := fun X Y A B l hA hB nA nB hd => by
  refine (h X Y A B l hA hB nA nB hd).trans ?_
  have h1 : Real.exp (-(l / Λ)) ≤ Real.exp (-(l / Λ')) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hΛ hΛ'
  have h2 : 0 ≤ Λ' := hΛ.le.trans hΛ'
  gcongr

theorem HasComparison.mono {L R : ℕ} [NeZero L] {b : ℝ} {H : Interaction L 2 R b} {Λ Λ' : ℝ}
    (h : HasComparison H Λ) (hΛ : 0 < Λ) (hΛ' : Λ ≤ Λ') : HasComparison H Λ' := by
  obtain ⟨d, ℳ, h1, h2, h3, h4⟩ := h
  have h5 : GoodMeasurement H Λ ℳ := ⟨h2, h4⟩
  exact hasComparison_of_good (h5.mono hΛ') (h1.trans (mul_le_mul_of_nonneg_right hΛ' (by positivity)))
    fun z => (h3 z).mono hΛ hΛ'

/-! ### The measurement is good -/

/-- A larger constant is a weaker statement. -/
theorem Clusters.mono {L : ℕ} {W Ph : Type*} [Fintype W] [DecidableEq W] [Fintype Ph] {q : ℕ} [NeZero q]
    {pos : W → Site L} {C C' : ℝ} {Φ : Matrix (Word W q) Ph ℂ} (h : Clusters pos C Φ) (hC : 0 < C)
    (hC' : C ≤ C') :
    Clusters pos C' Φ := fun X Y A B l hA hB nA nB hd => by
  refine (h X Y A B l hA hB nA nB hd).trans ?_
  have h1 : Real.exp (-(l / C)) ≤ Real.exp (-(l / C')) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hC hC'
  have h2 : 0 ≤ C' := hC.le.trans hC'
  gcongr

namespace MeasurementSetup
variable {𝒩 : MeasurementNumbers} {R : ℕ} {b : ℝ} {L : ℕ} [NeZero L] (S : MeasurementSetup 𝒩 R b L)
  (H₀ H H' : Interaction L 2 R b)

/-- **The measurement**: the frame of `H` and the instrument of `H'`, with numbered labels. -/
def measurement : Measurement (Word (Site L) 2) (Fin #(flags L S.n 𝒩.k)) (Fin 2) :=
  (instrumentMeasurement S.G H (S.instrument H₀ H') (wireCopy L S.n 𝒩.k) (S.copy_notMem_blank H₀ H')).relabel
    (flags L S.n 𝒩.k).equivFin

end MeasurementSetup

/-- **The measurement is good, and correlations decay in its branches.** Here `Q`, `C`, `c` are constants that
depend only on the range and on the numbers of the colors. The precision `ε₀` of the rounding and the constant
`Λ` depend only on the numbers of the measurement and on the strength of the interaction. -/
theorem exists_good (R c₁ c₂ : ℕ) : ∃ (Q : ℕ) (C c : ℝ), 1 ≤ Q ∧ 0 < c ∧ ∀ (𝒩 : MeasurementNumbers) (b : ℝ),
    𝒩.c₁ = c₁ → 𝒩.c₂ = c₂ → 𝒩.Small b Q 9 C c → ∃ ε₀ Λ : ℝ, 0 < ε₀ ∧ 1 ≤ Λ ∧ ∀ {L : ℕ} [NeZero L]
      (S : MeasurementSetup 𝒩 R b L) (H₀ H H' : Interaction L 2 R b), (∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε₀) →
        (#(flags L S.n 𝒩.k) : ℝ) ≤ Λ * (L : ℝ) ^ 2 ∧ GoodMeasurement H Λ (S.measurement H₀ H H') ∧
          ∀ z, Decays ((S.measurement H₀ H H').branch (gibbsOf H) z) (Q * 𝒩.ρ ^ 9 : ℕ) := by
  obtain ⟨Q, C₀, c, hQ, hC₀, hc, hclus⟩ := exists_branch_clusters R c₁ c₂
  obtain ⟨C₁, hC₁, hgood⟩ := exists_goodMeasurement.{0} R 10000
  refine ⟨Q, max C₀ C₁, c, hQ, hc, fun 𝒩 b e₁ e₂ h𝒩 => ?_⟩
  subst e₁ e₂
  by_cases hb : 0 ≤ b
  swap
  · -- there is no interaction with a negative bound
    exact ⟨1, 1, one_pos, le_rfl, fun _ _ H _ _ => absurd (Restoration.strength_nonneg H) hb⟩
  have hb1 : 0 ≤ 1 + b := by linarith
  have hs₀ : C₀ * (1 + b) ≤ Real.log 𝒩.s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hb1).trans h𝒩.s_large
  have hs₁ : C₁ * (1 + b) ≤ Real.log 𝒩.s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hb1).trans h𝒩.s_large
  obtain ⟨ε₀, hε₀, hclus⟩ := hclus 𝒩.s b hs₀
  have hρ1 := h𝒩.one_le_ρ
  have hQρ : 1 ≤ Q * 𝒩.ρ ^ 9 := Nat.mul_pos hQ (Nat.pow_pos hρ1)
  have hQρ0 : (0 : ℝ) < (2 * (Q * 𝒩.ρ ^ 9) : ℕ) := by exact_mod_cast (by omega : 0 < 2 * (Q * 𝒩.ρ ^ 9))
  obtain ⟨Λ, hΛ, hinf⟩ := Instrument.exists_localInfluence.{0, 0} h𝒩.κ_pos h𝒩.κ_le hQρ0 (stepRounds 𝒩.D₁ 𝒩.D₂)
    𝒩.radius (5 * 𝒩.k + 3)
  obtain ⟨Λ', hΛ', hgood⟩ := hgood b Λ 𝒩.s (5 * 𝒩.k + 3) (stepRounds 𝒩.D₁ 𝒩.D₂) 𝒩.radius hΛ
  refine ⟨ε₀, Λ', hε₀, hΛ', fun {L} _ S H₀ H H' hH => ?_⟩
  -- the decay in the branches
  have hpat : ∀ {X₀ : Finset (Site L)} (hX₀ : #X₀ ≤ 2) (y : Step S.n → Fin 𝒩.k → Fin 2),
      Clusters (Prod.fst : Reg L → Site L) (Q * 𝒩.ρ ^ 9 : ℕ)
        (branchMatrix S.G H (S.pattern H₀ H' hX₀ y).operations)ᴴ ∧
      Clusters (id : Site L → Site L) (Q * 𝒩.ρ ^ 9 : ℕ)
        (branchMatrix S.G H (S.pattern H₀ H' hX₀ y).operations) := fun hX₀ y =>
    hclus H H' S.G le_rfl le_rfl S.scale_M S.scale_s hH (S.pattern H₀ H' hX₀ y)
      (S.pattern H₀ H' hX₀ y).operations (by rw [(S.pattern H₀ H' hX₀ y).matrix_eq, S.amp])
      (S.F.P H').diam_region₁ ((S.F.P H').diam_region₂ _ _) hρ1
      h𝒩.passes (by have h := h𝒩.boxes₁; rw [← S.hζ₁] at h; exact h)
      (by have h := h𝒩.boxes₂; rw [← S.hζ₂] at h; exact h) h𝒩.tail
  have hle : ((Q * 𝒩.ρ ^ 9 : ℕ) : ℝ) ≤ (2 * (Q * 𝒩.ρ ^ 9) : ℕ) := by exact_mod_cast (by omega)
  have hle2 : (2 : ℝ) ≤ (2 * (Q * 𝒩.ρ ^ 9) : ℕ) := by exact_mod_cast (by omega)
  have hdec : ∀ X₀ : Finset (Site L), #X₀ ≤ 2 → ∀ z, Clusters (S.pos H₀) (2 * (Q * 𝒩.ρ ^ 9) : ℕ)
      ((S.instrument H₀ H').partialOut (inputMat S.G H (wireCopy L S.n 𝒩.k)) X₀ z) := fun X₀ hX₀ z =>
    (S.hasOperations H₀ H' hX₀ z).clusters S.G H (fun _ => rfl) hle2
      (Clusters.mono (hpat hX₀ _).1 (by exact_mod_cast hQρ) hle)
  -- the labels
  have hloc := hinf (S.instrument H₀ H') (inputMat S.G H (wireCopy L S.n 𝒩.k)) (S.length_rounds H₀ H').le
    (S.card_pos_le H₀) (blankProj_mul_inputMat S.G H _ _ (S.copy_notMem_blank H₀ H'))
    (inputMat_ne_zero S.G H _) hdec
  obtain ⟨hd, hg⟩ := hgood H S.G S.scale_M S.scale_s.le (by rw [S.scale_s]; exact hs₁) (S.instrument H₀ H')
    (wireCopy L S.n 𝒩.k) (S.copy_notMem_blank H₀ H') (fun _ => rfl) (S.length_rounds H₀ H').le
    (S.card_pos_le H₀) hloc
  refine ⟨hd, hg, fun z => ?_⟩
  exact (S.hasOperations H₀ H' (X₀ := ∅) (by simp) _).decays_relabel S.G H _
    (S.copy_notMem_blank H₀ H') (Nat.cast_nonneg _) (hpat (X₀ := ∅) (by simp) _).2

/-! ### Proposition 1 -/

/-- **Proposition 1 at a fixed temperature.** For every range `R` and every bound `b` of the interaction there
is a constant `Λ` such that for all tori and all interactions there is a measurement with at most `Λ n` binary
digits, whose weights are at least `e^(-Λ n)`, whose branches have decaying correlations with the length `Λ`,
and which satisfies the comparison inequality (16) at all times. -/
theorem comparisonAt (R : ℕ) {b : ℝ} (hb : 0 ≤ b) : ComparisonAt R b := by
  choose Q C c hQ hc hgood using exists_good R
  obtain ⟨𝒩, h𝒩, hS⟩ := exists_measurementSetup R hb 9 Q C c hc
  obtain ⟨ε₀, Λ, hε₀, hΛ, hgood⟩ := hgood 𝒩.c₁ 𝒩.c₂ 𝒩 b rfl rfl h𝒩
  obtain ⟨Λ₀, hΛ₀, hsmall⟩ := hasComparison_small R b 𝒩.L₀
  have hQρ : (0 : ℝ) < (Q 𝒩.c₁ 𝒩.c₂ * 𝒩.ρ ^ 9 : ℕ) := by
    exact_mod_cast Nat.mul_pos (hQ _ _) (Nat.pow_pos h𝒩.one_le_ρ)
  refine ⟨Λ + Λ₀ + (Q 𝒩.c₁ 𝒩.c₂ * 𝒩.ρ ^ 9 : ℕ), by linarith, fun L _ H => ?_⟩
  rcases le_total L 𝒩.L₀ with hL | hL
  · exact (hsmall L H hL).mono (by linarith) (by linarith)
  · obtain ⟨S⟩ := hS L hL
    obtain ⟨hd, hg, hdec⟩ := hgood S H H H fun Z => by rw [sub_self, norm_zero]; exact hε₀.le
    refine hasComparison_of_good (hg.mono (by linarith)) (hd.trans (mul_le_mul_of_nonneg_right (by linarith)
      (by positivity))) fun z => (hdec z).mono hQρ (by linarith)

end LocalExpectations
