import LocalExpectations.Model
import LocalExpectations.Measurement

/-!
# Proposition 1, the comparison of the two transitions

`ComparisonTheorem R` is Proposition 1 with the temperature dependence of the paper, and
`ComparisonAt R b` is the same statement at a fixed value `b` of `β J`. They are definitions of propositions.
This file does not prove them.

The inverse temperature is included in the interaction, so `b` is the bound for the norms at a site. The
labels are words of `d` bits.

**The condition on the branches.** The inequality (16) alone says nothing: a measurement with one label and
`σ = ρ` makes both sides zero. The point of the construction is that the states `σ_z` of the branches are
simple. Here this is the condition `Decays`: correlations in every branch decay exponentially, with a rate that
does not depend on the volume, as in Lemma 4. The Gibbs state itself may have long-range correlations.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations

/-- The energy `K` in the form that the library `Gibbs` uses, with a choice of an eigenbasis. -/
def gibbsEnergy {V : Type*} [Fintype V] [DecidableEq V] (K : Op V 2) (hK : K.IsHermitian) :
    Gibbs.Energy (Word V 2) := Gibbs.Energy.ofHermitian K hK

/-- The energy of an interaction is Hermitian. -/
theorem energy_isHermitian {L q R : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q R b) :
    H.energy.IsHermitian := by
  rw [Interaction.energy, IsHermitian, conjTranspose_sum]
  exact sum_congr rfl fun Z _ => H.hermitian Z

/-- **Decay of correlations** in a state `σ`, with the length `Λ`: the covariance of two contractions on
sets of `#X` and `#Y` sites at distance at least `l` is at most `Λ #X #Y e^{-l/Λ}`. -/
def Decays {L : ℕ} [NeZero L] (σ : Op (Site L) 2) (Λ : ℝ) : Prop :=
  ∀ (X Y : Finset (Site L)) (A B : Op (Site L) 2) (l : ℕ), SupportedOn X A → SupportedOn Y B →
    ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → (∀ x ∈ X, ∀ y ∈ Y, l ≤ Site.dist x y) →
      ‖trace (σ * (A * B)) - trace (σ * A) * trace (σ * B)‖ ≤ Λ * #X * #Y * Real.exp (-(l / Λ))

/-- **The conclusion of Proposition 1** for one interaction, with the constant `Λ` in the place of `e^{L_β}`:
a measurement with at most `Λ n` bits as labels, whose weights are at least `e^{-Λ n}`, whose branches have
exponentially decaying correlations, and which satisfies the inequality (16) for all times with
`A_t = Λ n² (1 + t) log (2 n)`. Here `n = L²`. -/
def HasComparison {L R : ℕ} [NeZero L] {b : ℝ} (H : Interaction L 2 R b) (Λ : ℝ) : Prop :=
  ∃ (d : ℕ) (ℳ : Measurement (Word (Site L) 2) (Fin d) (Fin 2)), (d : ℝ) ≤ Λ * (L : ℝ) ^ 2 ∧
    (∀ z, Real.exp (-(Λ * (L : ℝ) ^ 2)) ≤ ℳ.law (gibbsEnergy H.energy (energy_isHermitian H)) z) ∧
    (∀ z, Decays (ℳ.branch (gibbsEnergy H.energy (energy_isHermitian H)) z) Λ) ∧
    ∀ t : ℝ, 0 ≤ t → ℳ.Comparison (gibbsEnergy H.energy (energy_isHermitian H))
      (heis H.energy (energy_isHermitian H) t)
      (Λ * ((L : ℝ) ^ 2) ^ 2 * (1 + t) * Real.log (2 * (L : ℝ) ^ 2))

/-- **Proposition 1 at a fixed temperature**, together with Lemma 4 for the branches. The constant depends on
the range `R` and on the bound `b = β J`, but not on the volume or on the interaction. -/
def ComparisonAt (R : ℕ) (b : ℝ) : Prop :=
  ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (L : ℕ) [NeZero L] (H : Interaction L 2 R b), HasComparison H Λ

/-- **Proposition 1**, together with Lemma 4 for the branches. The constant is `exp (exp (C (1 + b)⁴))`, where
`C` depends only on the range. -/
def ComparisonTheorem (R : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ) (L : ℕ) [NeZero L] (H : Interaction L 2 R b),
    HasComparison H (Real.exp (Real.exp (C * (1 + b) ^ 4)))

theorem ComparisonTheorem.at {R : ℕ} (h : ComparisonTheorem R) (b : ℝ) : ComparisonAt R b := by
  obtain ⟨C, -, h⟩ := h
  exact ⟨_, Real.one_le_exp (Real.exp_pos _).le, fun L _ H => h b L H⟩

end LocalExpectations
