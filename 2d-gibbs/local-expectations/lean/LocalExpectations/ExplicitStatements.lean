import LocalExpectations.ProgramNumbers
import LocalExpectations.Rules

/-!
# The explicit temperature dependence: definitions

The constant of Theorem 1 in Eq. (6) is `exp (exp (C (1 + β J)⁴))`, up to the dependence on the support size
`k`. This file states the theorem with this constant (`LocalEstimationExplicit`) and defines the quantities
in which the sizes of the constants are measured.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ENNReal

namespace LocalExpectations

/-- **The size of the constants in Eq. (6)**: `exp (exp (C (1 + b)⁴))`. -/
def expExp (C b : ℝ) : ℝ := Real.exp (Real.exp (C * (1 + b) ^ 4))

/-- **Theorem 1 with an explicit temperature dependence**, for observables on `k` sites: the constant of
`LocalEstimationAt` is `exp (exp (C (1 + b)⁴))`, where `C` depends only on the range `R`, on `k` and on
`ξ`. -/
def LocalEstimationExplicit (R k : ℕ) (ξ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ b : ℝ, 0 ≤ b → ∀ (L : ℕ) [NeZero L] (T : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 4 →
    ∃ p : ℕ, (p : ℝ) ≤ C * Real.log (2 * (L : ℝ) ^ 2 * (1 + T) / ε) ∧
      ∀ lay : Layout L R k (width b p), ∃ (P : Program) (out : List ℕ) (r : ℕ),
        (P.cost : ℝ) ≤
          expExp C b * (((L : ℝ) ^ 2) ^ 3 * (1 + T) / ε ^ 2) * (2 * (L : ℝ) ^ 2 * (1 + T) / ε) ^ ξ ∧
        ∀ (H : Interaction L 2 R b) (x : Fin k → Site L) (A : Op (Fin k) 2),
          Function.Injective x → A.IsHermitian → ‖A‖ ≤ 1 →
          relaxTime H.energy (energy_isHermitian H) (observable x A) (ε / 8) ≤ T →
          ∀ m : Mem, Holds lay p (1 / 2 ^ p) H x A m →
            2 / 3 ≤ prob (P.law m) {m' | |m'.fixed r out - thermalMean H.energy (observable x A)| ≤ ε}

/-- **The numbers of the measurement are powers of the pitch `m`**, and the weight of a step is at least
`exp (-m^e)`. -/
structure MeasurementNumbers.Sized (𝒩 : MeasurementNumbers) (e : ℕ) : Prop where
  two_le : 2 ≤ 𝒩.m
  L₀_le : 𝒩.L₀ ≤ 𝒩.m ^ e
  lengths_le : 𝒩.s + 𝒩.ρ + 𝒩.D₁ + 𝒩.D₂ ≤ 𝒩.m ^ e
  k_le : 𝒩.k ≤ 𝒩.m ^ e
  κ_ge : Real.exp (-(𝒩.m : ℝ) ^ e) ≤ 𝒩.κ

/-- **What the analysis delivers, with explicit constants**: the hypothesis `LocalAnalysis` with constants of
the form `exp (exp (C (1 + b)⁴))`. -/
def LocalAnalysisExplicit (R k : ℕ) : Prop :=
  ∃ C₀ : ℝ, ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, ∀ b : ℝ, 0 ≤ b → ∀ (L : ℕ) [NeZero L] (p : ℕ) (η : ℝ), 0 < η →
    η ≤ 1 / 4 → ∃ 𝓡 : Rules L R k b p (expExp C₀ b) η,
      (𝓡.d : ℝ) ≤ expExp C b * (L : ℝ) ^ 2 * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓡.cost : ℝ) ≤ expExp C b * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓡.D + 1 : ℝ) ≤ expExp C b * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ

/-- **The bound of Lemma 6 for all balls**: the variance in a ball of radius `ℓ`, given the outside, is at
most `exp (a ℓ + E₀)` times the sum of the one-site variances in the ball of radius `4 ℓ`. The larger ball
contains a rectangle around the first one. -/
def BoundaryCost {L : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (pos : I → Site L) (π : (I → Fin 2) → ℝ)
    (a E₀ : ℝ) : Prop :=
  ∀ (x : Site L) (ℓ : ℕ) (f : (I → Fin 2) → ℝ),
    condVar π ({i | Site.dist x (pos i) ≤ ℓ} : Finset I) f ≤
      Real.exp (a * ℓ + E₀) * ∑ i with Site.dist x (pos i) ≤ 4 * ℓ, condVar π {i} f

/-- **All given numbers of a local computation are at most `Θ`**, or their inverses or logarithms are. -/
structure NumbersLE (𝒩 : MeasurementNumbers) (x₀ Rr p₀ cf Q K : ℕ) (b b₀ c Cw κT Λ₀ Θ : ℝ) : Prop where
  two_le : 2 ≤ Θ
  b_le : b ≤ Θ
  b₀_le : |b₀| ≤ Θ
  s_le : (𝒩.s : ℝ) ≤ Θ
  ρ_le : (𝒩.ρ : ℝ) ≤ Θ
  colours_le : (𝒩.c₁ + 𝒩.c₂ : ℝ) ≤ Θ
  x₀_le : (x₀ : ℝ) ≤ Θ
  Rr_le : (Rr : ℝ) ≤ Θ
  p₀_le : (p₀ : ℝ) ≤ Θ
  cf_le : (cf : ℝ) ≤ Θ
  Q_le : (Q : ℝ) ≤ Θ
  K_le : (K : ℝ) ≤ Θ
  c_ge : 1 / c ≤ Θ
  Cw_le : Cw ≤ Θ
  κT_ge : Real.log (1 / κT) ≤ Θ
  Λ₀_le : Λ₀ ≤ Θ

end LocalExpectations
