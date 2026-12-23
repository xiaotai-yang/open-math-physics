import GibbsDepth.Model
import GibbsDepth.Vectors

/-!
# The statement of Theorem 1

`DepthTheorem q r₀` is the main theorem of the paper for local dimension `q` and interaction
diameter `r₀`. It is a definition, not an assumption: files that prove it from intermediate
results list those results as explicit hypotheses.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-- `E = log(2L/ε)`, Eq. (9). -/
def budget (L : ℕ) (ε : ℝ) : ℝ := Real.log (2 * L / ε)

/-- `R = E / log(2 + E)`, Eq. (9). -/
def reach (L : ℕ) (ε : ℝ) : ℝ := budget L ε / Real.log (2 + budget L ε)

/-- The precision condition (5), `log(2L/ε) ≤ L² / [1 + log(2 + L)]^p`. -/
def Precision (p : ℝ) (L : ℕ) (ε : ℝ) : Prop :=
  budget L ε ≤ (L : ℝ) ^ 2 / (1 + Real.log (2 + L)) ^ p

/-- **Theorem 1 (Depth of a Gibbs ensemble).** For fixed `q` and `r₀` there are constants `C, p`
such that for every `β ≥ 0` and `0 < ε < 1/2` obeying (5), the minimum depth is finite and
`D_ε(ρ_β) ≤ exp(exp(C(1+βJ)³)) + C log(2L/ε) / log(2 + log(2L/ε))`. -/
def DepthTheorem (q r₀ : ℕ) [NeZero q] : Prop :=
  ∃ C p : ℝ, 0 < C ∧ 0 < p ∧
    ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J),
      0 ≤ β → 0 < ε → ε < 1 / 2 → Precision p L ε →
      ∃ D : ℕ, minDepth ε (H.gibbs β) = D ∧
        (D : ℝ) ≤ Real.exp (Real.exp (C * (1 + β * J) ^ 3)) + C * reach L ε

/-! ### Exact ensembles with approximate circuits, Eq. (23) -/

variable {L q : ℕ} [NeZero L] [NeZero q]

/-- Eq. (23) at depth `D` and vector error `δ`: an exact finite ensemble of unit vectors for `ρ`,
and circuits of depth at most `D` preparing each vector up to a phase and an error `δ`. -/
def ExactEnsemble (D : ℕ) (δ : ℝ) (ρ : Op (Site L) q) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (φ : Fin n → Word (Site L) q → ℂ) (U : Fin n → Op (Site L) q),
    (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1 ∧ (∀ z, HasDepth D (U z)) ∧ (∀ z, vnorm (φ z) = 1) ∧
    ρ = ∑ z, (p z : ℂ) • ket (φ z) ∧
    ∀ z, ∃ θ : ℂ, ‖θ‖ = 1 ∧ vnorm (U z *ᵥ Pi.single 0 1 - θ • φ z) ≤ δ

/-- Proposition 2 (above the threshold), for a mesh function `m` of `1 + βJ` and an exponent `a₀`.
If `log E ≥ m^{a₀}` the maximum depth is at most `C R`, uniformly in temperature. -/
def AboveThreshold (q r₀ : ℕ) [NeZero q] (m : ℝ → ℝ) (a₀ : ℝ) : Prop :=
  ∃ C p : ℝ, 0 < C ∧ 0 < p ∧
    ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J),
      0 ≤ β → 0 < ε → ε < 1 / 2 → Precision p L ε →
      m (1 + β * J) ^ a₀ ≤ Real.log (budget L ε) →
      ∃ D : ℕ, (D : ℝ) ≤ C * reach L ε ∧
        ExactEnsemble D (Real.exp (-2 * budget L ε)) (H.gibbs β)

/-- Proposition 3 (below the threshold). If `log E < m^{a₀}` the maximum depth is at most
`exp(poly(m))`. -/
def BelowThreshold (q r₀ : ℕ) [NeZero q] (m : ℝ → ℝ) (a₀ : ℝ) : Prop :=
  ∃ C k p : ℝ, 0 < C ∧ 0 < k ∧ 0 < p ∧
    ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J),
      0 ≤ β → 0 < ε → ε < 1 / 2 → Precision p L ε →
      Real.log (budget L ε) < m (1 + β * J) ^ a₀ →
      ∃ D : ℕ, (D : ℝ) ≤ Real.exp (C * m (1 + β * J) ^ k) ∧
        ExactEnsemble D (Real.exp (-2 * budget L ε)) (H.gibbs β)

/-- The part of Theorem 2 used in the last step: the mesh spacing obeys `1 ≤ m ≤ e^{C(1+βJ)³}`. -/
def CubicMesh (m : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → 1 ≤ m b ∧ m b ≤ Real.exp (C * b ^ 3)

end GibbsDepth
