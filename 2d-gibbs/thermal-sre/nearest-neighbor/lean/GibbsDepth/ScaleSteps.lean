import GibbsDepth.ScaleForm
import GibbsDepth.ThermalList

/-!
# Interfaces for the change of scale

* `WeakFormChange q C c`: one change of scale for a branch in weak form, the geometric part of Proposition 14.
  The number of layers in the result is an absolute constant.
* `InitialEnsemble q r₀ e`: Theorem 2 with the mesh bound `m ≤ exp (C (1 + b)^e)`. The exponent is `3` in the
  paper. The number of layers and the power `c₁` of the mesh in the diameters are fixed first, and then every
  power `a` can be reached for the size of the weak changes.

Both are statements only. The files that use them take them as explicit hypotheses. `InitialEnsemble q r₀ 3` is
proved in `TwoRingPressure.lean`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-- **One change of scale (Proposition 14, geometric form)** for a branch in weak form with a noisy product
input that contains many maximally mixed spins. -/
def WeakFormChange (q : ℕ) [NeZero q] (C c : ℝ) : Prop :=
  ∃ (C' : ℕ) (c' : ℝ) (X₀ : ℕ), 1 ≤ C' ∧ 0 < c' ∧
    ∀ {L X : ℕ} [NeZero L], X₀ ≤ X → C' * X ≤ L →
      ∀ l : List (WGate L q), WeakForm C c X l →
        ∀ (w : Word (Site L) q) (R : Finset (Site L)) (δ : ℝ),
          Real.exp (-(X : ℝ) ^ (1 / 20 : ℝ)) ≤ δ → δ ≤ 1 →
          (∀ x, ∃ r ∈ R, (Site.dist x r : ℝ) ≤ (X : ℝ) ^ (1 / 16 : ℝ)) →
          BranchSum 100 (C' * X) (Real.exp (-c' * X * Real.log X))
            (wprod l * productOp (noisyDens δ w R) * (wprod l)ᴴ)

/-- **Theorem 2 (Initial ensemble)**, with the exponent `e` in the bound for the mesh. For every power `a` and
every lower bound `C₀ (1 + b)` for the logarithm of the cell size `s` there is a choice of the cell size and
the mesh `m` as functions of `1 + b`. On tori of side at least a power of `m`, the operator `V Vᴴ` of
Eq. (10) has an exact resolution with at most `k₀` layers of diameter `m ^ c₁` and weak changes of size
`m ^ (-a)`. -/
def InitialEnsemble (q r₀ : ℕ) [NeZero q] (e : ℕ) : Prop :=
  ∃ k₀ c₁ : ℕ, ∀ (a : ℕ) (C₀ : ℝ), ∃ (c₃ : ℕ) (C₂ : ℝ) (m s : ℝ → ℕ),
    (∀ y : ℝ, 1 ≤ y → C₀ * y ≤ Real.log (s y) ∧ s y ≤ m y ∧ a ≤ m y ∧ (m y : ℝ) ≤ Real.exp (C₂ * y ^ e) ∧
      a * Real.log (m y) ≤ s y * Real.log (s y)) ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = 10000 →
      G.s = s (1 + b) → m (1 + b) ^ c₃ ≤ L →
      BranchSum k₀ (m (1 + b) ^ c₁) (((m (1 + b) : ℝ) ^ a)⁻¹)
        (gprod (G.initLayers H).flatten * (gprod (G.initLayers H).flatten)ᴴ)

end GibbsDepth
