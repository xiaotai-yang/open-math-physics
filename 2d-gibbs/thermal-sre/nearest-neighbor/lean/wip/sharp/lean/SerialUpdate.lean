import GibbsDepth.ExecGeometryAux
import GibbsDepth.BlankSites
import GibbsDepth.SparseExpansion

/-!
# The serial global update on a small torus

A path sum `M = X.run (fun _ => 0) 1 1 ζ m` on the whole torus, with small local circuits, is applied to the
word of zeros by one global update (`exists_update_approx`). The records are executed one value after the
other, in the operator order. The registers live in one of two far boxes `B₁`, `B₂`, whose data is compressed by
Lemma 40 (`blank_sites_prescribed`), so that no site of the torus has to be free.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

/-- **The serial preparation (T3a).** A path sum on the whole torus with small circuits of depth `T` and work
`S` prepares the direction of `M |0⟩` from the word of zeros, up to a phase, the error `C e^{-κ L²}` of the
final selection, and the distance `δ` of `M |0⟩` from the vector `v`. -/
def SerialPreparationStatement (q : ℕ) [NeZero q] : Prop :=
  ∃ (α κ : ℝ) (C n₀ : ℕ), 0 < α ∧ 0 < κ ∧
    ∀ {L : ℕ} [NeZero L] {b T S m : ℕ} {ζ δ : ℝ} {loc : Word (Fin b) q → Site L}
      (X : PathSum (Rec b q) (Site L) q) (v : Word (Site L) q → ℂ),
      X.Small T S univ loc → 0 ≤ ζ → ζ * (q : ℝ) ^ b ≤ 1 / 8 →
      (((m + 1) * (b + 1) * (2 * S + 1) ^ 2 : ℕ) : ℝ) ≤ α * (L : ℝ) ^ 2 →
      3 / 4 ≤ vnorm v → vnorm (X.run (fun _ => 0) 1 1 ζ m *ᵥ Pi.single 0 1 - v) ≤ δ →
      ∃ (V : Op (Site L) q) (θ : ℂ), HasDepth (C * (q ^ b) ^ n₀ * (L + m + b + T + S + 1) ^ n₀) V ∧
        ‖θ‖ = 1 ∧
        vnorm (V *ᵥ Pi.single 0 1 - θ • ((vnorm v : ℂ)⁻¹ • v)) ≤
          C * Real.exp (-(κ * (L : ℝ) ^ 2)) + C * δ

theorem serial_preparation (q : ℕ) [NeZero q] (hq : 2 ≤ q) : SerialPreparationStatement q := by
  sorry

end GibbsDepth
