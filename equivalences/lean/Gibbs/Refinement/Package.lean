import Gibbs.Refinement.Estimates

/-! # Package a scale so only the scalar recurrence remains -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
open Rotation Scale Iteration
namespace Refinement
open Contraction
variable {d z M n k r s t a R L : ℕ} {H : Sample d} {F : Family d}
  {Λ I S T : Region d} {D G : Layout d} {δ ε η J : ℝ}
  {Ω Z : Op (Block H × G.V H.sites)} {w : Vacuum ((Layout.data d).pair G)}

/-- The two unitaries use the same on-site spaces at successive scales. -/
structure Stage (F : Family d) (s : ℕ) (δ ε : ℝ) : Prop where
  spatial : BoundaryAt F (input d) (zoom d*s) ε
  start : ∀ H ∈ F, ∃ Ω, Good H (origin d) s ε Ω
  refine : ∀ H ∈ F, ∀ Ω, Good H (origin d) s δ Ω →
    ∃ Z : Op (Block H × (gear d).layout.V H.sites), Change ((Layout.data d).pair (gear d).layout) (Λ := H.sites) s δ Z ∧
      Good H (origin d) (zoom d*s) ε (Ω*Z)

theorem stage (x : 0 < s) (q : 0 ≤ η)
    (j : 0 ≤ δ) (small : δ ≤ room d)
    {y e : ℝ} (h : 0 ≤ y) (g : 0 ≤ e)
    (t : BoundaryAt F (input d) (zoom d*s) y)
    (p : DoubleAt F (test d+6) 6 (128*s) (η^2))
    (k : ∀ H ∈ F, Prepared H (gear d) (Register.distance d s)
      (initial d*mesh d s) (e^2))
    (u : stepCost d δ η + (2*(η+e)+y) ≤ ε) : Stage F s δ ε := by
  have b := step_nonneg d δ q
  refine ⟨t.relax (by linarith),?_,?_⟩
  · intro H v
    obtain ⟨Ω,a⟩ := seed p v (k H v) g q
    exact ⟨Ω,a.relax (by positivity) (by linarith)⟩
  · intro H v Ω r
    obtain ⟨Z,c,a⟩ := r.improve x q j small v p
    exact ⟨Z,c,a.relax b (by linarith)⟩

end Refinement
end Gibbs
