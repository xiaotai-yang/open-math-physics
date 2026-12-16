import Gibbs.Stretched.LargeTests
import Gibbs.Stretched.Radii

/-! # Uniform control of all tests following a single successful radius test -/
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
open Scale
namespace Iteration
variable {d R a k r s n M z L : ℕ} {Λ I S Q T X Y : Region d}
variable {H : Sample d} {F : Family d} {δ ε ζ J : ℝ} {i : I ⊆ H.sites}

theorem improve_broad (b : Bounds F R J) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ G ⊆ F, ∀ s : ℕ, 0 < s → R ≤ s →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → BoundaryAt G (need d) s δ →
      BroadAt G (zoom d*s) (C*(δ^2+exp (-c*s))) := by
  obtain ⟨K,m,p,q,h⟩ := b.grid_input (testSize d) 6
  obtain ⟨D,n,l,e,a⟩ := b.unitary_preparation (big d 0)
  have u : DecayAt 16 (fun s x => K*(x^16+exp (-m*(s:ℝ)))) :=
    ⟨K,m,p,q,fun _ _ _ _ => le_rfl⟩
  have t : DecayAt 4 (fun s x => D*(x^4+exp (-n*(s:ℝ)))) :=
    ⟨D,n,l,e,fun _ _ _ _ => le_rfl⟩
  obtain ⟨C,c,y,f,w⟩ := (budget_decay u t d (big d 0)).scale zero_lt_two
  refine ⟨C,c,y,f,fun G sub s i j δ g k v => ?_⟩
  have r := (h G sub s j δ g k v).1
  exact (wide_step i (by positivity) (by positivity) r
    (a G sub s i j δ g k (restrict_test v))).relax le_rfl (w s δ g k)

end Iteration
end Gibbs
