import Gibbs.Register.ParallelAction
import Gibbs.Grid.Circuit

/-! # Every grid gate fits the reserve for its color -/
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
namespace Register
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}
open Grid
variable {H : Sample d} {ε : ℝ} {p : Site d} {P : Region d} {z : ℕ}

lemma box_support (g : Gate H z r X p ε) :
    Local (Pool (Layout.data d)) (wide_sub : wide H.sites z p ⊆ H.sites) g.U :=
  (Pool (Layout.data d)).from_outside (wide_sub : wide H.sites z p ⊆ H.sites)
    (A := g.U) (g.acts.fixed sdiff_subset)

theorem layer {f : Process H} (b : Layer H z r X ε P f)
    (j : Separate H.sites z P) (v : Vacuum (Pool (Layout.data d))) :
    Runs (Layout.data d) H.sites z P v f := by
  induction b with
  | start => exact .empty v
  | @step P p f i _ g ih =>
    exact (ih (j.sub (subset_insert p P))).step i j g.acts.unit (box_support g) (reference H)

end Register
end Gibbs
