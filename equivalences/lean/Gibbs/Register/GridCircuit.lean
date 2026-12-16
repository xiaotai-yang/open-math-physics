import Gibbs.Register.GridLayer
import Gibbs.Register.Builds
import Gibbs.Grid.Prepare

/-! # The bounded-depth channel has a unitary realization on fixed local registers -/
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

def spare (d : ℕ) : Pack d := ⟨bank d,zeroBank d⟩

theorem layer_unitary {f : Process H} (b : Layer H z r X ε P f)
    (j : Separate H.sites z P) :
    Realizes (Layout.data d) H.sites (spare d) (6*z) f :=
  (layer b j (zeroBank d)).result j

theorem circuit {f : Process H} (b : Circuit H z n f) :
    Realizes (Layout.data d) H.sites (memory d n) (n*(6*z)) f := by
  induction b with
  | start =>
    rw [zero_mul]
    exact Realizes.identity _ _ _
  | step _ j l ih =>
    rw [Nat.succ_mul]
    exact ih.compose (layer_unitary l j)

end Register
end Gibbs
