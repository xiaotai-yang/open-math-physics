import Gibbs.Flux.Memory

/-! # The extended lift acts as the physical generator on every row test -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Flux
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
open Synthesis
variable {F : Energy ι} {P : Op ι} {ν : Type} [Fintype ν] [DecidableEq ν]

abbrev place (ι κ ν : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] := tensorOp (leftOp ι κ) (leftOp ι ν)

theorem physical [Nonempty ι] (F : Energy ι) (p : P.IsHermitian)
    (ν : Type) [Fintype ν] [DecidableEq ν] (X : Op (ι × κ)) :
    change (jump F P (place ι κ ν)) (place ι κ ν (driftOp F P))
      (leftOp (ι × κ) (ι × ν) X) =
      leftOp (ι × κ) (ι × ν) (amplify (CKG.single F P) κ X) := by
  have h := in_memory F P (Lift.view ι κ ν)
    (FirstOrder.extend (leftOp ι ι) κ X)
  have e : (Lift.view ι κ ν).comp (leftOp (ι × ι) κ) = place ι κ ν :=
    StarAlgHom.ext fun _ => Lift.double_test _
  rw [e,Lift.double_test,Lift.row_test,Lift.extend (Synthesis.seed F p).physical,
    Lift.row_test] at h
  exact h


end Gibbs.Flux
