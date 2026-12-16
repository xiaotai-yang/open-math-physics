import Gibbs.Flux.Test

/-! # Only the skew part of the drift needs an error bound -/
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

omit [DecidableEq μ] [DecidableEq κ] in
lemma mirror (h : D.IsHermitian) (Y : Matrix μ κ ℂ) (A : Op μ) :
    sample Y Y (D*Aᴴ) = pair (Aᴴ*Y) (D*Y) := by
  rw [test,Matrix.mul_assoc,Skew.symm,Skew.switch,h.eq]

omit [DecidableEq μ] [DecidableEq κ] in
lemma split (h : D.IsHermitian) (Y : Matrix μ κ ℂ) (A W : Op μ) :
    -sample Y Y (W-A*D-D*Aᴴ) =
      sample Y (D*Y) (A+Aᴴ) - sample Y Y W + pair ((Aᴴ-A)*Y) (D*Y) := by
  rw [map_sub,map_sub,mirror h,map_add,test Y _ (A*D),Matrix.mul_assoc,
    test Y _ A,test Y _ Aᴴ,←Skew.switch,
    Matrix.sub_mul,Skew.symm ((Aᴴ*Y)-(A*Y)),Skew.sub,
    Skew.symm (D*Y),Skew.symm (D*Y)]
  ring


end Gibbs.Flux
