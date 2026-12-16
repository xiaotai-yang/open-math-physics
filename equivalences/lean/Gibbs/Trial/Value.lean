import Gibbs.Information.Tangent

/-! # One variational expression for the information metric and the divergence -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Trial
open Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

def value (D : Op μ) (T : Op κ) (Z : Matrix μ κ ℂ) (t : ℝ) (W : Matrix μ κ ℂ) : ℝ :=
  2*pair Z W - (1-t)*pair D (W*Wᴴ) - t*pair T (Wᴴ*W)

omit [DecidableEq μ] [DecidableEq κ] in
lemma left (D : Op μ) (W : Matrix μ κ ℂ) :
    pair D (W*Wᴴ) = pair W (D*W) := by
  rw [Skew.symm,pair,pair,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

omit [DecidableEq μ] [DecidableEq κ] in
lemma right (T : Op κ) (W : Matrix μ κ ℂ) :
    pair T (Wᴴ*W) = pair W (W*T) := by
  rw [Skew.symm,pair,pair,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc]

omit [DecidableEq μ] [DecidableEq κ] in
lemma entries (Z W : Matrix μ κ ℂ) :
    pair Z W = ∑ j, ∑ i, (star (Z i j) * W i j).re := by
  simp only [pair,trace,diag_apply,Matrix.mul_apply,Complex.re_sum,conjTranspose_apply]

end Gibbs.Trial
