import Gibbs.KernelFlow.Bounds

/-! # Separate the common contraction and the two local errors -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.KernelFlow
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}

theorem errors (p : D.PosDef) (q : (Y*Yᴴ).PosDef) (l : Z*Zᴴ ≤ D)
    (F G H X B V : Op μ) :
    diff D (Y*Yᴴ) (Z*Yᴴ) (F+X) G (H+(B+V)) ≤
      diff D (Y*Yᴴ) (Z*Yᴴ) F G H + Information.metric D (Y*Yᴴ) (Z*Yᴴ) +
        Information.metric D (Y*Yᴴ) B + 2*trNorm V + trNorm X := by
  rw [unfold_diff p q,derivative_D p q,Skew.add]
  have m := polar p q (Z*Yᴴ) B
  have t := le_trans (le_abs_self _) (pair_tr (op_norm (cross_square p q l)) V)
  have w := le_trans (neg_le_abs _) (effect (gradient_nn p q (Z*Yᴴ))
    (gradient_le p q l) X)
  linarith only [m,t,w]

end Gibbs.KernelFlow
