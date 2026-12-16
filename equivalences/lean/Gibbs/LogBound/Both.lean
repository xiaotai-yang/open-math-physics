import Gibbs.LogBound.Tensor

/-! # All logarithmic commutators for a filtered direction by one real integral -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LogBound
open Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


open Double
def sum (X : Op μ) (Z : Op κ) := leftOp μ κ X + rightOp μ κ Zᵀ

theorem on_row (p : X.PosDef) (q : Z.PosDef) (w : 0 < b) (u : A.IsHermitian)
    (h : A * X * A ≤ ((b^2:ℝ):ℂ) • X) (l : ‖A‖ ≤ b) :
    Bounds (leftOp μ κ X) (sum X Z) (leftOp μ κ A) b :=
  LogBound.left (row_positive p κ) (col_positive μ q).posSemidef.nonneg w
    (embed_hermitian _ u) (lifted _ h) ((embed_norm _ _).trans l) (Register.lr μ κ _ _)

variable {C : Op κ}

theorem on_col (p : X.PosDef) (q : Z.PosDef) (w : 0 < b) (u : C.IsHermitian)
    (h : C * Z * C ≤ ((b^2:ℝ):ℂ) • Z) (l : ‖C‖ ≤ b) :
    Bounds (leftOp μ κ X) (sum X Z) (rightOp μ κ Cᵀ) b :=
  LogBound.right (row_positive p κ) (col_positive μ q) w (embed_hermitian _ u.transpose)
    (lifted _ (transposed h)) ((embed_norm _ _).trans ((Parent.transpose_le _).trans l))
    (Register.lr μ κ _ _).symm

end Gibbs.LogBound
