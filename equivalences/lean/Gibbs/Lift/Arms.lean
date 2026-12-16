import Gibbs.Lift.Testing

/-! # Left and right actions on the physical amplitude -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Lift
open Alignment CkgGap Double Production Binning
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {L : Generator μ} {A B C P X Y G : Op μ} {V : ι → Op μ}
  {M N Z : Op (μ × μ)}

def row (P : Op μ) := leftOp μ μ P
def col (D : Energy μ) (P : Op μ) := rightOp μ μ (D.slide (1/2) P)ᵀ

def bracket (V X : Op μ) := V*X - X*V

lemma star (P : Op μ) : (row P)ᴴ = row Pᴴ := (embed_star _ _).symm

lemma row_mul (P X : Op μ) : row (P*X) = row P * row X := map_mul _ _ _

lemma commute (D : Energy μ) (P X : Op μ) :
    Commute (row X) (col D P) := by
  unfold Commute SemiconjBy row col
  rw [left_test,right_test,←mul_kronecker_mul,←mul_kronecker_mul]
  simp

lemma split (D : Energy μ) (P : Op μ) :
    residualMap D P = row P - col D P := rfl

variable [Nonempty μ]

lemma left (D : Energy μ) (A X : Op μ) : row A * ket D X = ket D (A*X) := by
  rw [row,ket,ket,left_test,vec_action,transpose_one,Matrix.mul_one,Matrix.mul_assoc]

lemma right (D : Energy μ) (A X : Op μ) : col D A * ket D X = ket D (X*A) := by
  rw [col,ket,ket,right_test,vec_action,Matrix.one_mul,transpose_transpose,
    Matrix.mul_assoc,←Binning.row_root D A,Matrix.mul_assoc]

lemma jump (D : Energy μ) (A X : Op μ) :
    residualMap D A * ket D X = ket D (bracket A X) := by
  rw [split,Matrix.sub_mul,left,right,bracket,Lift.sub]

end Gibbs.Lift
