import Gibbs.Twins.Coefficients

/-! # The two residuals in a common spectral frame -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Twins
open CkgGap Ordered Alignment Double Loewner Shift
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

def error (A : Op μ) (B : Op κ) (v : ℝ) (Y : Matrix μ κ ℂ) :=
  A*Y-Y*(stretch v • B)

def extra (A : Op μ) (B : Op κ) (v : ℝ) (Y : Matrix μ κ ℂ) :=
  A*(lg (Y*Yᴴ)*Y) - lg (Y*Yᴴ)*(Y*(stretch v • B)) - (v:ℂ) • (A*Y) -
    act (lg (LogBound.sum (Y*Yᴴ) (Yᴴ*Y))) (error A B v Y)

lemma observe_error (L : Energy μ) (R : Energy κ) (A : Op μ) (B : Op κ)
    (v : ℝ) (Y : Matrix μ κ ℂ) (i : μ) (j : κ) :
    Levels.read L R (error A B v Y) i j =
      Levels.read L R (A*Y) i j - stretch v * Levels.read L R (Y*B) i j := by
  change observe L R _ i j = _
  rw [error,Matrix.mul_smul,map_sub,map_smul,Matrix.sub_apply,Matrix.smul_apply]
  rfl

lemma Match.back (k : Match L R Y) (A : Op μ) (B : Op κ) (v : ℝ) (i : μ) (j : κ) :
    reverse L R Y (error B A v Yᴴ) i j =
      (√(L.E i):ℂ)⁻¹ * (Levels.read L R (Y*B) i j*(R.E j:ℂ) -
      stretch v*((L.E i:ℂ)*Levels.read L R (A*Y) i j)) * (√(R.E j):ℂ)⁻¹ := by
  have e : Y*error B A v Yᴴ*Y = (Y*B)*R.mat - stretch v • (L.mat * (A*Y)) := by
    simp only [error,k.row,k.col,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.mul_assoc]
  rw [through,e]
  have c (Z W : Matrix μ κ ℂ) :
      Levels.read L R (Z - stretch v • W) =
        Levels.read L R Z - stretch v • Levels.read L R W := by
    simp only [Levels.read,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [c,last,coordinate,Energy.toBasis_mat,Energy.toBasis_mat,Matrix.sub_apply,Matrix.smul_apply,
    diagonal_mul,mul_diagonal,smul_eq_mul]

end Gibbs.Twins
