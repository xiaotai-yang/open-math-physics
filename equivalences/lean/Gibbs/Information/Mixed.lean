import Gibbs.Information.Difference
import Gibbs.Twins.Match

/-! # Moving the column factor through the divided logarithm -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

lemma product (L : Energy μ) (P : Energy ι) (R : Energy κ)
    (V : Matrix μ ι ℂ) (W : Matrix ι κ ℂ) :
    Levels.read L R (V*W) = Levels.read L P V * Levels.read P R W := by
  rw [Levels.read,Levels.read,Levels.read]
  simp only [Matrix.mul_assoc,←Matrix.mul_assoc P.U P.Uᴴ,Energy.U_mul_star,Matrix.one_mul]

lemma through (p : L.mat.PosDef) (m : Twins.Match P R Y) (Z : Matrix μ κ ℂ) (i : μ) (j : κ) :
    Levels.read L R (K L.mat P.mat (Z*Yᴴ)*Y) i j =
      ((R.E j * Loewner.slope (L.E i) (R.E j) : ℝ):ℂ) * Levels.read L R Z i j := by
  have e : Levels.read L R ((Z*Yᴴ)*Y) i j = Levels.read L R Z i j * (R.E j : ℂ) := by
    rw [Matrix.mul_assoc,←m.col,Twins.last,Energy.toBasis_mat,mul_diagonal]
  rw [Complex.ofReal_mul,mul_comm (R.E j : ℂ),mul_assoc,
    mul_comm (R.E j : ℂ),←e,product L P R,product L P R,Matrix.mul_apply,Matrix.mul_apply,
    Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Levels.coeff p m.pos]
  by_cases n : Levels.read P R Y k j = 0
  · simp [n]
  rw [m.same k j n,mul_assoc]

end Gibbs.Information
