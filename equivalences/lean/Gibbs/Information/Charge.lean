import Gibbs.Information.Pair

/-! # Exact coefficient of the quadratic form on a perturbed amplitude -/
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

lemma charge (p : L.mat.PosDef) (m : Twins.Match P R Y) (Z : Matrix μ κ ℂ) :
    metric L.mat (Y*Yᴴ) (Z*Yᴴ) =
    ∑ j, ∑ i, R.E j * Loewner.slope (L.E i) (R.E j) * ‖Levels.read L R Z i j‖^2 := by
  have e : metric L.mat P.mat (Z*Yᴴ) = pair Z (K L.mat P.mat (Z*Yᴴ) * Y) := by
    rw [metric,pair,pair,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
  rw [←m.row,e,←read_pair L R]
  exact weighted (through p m Z)

def gapLog (D : Op μ) (T : Op κ) :=
  lg (LogBound.sum D T) - leftOp μ κ (lg D)

lemma gapLog_formula (p : L.mat.PosDef) (q : R.mat.PosSemidef) (Z : Matrix μ κ ℂ) :
    pair Z (act (gapLog L.mat R.mat) Z) =
    ∑ j, ∑ i, (log (L.E i + R.E j)-log (L.E i)) * ‖Levels.read L R Z i j‖^2 := by
  rw [←read_pair L R]
  apply weighted
  intro i j
  rw [gapLog,act_sub,act_left,Twins.read_sub,Matrix.sub_apply,Twins.logarithm p q,
    Twins.coordinate,Levels.logarithm p,diagonal_mul,Complex.ofReal_sub,sub_mul]

lemma mass (L : Energy μ) (R : Energy κ) (Z : Matrix μ κ ℂ) :
    matHsNorm Z ^ 2 = ∑ j, ∑ i, 1 * ‖Levels.read L R Z i j‖^2 := by
  rw [←diag_pair,←read_pair L R]
  apply weighted
  simp

end Gibbs.Information
