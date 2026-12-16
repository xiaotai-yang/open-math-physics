import Gibbs.Trial.Value

/-! # Writing the variational expression in mixed eigenbases -/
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

lemma row (L : Energy μ) (R : Energy κ) (W : Matrix μ κ ℂ) :
    pair L.mat (W*Wᴴ) = ∑ j, ∑ i, L.E i * ‖Levels.read L R W i j‖^2 := by
  rw [left,←read_pair L R]
  apply Information.weighted
  intro i j
  rw [Twins.coordinate,Energy.toBasis_mat,diagonal_mul]

lemma column (L : Energy μ) (R : Energy κ) (W : Matrix μ κ ℂ) :
    pair R.mat (Wᴴ*W) = ∑ j, ∑ i, R.E j * ‖Levels.read L R W i j‖^2 := by
  rw [right,←read_pair L R]
  apply Information.weighted
  intro i j
  rw [Twins.last,Energy.toBasis_mat,mul_diagonal,mul_comm]

def term (a : ℝ) (z w : ℂ) := 2*(star z*w).re - a * ‖w‖^2

lemma mixed (L : Energy μ) (R : Energy κ) (Z W : Matrix μ κ ℂ) (t : ℝ) :
    value L.mat R.mat Z t W =
      ∑ j, ∑ i, term (affine (L.E i) (R.E j) t) (Levels.read L R Z i j)
        (Levels.read L R W i j) := by
  rw [value,row L R,column L R,←read_pair L R Z W,entries]
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  unfold term affine
  ring

end Gibbs.Trial
