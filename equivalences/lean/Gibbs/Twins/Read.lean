import Gibbs.Twins.Frame

/-! # Read a multiplier on the two spectra -/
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

lemma vec_read (L : Energy μ) (R : Energy κ) (Z : Matrix μ κ ℂ) :
    vec (Levels.read L R Z) = (joint L R).Uᴴ * vec Z := by
  simp only [joint,conjTranspose_conjTranspose,vec_action,transpose_transpose,Levels.read]

lemma logarithm (p : L.mat.PosDef) (q : R.mat.PosSemidef)
    (Z : Matrix μ κ ℂ) (i : μ) (j : κ) :
    Levels.read L R (act (lg (LogBound.sum L.mat R.mat)) Z) i j =
      (log (L.E i+R.E j):ℂ) * Levels.read L R Z i j := by
  let J := joint L R
  have u : J.mat.PosDef := by rw [show J.mat = _ from spectrum L R];exact sum_pd p q
  have e : vec (Levels.read L R (act (lg (LogBound.sum L.mat R.mat)) Z)) =
      J.toBasis (lg J.mat) * vec (Levels.read L R Z) := by
    rw [vec_read,vec_act,vec_read,←spectrum,Energy.toBasis,Matrix.mul_assoc,
      ←Matrix.mul_assoc J.U,Energy.U_mul_star,Matrix.one_mul,Matrix.mul_assoc]
  rw [Levels.logarithm u] at e
  have k := congrArg (fun M => M (i,j) ()) e
  dsimp only at k
  rw [diagonal_mul] at k
  exact k

lemma coordinate (L : Energy μ) (R : Energy κ) (A : Op μ) (Y : Matrix μ κ ℂ) :
    Levels.read L R (A*Y) = L.toBasis A * Levels.read L R Y := by
  simpa only [Matrix.mul_one,Energy.toBasis_one] using Levels.sides L R A Y 1

lemma last (L : Energy μ) (R : Energy κ) (Y : Matrix μ κ ℂ) (B : Op κ) :
    Levels.read L R (Y*B) = Levels.read L R Y * R.toBasis B := by
  simpa only [Matrix.one_mul,Energy.toBasis_one] using Levels.sides L R 1 Y B

lemma norm (L : Energy μ) (R : Energy κ) (Y : Matrix μ κ ℂ) :
    matHsNorm (Levels.read L R Y) = matHsNorm Y := by
  rw [Levels.read,matHsNorm_mul_unitary_right R.unit,
    matHsNorm_mul_unitary_left (show L.Uᴴ ∈ unitary _ from Unitary.star_mem L.unit)]

end Gibbs.Twins
