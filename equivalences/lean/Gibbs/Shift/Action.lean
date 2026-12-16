import Gibbs.FilteredList.Uniform

/-! # Vectorizing the two-sided resolvent equation -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shift
open Alignment Double Loewner CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

def act (D : Op (μ × κ)) (Y : Matrix μ κ ℂ) := Matrix.of fun i j =>
  (D * vec Y) (i,j) ()

omit [DecidableEq μ] [DecidableEq κ] in
lemma vec_act (D : Op (μ × κ)) (Y : Matrix μ κ ℂ) : vec (act D Y) = D * vec Y := by
  ext i j : 1
  cases j;rfl

omit [DecidableEq μ] [DecidableEq κ] [Fintype μ] [Fintype κ] in
lemma vec_inj : Function.Injective (vec (μ := μ) (κ := κ)) := by
  intro X Y h
  ext i j : 1
  exact congrArg (fun Z => Z (i,j) ()) h

def sides (S : Op μ) (T : Op κ) (t : ℝ) (X : Matrix μ κ ℂ) :=
  ((1-t:ℝ):ℂ) • X + (t:ℂ) • (S*X + X*T)

lemma summed (S : Op μ) (T : Op κ) (Y : Matrix μ κ ℂ) :
    LogBound.sum S T * vec Y = vec (S*Y+Y*T) := by
  rw [LogBound.sum,left_test,right_test,Matrix.add_mul,vec_action,vec_action,
    transpose_one,transpose_transpose,Matrix.mul_one,Matrix.one_mul]
  rfl

lemma represents (S : Op μ) (T : Op κ) (t : ℝ) (Y : Matrix μ κ ℂ) :
    line (LogBound.sum S T) t * vec Y = vec (sides S T t Y) := by
  rw [line,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,summed]
  rfl

end Gibbs.Shift
