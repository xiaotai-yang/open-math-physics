import Gibbs.Shift.Action

/-! # Solving the Sylvester equation on a positive row and semidefinite column -/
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

def solve (S : Op μ) (T : Op κ) (t : ℝ) (Z : Matrix μ κ ℂ) :=
  act (Loewner.resolvent (LogBound.sum S T) t) Z

lemma sum_pd (p : S.PosDef) (q : T.PosSemidef) : (LogBound.sum S T).PosDef := by
  unfold LogBound.sum
  apply (LogBound.row_positive p κ).add_posSemidef
  rw [right_test]
  exact PosSemidef.one.kronecker q.transpose

lemma solves (h : (LogBound.sum S T).PosDef) (a : t ∈ Set.Icc (0:ℝ) 1)
    (Z : Matrix μ κ ℂ) : sides S T t (solve S T t Z) = Z := by
  apply vec_inj
  rw [←represents,solve,vec_act,←Matrix.mul_assoc,Loewner.right h a,Matrix.one_mul]

lemma solve_sub (S : Op μ) (T : Op κ) (t : ℝ) (Z W : Matrix μ κ ℂ) :
    solve S T t (Z-W) = solve S T t Z-solve S T t W := by
  apply vec_inj
  have u (Z W : Matrix μ κ ℂ) : vec (Z-W) = vec Z - vec W := rfl
  rw [u,solve,solve,solve,vec_act,vec_act,vec_act,u,Matrix.mul_sub]

omit [DecidableEq μ] [DecidableEq κ] in
lemma adj (p : S.IsHermitian) (q : T.IsHermitian) (t : ℝ) (Y : Matrix μ κ ℂ) :
    (sides S T t Y)ᴴ = sides T S t Yᴴ := by
  simp only [sides,conjTranspose_add,conjTranspose_smul,conjTranspose_mul,p.eq,q.eq,
    Complex.star_def,Complex.conj_ofReal,add_comm (Yᴴ*S)]

end Gibbs.Shift
