import Gibbs.Shift.Row
import Gibbs.Shift.Sum

/-! # Linear maps for reading one output matrix or a single row -/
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

def applyTo (Z : Matrix μ κ ℂ) : Op (μ × κ) →L[ℂ] Matrix μ κ ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => act M Z
    map_add' := by intro M N;unfold act;rw [Matrix.add_mul];rfl
    map_smul' := by intro a M;unfold act;rw [Matrix.smul_mul];rfl }

omit [DecidableEq μ] [DecidableEq κ] in
lemma act_sub (M N : Op (μ × κ)) (Z : Matrix μ κ ℂ) :
    act (M-N) Z = act M Z-act N Z := by
  unfold act
  rw [Matrix.sub_mul]
  rfl

omit [DecidableEq μ] [DecidableEq κ] in
lemma act_add (M N : Op (μ × κ)) (Z : Matrix μ κ ℂ) :
    act (M+N) Z = act M Z+act N Z := map_add (applyTo Z) _ _

omit [DecidableEq μ] [DecidableEq κ] in
lemma act_mul (M N : Op (μ × κ)) (Z : Matrix μ κ ℂ) :
    act (M*N) Z = act M (act N Z) := by
  apply vec_inj
  rw [vec_act,vec_act,vec_act,Matrix.mul_assoc]

lemma act_left (G : Op μ) (Z : Matrix μ κ ℂ) :
    act (leftOp μ κ G) Z = G * Z := by
  apply vec_inj
  rw [vec_act,left_test,vec_action,transpose_one,Matrix.mul_one]

lemma act_right (H : Op κ) (Z : Matrix μ κ ℂ) :
    act (rightOp μ κ Hᵀ) Z = Z * H := by
  apply vec_inj
  rw [vec_act,right_test,vec_action,transpose_transpose,Matrix.one_mul]

end Gibbs.Shift
