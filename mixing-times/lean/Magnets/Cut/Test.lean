import Magnets.Cut.Variation

/-! # Linear tests for the two pieces of a normalized correlation -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
namespace Interpolate
variable {κ : Type} [Fintype κ] {P Q X Y H W A B C : Op κ}
  {x y t u v r Z K : ℝ}

def diffL (Z : ℝ) (A B P Q : Op κ) : Op κ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun X := av Z (X*P*B*Q) - av Z (A*P*B*Q)*av Z (X*B)
    map_add' X Y := by simp only [Matrix.add_mul,av_add];ring
    map_smul' t X := by
      have k : t • X = (t:ℂ) • X := (Complex.coe_smul t X).symm
      change av Z ((t • X)*P*B*Q) - av Z (A*P*B*Q)*av Z ((t • X)*B) =
        t * (av Z (X*P*B*Q) - av Z (A*P*B*Q)*av Z (X*B))
      rw [k];simp only [Matrix.smul_mul,av_smul];ring }

def diffR (Z : ℝ) (A B P Q : Op κ) : Op κ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun Y := av Z (A*P*Y*Q) - av Z (A*P*B*Q)*av Z (A*Y)
    map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul,av_add];ring
    map_smul' t X := by
      have k : t • X = (t:ℂ) • X := (Complex.coe_smul t X).symm
      change av Z (A*P*(t • X)*Q) - av Z (A*P*B*Q)*av Z (A*(t • X)) =
        t * (av Z (A*P*X*Q) - av Z (A*P*B*Q)*av Z (A*X))
      rw [k];simp only [Matrix.mul_smul,Matrix.smul_mul,av_smul];ring }

lemma diffL_value (Z : ℝ) (A B P Q X : Op κ) :
    diffL Z A B P Q X = av Z (X*P*B*Q) - av Z (A*P*B*Q)*av Z (X*B) := rfl
lemma diffR_value (Z : ℝ) (A B P Q Y : Op κ) :
    diffR Z A B P Q Y = av Z (A*P*Y*Q) - av Z (A*P*B*Q)*av Z (A*Y) := rfl

lemma diffL_cyclic (Z : ℝ) (A B C P Q W : Op κ) :
    diffL Z (A*C) B P Q (A*W*C) = response Z C B A P Q W := by
  rw [diffL_value,response]
  have e : av Z (A*W*C*P*B*Q) = av Z (C*P*B*Q*A*W) := by
    simp only [Matrix.mul_assoc]
    rw [av_cycle,Matrix.mul_assoc,av_cycle]
    simp only [Matrix.mul_assoc]
  rw [e]
  simp only [Matrix.mul_assoc]
  rw [av_cycle Z A,av_cycle Z A]
  simp only [Matrix.mul_assoc]
  rw [av_cycle Z W]
  simp only [Matrix.mul_assoc]

end Interpolate
end Magnets.Lee
