import Gibbs.ChangeLevel.Loss
import Gibbs.Skew.Uniform

/-! # A scalar test for the full gain and its Gram matrix -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Flux
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

def sample (Y Z : Matrix μ κ ℂ) : Op μ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => pair Y (A*Z)
    map_add' := by
      intro A B
      rw [Matrix.add_mul,pair,pair,pair,Matrix.mul_add,trace_add,Complex.add_re]
    map_smul' := by
      intro u A
      rw [RingHom.id_apply,Matrix.smul_mul,pair,pair,Matrix.mul_smul,trace_smul]
      exact map_smul Complex.reCLM u (trace (Yᴴ*(A*Z))) }

omit [DecidableEq μ] [DecidableEq κ] in
lemma test (Y Z : Matrix μ κ ℂ) (A : Op μ) : sample Y Z A = pair Y (A*Z) := rfl

omit [DecidableEq μ] [DecidableEq κ] in
lemma test_gram (Y Z : Matrix μ κ ℂ) (A : Op μ) :
    sample Y Z (Aᴴ*A) = pair (A*Y) (A*Z) := by
  rw [test,Matrix.mul_assoc,Skew.switch]

omit [DecidableEq μ] [DecidableEq κ] in
lemma test_gain (Y : Matrix μ κ ℂ) (A D : Op μ) :
    sample Y Y (Aᴴ*D*A) = pair (A*Y) (D*(A*Y)) := by
  rw [test,Matrix.mul_assoc,Matrix.mul_assoc,Skew.switch]


end Gibbs.Flux
