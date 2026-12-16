import Gibbs.Register.Rotate

/-! # Keep the data register while embedding an auxiliary algebra -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Register
variable {μ κ ι ν γ ω : Type} [Fintype μ] [DecidableEq μ]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [Fintype ν] [DecidableEq ν] [Fintype γ] [DecidableEq γ] [Fintype ω] [DecidableEq ω]

abbrev mount (μ : Type) [Fintype μ] [DecidableEq μ] (f : Op ι →⋆ₐ[ℂ] Op ν) :=
  tensorOp (StarAlgHom.id ℂ (Op μ)) f

lemma mount_test (f : Op ι →⋆ₐ[ℂ] Op ν) (A : Op μ) (B : Op ι) :
    mount μ f (A ⊗ₖ B) = A ⊗ₖ f B := tensor_test _ _ _ _

lemma mount_left (f : Op ι →⋆ₐ[ℂ] Op ν) (A : Op μ) :
    mount μ f (leftOp _ _ A) = leftOp _ _ A := by
  rw [left_test,mount_test,map_one,left_test]

lemma mount_right (f : Op ι →⋆ₐ[ℂ] Op ν) (A : Op ι) :
    mount μ f (rightOp _ _ A) = rightOp _ _ (f A) := by
  rw [right_test,mount_test,right_test]

lemma mount_comp (f : Op ι →⋆ₐ[ℂ] Op ν) (g : Op κ →⋆ₐ[ℂ] Op ι) (X : Op (μ × κ)) :
    mount μ f (mount μ g X) = mount μ (f.comp g) X := by
  rw [← StarAlgHom.comp_apply,mount,mount,mount,tensor_comp]
  rfl

lemma mount_local (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op κ →⋆ₐ[ℂ] Op ν) (X : Op (ι × κ)) :
    tensorOp f g X = mount μ g (tensorOp f (StarAlgHom.id ℂ (Op κ)) X) := by
  rw [← StarAlgHom.comp_apply,mount,tensor_comp]
  rfl

lemma left_right (A : Op μ) (B : Op ν) :
    leftOp μ ν A * rightOp μ ν B = A ⊗ₖ B := by
  rw [left_test,right_test,← mul_kronecker_mul,mul_one,one_mul]

lemma back_tensor (U : Op ν) (A : Op μ) (B : Op ν) :
    back (rightOp μ ν U) (A ⊗ₖ B) = A ⊗ₖ back U B := by
  rw [back,back,right_test,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one]

end Register
end Gibbs
