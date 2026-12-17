import Magnets.Tiny.Triplet
import Magnets.Tiny.Applied
import Magnets.Tiny.Moments

/-! # Exact matrix elements of the two-block interaction -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Purity Double


def first : Op Eight := (1/16:ℂ) • transfer coeffV
def second : Op Eight := (1/32:ℂ) • transfer coeffW
def blockP : Op Eight := coreP ⊗ₖ coreP
def cubic : Op Eight := (-45/8:ℂ) • (1 : Op Eight) + (1/4:ℂ) • (coreC ⊗ₖ coreC)

lemma first_herm : first.IsHermitian := (transfer_self _).smul (by simp [IsSelfAdjoint])
lemma second_herm : second.IsHermitian := (transfer_self _).smul (by simp [IsSelfAdjoint])

lemma testV : mat oneV = (16:ℂ) • (first * mat basis) := by
  rw [←verifyV,vecV,mat_sparse,first,Matrix.smul_mul,smul_smul]
  norm_num

lemma testW : mat oneW = (32:ℂ) • (second * mat basis) := by
  rw [←verifyW,vecW,mat_sparse,second,Matrix.smul_mul,smul_smul]
  norm_num

lemma testVV : mat twoV = (256:ℂ) • (first * (first * mat basis)) := by
  rw [←verifyVV,mat_sparse,testV]
  nth_rw 2 [first]
  rw [first]
  simp only [Matrix.smul_mul,Matrix.mul_smul]
  module

lemma testC : mat vecC = (4:ℂ) • ((coreC ⊗ₖ coreC) * mat basis) := by
  rw [vecC,mat_kron,mat_mul,basis,mat_kron,coreC,smul_kronecker,kronecker_smul,
    Matrix.smul_mul,Matrix.smul_mul,mul_kronecker_mul]
  module

lemma factor : blockP = mat basis * ((1/36:ℂ) • (mat (kron metric metric))) *
    (mat basis)ᴴ := by
  rw [blockP,coreP,p6,mat_mul,mat_mul,mat_adj,basis,mat_kron,
    conjTranspose_kronecker,mat_kron,Matrix.mul_smul,Matrix.smul_mul,smul_kronecker,kronecker_smul,
    mul_kronecker_mul,mul_kronecker_mul]
  module

lemma to_projection (A B : Op Eight)
    (h : (mat basis)ᴴ * A * mat basis = (mat basis)ᴴ * B * mat basis) :
    blockP * A * blockP = blockP * B * blockP := by
  have p := congrArg (fun x : Matrix Two Two ℂ =>
    mat basis * ((1/36:ℂ) • (mat (kron metric metric))) * x *
      ((1/36:ℂ) • (mat (kron metric metric))) * (mat basis)ᴴ) h
  simpa only [factor,Matrix.mul_assoc] using p

end Chiral.Tiny
end Magnets
