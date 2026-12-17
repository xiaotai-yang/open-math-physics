import Magnets.Tiny.Orientation

/-! # Comparing the physical and auxiliary orientations

On the part where the two real complex structures disagree, reflection
in both factors flips their signs. The excited levels are left alone.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Purity Double


abbrev Five := Four × Bool

lemma twice_neg (A : Op Five) : - -A = A := neg_neg A

def vacuum : Op Five := coreP ⊗ₖ (1:Op Bool)
def both : Op Five := orient ⊗ₖ mat j
def flip : Op Five := coreZ ⊗ₖ mat z
def disagree : Op Five := (1/2:ℂ) • (vacuum + both)
def input : Op Five := orient ⊗ₖ (1:Op Bool)
def output : Op Five := coreP ⊗ₖ mat j

lemma vac_sq : vacuum * vacuum = vacuum := by
  rw [vacuum,←mul_kronecker_mul,projP.sq,Matrix.one_mul]

lemma vac_both : vacuum * both = both := by
  rw [vacuum,both,←mul_kronecker_mul,vac_o,Matrix.one_mul]

lemma both_vac : both * vacuum = both := by
  rw [vacuum,both,←mul_kronecker_mul,o_vac,Matrix.mul_one]

lemma both_sq : both * both = vacuum := by
  rw [both,←mul_kronecker_mul,o_sq,j_sq,kron_neg_left,kron_neg_right,twice_neg];rfl

lemma flip_sq : flip * flip = vacuum := by
  rw [flip,←mul_kronecker_mul,z_sq,mat_z,pauli_square];rfl

lemma flip_self : flipᴴ = flip := by
  rw [flip,conjTranspose_kronecker,z_self,mat_z,(pauli_hermitian _).eq]

lemma flip_comm : flip * disagree = disagree * flip := by
  rw [disagree,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_add,Matrix.add_mul,flip,both,
    vacuum,←mul_kronecker_mul,←mul_kronecker_mul,←mul_kronecker_mul,←mul_kronecker_mul,
    zo,zj,kron_neg_left,kron_neg_right,twice_neg,z_vac,vac_z,Matrix.one_mul,Matrix.mul_one]

lemma select_proj : Projection disagree := by
  constructor
  · rw [IsHermitian,disagree,conjTranspose_smul,conjTranspose_add,both,vacuum,
      conjTranspose_kronecker,conjTranspose_kronecker,projP.herm.eq,conjTranspose_one,o_skew,
      j_skew,kron_neg_left,kron_neg_right,twice_neg]
    simp
  rw [disagree,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    vac_sq,both_sq,vac_both,both_vac]
  module

lemma select_vac : vacuum * disagree = disagree := by
  rw [disagree,Matrix.mul_smul,Matrix.mul_add,vac_sq,vac_both]

lemma selects : disagree * input = (1/2:ℂ) • (input - output) := by
  rw [disagree,Matrix.smul_mul,Matrix.add_mul,vacuum,both,input,
    ←mul_kronecker_mul,←mul_kronecker_mul,vac_o,Matrix.one_mul,Matrix.mul_one,
    o_sq,kron_neg_left,output,sub_eq_add_neg]

lemma selected : output * disagree = (1/2:ℂ) • (output - input) := by
  rw [disagree,Matrix.mul_smul,Matrix.mul_add,vacuum,both,output,
    ←mul_kronecker_mul,←mul_kronecker_mul,projP.sq,Matrix.mul_one,vac_o,
    j_sq,kron_neg_right,input,sub_eq_add_neg]

lemma flipping : output * flip = -(flip * output) := by
  rw [output,flip,←mul_kronecker_mul,←mul_kronecker_mul,zj,kron_neg_right,
    twice_neg,vac_z,z_vac]

end Chiral.Tiny
end Magnets
