import Gibbs.Geometry.Pauli
import Mathlib.Tactic.Module

/-!
# Infinitesimal rotations and symmetric multiplication

The factor in the bracket makes the three Pauli matrices a cyclic Lie basis.
The same bracket occurs twice in the associator of the Jordan product.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {ι : Type} [Fintype ι] {A B C P Q U V : Op ι} {z w : ℂ}

def joint (A B : Op ι) := (1/2:ℂ) • (A*B+B*A)
def turn (A B : Op ι) := (-Complex.I/2) • (A*B-B*A)

scoped infixl:72 " ◇ₘ " => Magnets.Ward.joint
scoped infixr:73 " ◃ₘ " => Magnets.Ward.turn

lemma swap (A B : Op ι) : A ◇ₘ B = B ◇ₘ A := by unfold joint; rw [add_comm]

lemma turn_opp (A B : Op ι) : A ◃ₘ B = -(B ◃ₘ A) := by
  simp only [turn,← smul_neg,neg_sub]

lemma turn_comm (p : Commute A B) : A ◃ₘ B = 0 := by rw [turn,p.eq,sub_self,smul_zero]

lemma joint_addL (A B C : Op ι) : (B+C) ◇ₘ A = (B ◇ₘ A) + (C ◇ₘ A) := by
  simp only [joint,Matrix.add_mul, Matrix.mul_add]; module
lemma joint_subL (A B C : Op ι) : (B-C) ◇ₘ A = (B ◇ₘ A) - (C ◇ₘ A) := by
  simp only [joint,Matrix.sub_mul, Matrix.mul_sub]; module
lemma joint_smulL (A B : Op ι) (z : ℂ) : (z • B) ◇ₘ A = z • (B ◇ₘ A) := by
  simp only [joint,Matrix.mul_smul,Matrix.smul_mul]; module
lemma joint_zeroL (A : Op ι) : 0 ◇ₘ A = 0 := by
  simp [joint]
lemma joint_sumL {κ : Type*} (I : Finset κ) (f : κ → Op ι) (A : Op ι) :
    (∑ i ∈ I, f i) ◇ₘ A = ∑ i ∈ I, f i ◇ₘ A := by
  simp only [joint, Matrix.sum_mul, Matrix.mul_sum,← sum_add_distrib,Finset.smul_sum]
lemma joint_addR (A B C : Op ι) : A ◇ₘ (B+C) = (A ◇ₘ B) + (A ◇ₘ C) := by
  simp only [joint,Matrix.add_mul, Matrix.mul_add]; module
lemma joint_subR (A B C : Op ι) : A ◇ₘ (B-C) = (A ◇ₘ B) - (A ◇ₘ C) := by
  simp only [joint,Matrix.sub_mul, Matrix.mul_sub]; module
lemma joint_smulR (A B : Op ι) (z : ℂ) : A ◇ₘ (z • B) = z • (A ◇ₘ B) := by
  simp only [joint,Matrix.mul_smul,Matrix.smul_mul]; module
lemma joint_zeroR (A : Op ι) : A ◇ₘ 0 = 0 := by
  simp [joint]
lemma joint_sumR {κ : Type*} (I : Finset κ) (f : κ → Op ι) (A : Op ι) :
    A ◇ₘ (∑ i ∈ I, f i) = ∑ i ∈ I, A ◇ₘ f i := by
  simp only [joint, Matrix.sum_mul, Matrix.mul_sum,← sum_add_distrib,Finset.smul_sum]
lemma turn_addL (A B C : Op ι) : (B+C) ◃ₘ A = (B ◃ₘ A) + (C ◃ₘ A) := by
  simp only [turn,Matrix.add_mul, Matrix.mul_add]; module
lemma turn_subL (A B C : Op ι) : (B-C) ◃ₘ A = (B ◃ₘ A) - (C ◃ₘ A) := by
  simp only [turn,Matrix.sub_mul, Matrix.mul_sub]; module
lemma turn_smulL (A B : Op ι) (z : ℂ) : (z • B) ◃ₘ A = z • (B ◃ₘ A) := by
  simp only [turn,Matrix.mul_smul,Matrix.smul_mul]; module
lemma turn_zeroL (A : Op ι) : 0 ◃ₘ A = 0 := by
  simp [turn]
lemma turn_sumL {κ : Type*} (I : Finset κ) (f : κ → Op ι) (A : Op ι) :
    (∑ i ∈ I, f i) ◃ₘ A = ∑ i ∈ I, f i ◃ₘ A := by
  simp only [turn, Matrix.sum_mul, Matrix.mul_sum,← sum_sub_distrib,Finset.smul_sum]
lemma turn_addR (A B C : Op ι) : A ◃ₘ (B+C) = (A ◃ₘ B) + (A ◃ₘ C) := by
  simp only [turn,Matrix.add_mul, Matrix.mul_add]; module
lemma turn_subR (A B C : Op ι) : A ◃ₘ (B-C) = (A ◃ₘ B) - (A ◃ₘ C) := by
  simp only [turn,Matrix.sub_mul, Matrix.mul_sub]; module
lemma turn_smulR (A B : Op ι) (z : ℂ) : A ◃ₘ (z • B) = z • (A ◃ₘ B) := by
  simp only [turn,Matrix.mul_smul,Matrix.smul_mul]; module
lemma turn_zeroR (A : Op ι) : A ◃ₘ 0 = 0 := by
  simp [turn]
lemma turn_sumR {κ : Type*} (I : Finset κ) (f : κ → Op ι) (A : Op ι) :
    A ◃ₘ (∑ i ∈ I, f i) = ∑ i ∈ I, A ◃ₘ f i := by
  simp only [turn, Matrix.sum_mul, Matrix.mul_sum,← sum_sub_distrib,Finset.smul_sum]

lemma joint_star (A B : Op ι) : (A ◇ₘ B)ᴴ = Aᴴ ◇ₘ Bᴴ := by
  simp only [joint,conjTranspose_smul,conjTranspose_add,conjTranspose_mul,
    Complex.star_def,map_div₀,map_one,map_ofNat,add_comm]
lemma turn_star (A B : Op ι) : (A ◃ₘ B)ᴴ = Aᴴ ◃ₘ Bᴴ := by
  simp only [turn,conjTranspose_smul,conjTranspose_sub,conjTranspose_mul,
    Complex.star_def,map_div₀,map_neg,map_ofNat,Complex.conj_I,neg_neg]
  module

variable [DecidableEq ι]
lemma norm_joint (A B : Op ι) : ‖A ◇ₘ B‖ ≤ ‖A‖*‖B‖ := by
  rw [joint,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  linarith only [norm_add_le (A*B) (B*A),norm_mul_le A B,norm_mul_le B A]
lemma norm_turn (A B : Op ι) : ‖A ◃ₘ B‖ ≤ ‖A‖*‖B‖ := by
  rw [turn,norm_smul,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]
  linarith only [norm_sub_le (A*B) (B*A),norm_mul_le A B,norm_mul_le B A]

omit [DecidableEq ι] in
lemma turn_joint (A B C : Op ι) :
    A ◃ₘ (B ◇ₘ C) = (A ◃ₘ B) ◇ₘ C + B ◇ₘ (A ◃ₘ C) := by
  simp only [joint,turn,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,
    Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  module

omit [DecidableEq ι] in
lemma jacobi (A B C : Op ι) :
    A ◃ₘ B ◃ₘ C = (A ◃ₘ B) ◃ₘ C + B ◃ₘ A ◃ₘ C := by
  simp only [turn,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  module

omit [DecidableEq ι] in
lemma associate (A B C : Op ι) :
    A ◇ₘ (B ◇ₘ C) = (A ◇ₘ B) ◇ₘ C + B ◃ₘ A ◃ₘ C := by
  simp only [joint,turn,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,
    Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring

end Magnets.Ward
