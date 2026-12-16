import Gibbs.CKG.Balance

/-!
# Passing from the energy basis to physical observables
-/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Energy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Energy ι)

def toBasis (A : Op ι) := D.Uᴴ * A * D.U
def fromBasis (A : Op ι) := D.U * A * D.Uᴴ

@[simp] lemma from_to (A : Op ι) : D.fromBasis (D.toBasis A) = A := by
  unfold toBasis fromBasis
  simp only [← Matrix.mul_assoc, U_mul_star, one_mul]
  rw [Matrix.mul_assoc, U_mul_star, mul_one]

@[simp] lemma to_from (A : Op ι) : D.toBasis (D.fromBasis A) = A := by
  unfold toBasis fromBasis
  simp only [← Matrix.mul_assoc, star_mul_U, one_mul]
  rw [Matrix.mul_assoc, star_mul_U, mul_one]

lemma toBasis_injective : Function.Injective D.toBasis :=
  Function.LeftInverse.injective D.from_to

@[simp] lemma toBasis_zero : D.toBasis 0 = 0 := by simp [toBasis]
@[simp] lemma fromBasis_zero : D.fromBasis 0 = 0 := by simp [fromBasis]
@[simp] lemma toBasis_one : D.toBasis 1 = 1 := by simp [toBasis]

@[simp] lemma toBasis_add (A B : Op ι) : D.toBasis (A+B) = D.toBasis A + D.toBasis B := by
  simp only [toBasis, Matrix.add_mul, Matrix.mul_add]

@[simp] lemma toBasis_sub (A B : Op ι) : D.toBasis (A-B) = D.toBasis A - D.toBasis B := by
  simp only [toBasis, Matrix.sub_mul, Matrix.mul_sub]

@[simp] lemma toBasis_smul (z : ℂ) (A : Op ι) : D.toBasis (z • A) = z • D.toBasis A := by
  rw [toBasis, toBasis, Matrix.mul_smul, Matrix.smul_mul]

@[simp] lemma toBasis_mul (A B : Op ι) : D.toBasis (A*B) = D.toBasis A * D.toBasis B := by
  unfold toBasis
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ D.U D.Uᴴ, U_mul_star, mul_one]

@[simp] lemma toBasis_star (A : Op ι) : D.toBasis Aᴴ = (D.toBasis A)ᴴ := by
  simp [toBasis, Matrix.mul_assoc]

lemma toBasis_hermitian {A : Op ι} (h : A.IsHermitian) : (D.toBasis A).IsHermitian := by
  rw [IsHermitian, ← toBasis_star, h.eq]

@[simp] lemma trace_toBasis (A : Op ι) : trace (D.toBasis A) = trace A := by
  rw [toBasis, trace_mul_cycle, U_mul_star, one_mul]

lemma toBasis_sum {κ : Type*} [Fintype κ] (A : κ → Op ι) :
    D.toBasis (∑ k, A k) = ∑ k, D.toBasis (A k) := by
  simp only [toBasis, Matrix.mul_sum, Matrix.sum_mul]

def root : Op ι := D.fromBasis (CKG.W D.E)

lemma kms_basis (A B : Op ι) :
    kms D.root A B = kms (CKG.W D.E) (D.toBasis A) (D.toBasis B) := by
  unfold kms
  rw [← D.trace_toBasis]
  simp only [toBasis_mul, toBasis_star, root, to_from]

variable [Nonempty ι]

lemma root_square : D.root * D.root = (D.Z : ℂ) • D.gibbs.mat := by
  apply D.toBasis_injective
  rw [toBasis_mul, root, to_from, boltzmann, exp_diagonalization]
  change CKG.W D.E * CKG.W D.E = D.toBasis (D.fromBasis _)
  rw [to_from, CKG.W, diagonal_mul_diagonal]
  congr 1
  funext i
  exact CKG.w_square _ _

lemma kms_one (A : Op ι) : kms D.root 1 A = (D.Z : ℂ) * D.gibbs.mean A := by
  rw [kms, conjTranspose_one, one_mul, trace_mul_cycle, root_square, Matrix.smul_mul,
    trace_smul, smul_eq_mul, State.mean]

end Gibbs.Energy
