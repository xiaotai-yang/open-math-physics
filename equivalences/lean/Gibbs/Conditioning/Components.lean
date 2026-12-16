import Gibbs.Hamiltonian.Evolution

/-!
# Frequency components in a finite system

No common eigenbasis for the two Hamiltonians is used. A component for Y is
decomposed a second time in the eigenbasis of X.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Energy
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Energy ι)

def freq (k : ι × ι) := D.E k.1 - D.E k.2

def piece (k : ι × ι) (A : Op ι) :=
  D.fromBasis (Matrix.single k.1 k.2 (D.toBasis A k.1 k.2))

lemma piece_coord (k : ι × ι) (A : Op ι) (i j : ι) :
    D.toBasis (D.piece k A) i j = if k = (i,j) then D.toBasis A i j else 0 := by
  rw [piece, to_from, Matrix.single_apply]
  simp only [Prod.ext_iff]
  split_ifs with h
  · rw [h.1,h.2]
  · rfl

lemma pieces (A : Op ι) : ∑ k, D.piece k A = A := by
  apply D.toBasis_injective
  ext i j : 1
  rw [toBasis_sum, Matrix.sum_apply]
  simp only [piece_coord, Fintype.sum_ite_eq']

lemma rotate_piece (k : ι × ι) (A : Op ι) (t : ℝ) :
    D.rotate t (D.piece k A) = phase (D.freq k) t • D.piece k A := by
  apply D.toBasis_injective
  ext i j : 1
  rw [rotate_coord,toBasis_smul,Matrix.smul_apply,piece_coord]
  split
  · subst k; rfl
  · simp

lemma bracket_piece (k : ι × ι) (A : Op ι) :
    D.mat * D.piece k A - D.piece k A * D.mat = (D.freq k:ℂ) • D.piece k A := by
  apply D.toBasis_injective
  ext i j : 1
  rw [toBasis_sub,toBasis_mul,toBasis_mul,toBasis_mat,sub_apply,diagonal_mul,mul_diagonal,
    toBasis_smul,Matrix.smul_apply,piece_coord]
  split
  · subst k
    simp only [freq, Complex.ofReal_sub, smul_eq_mul]
    ring
  · simp

def power (s : ℝ) := D.fromBasis (diagonal fun i => (exp (s * D.E i) : ℂ))

lemma power_mul (s t : ℝ) : D.power s * D.power t = D.power (s+t) := by
  apply D.toBasis_injective
  simp only [toBasis_mul,power,to_from,diagonal_mul_diagonal,add_mul,exp_add,Complex.ofReal_mul]

@[simp] lemma power_zero : D.power 0 = 1 := by
  apply D.toBasis_injective
  simp [power,diagonal_one]

@[simp] lemma power_star (s : ℝ) : (D.power s)ᴴ = D.power s := by
  apply D.toBasis_injective
  simp only [toBasis_star,power,to_from,diagonal_conjTranspose]
  congr 1
  funext i
  exact Complex.conj_ofReal _

lemma power_piece (k : ι × ι) (A : Op ι) (s : ℝ) :
    D.power s * D.piece k A * D.power (-s) =
      (exp (s * D.freq k) : ℂ) • D.piece k A := by
  apply D.toBasis_injective
  ext i j : 1
  rw [toBasis_mul,toBasis_mul,power,power,to_from,to_from,mul_diagonal,diagonal_mul,
    toBasis_smul,Matrix.smul_apply,piece_coord]
  split
  · subst k
    rw [freq,mul_sub,sub_eq_add_neg,exp_add,← neg_mul,Complex.ofReal_mul,smul_eq_mul]
    ring
  · simp

end Gibbs.Energy
