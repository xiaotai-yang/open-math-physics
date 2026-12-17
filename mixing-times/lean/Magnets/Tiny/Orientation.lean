import Magnets.Tiny.Doublet

/-! # A normalized orientation on the singlet doublet -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Purity Double


def amp : ℝ := √3
def orient := ((amp:ℂ)⁻¹) • coreC

lemma amp_sq : (amp:ℂ) * amp = 3 := by
  rw [←Complex.ofReal_mul,amp,Real.mul_self_sqrt (by norm_num)];norm_num

lemma amp_ne : (amp:ℂ) ≠ 0 := by unfold amp;positivity

lemma o_skew : orientᴴ = -orient := by
  rw [orient,conjTranspose_smul,c_skew,smul_neg]
  simp

lemma o_sq : orient * orient = -coreP := by
  rw [orient,Matrix.smul_mul,Matrix.mul_smul,c_sq,smul_smul,←mul_inv,amp_sq,smul_smul]
  norm_num

lemma o_vac : orient * coreP = orient := by
  rw [orient,Matrix.smul_mul,c_vac]

lemma vac_o : coreP * orient = orient := by
  rw [orient,Matrix.mul_smul,vac_c]

lemma zo : coreZ * orient = -(orient * coreZ) := by
  rw [orient,Matrix.mul_smul,Matrix.smul_mul,z_anti,smul_neg]

lemma o_plain : Lee.Plain orient := by
  simpa only [Complex.ofReal_inv] using c_plain.scale amp⁻¹

lemma c_orient : coreC = (amp:ℂ) • orient := by
  rw [orient,smul_inv_smul₀ amp_ne]

lemma j_skew : (mat j)ᴴ = -mat j := by
  rw [mat_j,conjTranspose_smul,(pauli_hermitian _).eq]
  simp

lemma j_sq : mat j * mat j = -1 := by
  rw [mat_j,Matrix.smul_mul,Matrix.mul_smul,pauli_square,smul_smul,Complex.I_mul_I,
    neg_one_smul]

lemma zj : mat z * mat j = -(mat j * mat z) := by
  rw [←mat_mul,←mat_mul]
  have h : mul z j = times (-1) (mul j z) := eq_of_check (by decide +kernel)
  rw [h,mat_times];norm_num

lemma kron_neg_left (A : Matrix α β ℂ) (B : Matrix ι κ ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext i k : 1;simp
lemma kron_neg_right (A : Matrix α β ℂ) (B : Matrix ι κ ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext i k : 1;simp

lemma _root_.Magnets.Lee.Plain.kron {α β : Type}
    {A : Op α} {B : Op β} (h : Lee.Plain A) (g : Lee.Plain B) :
    Lee.Plain (A ⊗ₖ B) := by
  intro i k
  simp only [kroneckerMap_apply,map_mul,h _ _,g _ _]

end Chiral.Tiny
end Magnets
