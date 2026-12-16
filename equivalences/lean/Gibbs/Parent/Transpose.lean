import Gibbs.Rows.Equilibrium
import Gibbs.Refinement.Preparation

/-! # Norm and covariance of right multiplication on the double -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}

local instance : CStarAlgebra (Op μ) where

lemma transpose_psd (A : Op μ) (h : A.PosSemidef) : ‖Aᵀ‖ ≤ ‖A‖ := by
  have g := (CStarAlgebra.norm_le_iff_le_algebraMap A (norm_nonneg A)
    h.nonneg).mp le_rfl
  rw [←sub_nonneg,Matrix.nonneg_iff_posSemidef] at g
  have p := g.transpose
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg A)
    h.transpose.nonneg,←sub_nonneg,Matrix.nonneg_iff_posSemidef]
  rw [transpose_sub,Algebra.algebraMap_eq_smul_one] at p
  erw [Matrix.transpose_smul ‖A‖ (1 : Op μ),transpose_one] at p
  rw [Algebra.algebraMap_eq_smul_one]
  exact p

lemma transpose_le (A : Op μ) : ‖Aᵀ‖ ≤ ‖A‖ := by
  have k := transpose_psd (Aᴴ*A) (posSemidef_conjTranspose_mul_self A)
  rw [transpose_mul,conjTranspose_transpose,←transpose_conjTranspose,
    l2_opNorm_conjTranspose_mul_self] at k
  have h := l2_opNorm_conjTranspose_mul_self Aᵀᴴ
  rw [conjTranspose_conjTranspose,l2_opNorm_conjTranspose] at h
  rw [h] at k
  nlinarith [norm_nonneg A]

def difference (A B : Op μ) := leftOp μ μ A - rightOp μ μ Bᵀ

lemma difference_norm (A B : Op μ) : ‖difference A B‖ ≤ ‖A‖ + ‖B‖ :=
  (norm_sub_le _ _).trans (add_le_add (embed_norm _ _)
    ((embed_norm _ _).trans (transpose_le B)))

lemma difference_sub (A B P Y : Op μ) :
    difference A B - difference P Y = difference (A-P) (B-Y) := by
  simp only [difference,transpose_sub,map_sub]
  abel

end Parent
end Gibbs
