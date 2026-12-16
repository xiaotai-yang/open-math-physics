import Gibbs.Parent.Gram

/-! # An explicit finite sum for the integrated operator -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable (a : ι → ℝ) (R : ι → Op μ)

def weighted (t : ℝ) := (Rows.density t:ℂ) • bulk a R t

lemma weighted_eq (t : ℝ) :
    weighted a R t = ∑ i, ∑ j,
      ((Rows.density t:ℂ) * phase (a j-a i) t) •
        ((coeff (a i) (a j):ℂ) • ((R i)ᴴ * R j)) := by
  rw [weighted,bulk_eq]
  simp only [Finset.smul_sum,smul_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_assoc,mul_comm (coeff _ _:ℂ)]

lemma weighted_int : Integrable (weighted a R) := by
  rw [show weighted a R = _ from funext (weighted_eq a R)]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (Rows.density_int (a j-a i)).smul_const _

lemma matrix_eq :
    matrix a R = ∑ i, ∑ j, kernelC (a i) (a j) • ((R i)ᴴ * R j) := by
  have p (i j : ι) := (Rows.density_int (a j-a i)).smul_const
    ((coeff (a i) (a j):ℂ) • ((R i)ᴴ * R j))
  change (∫ t, weighted a R t) = _
  simp_rw [weighted_eq]
  erw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => p i j)]
  refine sum_congr rfl fun i _ => ?_
  erw [integral_finset_sum _ (fun j _ => p i j)]
  refine sum_congr rfl fun j _ => ?_
  erw [integral_smul_const,Rows.transform]
  rw [smul_smul,kernelC,Rows.kernel,Complex.ofReal_mul,mul_comm]

local instance : CStarAlgebra (Op μ) where

lemma matrix_psd : (matrix a R).PosSemidef := by
  rw [←Matrix.nonneg_iff_posSemidef,matrix]
  refine integral_nonneg fun t => Matrix.nonneg_iff_posSemidef.mpr (psd_real_smul
    (Rows.density_pos t).le (Matrix.nonneg_iff_posSemidef.mp ?_))
  exact integral_nonneg fun _ => (posSemidef_conjTranspose_mul_self _).nonneg

end Parent
end Gibbs
