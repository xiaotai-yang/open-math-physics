import Gibbs.GramLine.Phase

/-! # The continuation pairs vectors shifted by opposite real frequencies -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.GramLine
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}
variable (f : ι → ℝ) (Y : ι → Op μ)


def kernelAt (z : ℂ) (u : ℝ) := ∑ i, ∑ j, ((integrand (f i) (f j) u:ℂ) *
  wave (f j-f i) z) * pairing (Y i) (Y j)

def gram (z : ℂ) := ∑ i, ∑ j, ((coeff (f i) (f j):ℂ) *
  wave (f j-f i) z) * pairing (Y i) (Y j)

lemma pair_sum (v w : ι → ℂ) :
    pairing (∑ i, v i • Y i) (∑ i, w i • Y i) =
      ∑ i, ∑ j, (star (v i) * w j) * pairing (Y i) (Y j) := by
  rw [pairing,conjTranspose_sum,Finset.sum_mul,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,trace_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,mul_assoc,pairing]

lemma identity (z : ℂ) (u : ℝ) :
    kernelAt f Y z u = (toll z.im u:ℂ) *
      pairing (vector f Y z.re (u+2*z.im)) (vector f Y z.re (u-2*z.im)) := by
  simp only [kernelAt,vector,product,pair_sum,Finset.mul_sum,mul_assoc]

lemma arithmetic (A B : Op μ) :
    ‖pairing A B‖ ≤ (matHsNorm A^2 + matHsNorm B^2)/2 := by
  apply (norm_trace_mul_le_hsNorm Aᴴ B).trans
  rw [matHsNorm_conjTranspose]
  nlinarith [sq_nonneg (matHsNorm A - matHsNorm B)]

end Gibbs.GramLine
