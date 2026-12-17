import Magnets.Wave.Test

/-! # Evaluation at zero costs only the two adjacent shifted norms -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

omit [DecidableEq μ] in
lemma pairing_bound (A B : Op μ) :
    (Rows.pairing A B).re ≤ (matHsNorm A)^2 + (matHsNorm B)^2 := by
  have h := (Complex.re_le_norm _).trans (norm_trace_mul_le_hsNorm Aᴴ B)
  rw [matHsNorm_conjTranspose] at h
  unfold Rows.pairing
  linarith only [h,sq_nonneg (matHsNorm A - matHsNorm B),sq_nonneg (matHsNorm A),
    sq_nonneg (matHsNorm B)]

lemma measureAt_bound (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ)
    (A B : Op μ) :
    (∫ t, measureAt D s T A B t) ≤ (matHsNorm B)^2 + (size D s T A)^2 := by
  have h : good (orbit D s T A) := orbit_good _ _ _ _
  unfold good at h
  have p := integral_mono (measureAt_integral D s T A B).1
    ((weight_int.mul_const (matHsNorm B ^ 2)).add h) (by
      intro t
      simp only [Pi.add_apply,measureAt,orbit,← mul_add]
      exact mul_le_mul_of_nonneg_left (pairing_bound _ _) (weight_pos _).le)
  simp only [Pi.add_apply] at p
  rw [integral_add (weight_int.mul_const _) h,integral_mul_const,weight_total,one_mul] at p
  rw [size,rms_square]
  exact p

lemma evaluation (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :
    matHsNorm (T A) ≤ size D s T (D.slide s A) + size D s T (D.slide (-s) A) := by
  have p := measureAt_bound D s T (D.slide s A + D.slide (-s) A) (T A)
  rw [average_shift,show (Rows.pairing (T A) (T A)).re = matHsNorm (T A)^2 from
    (matHsNorm_sq _).symm] at p
  exact (le_of_sq_le_sq (by linarith only [p] :
    matHsNorm (T A)^2 ≤ size D s T (D.slide s A + D.slide (-s) A)^2)
    (size_pos _ _ _ _)).trans (size_add _ _ _ _ _)

end Magnets.Wave
