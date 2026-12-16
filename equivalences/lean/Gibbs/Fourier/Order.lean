import Gibbs.Fourier.Gaussian

/-!
# Dropping the acceptance factor in positive semidefinite order
-/
noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder
namespace Gibbs.CKG

def rejected (ν μ : ℝ) := overlap ν μ - coeff ν μ

theorem rejected_gram : GramFormula rejected rejectAmplitude := by
  constructor
  · intro ν μ
    change Integrable (fun u => rejectAmplitude u ν * rejectAmplitude u μ)
    simp_rw [reject_product]
    exact (bare_integrable ν μ).sub (integrand_integrable ν μ)
  · intro ν μ
    simp only [feature, reject_product, integral_sub (bare_integrable ν μ)
      (integrand_integrable ν μ), bare_overlap]
    rfl

theorem kernel_domination {ι : Type*} [Fintype ι] (ν : ι → ℝ) :
    gram coeff ν ≤ gram overlap ν := by
  have h : gram overlap ν - gram coeff ν = gram rejected ν := by
    ext i j : 1
    simp [gram, rejected]
  exact sub_nonneg.mp (h.symm ▸ (rejected_gram.psd ν).nonneg)

end Gibbs.CKG
