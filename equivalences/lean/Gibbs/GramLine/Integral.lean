import Gibbs.GramLine.Product

/-! # The integral of the continued kernel -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.GramLine
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}
variable (f : ι → ℝ) (Y : ι → Op μ)


lemma finite (z : ℂ) : Integrable (kernelAt f Y z) := by
  unfold kernelAt
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (((integrand_integrable _ _).ofReal).mul_const _).mul_const _

lemma total (z : ℂ) : (∫ u, kernelAt f Y z u) = gram f Y z := by
  have h (i j : ι) := (((integrand_integrable (f i) (f j)).ofReal).mul_const
    (wave (f j-f i) z)).mul_const (pairing (Y i) (Y j))
  unfold kernelAt gram
  erw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => h i j)]
  refine sum_congr rfl fun i _ => ?_
  erw [integral_finset_sum _ (fun j _ => h i j)]
  refine sum_congr rfl fun j _ => ?_
  erw [integral_mul_const,integral_mul_const,integral_complex_ofReal,coeff]
  rfl

lemma real (t : ℝ) : (gram f Y t).re = innerCost f Y t := by
  have v := inner_eval f Y t
  apply mul_left_cancel₀ (Rows.density_pos t).ne'
  rw [v]
  simp only [gram,Complex.re_sum,wave_real,Rows.term,mul_assoc,real_part,Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

end Gibbs.GramLine
