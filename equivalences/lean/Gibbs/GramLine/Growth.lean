import Gibbs.GramLine.Integral

/-! # Growth in the imaginary direction controlled by the real Gram form -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.GramLine
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}
variable (f : ι → ℝ) (Y : ι → Op μ)


lemma point (z : ℂ) (u : ℝ) :
    ‖kernelAt f Y z u‖ ≤ exp (3*z.im^2+1) *
      ((matHsNorm (vector f Y z.re (u+2*z.im))^2 +
        matHsNorm (vector f Y z.re (u-2*z.im))^2)/2) := by
  rw [identity, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (show 0 ≤ toll z.im u from (exp_pos _).le)]
  exact mul_le_mul (toll_le _ _) (arithmetic _ _) (norm_nonneg _) (exp_pos _).le

lemma growth (z : ℂ) :
    ‖gram f Y z‖ ≤ exp (3*z.im^2+1) * innerCost f Y z.re := by
  let H := fun u => matHsNorm (vector f Y z.re u)^2
  have h : Integrable H := square_finite _ _ _
  rw [←total]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (finite f Y z).norm
    ((((h.comp_add_right (2*z.im)).add (h.comp_sub_right (2*z.im))).div_const 2).const_mul
      (exp (3*z.im^2+1))) (point f Y z)).trans
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_div,
    integral_add (h.comp_add_right _) (h.comp_sub_right _),
    integral_add_right_eq_self H, integral_sub_right_eq_self H,add_self_div_two]
  exact le_rfl

end Gibbs.GramLine
