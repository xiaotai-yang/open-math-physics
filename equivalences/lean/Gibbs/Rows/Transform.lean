import Gibbs.Rows.Density

/-! # Fourier transform of the real time weight -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}

open Set

lemma density_int (u : ℝ) : Integrable (fun t => (density t:ℂ) * phase u t) := by
  have w := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    clock_deriv clock_inj (fun t => (density t:ℂ)*phase u t)
  rw [clock_image,integrableOn_univ] at w
  apply w.mpr
  exact (tilt_integrable (a := 0) (by norm_num) u).congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ p => (change_tilt u p).symm)

theorem transform (u : ℝ) :
    (∫ t, (density t:ℂ) * phase u t) = (sechWeight u:ℂ) := by
  have w := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo clock_deriv
    clock_inj (fun t => (density t:ℂ)*phase u t)
  rw [clock_image,setIntegral_univ] at w
  rw [w,←integral_tilt]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ p => change_tilt u p

lemma density_integrable : Integrable density := by
  refine (density_int 0).norm.congr (ae_of_all _ ?_)
  intro t
  dsimp only
  rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (density_pos _).le]

end Rows
end Gibbs
