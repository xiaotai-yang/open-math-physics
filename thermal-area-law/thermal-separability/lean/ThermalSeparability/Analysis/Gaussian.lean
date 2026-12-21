import ThermalSeparability.Analysis.Parameter
import ThermalSeparability.Analysis.Gluing

/-! The broad weight in the angle and the narrow smoothing kernel.
It is useful to leave the latter unnormalized on a finite interval.
Only its mass and its comparison with a Cauchy kernel are used. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval


def weightG (v : ℝ) := exp (-(v^2))
def smooth (δ t : ℝ) := weightG (t/δ) / δ
def kernel (δ : ℝ) (z : ℂ) := Complex.exp (-((z/δ)^2)) / δ

variable {δ t u T : ℝ}
theorem weightG_pos (x : ℝ) : 0 < weightG x := exp_pos _
theorem weightG_cont : Continuous weightG := by unfold weightG; fun_prop
theorem weightG_int : Integrable weightG := by
  simpa [weightG] using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)

theorem weightG_mass : ∫ x, weightG x ≤ 2 := by
  have e : ∫ x, weightG x = √π := by simpa [weightG] using integral_gaussian 1
  rw [e]
  exact sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_le_four]⟩

theorem weightG_floor (ht : |t| ≤ 1/2) : 1/2 ≤ weightG t := by
  have k := sq_le_sq.mpr (ht.trans (le_abs_self _))
  unfold weightG
  linarith [add_one_le_exp (-(t^2))]

theorem smooth_pos (hd : 0 < δ) (t : ℝ) : 0 < smooth δ t :=
  div_pos (weightG_pos _) hd

theorem smooth_cont (δ : ℝ) : Continuous (smooth δ) :=
  (weightG_cont.comp (continuous_id.div_const δ)).div_const _

theorem kernel_real (δ t : ℝ) : kernel δ t = (smooth δ t:ℂ) := by
  simp [kernel,smooth,weightG]

theorem kernel_size (hd : 0 < δ) (z : ℂ) :
    ‖kernel δ z‖ = smooth δ z.re * exp ((z.im/δ)^2) := by
  rw [kernel,norm_div,Complex.norm_exp,Complex.norm_real,norm_of_nonneg hd.le,
    Complex.neg_re,sq,Complex.mul_re,Complex.div_ofReal_re,Complex.div_ofReal_im]
  rw [neg_sub,sub_eq_add_neg,exp_add,smooth,weightG,sq,sq]; ring

theorem kernel_diff (δ : ℝ) : Differentiable ℂ (kernel δ) := by unfold kernel;fun_prop

theorem smooth_cauchy (hd : 0 < δ) (t : ℝ) : smooth δ t ≤ cauchy δ t := by
  let u := (t/δ)^2
  unfold smooth weightG cauchy
  rw [exp_neg]
  apply (div_le_div_iff₀ hd (by positivity : 0 < δ^2+t^2)).mpr
  have k := mul_le_mul_of_nonneg_right (add_one_le_exp u) (sq_nonneg δ)
  rw [inv_mul_le_iff₀ (exp_pos _),←sq]
  rw [show (t/δ)^2 = u from rfl]
  apply le_trans _ k
  apply le_of_eq
  unfold u;field_simp;ring

theorem smooth_mass (hd : 0 < δ) {a b : ℝ} (h : a ≤ b) :
    ∫ t in a..b, smooth δ t ≤ 4 := by
  let v := |a|+|b|
  have l : -v ≤ a := by unfold v;linarith [neg_abs_le a,abs_nonneg b]
  have r : b ≤ v := by unfold v;linarith [le_abs_self b,abs_nonneg a]
  have k := intervalIntegral.integral_mono_on h ((smooth_cont δ).intervalIntegrable _ _)
    ((cauchy_cont hd).intervalIntegrable _ _) (μ:=volume) (fun t _ => smooth_cauchy hd t)
  exact k.trans ((intervalIntegral.integral_mono_interval l h r
    (.of_forall (cauchy_nonneg hd)) ((cauchy_cont hd).intervalIntegrable _ _)).trans
      (cauchy_mass hd v))

theorem smooth_floor (hd : 0 < δ) (ht : |t| ≤ δ/2) : (1/2)/δ ≤ smooth δ t := by
  apply div_le_div_of_nonneg_right _ hd.le
  apply weightG_floor
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  linarith

theorem mass_floor (hd : 0 < δ) (ht : δ ≤ T) :
    1/2 ≤ ∫ t in -T..T, smooth δ t := by
  have h : -(δ/2) ≤ δ/2 := by linarith
  have k := intervalIntegral.integral_mono_on h
    ((continuous_const (y:=(1/2)/δ)).intervalIntegrable _ _) ((smooth_cont δ).intervalIntegrable _ _)
    (μ:=volume) (fun _ he => smooth_floor hd (abs_le.mpr he))
  rw [intervalIntegral.integral_const,smul_eq_mul] at k
  rw [show (δ/2- -(δ/2))*((1/2)/δ) = 1/2 by field_simp;ring] at k
  exact k.trans (intervalIntegral.integral_mono_interval (by linarith) h (by linarith)
    (.of_forall fun t => (smooth_pos hd t).le) ((smooth_cont δ).intervalIntegrable _ _))

theorem smooth_tail (hd : 0 < δ) (hu : 0 < u) (ht : u ≤ |t|) :
    smooth δ t ≤ (2*δ/u)*cauchy u t := by
  refine (smooth_cauchy hd _).trans ?_
  have he := sq_le_sq.mpr (show |u| ≤ |t| by rwa [abs_of_pos hu])
  rw [cauchy,cauchy]
  field_simp
  nlinarith

end ThermalSeparability.Analysis
