import ThermalSeparability.Analysis.Gluing
import ThermalSeparability.Analysis.Balance

/-!
# The simple-pole strip formula

The quotient (f(z) - f(0)) / sin(πz) has a removable singularity.
It gives a middle-line identity for even functions and the boundary
comparison needed for tests of a partial transpose.
-/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

variable {f : ℂ → ℂ} {x t : ℝ}

def quotient (f : ℂ → ℂ) (z : ℂ) := dslope f 0 z / dslope sine 0 z
def mid (f : ℂ → ℂ) (t : ℝ) := (quotient f (axis t)).re
def sech (t : ℝ) := (cosh (π*t))⁻¹
def other (f : ℂ → ℂ) (t : ℝ) := sech t * ((f (edge t)).re - (f 0).re)

theorem quotient_eq (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    quotient f z = (f z-f 0)/sine z := by
  rw [quotient,dslope_of_ne _ hz,dslope_of_ne _ hz,slope_def_field,slope_def_field,
    show sine 0 = 0 by simp [sine],sub_zero,sub_zero,div_div_div_cancel_right₀ hz]

theorem quotient_diff (d : Differentiable ℂ f) {z : ℂ} (h : 0 ≤ z.re) (k : z.re ≤ 1/2) :
    DifferentiableAt ℂ (quotient f) z :=
  (dslope_diff d z).div (dslope_diff sine_diff z) (sine_slope_ne h k)

theorem mid_cont (d : Differentiable ℂ f) : Continuous (mid f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact Complex.continuous_re.continuousAt.comp ((quotient_diff d (z:=axis t)
    (by simp) (by simp)).continuousAt.comp (f:=axis) (by unfold axis;fun_prop))

theorem sech_pos (t : ℝ) : 0 < sech t := inv_pos.mpr (cosh_pos _)
theorem sech_cont : Continuous sech :=
  Continuous.inv₀ (by fun_prop) (fun _ => (cosh_pos _).ne')

theorem other_cont (d : Differentiable ℂ f) : Continuous (other f) :=
  sech_cont.mul ((Complex.continuous_re.comp (d.continuous.comp
    (show Continuous edge by unfold edge line;fun_prop))).sub continuous_const)

theorem mid_eq (f : ℂ → ℂ) (ht : t ≠ 0) :
    mid f t = ((f (axis t)).im - (f 0).im) / sinh (π*t) := by
  have hn : axis t ≠ 0 := norm_pos_iff.mp (by rw [axis_norm];exact abs_pos.mpr ht)
  rw [mid,quotient_eq _ hn,sine_axis,mul_comm _ I,div_mul_eq_div_div,
    Complex.div_ofReal_re,Complex.div_I,Complex.neg_re,Complex.mul_I_re,neg_neg,Complex.sub_im]

theorem edge_real (f : ℂ → ℂ) (t : ℝ) : (quotient f (edge t)).re = other f t := by
  have hn : edge t ≠ 0 := by intro e;have := congrArg Complex.re e;norm_num at this
  rw [quotient_eq _ hn,sine_edge,Complex.div_ofReal_re,Complex.sub_re,other,sech,div_eq_mul_inv,mul_comm]

theorem quotient_decay (h : Uniform f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1/2 → 1 ≤ |z.im| →
      ‖quotient f z‖ ≤ C / |z.im| := by
  obtain ⟨M,hm,e⟩ := h
  refine ⟨M+M,by positivity,fun z hl hr ht => ?_⟩
  have he : z ≠ 0 := by intro g;rw [g,Complex.zero_im,abs_zero] at ht;linarith
  rw [quotient_eq _ he,norm_div]
  refine div_le_div₀ (by positivity) ((norm_sub_le _ _).trans
    (add_le_add (e z hl hr) (e 0 (by simp) (by simp)))) (by linarith) ?_
  exact le_of_sq_le_sq (by rw [sq_abs];exact sine_lower z) (norm_nonneg _)

theorem edge_limit (d : Differentiable ℂ f) (b : Uniform f) :
    Tendsto (fun t : ℝ => (∫ v in -t..t, mid f v) - ∫ v in -t..t, other f v) atTop (𝓝 0) := by
  obtain ⟨C,hc,h⟩ := quotient_decay b
  have e (v : ℝ) (hv : 1 ≤ |v|) :
      ‖cap (quotient f) (1/2) v‖ ≤ C / |v| * |1/2-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hr
    simpa using h (line r v) (by simpa using hr.1.le) (by simpa using hr.2) (by simpa)
  apply squeeze_zero_norm' (a:=fun t => C/t) _ (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have q := edge_rectangle (f:=quotient f) (x:=1/2) (fun w hw => by
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1/2)] at hw
    exact quotient_diff d hw.1 hw.2) t
  change (∫ v in -t..t, mid f v) = (∫ v in -t..t, (quotient f (edge v)).re) + _ at q
  simp_rw [edge_real] at q
  rw [q,add_sub_cancel_left,Real.norm_eq_abs]
  apply (Complex.abs_im_le_norm _).trans
  apply (norm_sub_le _ _).trans
  have hp : 0 ≤ t := by linarith
  have hl := e (-t) (by rwa [abs_neg,abs_of_nonneg hp])
  have hr := e t (by rwa [abs_of_nonneg hp])
  rw [abs_neg,abs_of_nonneg hp,sub_zero,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hl
  rw [abs_of_nonneg hp,sub_zero,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hr
  linarith only [hl,hr]

end ThermalSeparability.Analysis
