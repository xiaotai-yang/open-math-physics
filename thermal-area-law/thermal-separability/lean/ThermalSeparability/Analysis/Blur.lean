import ThermalSeparability.Analysis.Boundary
import ThermalSeparability.Analysis.Optimization

/-! Average before passing to the other edge. Translated intervals
differ only at their endpoints. The bound E/h is enough, and avoids
a principal value or any derivative estimate for the local dynamics. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

variable {h T E B : ℝ} {f : ℂ → ℂ}

def blur (h : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  (↑((2*h)⁻¹:ℝ):ℂ) * ∫ v in -h..h, f (z+axis v)

theorem blur_diff (d : Differentiable ℂ f) (hh : 0 ≤ h) : Differentiable ℂ (blur h f) := by
  refine (differentiable_const _).mul (interval_entire (neg_le_self hh)
    (fun t => d.comp (differentiable_id.add (differentiable_const _))) ?_)
  exact d.continuous.comp (by unfold axis;fun_prop)

theorem blur_bound (hh : 0 < h) {z : ℂ} (k : ∀ v, ‖f (z+axis v)‖ ≤ B) :
    ‖blur h f z‖ ≤ B := by
  rw [blur,norm_mul,Complex.norm_real,norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const (fun v _ => k v)) (by positivity)).trans_eq
  rw [abs_of_nonneg (by linarith : 0 ≤ h- -h)]
  field_simp;ring

theorem translate_imaginary {F : ℝ → ℝ} (c : Continuous F) (b : ∀ y, |y| ≤ T+1 → |F y| ≤ E)
    (hh : 0 < h) (hs : h ≤ 1) {t : ℝ} (ht : |t| ≤ T) :
    |(∫ v in -h..h, F (t+v)) - ∫ v in -h..h, F v| ≤ 2*E*|t| := by
  have endcap (x : ℝ) (hx : |x| ≤ h) : ‖∫ v in x- -t..x, F v‖ ≤ E*|t| := by
    have he : |x-(x- -t)| = |t| := by rw [sub_sub_cancel,abs_neg]
    conv_rhs => rw [←he]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [Real.norm_eq_abs]
    apply b
    have k := (abs_add_le x t).trans (add_le_add hx ht)
    rw [sub_neg_eq_add] at hy
    have h₁ := abs_le.mp hx
    have h₂ := abs_le.mp k
    rcases mem_uIcc.mp (uIoc_subset_uIcc hy) with e|e <;>
      rw [abs_le] <;> constructor <;> linarith [e.1,e.2,(abs_nonneg _).trans ht]
  have shifted (a b s : ℝ) :
      (∫ t in a-s..b-s, F t) - (∫ t in a..b, F t) =
      (∫ t in a-s..a, F t) - (∫ t in b-s..b, F t) := by
    rw [sub_eq_sub_iff_add_eq_add, intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable _ _) (c.intervalIntegrable _ _),intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  simp_rw [add_comm t,intervalIntegral.integral_comp_add_right]
  rw [←sub_neg_eq_add (-h),←sub_neg_eq_add h,shifted,← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans ((add_le_add (endcap (-h) (by simp [abs_of_pos hh]))
    (endcap h (abs_of_pos hh).le)).trans_eq (by ring))

theorem blur_increment (d : Differentiable ℂ f) (hh : 0 < h) (hs : h ≤ 1)
    (k : ∀ t, |t| ≤ T+1 → |(f (axis t)).im| ≤ E)
    {t : ℝ} (ht : |t| ≤ T) :
    |(blur h f (axis t)).im - (blur h f 0).im| ≤ (E/h)*|t| := by
  let F := fun t => (f (axis t)).im
  have c : Continuous F := Complex.continuous_im.comp
    (d.continuous.comp (by unfold axis;fun_prop : Continuous axis))
  have a (z : ℂ) : (blur h f z).im = (2*h)⁻¹ * ∫ v in -h..h, (f (z+axis v)).im := by
    have e : Continuous (fun v => f (z+axis v)) :=
      d.continuous.comp (by unfold axis;fun_prop)
    erw [blur,Complex.im_ofReal_mul,Complex.imCLM.intervalIntegral_comp_comm (e.intervalIntegrable _ _)]
    rfl
  rw [a,a,←mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2*h)⁻¹)]
  simp_rw [zero_add,show ∀ v,axis t+axis v = axis (t+v) from fun v => by simp [axis,add_mul] ]
  exact (mul_le_mul_of_nonneg_left (translate_imaginary c k hh hs ht)
    (by positivity : 0 ≤ (2*h)⁻¹)).trans_eq (by field_simp)

theorem blurred (d : Differentiable ℂ f) (b : Uniform f)
    (hh : 0 < h) (hs : h ≤ 1) (he : 0 ≤ E) (ht : 1 ≤ T)
    (l : ∀ t, ‖f (axis t)‖ ≤ 1) (r : ∀ t, ‖f (edge t)‖ ≤ B)
    (k : ∀ t, |t| ≤ T+1 → |(f (axis t)).im| ≤ E) :
    (blur h f 0).re ≤ B + 2*(E/h+4*exp (-T)) := by
  have u : Uniform (blur h f) := by
    obtain ⟨a,ha,g⟩ := b
    refine ⟨a,ha, fun z hl hr => blur_bound hh fun v => g _ (by simpa using hl) (by simpa using hr)⟩
  have a (t : ℝ) : |(blur h f (axis t)).im| ≤ 1 := by
    apply (Complex.abs_im_le_norm _).trans
    exact blur_bound hh fun v => by simpa [axis,add_mul] using l (t+v)
  apply strip_test (blur_diff d hh.le) u (by positivity) ht (fun _ e => blur_increment d hh hs k e)
  · intro t _
    have h₀ := a 0
    rw [show axis 0=0 by simp [axis] ] at h₀
    exact (abs_sub _ _).trans (by linarith [a t])
  · intro t
    exact (Complex.re_le_norm _).trans (blur_bound hh fun v =>
      by simpa [edge,line,axis,add_mul,add_assoc] using r (t+v))

theorem blur_lower (d : Differentiable ℂ f) (hh : 0 < h)
    {c : ℝ → ℝ} {D a b x : ℝ} (hc : Budget c D) (hb : 0 ≤ b)
    (e : ∀ t, |t| ≤ h → x ≤ (f (axis t)).re + a + b*c t) :
    x ≤ (blur h f 0).re + a + b*D/(2*h) := by
  have cf : Continuous (fun t => f (axis t)) := d.continuous.comp (by unfold axis;fun_prop)
  have ca : Continuous (fun t => (f (axis t)).re) := Complex.continuous_re.comp cf
  have cb : Continuous (fun t => (f (axis t)).re+a) := ca.add continuous_const
  have r := intervalIntegral.integral_mono_on (neg_le_self hh.le) (μ:=volume)
    (continuous_const.intervalIntegrable _ _) ((cb.add (hc.1.const_mul b)).intervalIntegrable _ _)
      (fun v hv => e v (abs_le.mpr hv))
  erw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_add
    (cb.intervalIntegrable _ _) ((hc.1.const_mul b).intervalIntegrable _ _),
    intervalIntegral.integral_add (ca.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    interval_re cf,intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at r
  simp only [blur,zero_add,Complex.re_ofReal_mul]
  field_simp
  linarith only [r,mul_le_mul_of_nonneg_left (hc.2 h hh) hb]

end ThermalSeparability.Analysis
