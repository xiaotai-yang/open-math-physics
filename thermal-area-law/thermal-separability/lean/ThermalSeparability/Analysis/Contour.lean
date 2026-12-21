import ThermalSeparability.Analysis.Kernel

/-! A finite-rectangle proof of the strip formula, with linear growth
allowed. The second divided difference has a continuous value at zero,
so the statement needs no principal-value convention. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

def Growth (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1/2 → ‖f z‖ ≤ C*(1+‖z‖)

def Uniform (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1/2 → ‖f z‖ ≤ C

variable {f : ℂ → ℂ}

theorem Uniform.growth (h : Uniform f) : Growth f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun z hl hr => (h z hl hr).trans (le_mul_of_one_le_right hC
    (le_add_of_nonneg_right (norm_nonneg _)))⟩

theorem Uniform.id_mul (h : Uniform f) : Growth (fun z => z * f z) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun z hl hr => ?_⟩
  rw [norm_mul,mul_comm]
  exact mul_le_mul (h z hl hr) (le_add_of_nonneg_left zero_le_one) (norm_nonneg _) hC

theorem regular_decay (h : Growth f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1/2 → 1 ≤ |z.im| →
      ‖regular f z‖ ≤ C / |z.im| := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨4*C+2*‖deriv f 0‖, by positivity, fun z hl hr ht => ?_⟩
  have hi : 0 < |z.im| := zero_lt_one.trans_le ht
  have hz : z ≠ 0 := by rintro rfl; norm_num at ht
  have hd : 0 < ‖sine z‖^2 := pow_pos (norm_pos_iff.mpr (sine_nonzero hl hr hz)) _
  have hn : ‖z‖ ≤ 2 * |z.im| := by
    apply (Complex.norm_le_abs_re_add_abs_im z).trans
    rw [abs_of_nonneg hl]
    linarith
  have h0 : ‖f 0‖ ≤ C := by simpa using h 0 (by simp) (by simp)
  have ha : ‖f z - f 0 - z * deriv f 0‖ ≤ (4*C+2*‖deriv f 0‖) * |z.im| := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have h₁ := mul_le_mul_of_nonneg_right hn (norm_nonneg (deriv f 0))
    nlinarith [norm_sub_le (f z) (f 0),h z hl hr,mul_le_mul_of_nonneg_left hn hC]
  rw [regular_eq f hz,norm_div,norm_pow]
  apply (div_le_div_of_nonneg_right ha hd.le).trans
  rw [div_le_div_iff₀ hd hi, mul_assoc,← sq,sq_abs]
  exact mul_le_mul_of_nonneg_left (sine_lower z) (by positivity)

def horizontal (g : ℂ → ℂ) (t : ℝ) := ∫ x : ℝ in (0:ℝ)..1/2, g (line x t)

def jump (f : ℂ → ℂ) (t : ℝ) : ℝ :=
  (regular f (axis t)).re - (regular f (edge t)).re

theorem regular_vertical (hf : Differentiable ℂ f) {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1/2) :
    Continuous fun t : ℝ => regular f (line x t) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (regular_diff hf (z := line x t) (by simpa using hl) (by simpa using hr)).continuousAt.comp
    (f := fun y : ℝ => line x y) (by unfold line; fun_prop)

theorem jump_continuous (hf : Differentiable ℂ f) : Continuous (jump f) := by
  have hl := regular_vertical hf (le_refl 0) (by norm_num)
  simp only [line_left] at hl
  exact (Complex.continuous_re.comp hl).sub (Complex.continuous_re.comp
    (regular_vertical hf (by norm_num) (le_refl (1/2))))

theorem interval_re {g : ℝ → ℂ} (hg : Continuous g) (a b : ℝ) :
    (∫ x in a..b, (g x).re) = (∫ x in a..b, g x).re :=
  Complex.reCLM.intervalIntegral_comp_comm (hg.intervalIntegrable a b)

theorem rectangle (hf : Differentiable ℂ f) (t : ℝ) :
    (∫ u in -t..t, jump f u) =
      (horizontal (regular f) (-t) - horizontal (regular f) t).im := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (regular f) (line 0 (-t)) (line (1/2) t) (by
      intro z hz
      have hh : z.re ∈ Set.uIcc (0:ℝ) (1/2) := by
        simpa only [line_re] using hz.1
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hh
      exact (regular_diff hf hh.1 hh.2).differentiableWithinAt)
  have hv := congrArg Complex.im h
  simp only [line_re,line_im,Complex.ofReal_zero,zero_add,smul_eq_mul,
    Complex.sub_im,Complex.add_im,Complex.I_mul_im,Complex.zero_im] at hv
  have hl : Continuous (fun y => regular f (axis y)) := by
    simpa only [line_left] using regular_vertical hf (le_refl 0) (by norm_num)
  have hr : Continuous (fun y => regular f (edge y)) :=
    regular_vertical hf (by norm_num) (le_refl (1/2))
  have lc : Continuous fun t => (regular f (axis t)).re := Complex.continuous_re.comp hl
  have rc : Continuous fun t => (regular f (edge t)).re := Complex.continuous_re.comp hr
  unfold jump
  rw [intervalIntegral.integral_sub (lc.intervalIntegrable _ _) (rc.intervalIntegrable _ _),
    interval_re hl, interval_re hr, Complex.sub_im]
  unfold horizontal edge axis line
  linarith

theorem jump_limit (hf : Differentiable ℂ f) (hg : Growth f) :
    Tendsto (fun t : ℝ => ∫ u in -t..t, jump f u) atTop (𝓝 0) := by
  obtain ⟨C,hC,hh⟩ := regular_decay hg
  have hu (t : ℝ) (ht : 1 ≤ |t|) : ‖horizontal (regular f) t‖ ≤ C / |t| * |1/2-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
    simpa using hh (line x t) (by simpa using hx.1.le) (by simpa using hx.2) (by simpa)
  apply squeeze_zero_norm' (a := fun t => C/t) _ (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [Real.norm_eq_abs, rectangle hf]
  apply (Complex.abs_im_le_norm _).trans
  apply (norm_sub_le _ _).trans
  have hp : 0 ≤ t := zero_le_one.trans ht
  have h₁ := hu (-t) (by rwa [abs_neg,abs_of_nonneg hp])
  have h₂ := hu t (by rwa [abs_of_nonneg hp])
  rw [abs_neg,abs_of_nonneg hp,sub_zero,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h₁
  rw [abs_of_nonneg hp,sub_zero,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h₂
  linarith

end ThermalSeparability.Analysis
