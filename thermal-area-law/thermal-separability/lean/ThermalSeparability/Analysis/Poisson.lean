import ThermalSeparability.Analysis.Contour

/-! The exact strip identity for functions with real slope at zero.
The kernels are integrated against dt. The identity has no unspecified
normalizing constant. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

def weight (t : ℝ) := π / (2 * cosh (π*t)^2)
def logistic (t : ℝ) := (1 + exp (-(2*π)*t))⁻¹

theorem weight_pos (t : ℝ) : 0 < weight t := by
  have := cosh_pos (π*t)
  unfold weight
  positivity

theorem weight_cont : Continuous weight := by
  unfold weight
  exact continuous_const.div (by fun_prop) (fun t => by have := cosh_pos (π*t); positivity)

theorem weight_deriv (t : ℝ) : HasDerivAt logistic (weight t) t := by
  have hh := ((((hasDerivAt_id' t).const_mul (-(2*π))).exp).const_add 1).inv
    (by dsimp; positivity)
  have h : weight t = -(exp (-(2*π)*t) * (-(2*π) * 1)) / (1 + exp (-(2*π)*t))^2 := by
    have e : exp (-(2*π)*t) = (exp (π*t))⁻¹ ^ 2 := by
      rw [show -(2*π)*t = -(π*t) + -(π*t) by ring,exp_add,exp_neg,sq]
    rw [weight,e,cosh_eq,exp_neg]
    have hp := exp_pos (π*t)
    field_simp
  rw [h]
  exact hh

theorem logistic_neg (t : ℝ) : logistic (-t) = 1 - logistic t := by
  unfold logistic
  rw [mul_neg,exp_neg]
  have hp := exp_pos (-(2*π)*t)
  field_simp
  ring

theorem weight_mass (t : ℝ) :
    ∫ u in -t..t, weight u = 2*logistic t - 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => weight_deriv x)
    (weight_cont.intervalIntegrable _ _), logistic_neg]
  ring

theorem weight_limit : Tendsto (fun t => ∫ u in -t..t, weight u) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => exp (-(2*π)*t)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by positivity : (0:ℝ) < 2*π)))
  have ht : Tendsto logistic atTop (𝓝 1) := by
    simpa only [add_zero, inv_one] using (h.const_add 1).inv₀ (by norm_num)
  simp_rw [weight_mass]
  simpa only [mul_one, show (2:ℝ) - 1 = 1 by norm_num] using ((ht.const_mul 2).sub_const 1)

variable {f : ℂ → ℂ}

def cost (f : ℂ → ℂ) (t : ℝ) := π * jump f t - (deriv f 0).re * weight t

theorem cost_cont (hf : Differentiable ℂ f) : Continuous (cost f) :=
  (continuous_const.mul (jump_continuous hf)).sub (continuous_const.mul weight_cont)

theorem cost_limit (hf : Differentiable ℂ f) (hg : Growth f) :
    Tendsto (fun t => ∫ u in -t..t, cost f u) atTop (𝓝 (-(deriv f 0).re)) := by
  have he (t : ℝ) : ∫ u in -t..t, cost f u =
      π * (∫ u in -t..t, jump f u) - (deriv f 0).re * (∫ u in -t..t, weight u) := by
    unfold cost
    rw [intervalIntegral.integral_sub
      ((jump_continuous hf).const_mul π |>.intervalIntegrable _ _)
      ((weight_cont.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp_rw [he]
  simpa using ((jump_limit hf hg).const_mul π).sub (weight_limit.const_mul (deriv f 0).re)

theorem regular_axis (f : ℂ → ℂ) (h : (deriv f 0).im = 0) {t : ℝ} (ht : t ≠ 0) :
    (regular f (axis t)).re = ((f 0).re - (f (axis t)).re) / sinh (π*t)^2 := by
  have hn : axis t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  rw [regular_eq _ hn,sine_axis,mul_pow,Complex.I_sq,mul_neg_one,div_neg,
    ← Complex.ofReal_pow,Complex.neg_re,Complex.div_ofReal_re,
    Complex.sub_re,Complex.sub_re,Complex.mul_re,axis_re,h]
  ring

theorem regular_edge (f : ℂ → ℂ) (h : (deriv f 0).im = 0) (t : ℝ) :
    (regular f (edge t)).re = ((f (edge t)).re - (f 0).re - (deriv f 0).re/2) /
      cosh (π*t)^2 := by
  have hn : edge t ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
  rw [regular_eq _ hn,sine_edge,← Complex.ofReal_pow,Complex.div_ofReal_re,
    Complex.sub_re,Complex.sub_re,Complex.mul_re,edge_re,h]
  ring

theorem cost_eq (f : ℂ → ℂ) (h : (deriv f 0).im = 0) {t : ℝ} (ht : t ≠ 0) :
    cost f t = π * ((f 0).re - (f (axis t)).re) / sinh (π*t)^2 +
      π * ((f 0).re - (f (edge t)).re) / cosh (π*t)^2 := by
  rw [cost,jump,regular_axis _ h ht,regular_edge _ h,weight]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem continuous_order {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (ho : ∀ t, t ≠ 0 → g t ≤ h t) (t : ℝ) : g t ≤ h t := by
  by_cases he : t = 0
  · subst t
    apply le_of_tendsto_of_tendsto
      ((hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      ((hh.tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ho y hy
  · exact ho t he

end ThermalSeparability.Analysis
