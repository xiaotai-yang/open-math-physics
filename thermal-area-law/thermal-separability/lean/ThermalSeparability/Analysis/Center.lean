import ThermalSeparability.Analysis.Edge

/-! The middle value of a symmetric strip as an average of its
boundary values. We need only the upper bound on the mass for this
step. The normalization limit is useful for trace comparisons. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

variable {f : ℂ → ℂ} {t h U : ℝ}

def primitive (t : ℝ) := (2/π)*arctan (exp (π*t))
theorem sech_deriv (t : ℝ) : HasDerivAt primitive (sech t) t := by
  have d := (((hasDerivAt_id' t).const_mul π).exp.arctan).const_mul (2/π)
  convert d using 1
  rw [sech,cosh_eq,exp_neg]
  have hp := pi_pos
  have he := exp_pos (π*t)
  field_simp
  ring

theorem sech_mass (t : ℝ) : (∫ v in -t..t, sech v) = primitive t - primitive (-t) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => sech_deriv x)
    (sech_cont.intervalIntegrable _ _)

theorem sech_limit : Tendsto (fun t : ℝ => ∫ v in -t..t, sech v) atTop (𝓝 1) := by
  have hl : Tendsto (fun t : ℝ => exp (π*t)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop pi_pos)
  have hr : Tendsto (fun t : ℝ => exp (π*(-t))) atTop (𝓝 0) := by
    simp only [mul_neg,exp_neg]
    exact hl.inv_tendsto_atTop
  have a := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hl
  have b := (continuous_arctan.tendsto _).comp hr
  simp_rw [sech_mass,primitive]
  have e : (2/π)*(π/2) - (2/π)*arctan 0 = 1 := by rw [arctan_zero];field_simp;ring
  rw [←e]
  exact (a.const_mul _).sub (b.const_mul _)

theorem mid_odd (h : Function.Even f) (t : ℝ) : mid f (-t) = -mid f t := by
  by_cases ht : t = 0
  · subst t
    have g : deriv f 0 = 0 := by
      by_cases d : DifferentiableAt ℂ f 0
      · have e := (show HasDerivAt f (deriv f 0) (-(0:ℂ)) by rw [neg_zero];exact d.hasDerivAt).scomp
          (0:ℂ) (hasDerivAt_id' (0:ℂ)).neg
        have k := d.hasDerivAt.unique (show HasDerivAt f (-(1:ℂ) • deriv f 0) 0 by
          simpa only [Function.comp_def,h _] using e)
        rw [neg_smul,one_smul] at k
        exact neg_eq_self.mp k.symm
      exact deriv_zero_of_not_differentiableAt d
    simp [mid,axis,quotient,g]
  rw [mid_eq _ (neg_ne_zero.mpr ht),mid_eq _ ht,
    show axis (-t) = -axis t by simp [axis],h _,mul_neg,sinh_neg,div_neg_eq_neg_div]

theorem mid_integral (h : Function.Even f) (t : ℝ) :
    (∫ v in -t..t, mid f v) = 0 := by
  have e := intervalIntegral.integral_comp_neg (a:=-t) (b:=t) (mid f)
  simp only [mid_odd h,neg_neg,intervalIntegral.integral_neg] at e
  linarith

theorem even_limit (d : Differentiable ℂ f) (b : Uniform f) (h : Function.Even f) :
    Tendsto (fun t : ℝ => ∫ v in -t..t, other f v) atTop (𝓝 0) := by
  have k := (edge_limit d b).neg
  simpa only [mid_integral h,zero_sub,neg_neg,neg_zero] using k

theorem center_projection (d : Differentiable ℂ f) (b : Uniform f) (h : Function.Even f)
    (he : ∀ v, (f (edge v)).re ≤ U) (hh : 0 ≤ t) :
    (∫ v in -t..t, sech v * (U - (f (edge v)).re)) ≤ U - (f 0).re := by
  have hh' := ((sech_limit.mul_const (U - (f 0).re)).sub (even_limit d b h))
  rw [one_mul,sub_zero] at hh'
  apply ge_of_tendsto hh'
  filter_upwards [eventually_ge_atTop t] with T hT
  rw [←intervalIntegral.integral_mul_const,
    ←intervalIntegral.integral_sub ((sech_cont.mul_const _).intervalIntegrable _ _)
      ((other_cont d).intervalIntegrable _ _)]
  have eq (v : ℝ) : sech v * (U-(f 0).re) - other f v = sech v*(U-(f (edge v)).re) := by
    unfold other;ring
  simp_rw [eq]
  have c : Continuous (fun v => sech v * (U - (f (edge v)).re)) :=
    sech_cont.mul (continuous_const.sub (Complex.continuous_re.comp
      (d.continuous.comp (by unfold edge line;fun_prop : Continuous edge))))
  exact intervalIntegral.integral_mono_interval (neg_le_neg hT) (neg_le_self hh) hT
    (.of_forall fun v => mul_nonneg (sech_pos _).le (sub_nonneg.mpr (he v))) (c.intervalIntegrable _ _)

end ThermalSeparability.Analysis
