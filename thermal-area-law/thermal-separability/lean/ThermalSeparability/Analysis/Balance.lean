import ThermalSeparability.Analysis.Poisson

/-!
# Selecting an accurate rotation

The hypotheses are precisely the two contractive vertical edges, the
value and slope at zero, and a (possibly dimension-dependent) bound
inside the strip. The final estimate has no dependence on that bound.
-/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open scoped Topology

structure Profile (f : ℂ → ℂ) (δ : ℝ) : Prop where
  diff : Differentiable ℂ f
  bounded : Uniform f
  origin : f 0 = 1
  slope : HasDerivAt f (-(δ:ℂ)) 0
  left : ∀ t : ℝ, (f (axis t)).re ≤ 1
  right : ∀ t : ℝ, (f (edge t)).re ≤ 1

variable {f : ℂ → ℂ} {δ : ℝ}

theorem Profile.eq (hf : Profile f δ) {t : ℝ} (ht : t ≠ 0) :
    cost f t = π * (1 - (f (axis t)).re) / sinh (π*t)^2 +
      π * (1 - (f (edge t)).re) / cosh (π*t)^2 := by
  rw [cost_eq f (by simp [hf.slope.deriv]) ht, hf.origin, Complex.one_re]

theorem Profile.nonneg (hf : Profile f δ) (t : ℝ) : 0 ≤ cost f t := by
  apply continuous_order (g := fun _ => 0) continuous_const (cost_cont hf.diff) _ t
  intro y hy
  rw [hf.eq hy]
  have h₁ := sub_nonneg.mpr (hf.left y)
  have h₂ := sub_nonneg.mpr (hf.right y)
  positivity

theorem Profile.limit (hf : Profile f δ) :
    Tendsto (fun t => ∫ u in -t..t, cost f u) atTop (𝓝 δ) := by
  simpa only [hf.slope.deriv,Complex.neg_re,Complex.ofReal_re,neg_neg] using
    cost_limit hf.diff hf.bounded.growth

theorem Profile.total_nonneg (hf : Profile f δ) : 0 ≤ δ := by
  refine ge_of_tendsto hf.limit ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact intervalIntegral.integral_nonneg (by linarith) fun u _ => hf.nonneg u

theorem Profile.bound (hf : Profile f δ) {h : ℝ} (hh : 0 ≤ h) :
    ∫ t in -h..h, cost f t ≤ δ := by
  apply ge_of_tendsto hf.limit
  filter_upwards [eventually_ge_atTop h] with t ht
  exact intervalIntegral.integral_mono_interval (neg_le_neg ht) (neg_le_self hh) ht
    (.of_forall fun u => hf.nonneg u) ((cost_cont hf.diff).intervalIntegrable _ _)

theorem Profile.edge_bound (hf : Profile f δ) (t : ℝ) :
    π * (1 - (f (edge t)).re) / cosh (π*t)^2 ≤ cost f t := by
  apply continuous_order (g := fun u => π * (1 - (f (edge u)).re) / cosh (π*u)^2)
    _ (cost_cont hf.diff) _ t
  · have h : Continuous (fun u => (f (edge u)).re) :=
      Complex.continuous_re.comp (hf.diff.continuous.comp (by unfold edge line; fun_prop))
    exact Continuous.div (by fun_prop) (by fun_prop) (fun u => pow_ne_zero _ (cosh_pos _).ne')
  intro u hu
  rw [hf.eq hu]
  exact le_add_of_nonneg_left (div_nonneg (mul_nonneg pi_pos.le
    (sub_nonneg.mpr (hf.left _))) (sq_nonneg _))

theorem cosh_cap {t : ℝ} (ht : |t| ≤ 1) : cosh (π*t) ≤ exp π := by
  have ⟨h₁,h₂⟩ := abs_le.mp ht
  rw [cosh_eq]
  have ha : exp (π*t) ≤ exp π := exp_le_exp.mpr (by nlinarith [pi_pos])
  have hb : exp (-(π*t)) ≤ exp π := exp_le_exp.mpr (by nlinarith [pi_pos])
  linarith

/-- A rotation in any symmetric interval of radius at most one. -/
theorem Profile.select (hf : Profile f δ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    ∃ t : ℝ, |t| ≤ h ∧ 2 * (1 - (f (edge t)).re) ≤ exp π ^ 2 * (δ/h) := by
  have hne : (Icc (-h) h).Nonempty := ⟨0,by constructor <;> linarith⟩
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn hne (cost_cont hf.diff).continuousOn
  have ha : |t| ≤ h := abs_le.mpr ht
  have hb : 2 * cost f t ≤ δ/h := by
    rw [le_div_iff₀ hh]
    have hi := intervalIntegral.integral_mono_on (neg_le_self hh.le)
      (continuous_const (y := cost f t) |>.intervalIntegrable (-h) h (μ := volume))
      ((cost_cont hf.diff).intervalIntegrable _ _)
      (fun u hu => hmin hu)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hi
    linarith [hf.bound hh.le]
  refine ⟨t, ha, ?_⟩
  have hc := (div_le_iff₀ (pow_pos (cosh_pos _) 2)).mp (hf.edge_bound t)
  have he := pow_le_pow_left₀ (cosh_pos _).le (cosh_cap (ha.trans hh')) 2
  have hp := mul_le_mul_of_nonneg_left he (hf.nonneg t)
  have hq := mul_le_mul_of_nonneg_left hb (sq_nonneg (exp π))
  have h₁ := sub_nonneg.mpr (hf.right t)
  nlinarith [Real.two_le_pi,mul_nonneg (sub_nonneg.mpr Real.two_le_pi) h₁]

end ThermalSeparability.Analysis
