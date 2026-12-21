import ThermalSeparability.Analysis.Quadratic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Entire functions obtained by integration. A bound on the function
on a disk supplies the dominating function for all difference quotients
at its center, including near a repeated spectral value. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

variable {μ : Measure ℝ} {F : ℂ → ℝ → ℂ}

set_option maxHeartbeats 600000 in
theorem parametric (d : ∀ t, Differentiable ℂ (fun z => F z t))
    (c : ∀ z, Continuous (F z))
    (b : ∀ z : ℂ, ∃ g : ℝ → ℝ, Integrable g μ ∧
      ∀ᵐ t ∂μ, ∀ w : ℂ, ‖w‖ ≤ 1/2 → ‖F (z+w) t‖ ≤ g t) :
    Differentiable ℂ (fun z => ∫ t, F z t ∂μ) := by
  have hi (z : ℂ) : Integrable (F z) μ := by
    obtain ⟨g,hg,bg⟩ := b z
    apply hg.mono' (c z).aestronglyMeasurable
    filter_upwards [bg] with t ht
    simpa using ht 0 (by norm_num)
  intro z
  obtain ⟨g,hg,bg⟩ := b z
  let R := fun w : ℂ => fun t => w⁻¹ • (F (z+w) t - F z t)
  let Y := fun t => deriv (fun s => F s t) z
  have hme : ∀ᶠ w in 𝓝[≠] (0:ℂ), AEStronglyMeasurable (R w) μ :=
    Eventually.of_forall fun w => (((c _).sub (c _)).const_smul w⁻¹).aestronglyMeasurable
  have hbo : ∀ᶠ w in 𝓝[≠] (0:ℂ), ∀ᵐ t ∂μ, ‖R w t‖ ≤ 4*g t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/2))] with w hw hq
    have hn : w ≠ 0 := hw
    have hb : ‖w‖ ≤ 1/2 := le_of_lt (by simpa using hq)
    filter_upwards [bg] with t ht
    let f := fun u => F (z+u) t
    have k : DiskBound f (g t) := ht
    have hd : Differentiable ℂ f := (d t).comp (differentiable_id.const_add _)
    have h := k.slope hd w hb
    rw [dslope_of_ne _ hn,slope_def_module,sub_zero] at h
    simpa only [R,f,add_zero] using h
  have hlim := tendsto_integral_filter_of_dominated_convergence (f:=Y) _ hme hbo
    (hg.const_mul 4) (Eventually.of_forall fun t => (d t z).hasDerivAt.tendsto_slope_zero)
  have e (w : ℂ) : ∫ t, R w t ∂μ = w⁻¹ • ((∫ t, F (z+w) t ∂μ) - (∫ t, F z t ∂μ)) := by
    unfold R
    rw [integral_smul,integral_sub (hi _) (hi _)]
  simp_rw [e] at hlim
  exact (hasDerivAt_iff_tendsto_slope_zero (f:=fun z => ∫ t, F z t ∂μ) (x:=z)
    (f':=∫ t, Y t ∂μ) |>.mpr hlim).differentiableAt

theorem interval_entire {a b : ℝ} (hab : a ≤ b)
    (d : ∀ t, Differentiable ℂ (fun z => F z t))
    (c : Continuous (Function.uncurry F)) :
    Differentiable ℂ (fun z => ∫ t in a..b, F z t) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  apply parametric d (fun z => c.comp (continuous_const.prodMk continuous_id))
  intro z
  have hc : Continuous (fun x : ℂ × ℝ => ‖F (z+x.1) x.2‖) :=
    (c.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)).norm
  obtain ⟨r,hr⟩ := ((isCompact_closedBall (0:ℂ) (1/2)).prod (isCompact_Icc (a:=a) (b:=b))).bddAbove_image hc.continuousOn
  refine ⟨fun _ => r,integrableOn_const ?_,?_⟩
  · exact measure_Ioc_lt_top.ne
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro w hw
  exact hr (mem_image_of_mem _ (show (w,t) ∈ Metric.closedBall (0:ℂ) (1/2) ×ˢ Icc a b from
    ⟨by simpa using hw, ⟨ht.1.le,ht.2⟩⟩))

end ThermalSeparability.Analysis
