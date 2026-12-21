import ThermalSeparability.Analysis.Gaussian

/-! Moving an entire, Gaussian-weighted scalar pairing up by a real
half-step in the imaginary direction. Only scalar integrals occur. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

theorem weightG_decay : Tendsto weightG atTop (𝓝 0) := by
  apply tendsto_exp_atBot.comp
  exact tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))

theorem conjugate_diff {f : ℂ → ℂ} (h : Differentiable ℂ f) :
    Differentiable ℂ fun z => star (f (star z)) := by
  intro z
  have e := (h (star z)).hasDerivAt.tendsto_slope_zero
  have b : Tendsto (star : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [star_zero] using (tendsto_star (0:ℂ)).mono_left
        (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)),by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (show star t ≠ 0 by simpa using (show t ≠ 0 from ht))⟩
  have k := (tendsto_star _).comp (e.comp b)
  refine ((hasDerivAt_iff_tendsto_slope_zero
    (f:=fun w => star (f (star w))) (x:=z) (f':=star (deriv f (star z)))).mpr ?_).differentiableAt
  simpa only [Function.comp_def,star_add,star_sub,smul_eq_mul,StarMul.star_mul,star_inv₀,
    star_star,mul_comm] using k

theorem integral_shift {f : ℂ → ℂ} (h : Differentiable ℂ f) {M : ℝ}
    (b : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 1/2 → ‖f z‖ ≤ weightG z.re * M) :
    (∫ v : ℝ, f v) = ∫ v : ℝ, f (line v (1/2)) := by
  let side := fun (t : ℝ) => ∫ u in (0:ℝ)..1/2, f (line t u)
  have small (t : ℝ) : ‖side t‖ ≤ weightG t * M * |1/2-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hu
    simpa using b (line t u) (by simpa using hu.1.le) (by simpa using hu.2)
  have rect (t : ℝ) : (∫ v in -t..t, f v) - (∫ v in -t..t, f (line v (1/2))) =
      - (I * (side t - side (-t))) := by
    have k := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      (line (-t) 0) (line t (1/2)) h.differentiableOn
    rw [eq_neg_iff_add_eq_zero,mul_sub,←add_sub_assoc]
    simp only [line_re,line_im,Complex.ofReal_zero,zero_mul,add_zero,smul_eq_mul] at k
    exact k
  have low : Integrable (fun v : ℝ => f v) :=
    (weightG_int.mul_const M).mono' (h.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (.of_forall fun v => b _ (by simp) (by simp))
  have high : Integrable (fun v : ℝ => f (line v (1/2))) :=
    (weightG_int.mul_const M).mono' (h.continuous.comp (by unfold line;fun_prop :
      Continuous fun v => line v (1/2))).aestronglyMeasurable
        (.of_forall fun v => by simpa only [line_re] using b (line v (1/2)) (by simp) (by simp))
  have left := intervalIntegral_tendsto_integral low tendsto_neg_atTop_atBot tendsto_id
  have right := intervalIntegral_tendsto_integral high tendsto_neg_atTop_atBot tendsto_id
  have e := left.sub right
  simp only [id_eq,rect] at e
  have limit : Tendsto (fun t : ℝ => weightG t * M * |1/2-0|) atTop (𝓝 0) := by
    simpa only [zero_mul] using (weightG_decay.mul_const M).mul_const |(1:ℝ)/2-0|
  have p : Tendsto side atTop (𝓝 0) := squeeze_zero_norm small limit
  have q : Tendsto (fun t => side (-t)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by simpa [weightG] using small (-t)) limit
  have k := ((p.sub q).const_mul I).neg
  rw [sub_zero,mul_zero,neg_zero] at k
  exact sub_eq_zero.mp (tendsto_nhds_unique e k)

end ThermalSeparability.Analysis
