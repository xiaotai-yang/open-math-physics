import Gibbs.Recovery.Sine

/-! # Removing the two endpoint zeros -/
noncomputable section
open Complex Set Filter Topology
namespace Gibbs.Recovery

def midQuot (f : ℂ → ℂ) (z : ℂ) :=
  if z = 0 ∨ z = 1 then deriv f z / deriv wave z else (f z - f 0) / wave z

lemma midQuot_cont {f : ℂ → ℂ} (hd : Differentiable ℂ f) (he : f 1 = f 0)
    {z : ℂ} (hz : z.re ∈ Icc (0:ℝ) 1) :
    ContinuousAt (midQuot f) z := by
  by_cases h : z = 0 ∨ z = 1
  · have hz' : wave z = 0 ∧ f z = f 0 ∧ deriv wave z ≠ 0 := by
      rw [(wave_diff z).deriv]
      rcases h with rfl | rfl <;> simp [wave, he, Real.pi_ne_zero]
    apply ((continuousAt_dslope_same.mpr (hd z)).div
      (continuousAt_dslope_same.mpr (wave_diff z).differentiableAt)
      (by rw [dslope_same]; exact hz'.2.2 : dslope wave z z ≠ 0)).congr_of_eventuallyEq
    have hn : ∀ᶠ u in 𝓝 z, (u = 0 ∨ u = 1) → u = z := by
      rcases h with rfl | rfl
      · filter_upwards [eventually_ne_nhds zero_ne_one] with u hu h using h.resolve_right hu
      · filter_upwards [eventually_ne_nhds one_ne_zero] with u hu h using h.resolve_left hu
    filter_upwards [hn] with u hu
    rw [midQuot, Pi.div_apply]
    split_ifs with hv
    · rw [hu hv, dslope_same, dslope_same]
    · have k : u ≠ z := by rintro rfl; contradiction
      rw [dslope_of_ne f k, dslope_of_ne wave k, slope_def_field, slope_def_field,
        hz'.1, hz'.2.1, sub_zero, div_div_div_cancel_right₀ (sub_ne_zero.mpr k)]
  · apply (((hd z).continuousAt.sub (continuousAt_const (y := f 0))).div (wave_diff z).continuousAt
      (wave_ne hz h)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds (not_or.mp h).1, eventually_ne_nhds (not_or.mp h).2]
      with u u₀ u₁ using if_neg (not_or.mpr ⟨u₀,u₁⟩)

lemma midQuot_diff {f : ℂ → ℂ} (hd : Differentiable ℂ f) {z : ℂ}
    (hz : z.re ∈ Ioo (0:ℝ) 1) : DifferentiableAt ℂ (midQuot f) z := by
  have e : ¬(z = 0 ∨ z = 1) := by rintro (rfl|rfl) <;> simp at hz
  apply (((hd z).sub_const (f 0)).div (wave_diff z).differentiableAt
    (wave_ne (Ioo_subset_Icc_self hz) e)).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds (not_or.mp e).1, eventually_ne_nhds (not_or.mp e).2]
    with u u₀ u₁ using if_neg (not_or.mpr ⟨u₀,u₁⟩)

lemma midQuot_half (f : ℂ → ℂ) : midQuot f (1/2) = f (1/2) - f 0 := by
  have h : ¬((1:ℂ)/2 = 0 ∨ (1:ℂ)/2 = 1) := by norm_num
  rw [midQuot, if_neg h, wave_half, div_one]


lemma abs_div_im (z : ℂ) (u : ℝ) :
    |(z / (u * I)).re| = |z.im| / |u| := by
  rw [div_mul_eq_div_div_swap, div_ofReal_re, div_I, neg_re, mul_I_re,
    neg_neg, abs_div]

lemma limit_at_zero {g : ℝ → ℝ} {b : ℝ} (h : ContinuousAt g 0)
    (k : ∀ t, t ≠ 0 → g t ≤ b) : ∀ t, g t ≤ b := by
  intro t
  by_cases ht : t = 0
  · rw [ht]
    exact le_of_tendsto (h.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (eventually_mem_nhdsWithin.mono fun u hu => k u hu)
  · exact k t ht

lemma midQuot_edge {f : ℂ → ℂ} (hd : Differentiable ℂ f) (he : f 1 = f 0)
    (hf : (f 0).im = 0) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x : ℝ, x = 0 ∨ x = 1 → ∀ t : ℝ,
      |(f (x + t*I)).im| ≤ b * |Real.sinh (Real.pi*t)|)
    (x : ℝ) (hx : x = 0 ∨ x = 1) (t : ℝ) :
    |(midQuot f (x + t*I)).re| ≤ b := by
  apply limit_at_zero (g := fun u : ℝ => |(midQuot f (x + u*I)).re|) _ _ t
  · have g : ContinuousAt (fun u : ℝ => (x:ℂ) + u*I) 0 := by fun_prop
    have k : ((x:ℂ) + ((0:ℝ):ℂ)*I).re ∈ Icc (0:ℝ) 1 := by
      rcases hx with rfl|rfl <;> simp
    have m : ContinuousAt (fun u : ℝ => midQuot f (x + u*I)) 0 :=
      ContinuousAt.comp (f := fun u : ℝ => (x:ℂ) + u*I) (midQuot_cont hd he k) g
    exact (ContinuousAt.comp (f := fun u : ℝ => midQuot f (x + u*I))
      continuous_re.continuousAt m).abs
  intro u hu
  have ne : ¬((x:ℂ) + u*I = 0 ∨ (x:ℂ) + u*I = 1) := by
    rintro (e|e) <;> have := congrArg Complex.im e <;> simp [hu] at this
  have m : |(f (x + u*I)).im| / |Real.sinh (Real.pi*u)| ≤ b :=
    div_le_of_le_mul₀ (abs_nonneg _) hb (h x hx u)
  change |(midQuot f (x + u*I)).re| ≤ b
  rw [midQuot, if_neg ne]
  rcases hx with rfl|rfl
  · simp only [ofReal_zero, zero_add, wave_left, abs_div_im, sub_im, hf, sub_zero] at *
    exact m
  · rw [ofReal_one, wave_right, div_neg, neg_re, abs_neg, abs_div_im, sub_im, hf, sub_zero]
    simpa only [ofReal_one] using m

end Gibbs.Recovery
