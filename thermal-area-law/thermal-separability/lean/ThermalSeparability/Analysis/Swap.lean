import ThermalSeparability.Analysis.Gaussian

/-! Fubini on compact rectangles and averaging with translated
intervals. All inequalities use nonnegative real integrands. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval


variable {f : ℝ → ℝ → ℝ} {a b c d h T δ u : ℝ}

theorem interval_swap (hf : Continuous (Function.uncurry f)) (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ t in a..b, ∫ v in c..d, f t v) = ∫ v in c..d, ∫ t in a..b, f t v := by
  simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem interval_cont (hf : Continuous (Function.uncurry f)) (a b : ℝ) :
    Continuous fun v => ∫ t in a..b, f v t :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _

theorem averaged_subinterval {F : ℝ → ℝ} (hc : Continuous F) (hf : ∀ t, 0 ≤ F t)
    (hh : 0 < h) (hd : 0 < δ) (hb : δ ≤ h) :
    δ*(∫ u in -(h/2)..(h/2), F u) ≤
      ∫ v in -h..h, ∫ t in -(δ/2)..(δ/2), F (v+t) := by
  have hv : -h ≤ h := by linarith
  have ht : -(δ/2) ≤ δ/2 := by linarith
  rw [interval_swap (f:=fun v t => F (v+t))
    (hc.comp (continuous_fst.add continuous_snd)) hv ht]
  have e (t : ℝ) (g : t ∈ Icc (-(δ/2)) (δ/2)) :
      (∫ u in -(h/2)..(h/2), F u) ≤ ∫ v in -h..h, F (v+t) := by
    rw [intervalIntegral.integral_comp_add_right]
    obtain ⟨l,r⟩ := g
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (.of_forall hf) (hc.intervalIntegrable _ _)
  have k := intervalIntegral.integral_mono_on ht (μ:=volume)
    (continuous_const.intervalIntegrable _ _)
    ((interval_cont (f:=fun t v => F (v+t)) (hc.comp (continuous_snd.add continuous_fst)) _ _).intervalIntegrable _ _) e
  simpa only [intervalIntegral.integral_const,smul_eq_mul,show δ/2 - -(δ/2) = δ by ring] using k

theorem smooth_short {F : ℝ → ℝ} (hc : Continuous F) (hf : ∀ t, 0 ≤ F t)
    (hd : 0 < δ) (ht : δ ≤ T) :
    (∫ t in -(δ/2)..δ/2, F t) ≤ 2*δ*∫ t in -T..T, smooth δ t * F t := by
  have hv : -(δ/2) ≤ δ/2 := by linarith
  have cq : Continuous (fun t => smooth δ t * F t) := (smooth_cont δ).mul hc
  have hi := intervalIntegral.integral_mono_on hv (μ:=volume)
    ((hc.const_mul ((1/2)/δ)).intervalIntegrable _ _) (cq.intervalIntegrable _ _)
    (fun t h => mul_le_mul_of_nonneg_right (smooth_floor hd (abs_le.mpr h)) (hf _))
  have hb := hi.trans (intervalIntegral.integral_mono_interval
    (by linarith : -T ≤ -(δ/2)) hv (by linarith : δ/2 ≤ T) (.of_forall fun t => mul_nonneg (smooth_pos hd t).le (hf _))
    (cq.intervalIntegrable _ _))
  rw [intervalIntegral.integral_const_mul] at hb
  have k := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*δ)
  rwa [← mul_assoc,show 2*δ*((1/2)/δ) = 1 by field_simp,one_mul] at k

theorem smooth_glue {F : ℝ → ℝ} (hc : Continuous F) (hf : ∀ t, 0 ≤ F t)
    (hk : ∀ t, F t ≤ 4) (hd : 0 < δ) (hu : 0 < u) (ht : u ≤ T) :
    (∫ t in -T..T, smooth δ t * F t) ≤
      (∫ t in -u..u, cauchy δ t * F t) + 32*δ/u := by
  let g := fun t => smooth δ t * F t
  let b := fun t => (2*δ/u)*4*cauchy u t
  have cg : Continuous g := (smooth_cont δ).mul hc
  have cb : Continuous b := continuous_const.mul (cauchy_cont hu)
  have tail (t : ℝ) (he : u ≤ |t|) : g t ≤ b t := by
    apply (mul_le_mul (smooth_tail hd hu he) (hk t) (hf t)
      (mul_nonneg (by positivity) (cauchy_nonneg hu t))).trans_eq
    unfold b;ring
  have bound : (∫ t in -T..T, g t) ≤
      (∫ t in -u..u, g t) + (∫ t in -T..T, b t) := by
    have l := intervalIntegral.integral_mono_on (neg_le_neg ht) (cg.intervalIntegrable _ _)
      (cb.intervalIntegrable _ _) (μ:=volume) (fun t h => tail t (by linarith [h.2,neg_le_abs t]))
    have r := intervalIntegral.integral_mono_on ht (cg.intervalIntegrable _ _)
      (cb.intervalIntegrable _ _) (μ:=volume) (fun t h => tail t (h.1.trans (le_abs_self t)))
    have z : 0 ≤ ∫ t in -u..u, b t := intervalIntegral.integral_nonneg (neg_le_self hu.le)
      (fun t _ => mul_nonneg (by positivity) (cauchy_nonneg hu _))
    have split (f : ℝ → ℝ) (c : Continuous f) :
        (∫ t in -T..T, f t) = (∫ t in -T..-u, f t) +
          (∫ t in -u..u, f t) + ∫ t in u..T, f t := by
      rw [intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ _)
        (c.intervalIntegrable _ _),intervalIntegral.integral_add_adjacent_intervals
          (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
    rw [split g cg,split b cb]
    linarith only [l,r,z]
  apply bound.trans
  apply add_le_add
  · exact intervalIntegral.integral_mono_on (neg_le_self hu.le) (cg.intervalIntegrable _ _)
      (((cauchy_cont hd).mul hc).intervalIntegrable _ _) (fun t _ =>
        mul_le_mul_of_nonneg_right (smooth_cauchy hd t) (hf _))
  · unfold b
    rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (cauchy_mass hu T) (by positivity :
      0 ≤ (2*δ/u)*4)).trans_eq (by ring)

end ThermalSeparability.Analysis
