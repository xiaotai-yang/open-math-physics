import ThermalSeparability.Analysis.Damping
import ThermalSeparability.Analysis.Slide

/-!
# A one-sided boundary test

A function bounded in a strip with a nearly real trace on its central
segment can be tested at zero by the other edge. The constant is
independent of the length of the segment. A half-rate hyperbolic
kernel controls both the origin and the tails.
-/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

variable {T t E B : ℝ} {f : ℂ → ℂ}

theorem farther_sinh (ht : 1 ≤ T) (h : T ≤ |t|) :
    exp T / 4 ≤ |sinh (π*(t/2))| := by
  have hv : T ≤ π*(|t|/2) := by nlinarith [two_le_pi,abs_nonneg t]
  have he : |sinh (π*(t/2))| = |sinh (π*(|t|/2))| := by
    rcases le_total 0 t with e|e
    · rw [abs_of_nonneg e]
    rw [abs_of_nonpos e,neg_div,mul_neg,sinh_neg,abs_neg]
  rw [he]
  apply le_trans _ (le_abs_self _)
  rw [sinh_eq]
  have hl := exp_le_one_iff.mpr (show -(π*(|t|/2)) ≤ 0 by linarith)
  linarith [exp_le_exp.mpr hv,add_one_le_exp T]

theorem mid_dominate (he : 0 ≤ E) (ht : 1 ≤ T) (nt : t ≠ 0)
    (ha : |t| ≤ T → |(f (axis t)).im - (f 0).im| ≤ E*|t|)
    (hb : T ≤ |t| → |(f (axis t)).im - (f 0).im| ≤ 2) :
    |mid f t| ≤ (E + 4*exp (-T))*sech (t/2) := by
  have eq : |sinh (π*t)| = 2*|sinh (π*(t/2))| * cosh (π*(t/2)) := by
    conv_lhs => rw [show π*t=2*(π*(t/2)) by ring,sinh_two_mul,abs_mul,abs_mul,
      abs_of_pos (cosh_pos _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hs : 0 < |sinh (π*t)| := (abs_pos.mpr nt).trans_le (sinh_lower _)
  rw [mid_eq _ nt,abs_div,div_le_iff₀ hs,eq,sech,←div_eq_mul_inv,←mul_assoc,
    div_mul_eq_mul_div,div_mul_cancel₀ _ (cosh_pos _).ne']
  rcases le_total |t| T with h|h
  · apply (ha h).trans
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (by
      have k := sinh_lower (t/2)
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at k
      linarith) (abs_nonneg _) (by positivity)
  apply (hb h).trans
  have he' := mul_le_mul_of_nonneg_left (farther_sinh ht h) (exp_pos (-T)).le
  rw [←mul_div_assoc,←exp_add,neg_add_cancel,exp_zero] at he'
  nlinarith only [he',mul_nonneg he (abs_nonneg (sinh (π*(t/2))))]

theorem mid_lower (d : Differentiable ℂ f) (he : 0 ≤ E) (ht : 1 ≤ T)
    (ha : ∀ t : ℝ, |t| ≤ T → |(f (axis t)).im - (f 0).im| ≤ E*|t|)
    (hb : ∀ t : ℝ, T ≤ |t| → |(f (axis t)).im - (f 0).im| ≤ 2) (t : ℝ) (hp : 0 ≤ t) :
    -(2*(E+4*exp (-T))) ≤ ∫ y in -t..t, mid f y := by
  let K := E+4*exp (-T)
  have hk : 0 ≤ K := by unfold K; positivity
  have c : Continuous (fun y : ℝ => K*sech (y/2)) :=
    (sech_cont.comp (continuous_id.div_const 2)).const_mul _
  have q : ∫ y in -t..t, -(mid f y) ≤ ∫ y in -t..t, K*sech (y/2) := by
    apply intervalIntegral.integral_mono_ae (neg_le_self hp)
      ((mid_cont d).neg.intervalIntegrable _ _) (c.intervalIntegrable _ _)
    filter_upwards [ae_not_zero] with y hy
    exact (neg_le_abs _).trans (mid_dominate he ht hy (ha y) (hb y))
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div sech (by norm_num : (2:ℝ) ≠ 0),neg_div,smul_eq_mul] at q
  have cap : ∫ u in -(t/2)..t/2, sech u ≤ 1 := by
    apply ge_of_tendsto sech_limit
    filter_upwards [eventually_ge_atTop (t/2)] with u hu
    exact intervalIntegral.integral_mono_interval (neg_le_neg hu) (by linarith) hu
      (.of_forall fun x => (sech_pos x).le) (sech_cont.intervalIntegrable _ _)
  change -(2*K) ≤ _
  linarith only [q,mul_le_mul_of_nonneg_left cap hk]

theorem strip_test (d : Differentiable ℂ f) (b : Uniform f)
    (he : 0 ≤ E) (ht : 1 ≤ T)
    (ha : ∀ t : ℝ, |t| ≤ T → |(f (axis t)).im - (f 0).im| ≤ E*|t|)
    (hb : ∀ t : ℝ, T ≤ |t| → |(f (axis t)).im - (f 0).im| ≤ 2)
    (r : ∀ t : ℝ, (f (edge t)).re ≤ B) :
    (f 0).re ≤ B + 2*(E+4*exp (-T)) := by
  have lim := (sech_limit.mul_const (B-(f 0).re)).add (edge_limit d b)
  rw [one_mul,add_zero] at lim
  have k : -(2*(E+4*exp (-T))) ≤ B - (f 0).re := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
    have v := intervalIntegral.integral_mono_on (neg_le_self h) (μ:=volume)
      ((other_cont d).intervalIntegrable _ _)
      ((sech_cont.mul_const (B-(f 0).re)).intervalIntegrable _ _)
      (fun x _ => mul_le_mul_of_nonneg_left (sub_le_sub (r x) le_rfl) (sech_pos x).le)
    rw [intervalIntegral.integral_mul_const] at v
    linarith only [v,mid_lower d he ht ha hb t h]
  linarith

end ThermalSeparability.Analysis
