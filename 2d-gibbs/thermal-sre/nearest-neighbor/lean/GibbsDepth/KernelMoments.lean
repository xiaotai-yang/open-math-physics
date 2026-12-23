import GibbsDepth.FlowProducts
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 8: moments of the reversed kernels

The two generators of Eq. (87) are double integrals `-i ∫ ν(u) ∫₀^u e^{itK} P e^{-itK} dt du`. Inverting the
order of integration gives a single integral over the time `t` against the tail `g` of the kernel, Eq. (90).
This file turns that integral into a convergent sum. The time is cut into cells `±[k a, (k + 1) a)`. Inside a
cell the integrand is a power series in the time `v` from the start of the cell, so only the numbers
`∫₀^a g(±(k a + v)) (±v)^m/m! dv` enter. They depend on the kernel alone, not on the Hamiltonian.

All statements hold for every `RapidKernel`, so for the kernels `nuA` and `nuF` of both generators.

* `kernelTail ν` is the tail `g`, and `norm_kernelTail_le` is Eq. (90): `‖g(t)‖ ≤ C e^{-e^{|t|}/5}`. The
  versions with the suffix `_strong` have the exponent `2/5`. `tailConst` is the constant `C`.
* `integrable_exp_mul_kernelTail`: the tail is integrable against every exponential.
* `integral_smul_primitive` and `flowGen_eq_integral`: the order of integration inverted.
* `kernelMoment ν a σ k m` is the moment of order `m` on the cell `k` of the half-line with the sign `σ`. By
  `norm_kernelMoment_le` it is at most `C a^(m+1)/(m+1)! e^{-e^{k a}/5}`.
* `hasSum_kernelMoment_words`: the assembly for a countable family of words, each with a sign, a cell and a
  power. `hasSum_kernelMoment` is the case of one coefficient for each sign, cell and power.
* `tsum_kernelMoment_tail_le` and `norm_integral_sub_sum_le`: the words beyond the time `k₀ a` have a total
  weight of order `e^{-e^{k₀ a}/5}`, uniformly in the step `a ≤ 1`. The coefficients may grow like
  `r^m e^{b k a}` (`growth_of_exp`), and even like `r^m exp (e^{k a}/5)`.
* `hasSum_evo` and `hasSum_flowGen`: the Taylor series of the real-time evolution in nested commutators, and
  the generators as a convergent sum of moments and evolved nested commutators.
-/

noncomputable section
open MeasureTheory Filter Finset
open scoped Topology Matrix.Norms.L2Operator

namespace GibbsDepth

section Tail

/-- The tail of a kernel, the kernel `g±` of Eq. (90): `∫_{u > t} ν` for `t ≥ 0` and `-∫_{u < t} ν` for
`t < 0`. -/
def kernelTail (ν : ℝ → ℂ) (t : ℝ) : ℂ :=
  if 0 ≤ t then ∫ u in Set.Ioi t, ν u else -∫ u in Set.Iio t, ν u

/-- The constant in the bounds for the tails of both kernels. -/
def tailConst : ℝ := 5 / 2 * Kernel.mass⁻¹

theorem tailConst_pos : 0 < tailConst := mul_pos (by norm_num) (inv_pos.mpr Kernel.mass_pos)

namespace KernelMoments

variable {ν : ℝ → ℂ}

/-! ### The two half-lines -/

theorem integrable_rapid (hν : RapidKernel ν) : Integrable ν := by
  have h1 : Integrable fun x : ℝ => Kernel.mass⁻¹ * Real.exp (-(1 / 5) * x ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  refine h1.mono' hν.cont.aestronglyMeasurable (Eventually.of_forall fun u => (hν.bound u).trans ?_)
  exact mul_le_mul_of_nonneg_left (exp_cosh_le_gauss u) (inv_nonneg.mpr Kernel.mass_pos.le)

/-- The reflected kernel. -/
theorem rapid_neg (hν : RapidKernel ν) : RapidKernel fun u => ν (-u) where
  cont := hν.cont.comp continuous_neg
  bound u := by simpa [Real.cosh_neg] using hν.bound (-u)

theorem hasDerivAt_exp_exp (u : ℝ) :
    HasDerivAt (fun u : ℝ => -(5 / 2) * Real.exp (-(2 / 5) * Real.exp u))
      (Real.exp u * Real.exp (-(2 / 5) * Real.exp u)) u := by
  have h1 : HasDerivAt (fun u : ℝ => -(2 / 5) * Real.exp u) (-(2 / 5) * Real.exp u) u :=
    (Real.hasDerivAt_exp u).const_mul _
  have h2 := h1.exp.const_mul (-(5 / 2) : ℝ)
  convert h2 using 1
  ring

theorem tendsto_exp_exp :
    Tendsto (fun u : ℝ => -(5 / 2) * Real.exp (-(2 / 5) * Real.exp u)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => -(2 / 5) * Real.exp u) atTop atBot :=
    Real.tendsto_exp_atTop.const_mul_atTop_of_neg (by norm_num)
  have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (-(5 / 2) : ℝ)
  simpa using h2

theorem integrableOn_exp_exp (t : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp u * Real.exp (-(2 / 5) * Real.exp u)) (Set.Ioi t) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun u _ => hasDerivAt_exp_exp u) (fun u _ => by positivity)
    tendsto_exp_exp

theorem integral_exp_exp (t : ℝ) :
    ∫ u in Set.Ioi t, Real.exp u * Real.exp (-(2 / 5) * Real.exp u) =
      5 / 2 * Real.exp (-(2 / 5) * Real.exp t) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun u _ => hasDerivAt_exp_exp u) (fun u _ => by positivity)
    tendsto_exp_exp]
  ring

/-- `(4/5) cosh u ≥ (2/5) e^u`, in the form used for the tail. -/
theorem exp_cosh_le {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-(4 / 5) * Real.cosh u) ≤ Real.exp u * Real.exp (-(2 / 5) * Real.exp u) := by
  have h1 : Real.exp (-(4 / 5) * Real.cosh u) ≤ Real.exp (-(2 / 5) * Real.exp u) := by
    apply Real.exp_le_exp.mpr
    rw [Real.cosh_eq]
    have := Real.exp_pos (-u)
    linarith
  exact h1.trans (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp hu))

theorem norm_integral_Ioi_le (hν : RapidKernel ν) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ u in Set.Ioi t, ν u‖ ≤ tailConst * Real.exp (-(2 / 5) * Real.exp t) := by
  have h1 : tailConst * Real.exp (-(2 / 5) * Real.exp t) =
      ∫ u in Set.Ioi t, Kernel.mass⁻¹ * (Real.exp u * Real.exp (-(2 / 5) * Real.exp u)) := by
    rw [integral_const_mul, integral_exp_exp, tailConst]
    ring
  rw [h1]
  refine norm_integral_le_of_norm_le ((integrableOn_exp_exp t).const_mul _) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (hν.bound u).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_cosh_le (ht.trans (le_of_lt hu)))
    (inv_nonneg.mpr Kernel.mass_pos.le)

theorem integral_Iio_eq (ν : ℝ → ℂ) (t : ℝ) : ∫ u in Set.Iio t, ν u = ∫ u in Set.Ioi (-t), ν (-u) := by
  rw [integral_comp_neg_Ioi, neg_neg, integral_Iic_eq_integral_Iio]

end KernelMoments
open KernelMoments

variable {ν : ℝ → ℂ}

theorem kernelTail_of_nonneg {t : ℝ} (ht : 0 ≤ t) : kernelTail ν t = ∫ u in Set.Ioi t, ν u := if_pos ht

theorem kernelTail_of_neg {t : ℝ} (ht : t < 0) : kernelTail ν t = -∫ u in Set.Iio t, ν u :=
  if_neg (not_le.mpr ht)

/-- Eq. (90) for both kernels of Eq. (87), with exponent `2/5`. -/
theorem norm_kernelTail_le_strong (hν : RapidKernel ν) (t : ℝ) :
    ‖kernelTail ν t‖ ≤ tailConst * Real.exp (-(2 / 5) * Real.exp |t|) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [kernelTail_of_nonneg ht, abs_of_nonneg ht]
    exact norm_integral_Ioi_le hν ht
  · rw [kernelTail_of_neg ht, abs_of_neg ht, norm_neg, integral_Iio_eq]
    exact norm_integral_Ioi_le (rapid_neg hν) (by linarith)

/-- Eq. (90) for both kernels of Eq. (87). -/
theorem norm_kernelTail_le (hν : RapidKernel ν) (t : ℝ) :
    ‖kernelTail ν t‖ ≤ tailConst * Real.exp (-(Real.exp |t|) / 5) := by
  refine (norm_kernelTail_le_strong hν t).trans (mul_le_mul_of_nonneg_left ?_ tailConst_pos.le)
  apply Real.exp_le_exp.mpr
  have := Real.exp_pos |t|
  linarith

end Tail

section Fubini

variable {ν : ℝ → ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace KernelMoments

theorem continuous_integral_Ioi (h : Integrable ν) : Continuous fun t => ∫ u in Set.Ioi t, ν u := by
  have e : (fun t => ∫ u in Set.Ioi t, ν u) =
      fun t => (∫ u in Set.Ioi (0 : ℝ), ν u) - ∫ u in (0 : ℝ)..t, ν u := by
    funext t
    rw [← intervalIntegral.integral_interval_add_Ioi h.integrableOn h.integrableOn (a := 0) (b := t)]
    ring
  rw [e]
  exact continuous_const.sub (intervalIntegral.continuous_primitive (fun a b => h.intervalIntegrable) 0)

theorem continuous_integral_Iio (h : Integrable ν) : Continuous fun t => ∫ u in Set.Iio t, ν u := by
  simp only [integral_Iio_eq]
  exact (continuous_integral_Ioi (ν := fun u => ν (-u)) h.comp_neg).comp continuous_neg

theorem exp_mul_exp_exp_le (c t : ℝ) :
    Real.exp (c * |t|) * Real.exp (-(2 / 5) * Real.exp |t|) ≤
      Real.exp (5 / 2 * c ^ 2) * Real.exp (-(1 / 10) * t ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg t)
  have h2 := sq_nonneg (|t| - 5 * c)
  have h3 : |t| ^ 2 = t ^ 2 := sq_abs t
  have h4 := abs_nonneg t
  nlinarith

end KernelMoments
open KernelMoments

theorem measurable_kernelTail (h : Integrable ν) : Measurable (kernelTail ν) := by
  unfold kernelTail
  exact Measurable.ite measurableSet_Ici (continuous_integral_Ioi h).measurable
    (continuous_integral_Iio h).neg.measurable

/-- The tail is integrable against every exponential. -/
theorem integrable_exp_mul_kernelTail (hν : RapidKernel ν) (c : ℝ) :
    Integrable fun t => Real.exp (c * |t|) * ‖kernelTail ν t‖ := by
  have h1 : Integrable fun t : ℝ => tailConst * Real.exp (5 / 2 * c ^ 2) * Real.exp (-(1 / 10) * t ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  have hm := (measurable_kernelTail (integrable_rapid hν)).norm
  refine h1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc Real.exp (c * |t|) * ‖kernelTail ν t‖
      ≤ Real.exp (c * |t|) * (tailConst * Real.exp (-(2 / 5) * Real.exp |t|)) :=
        mul_le_mul_of_nonneg_left (norm_kernelTail_le_strong hν t) (Real.exp_pos _).le
    _ = tailConst * (Real.exp (c * |t|) * Real.exp (-(2 / 5) * Real.exp |t|)) := by ring
    _ ≤ tailConst * (Real.exp (5 / 2 * c ^ 2) * Real.exp (-(1 / 10) * t ^ 2)) :=
        mul_le_mul_of_nonneg_left (exp_mul_exp_exp_le c t) tailConst_pos.le
    _ = _ := by ring

theorem integrable_kernelTail (hν : RapidKernel ν) : Integrable (kernelTail ν) := by
  have h := integrable_exp_mul_kernelTail hν 0
  simp only [zero_mul, Real.exp_zero, one_mul] at h
  exact (integrable_norm_iff (measurable_kernelTail (integrable_rapid hν)).aestronglyMeasurable).mp h

/-- The tail is integrable against every function of exponential growth. -/
theorem integrable_kernelTail_smul (hν : RapidKernel ν) {F : ℝ → E} (hF : AEStronglyMeasurable F volume)
    {B c : ℝ} (hb : ∀ t, ‖F t‖ ≤ B * Real.exp (c * |t|)) : Integrable fun t => kernelTail ν t • F t := by
  refine ((integrable_exp_mul_kernelTail hν c).const_mul B).mono'
    ((measurable_kernelTail (integrable_rapid hν)).aestronglyMeasurable.smul hF)
    (Eventually.of_forall fun t => ?_)
  rw [norm_smul]
  calc ‖kernelTail ν t‖ * ‖F t‖ ≤ ‖kernelTail ν t‖ * (B * Real.exp (c * |t|)) :=
        mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _)
    _ = _ := by ring

namespace KernelMoments

/-! ### Fubini -/

/-- The sign of the pair `(u, t)` in `∫ ν(u) ∫₀^u F(t) dt du`. -/
def cut (u t : ℝ) : ℝ := (Set.Ioc 0 u).indicator 1 t - (Set.Ioc u 0).indicator 1 t

theorem measurable_cut : Measurable fun p : ℝ × ℝ => cut p.1 p.2 := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc p.1 0} :=
    (measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
  have e : (fun p : ℝ × ℝ => cut p.1 p.2) = fun p =>
      {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 p.1}.indicator (1 : ℝ × ℝ → ℝ) p -
        {p : ℝ × ℝ | p.2 ∈ Set.Ioc p.1 0}.indicator (1 : ℝ × ℝ → ℝ) p := by
    funext p
    simp only [cut, Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  rw [e]
  exact (measurable_one.indicator h1).sub (measurable_one.indicator h2)

/-- For a fixed end point `u` the cut gives the interval integral. -/
theorem integral_cut_smul [CompleteSpace E] (u : ℝ) {F : ℝ → E}
    (hF : ∀ a b, IntervalIntegrable F volume a b) :
    ∫ t, (cut u t : ℂ) • F t = ∫ t in (0 : ℝ)..u, F t := by
  have e : (fun t => (cut u t : ℂ) • F t) =
      fun t => (Set.Ioc 0 u).indicator F t - (Set.Ioc u 0).indicator F t := by
    funext t
    by_cases h1 : t ∈ Set.Ioc 0 u <;> by_cases h2 : t ∈ Set.Ioc u 0 <;> simp [cut, h1, h2]
  rw [e, integral_sub ((hF 0 u).1.integrable_indicator measurableSet_Ioc)
    ((hF 0 u).2.integrable_indicator measurableSet_Ioc), integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc, intervalIntegral]

/-- For a fixed time `t ≠ 0` the cut gives the tail of the kernel. -/
theorem integral_mul_cut {t : ℝ} (ht : t ≠ 0) : ∫ u, ν u * (cut u t : ℂ) = kernelTail ν t := by
  rcases lt_or_gt_of_ne ht with h | h
  · have e : (fun u => ν u * (cut u t : ℂ)) = (Set.Iio t).indicator fun u => -ν u := by
      funext u
      have h1 : t ∉ Set.Ioc 0 u := fun hh => absurd hh.1 (not_lt.mpr h.le)
      by_cases h2 : u < t
      · simp [cut, h1, h2, h.le]
      · simp [cut, h1, h2]
    rw [e, integral_indicator measurableSet_Iio, integral_neg, kernelTail_of_neg h]
  · have e : (fun u => ν u * (cut u t : ℂ)) = (Set.Ici t).indicator ν := by
      funext u
      have h1 : t ∉ Set.Ioc u 0 := fun hh => absurd hh.2 (not_le.mpr h)
      by_cases h2 : t ≤ u
      · simp [cut, h1, h2, h]
      · simp [cut, h1, h2]
    rw [e, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, kernelTail_of_nonneg h.le]

theorem abs_cut_le (u t : ℝ) : |cut u t| ≤ 1 := by
  unfold cut
  by_cases h1 : t ∈ Set.Ioc 0 u <;> by_cases h2 : t ∈ Set.Ioc u 0 <;> simp [h1, h2]

theorem cut_eq_zero {u t : ℝ} (h : t ∉ Set.uIoc 0 u) : cut u t = 0 := by
  rw [Set.uIoc, Set.mem_Ioc, not_and_or, not_lt, not_le] at h
  have h1 : t ∉ Set.Ioc 0 u := fun hh => by
    rcases h with h | h
    · exact absurd hh.1 (not_lt.mpr (h.trans (min_le_left _ _)))
    · exact absurd hh.2 (not_le.mpr ((le_max_right _ _).trans_lt h))
  have h2 : t ∉ Set.Ioc u 0 := fun hh => by
    rcases h with h | h
    · exact absurd hh.1 (not_lt.mpr (h.trans (min_le_right _ _)))
    · exact absurd hh.2 (not_le.mpr ((le_max_left _ _).trans_lt h))
  simp [cut, h1, h2]

end KernelMoments

/-- The order of integration in Eq. (87) inverted, for a bounded function of the time. -/
theorem integral_smul_primitive [CompleteSpace E] (hν : RapidKernel ν) {F : ℝ → E} (hF : Continuous F)
    {B : ℝ} (hB : ∀ t, ‖F t‖ ≤ B) :
    ∫ u, ν u • ∫ t in (0 : ℝ)..u, F t = ∫ t, kernelTail ν t • F t := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set G : ℝ → ℝ → E := fun u t => (ν u * (cut u t : ℂ)) • F t with hG
  have hGn : ∀ u t, ‖G u t‖ ≤ (Set.uIoc 0 u).indicator (fun _ => ‖ν u‖ * B) t := by
    intro u t
    by_cases h : t ∈ Set.uIoc 0 u
    · rw [Set.indicator_of_mem h, hG]
      simp only
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖ν u‖ * |cut u t| * ‖F t‖ ≤ ‖ν u‖ * 1 * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_cut_le u t) (norm_nonneg _)) (hB t)
              (norm_nonneg _) (by positivity)
        _ = ‖ν u‖ * B := by ring
    · rw [Set.indicator_of_notMem h, hG]
      simp [cut_eq_zero h]
  have hm : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) := by
    refine AEStronglyMeasurable.smul ?_ ?_
    · exact (hν.cont.comp continuous_fst).aestronglyMeasurable.mul
        (Complex.measurable_ofReal.comp measurable_cut).aestronglyMeasurable
    · exact (hF.comp continuous_snd).aestronglyMeasurable
  have hdom : ∀ u, Integrable ((Set.uIoc 0 u).indicator fun _ : ℝ => ‖ν u‖ * B) := fun u =>
    (integrableOn_const (by simp)).integrable_indicator measurableSet_uIoc
  have hu : ∀ u, Integrable (G u) := by
    intro u
    refine (hdom u).mono' ?_ (Eventually.of_forall fun t => hGn u t)
    refine AEStronglyMeasurable.smul ?_ hF.aestronglyMeasurable
    exact (measurable_const.mul (Complex.measurable_ofReal.comp
      (measurable_cut.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
  have hint : Integrable (Function.uncurry G) (volume.prod volume) := by
    rw [integrable_prod_iff hm]
    refine ⟨Eventually.of_forall hu, ?_⟩
    refine (hν.flow.moment.const_mul B).mono' hm.norm.integral_prod_right'
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ t, ‖Function.uncurry G (u, t)‖ ≤ ∫ t, (Set.uIoc 0 u).indicator (fun _ => ‖ν u‖ * B) t :=
          integral_mono (hu u).norm (hdom u) fun t => hGn u t
      _ = B * (‖ν u‖ * |u|) := by
          rw [integral_indicator measurableSet_uIoc, setIntegral_const, Measure.real, Real.volume_uIoc,
            sub_zero, ENNReal.toReal_ofReal (abs_nonneg u), smul_eq_mul]
          ring
  have h1 : ∀ u, ∫ t, G u t = ν u • ∫ t in (0 : ℝ)..u, F t := by
    intro u
    rw [← integral_cut_smul u fun a b => hF.intervalIntegrable a b, ← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp only [hG, mul_smul])
  have h2 : ∀ᵐ t : ℝ, ∫ u, G u t = kernelTail ν t • F t := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
    rw [← integral_mul_cut ht]
    exact integral_smul_const (fun u => ν u * (cut u t : ℂ)) (F t)
  calc ∫ u, ν u • ∫ t in (0 : ℝ)..u, F t = ∫ u, ∫ t, G u t := by simp only [h1]
    _ = ∫ t, ∫ u, G u t := integral_integral_swap hint
    _ = _ := integral_congr_ae h2

end Fubini

section Moments

section Flow
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The generators of Eq. (87) with the order of integration inverted. -/
theorem flowGen_eq_integral {ν : ℝ → ℂ} (hν : RapidKernel ν) {K : Matrix n n ℂ} (hK : K.IsHermitian)
    (P : Matrix n n ℂ) : flowGen ν K P = (-Complex.I) • ∫ t, kernelTail ν t • evo K t P := by
  rw [flowGen]
  congr 1
  exact integral_smul_primitive hν (continuous_evo K P) fun t => (norm_evo hK t P).le

end Flow

/-! ### Moments on cells -/

/-- The sign of a half-line of times: `1` for `true` and `-1` for `false`. -/
def timeSign (σ : Bool) : ℝ := if σ then 1 else -1

@[simp] theorem timeSign_true : timeSign true = 1 := rfl
@[simp] theorem timeSign_false : timeSign false = -1 := rfl

theorem timeSign_mul_self (σ : Bool) : timeSign σ * timeSign σ = 1 := by cases σ <;> simp

theorem abs_timeSign (σ : Bool) : |timeSign σ| = 1 := by cases σ <;> simp

/-- The moment of order `m` of the tail of a kernel over the cell `±[k a, (k + 1) a)` of the time. -/
def kernelMoment (ν : ℝ → ℂ) (a : ℝ) (σ : Bool) (k m : ℕ) : ℂ :=
  ∫ v in (0 : ℝ)..a, kernelTail ν (timeSign σ * (k * a + v)) *
    (((timeSign σ * v) ^ m / m.factorial : ℝ) : ℂ)

/-- The bound for a moment without the constant of the kernel. -/
def momentWeight (a : ℝ) (k m : ℕ) : ℝ :=
  a ^ (m + 1) / (m + 1).factorial * Real.exp (-(2 / 5) * Real.exp (k * a))

variable {ν : ℝ → ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem momentWeight_nonneg {a : ℝ} (ha : 0 ≤ a) (k m : ℕ) : 0 ≤ momentWeight a k m := by
  unfold momentWeight; positivity

namespace KernelMoments

theorem norm_moment_integrand_le (hν : RapidKernel ν) {a : ℝ} (ha : 0 ≤ a) (σ : Bool) (k m : ℕ) {v : ℝ}
    (hv : 0 ≤ v) :
    ‖kernelTail ν (timeSign σ * (k * a + v)) * (((timeSign σ * v) ^ m / m.factorial : ℝ) : ℂ)‖ ≤
      tailConst * Real.exp (-(2 / 5) * Real.exp (k * a)) / m.factorial * v ^ m := by
  have h1 := norm_kernelTail_le_strong hν (timeSign σ * (k * a + v))
  have h2 : (0 : ℝ) ≤ k * a := by positivity
  rw [abs_mul, abs_timeSign, one_mul, abs_of_nonneg (by linarith)] at h1
  have h3 : ‖(((timeSign σ * v) ^ m / m.factorial : ℝ) : ℂ)‖ = v ^ m / m.factorial := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_timeSign, one_mul,
      abs_of_nonneg hv, abs_of_nonneg (Nat.cast_nonneg _)]
  have h4 : Real.exp (-(2 / 5) * Real.exp (k * a + v)) ≤ Real.exp (-(2 / 5) * Real.exp (k * a)) := by
    apply Real.exp_le_exp.mpr
    have := Real.exp_le_exp.mpr (by linarith : (k : ℝ) * a ≤ k * a + v)
    linarith
  rw [norm_mul, h3]
  calc ‖kernelTail ν (timeSign σ * (k * a + v))‖ * (v ^ m / m.factorial)
      ≤ tailConst * Real.exp (-(2 / 5) * Real.exp (k * a)) * (v ^ m / m.factorial) :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h4 tailConst_pos.le))
          (by positivity)
    _ = _ := by ring

theorem integral_majorant {a : ℝ} (k m : ℕ) :
    ∫ v in (0 : ℝ)..a, tailConst * Real.exp (-(2 / 5) * Real.exp (k * a)) / m.factorial * v ^ m =
      tailConst * momentWeight a k m := by
  rw [intervalIntegral.integral_const_mul, integral_pow, momentWeight, Nat.factorial_succ]
  have h1 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem integral_norm_moment_le (hν : RapidKernel ν) {a : ℝ} (ha : 0 ≤ a) (σ : Bool) (k m : ℕ) :
    ∫ v in (0 : ℝ)..a, ‖kernelTail ν (timeSign σ * (k * a + v)) *
      (((timeSign σ * v) ^ m / m.factorial : ℝ) : ℂ)‖ ≤ tailConst * momentWeight a k m := by
  rw [← integral_majorant]
  have hi : IntervalIntegrable (fun v : ℝ => tailConst * Real.exp (-(2 / 5) * Real.exp (k * a)) /
      m.factorial * v ^ m) volume 0 a := Continuous.intervalIntegrable (by fun_prop) 0 a
  have h := intervalIntegral.norm_integral_le_of_norm_le ha (f := fun v : ℝ =>
    ‖kernelTail ν (timeSign σ * (k * a + v)) * (((timeSign σ * v) ^ m / m.factorial : ℝ) : ℂ)‖)
    (Eventually.of_forall fun v hv => by
      rw [norm_norm]; exact norm_moment_integrand_le hν ha σ k m hv.1.le) hi
  exact (Real.le_norm_self _).trans h

end KernelMoments
open KernelMoments

/-- The moment bound, with the exponent `2/5`. -/
theorem norm_kernelMoment_le_strong (hν : RapidKernel ν) {a : ℝ} (ha : 0 ≤ a) (σ : Bool) (k m : ℕ) :
    ‖kernelMoment ν a σ k m‖ ≤ tailConst * momentWeight a k m :=
  (intervalIntegral.norm_integral_le_integral_norm ha).trans (integral_norm_moment_le hν ha σ k m)

/-- The moment bound. -/
theorem norm_kernelMoment_le (hν : RapidKernel ν) {a : ℝ} (ha : 0 ≤ a) (σ : Bool) (k m : ℕ) :
    ‖kernelMoment ν a σ k m‖ ≤
      tailConst * (a ^ (m + 1) / (m + 1).factorial) * Real.exp (-(Real.exp (k * a)) / 5) := by
  refine (norm_kernelMoment_le_strong hν ha σ k m).trans ?_
  rw [momentWeight, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg tailConst_pos.le (by positivity))
  have := Real.exp_pos (k * a)
  linarith

end Moments

section Cells

variable {ν : ℝ → ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace KernelMoments

/-! ### One word on its cell -/

/-- An integral over a cell `±[k a, (k + 1) a)`. -/
theorem integral_cell {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : ℝ → G) {a : ℝ}
    (ha : 0 ≤ a) (σ : Bool) (k : ℕ) :
    ∫ t, (Set.Ico (k * a) (k * a + a)).indicator g (timeSign σ * t) =
      ∫ v in (0 : ℝ)..a, g (k * a + v) := by
  have h1 : ∫ t, (Set.Ico (k * a) (k * a + a)).indicator g (timeSign σ * t) =
      ∫ t, (Set.Ico (k * a) (k * a + a)).indicator g t := by
    cases σ
    · simp only [timeSign_false, neg_one_mul]
      exact integral_neg_eq_self _ volume
    · simp only [timeSign_true, one_mul]
  rw [h1, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_left, add_zero]

/-- The integrand of one word as a function of `s = |t|`. -/
def cellTerm (ν : ℝ → ℂ) (a : ℝ) (σ : Bool) (k m : ℕ) (x : E) (s : ℝ) : E :=
  (kernelTail ν (timeSign σ * s) * (((timeSign σ * (s - k * a)) ^ m / m.factorial : ℝ) : ℂ)) • x

/-- The integrand of one word as a function of the time. -/
def cellFun (ν : ℝ → ℂ) (a : ℝ) (σ : Bool) (k m : ℕ) (x : E) (t : ℝ) : E :=
  (Set.Ico (k * a) (k * a + a)).indicator (cellTerm ν a σ k m x) (timeSign σ * t)

theorem cellTerm_add (a : ℝ) (σ : Bool) (k m : ℕ) (x : E) (v : ℝ) :
    cellTerm ν a σ k m x (k * a + v) = (kernelTail ν (timeSign σ * (k * a + v)) *
      (((timeSign σ * v) ^ m / m.factorial : ℝ) : ℂ)) • x := by
  rw [cellTerm, add_sub_cancel_left]

theorem integral_cellFun [CompleteSpace E] {a : ℝ} (ha : 0 ≤ a) (σ : Bool) (k m : ℕ) (x : E) :
    ∫ t, cellFun ν a σ k m x t = kernelMoment ν a σ k m • x := by
  simp only [cellFun]
  rw [integral_cell _ ha, kernelMoment]
  simp only [cellTerm_add]
  exact intervalIntegral.integral_smul_const _ x

theorem integral_norm_cellFun_le (hν : RapidKernel ν) {a : ℝ} (ha : 0 ≤ a) (σ : Bool) (k m : ℕ) (x : E) :
    ∫ t, ‖cellFun ν a σ k m x t‖ ≤ tailConst * momentWeight a k m * ‖x‖ := by
  have e : (fun t => ‖cellFun ν a σ k m x t‖) = fun t =>
      (Set.Ico (k * a) (k * a + a)).indicator (fun s => ‖cellTerm ν a σ k m x s‖) (timeSign σ * t) := by
    funext t
    rw [cellFun, norm_indicator_eq_indicator_norm]
  rw [e, integral_cell _ ha]
  simp only [cellTerm_add, norm_smul]
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (integral_norm_moment_le hν ha σ k m) (norm_nonneg _)

theorem integrable_cellFun (hν : RapidKernel ν) (a : ℝ) (σ : Bool) (k m : ℕ) (x : E) :
    Integrable (cellFun ν a σ k m x) := by
  have h1 : Integrable fun s => kernelTail ν (timeSign σ * s) := by
    cases σ
    · simpa using (integrable_kernelTail hν).comp_neg
    · simpa using integrable_kernelTail hν
  have h2 : IntegrableOn (cellTerm ν a σ k m x) (Set.Ico (k * a) (k * a + a)) := by
    refine Integrable.smul_const ?_ x
    exact (h1.integrableOn.mul_continuousOn (Continuous.continuousOn (by fun_prop)) isCompact_Icc).mono_set
      Set.Ico_subset_Icc_self
  have h3 := h2.integrable_indicator measurableSet_Ico
  unfold cellFun
  cases σ
  · simpa using h3.comp_neg
  · simpa using h3

/-- Each time `t ≠ 0` lies in one cell. -/
theorem mem_cell_iff {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ≠ 0) (σ : Bool) (k : ℕ) :
    timeSign σ * t ∈ Set.Ico (k * a) (k * a + a) ↔ σ = decide (0 < t) ∧ k = ⌊|t| / a⌋₊ := by
  have h0 : (0 : ℝ) ≤ |t| / a := by positivity
  have h1 : k = ⌊|t| / a⌋₊ ↔ |t| ∈ Set.Ico (k * a) (k * a + a) := by
    rw [eq_comm, Nat.floor_eq_iff h0, le_div_iff₀ ha, div_lt_iff₀ ha, Set.mem_Ico, add_mul, one_mul]
  have h2 : (0 : ℝ) ≤ k * a := by positivity
  rw [h1]
  rcases lt_or_gt_of_ne ht with h | h
  · rw [abs_of_neg h]
    cases σ
    · simp [not_lt.mpr h.le]
    · simp only [timeSign_true, one_mul, Set.mem_Ico]
      constructor
      · intro hh; linarith [hh.1]
      · intro hh; simp [not_lt.mpr h.le] at hh
  · rw [abs_of_pos h]
    cases σ
    · simp only [timeSign_false, neg_one_mul, Set.mem_Ico]
      constructor
      · intro hh; linarith [hh.1]
      · intro hh; simp [h] at hh
    · simp [h]

end KernelMoments

end Cells

section Assembly

variable {ν : ℝ → ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace KernelMoments

theorem timeSign_decide_mul {t : ℝ} (ht : t ≠ 0) : timeSign (decide (0 < t)) * t = |t| := by
  rcases lt_or_gt_of_ne ht with h | h
  · simp [not_lt.mpr h.le, abs_of_neg h]
  · simp [h, abs_of_pos h]

/-- The integrand of one word at the time `t`. -/
theorem cellFun_eq {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ≠ 0) (σ : Bool) (k m : ℕ) (x : E) :
    cellFun ν a σ k m x t = if σ = decide (0 < t) ∧ k = ⌊|t| / a⌋₊ then kernelTail ν t •
      (((timeSign (decide (0 < t)) * (|t| - ⌊|t| / a⌋₊ * a)) ^ m / m.factorial : ℝ) : ℂ) • x else 0 := by
  rw [cellFun]
  split_ifs with h
  · rw [Set.indicator_of_mem ((mem_cell_iff ha ht σ k).mpr h), cellTerm, h.1, h.2, ← mul_assoc,
      timeSign_mul_self, one_mul, timeSign_decide_mul ht, mul_smul]
  · exact Set.indicator_of_notMem (fun hh => h ((mem_cell_iff ha ht σ k).mp hh)) _

end KernelMoments
open KernelMoments

variable [CompleteSpace E]

/-- **Assembly over words.** Let the words `j` have a sign `sg j`, a cell `cell j` and a degree `deg j`. If on
every cell `F` is the sum of `(±v)^(deg j)/(deg j)! • c j` over the words of this cell, where `v` is the time
from the start of the cell, then the integral of `F` against the tail of the kernel is the sum over all words,
each with its moment. -/
theorem hasSum_kernelMoment_words {J : Type*} [Countable J] (hν : RapidKernel ν) {a : ℝ} (ha : 0 < a)
    (sg : J → Bool) (cell deg : J → ℕ) {F : ℝ → E} {c : J → E}
    (hF : ∀ (σ : Bool) (k : ℕ), ∀ v ∈ Set.Ico 0 a, F (timeSign σ * (k * a + v)) =
      ∑' j : {j // sg j = σ ∧ cell j = k},
        (((timeSign σ * v) ^ deg j.1 / (deg j.1).factorial : ℝ) : ℂ) • c j.1)
    (hs : Summable fun j => momentWeight a (cell j) (deg j) * ‖c j‖) :
    HasSum (fun j => kernelMoment ν a (sg j) (cell j) (deg j) • c j) (∫ t, kernelTail ν t • F t) := by
  have h0 : Summable fun j => ∫ t, ‖cellFun ν a (sg j) (cell j) (deg j) (c j) t‖ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun t => norm_nonneg _)
      (fun j => (integral_norm_cellFun_le hν ha.le _ _ _ _).trans_eq (mul_assoc _ _ _))
      (hs.mul_left tailConst)
  have h1 := hasSum_integral_of_summable_integral_norm
    (fun j => integrable_cellFun hν a (sg j) (cell j) (deg j) (c j)) h0
  simp only [integral_cellFun ha.le] at h1
  have h2 : ∀ᵐ t : ℝ, ∑' j, cellFun ν a (sg j) (cell j) (deg j) (c j) t = kernelTail ν t • F t := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
    set σ := decide (0 < t) with hσ
    set k := ⌊|t| / a⌋₊ with hk
    have hmem := (mem_cell_iff ha ht σ k).mpr ⟨hσ, hk⟩
    rw [hσ, timeSign_decide_mul ht] at hmem
    have hv : |t| - k * a ∈ Set.Ico 0 a := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hFt := hF σ k _ hv
    have e : timeSign σ * (k * a + (|t| - k * a)) = t := by
      rw [add_sub_cancel, hσ, ← timeSign_decide_mul ht, ← mul_assoc, timeSign_mul_self, one_mul]
    rw [e] at hFt
    rw [hFt, ← tsum_const_smul'']
    have h3 : ∀ j, cellFun ν a (sg j) (cell j) (deg j) (c j) t =
        {j | sg j = σ ∧ cell j = k}.indicator (fun j => kernelTail ν t •
          (((timeSign σ * (|t| - k * a)) ^ deg j / (deg j).factorial : ℝ) : ℂ) • c j) j := by
      intro j
      rw [cellFun_eq ha ht, ← hσ, ← hk]
      by_cases h : sg j = σ ∧ cell j = k
      · rw [if_pos h, Set.indicator_of_mem (show j ∈ {j | sg j = σ ∧ cell j = k} from h)]
      · rw [if_neg h, Set.indicator_of_notMem (show j ∉ {j | sg j = σ ∧ cell j = k} from h)]
    simp only [h3]
    exact (tsum_subtype {j | sg j = σ ∧ cell j = k} fun j => kernelTail ν t •
      (((timeSign σ * (|t| - k * a)) ^ deg j / (deg j).factorial : ℝ) : ℂ) • c j).symm
  rwa [integral_congr_ae h2] at h1

/-- **Assembly over cells and powers.** If `F (±(k a + v)) = ∑ m, (±v)^m/m! • c σ k m` for `0 ≤ v < a`, then
`∫ g F` is the sum of the moments of the tail `g` with the coefficients `c`. -/
theorem hasSum_kernelMoment (hν : RapidKernel ν) {a : ℝ} (ha : 0 < a) {F : ℝ → E} {c : Bool → ℕ → ℕ → E}
    (hF : ∀ (σ : Bool) (k : ℕ), ∀ v ∈ Set.Ico 0 a, F (timeSign σ * (k * a + v)) =
      ∑' m : ℕ, (((timeSign σ * v) ^ m / m.factorial : ℝ) : ℂ) • c σ k m)
    (hs : Summable fun p : Bool × ℕ × ℕ => momentWeight a p.2.1 p.2.2 * ‖c p.1 p.2.1 p.2.2‖) :
    HasSum (fun p : Bool × ℕ × ℕ => kernelMoment ν a p.1 p.2.1 p.2.2 • c p.1 p.2.1 p.2.2)
      (∫ t, kernelTail ν t • F t) := by
  refine hasSum_kernelMoment_words hν ha (fun p : Bool × ℕ × ℕ => p.1) (fun p => p.2.1) (fun p => p.2.2)
    (c := fun p => c p.1 p.2.1 p.2.2) (fun σ k v hv => ?_) hs
  rw [hF σ k v hv]
  let e : ℕ ≃ {p : Bool × ℕ × ℕ // p.1 = σ ∧ p.2.1 = k} :=
    { toFun := fun m => ⟨(σ, k, m), rfl, rfl⟩
      invFun := fun p => p.1.2.2
      left_inv := fun m => rfl
      right_inv := by
        rintro ⟨⟨s, l, m⟩, h1, h2⟩
        simp only at h1 h2
        subst h1; subst h2
        rfl }
  exact e.tsum_eq (fun p : {p : Bool × ℕ × ℕ // p.1 = σ ∧ p.2.1 = k} =>
    (((timeSign σ * v) ^ p.1.2.2 / p.1.2.2.factorial : ℝ) : ℂ) • c p.1.1 p.1.2.1 p.1.2.2)

end Assembly

section Growth

variable {ν : ℝ → ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace KernelMoments

/-! ### Sums over the cells and the powers -/

theorem summable_powers {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    Summable (fun m : ℕ => a ^ (m + 1) / (m + 1).factorial * r ^ m) ∧
      ∑' m : ℕ, a ^ (m + 1) / (m + 1).factorial * r ^ m ≤ a * Real.exp (a * r) := by
  have h1 : HasSum (fun m : ℕ => a * ((a * r) ^ m / m.factorial)) (a * Real.exp (a * r)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (a * r)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_left a
  have h2 : ∀ m : ℕ, a ^ (m + 1) / (m + 1).factorial * r ^ m ≤ a * ((a * r) ^ m / m.factorial) := by
    intro m
    have h3 : (m.factorial : ℝ) ≤ (m + 1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ m)
    have h4 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    calc a ^ (m + 1) / (m + 1).factorial * r ^ m ≤ a ^ (m + 1) / m.factorial * r ^ m :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) h4 h3) (by positivity)
      _ = _ := by rw [mul_pow, pow_succ]; ring
  have h5 : Summable fun m : ℕ => a ^ (m + 1) / (m + 1).factorial * r ^ m :=
    Summable.of_nonneg_of_le (fun m => by positivity) h2 h1.summable
  exact ⟨h5, (h5.tsum_le_tsum h2 h1.summable).trans_eq h1.tsum_eq⟩

theorem summable_cells {a : ℝ} (ha : 0 < a) (k₀ : ℕ) :
    Summable (fun k : ℕ => if k₀ ≤ k then Real.exp (-(1 / 5) * Real.exp (k * a)) else 0) ∧
      ∑' k : ℕ, (if k₀ ≤ k then Real.exp (-(1 / 5) * Real.exp (k * a)) else 0) ≤
        (1 + 5 / a) * Real.exp (-(1 / 5) * Real.exp (k₀ * a)) := by
  set f : ℕ → ℝ := fun k => if k₀ ≤ k then Real.exp (-(1 / 5) * Real.exp (k * a)) else 0 with hf
  set q := Real.exp (-(a / 5)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hinj : Function.Injective fun j : ℕ => k₀ + j := fun i j h => Nat.add_left_cancel h
  have hsupp : Function.support f ⊆ Set.range fun j : ℕ => k₀ + j := by
    intro k hk
    by_cases h : k₀ ≤ k
    · exact ⟨k - k₀, by simp only; omega⟩
    · exact absurd (if_neg h) hk
  have h1 : ∀ j : ℕ, f (k₀ + j) ≤ Real.exp (-(1 / 5) * Real.exp (k₀ * a)) * q ^ j := by
    intro j
    simp only [hf, if_pos (Nat.le_add_right k₀ j)]
    rw [hq, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h2 : Real.exp (((k₀ + j : ℕ) : ℝ) * a) = Real.exp (k₀ * a) * Real.exp (j * a) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have h3 := Real.add_one_le_exp ((j : ℝ) * a)
    have h4 : 1 ≤ Real.exp ((k₀ : ℝ) * a) := Real.one_le_exp (by positivity)
    have h5 : (0 : ℝ) ≤ j * a := by positivity
    rw [h2]
    nlinarith
  have h6 : HasSum (fun j : ℕ => Real.exp (-(1 / 5) * Real.exp (k₀ * a)) * q ^ j)
      (Real.exp (-(1 / 5) * Real.exp (k₀ * a)) * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0.le hq1).mul_left _
  have h7 : Summable fun j : ℕ => f (k₀ + j) :=
    Summable.of_nonneg_of_le (fun j => by simp only [hf]; split_ifs <;> positivity) h1 h6.summable
  have h8 : Summable f := (hinj.summable_iff fun k hk => by
    by_contra h
    exact hk (hsupp h)).mp h7
  refine ⟨h8, ?_⟩
  rw [← hinj.tsum_eq hsupp]
  refine ((h7.tsum_le_tsum h1 h6.summable).trans_eq h6.tsum_eq).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  -- `1 / (1 - e^{-y}) ≤ 1 + 1 / y`
  have h9 : 1 + a / 5 ≤ q⁻¹ := by
    rw [hq, ← Real.exp_neg, neg_neg]
    linarith [Real.add_one_le_exp (a / 5)]
  have h10 : q * (1 + a / 5) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h9 hq0.le
    rwa [mul_inv_cancel₀ hq0.ne'] at this
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  have h11 : (1 + 5 / a) * (1 - q) = (1 + 5 / a) - (5 / a) * (q * (1 + a / 5)) := by
    field_simp
    ring
  rw [h11]
  have := mul_le_mul_of_nonneg_left h10 (by positivity : (0 : ℝ) ≤ 5 / a)
  linarith

/-- The majorant of all words with `k ≥ k₀`. -/
theorem summable_majorant {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (k₀ : ℕ) :
    Summable (fun p : Bool × ℕ × ℕ => (if k₀ ≤ p.2.1 then Real.exp (-(1 / 5) * Real.exp (p.2.1 * a)) else 0) *
      (a ^ (p.2.2 + 1) / (p.2.2 + 1).factorial * r ^ p.2.2)) ∧
      ∑' p : Bool × ℕ × ℕ, (if k₀ ≤ p.2.1 then Real.exp (-(1 / 5) * Real.exp (p.2.1 * a)) else 0) *
        (a ^ (p.2.2 + 1) / (p.2.2 + 1).factorial * r ^ p.2.2) ≤
        2 * (a + 5) * Real.exp (a * r) * Real.exp (-(1 / 5) * Real.exp (k₀ * a)) := by
  obtain ⟨c1, c2⟩ := summable_cells ha k₀
  obtain ⟨p1, p2⟩ := summable_powers ha.le hr
  set x : ℕ → ℝ := fun k => if k₀ ≤ k then Real.exp (-(1 / 5) * Real.exp (k * a)) else 0 with hx
  set y : ℕ → ℝ := fun m => a ^ (m + 1) / (m + 1).factorial * r ^ m with hy
  have hx0 : ∀ k, 0 ≤ x k := fun k => by simp only [hx]; split_ifs <;> positivity
  have hy0 : ∀ m, 0 ≤ y m := fun m => by simp only [hy]; positivity
  have h1 : Summable fun q : ℕ × ℕ => x q.1 * y q.2 := c1.mul_of_nonneg p1 hx0 hy0
  have h2 : HasSum (fun q : ℕ × ℕ => x q.1 * y q.2) ((∑' k, x k) * ∑' m, y m) := c1.hasSum.mul p1.hasSum h1
  have h3 : HasSum (fun p : Bool × ℕ × ℕ => x p.2.1 * y p.2.2) (2 * ((∑' k, x k) * ∑' m, y m)) := by
    have h4 : HasSum (fun _ : Bool => (1 : ℝ)) 2 := by
      have := hasSum_fintype (fun _ : Bool => (1 : ℝ))
      simpa using this
    have h5 : Summable fun p : Bool × ℕ × ℕ => (1 : ℝ) * (x p.2.1 * y p.2.2) :=
      h4.summable.mul_of_nonneg h1 (fun _ => zero_le_one) fun q => mul_nonneg (hx0 _) (hy0 _)
    simpa only [one_mul] using h4.mul h2 h5
  refine ⟨h3.summable, h3.tsum_eq.trans_le ?_⟩
  have h6 : (∑' k, x k) * ∑' m, y m ≤
      ((1 + 5 / a) * Real.exp (-(1 / 5) * Real.exp (k₀ * a))) * (a * Real.exp (a * r)) :=
    mul_le_mul c2 p2 (tsum_nonneg hy0) (by positivity)
  refine (mul_le_mul_of_nonneg_left h6 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  field_simp

/-- A linear exponent is absorbed by the double exponential. -/
theorem mul_le_add_exp {b T : ℝ} (hb : 0 ≤ b) (hbT : 5 * b ≤ Real.exp T) (x : ℝ) :
    b * x ≤ b * T + 1 / 5 * Real.exp x := by
  rcases le_total x T with h | h
  · have := mul_le_mul_of_nonneg_left h hb
    have := Real.exp_pos x
    linarith
  · have h1 := Real.add_one_le_exp (x - T)
    have h2 : Real.exp x = Real.exp T * Real.exp (x - T) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : 0 ≤ x - T := by linarith
    have h4 : 5 * b * (x - T) ≤ Real.exp T * Real.exp (x - T) :=
      mul_le_mul hbT (by linarith) h3 (Real.exp_pos _).le
    rw [h2]
    linarith

end KernelMoments
open KernelMoments

omit [NormedSpace ℂ E] in
/-- Coefficients that grow like `r^m e^{b k a}` satisfy the hypothesis of the theorems below. -/
theorem growth_of_exp {a B r b T : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hb : 0 ≤ b) (hbT : 5 * b ≤ Real.exp T)
    {c : Bool → ℕ → ℕ → E} (hc : ∀ σ k m, ‖c σ k m‖ ≤ B * r ^ m * Real.exp (b * (k * a))) (σ : Bool)
    (k m : ℕ) : ‖c σ k m‖ ≤ B * Real.exp (b * T) * r ^ m * Real.exp (1 / 5 * Real.exp (k * a)) := by
  refine (hc σ k m).trans ?_
  have h := Real.exp_le_exp.mpr (mul_le_add_exp hb hbT (k * a))
  rw [Real.exp_add] at h
  calc B * r ^ m * Real.exp (b * (k * a))
      ≤ B * r ^ m * (Real.exp (b * T) * Real.exp (1 / 5 * Real.exp (k * a))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

section Growth
variable (hν : RapidKernel ν) {a B r : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hr : 0 ≤ r) {c : Bool → ℕ → ℕ → E}
  (hc : ∀ σ k m, ‖c σ k m‖ ≤ B * r ^ m * Real.exp (1 / 5 * Real.exp (k * a)))
include ha hc

namespace KernelMoments

omit [NormedSpace ℂ E] in
theorem weight_le (p : Bool × ℕ × ℕ) (k₀ : ℕ) :
    (if k₀ ≤ p.2.1 then momentWeight a p.2.1 p.2.2 * ‖c p.1 p.2.1 p.2.2‖ else 0) ≤
      B * ((if k₀ ≤ p.2.1 then Real.exp (-(1 / 5) * Real.exp (p.2.1 * a)) else 0) *
        (a ^ (p.2.2 + 1) / (p.2.2 + 1).factorial * r ^ p.2.2)) := by
  split_ifs with h
  · refine (mul_le_mul_of_nonneg_left (hc p.1 p.2.1 p.2.2) (momentWeight_nonneg ha.le _ _)).trans_eq ?_
    have e : Real.exp (-(2 / 5) * Real.exp (p.2.1 * a)) * Real.exp (1 / 5 * Real.exp (p.2.1 * a)) =
        Real.exp (-(1 / 5) * Real.exp (p.2.1 * a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [momentWeight, ← e]
    ring
  · simp

include hr

omit [NormedSpace ℂ E] in
theorem summable_weight (k₀ : ℕ) : Summable fun p : Bool × ℕ × ℕ =>
    if k₀ ≤ p.2.1 then momentWeight a p.2.1 p.2.2 * ‖c p.1 p.2.1 p.2.2‖ else 0 :=
  Summable.of_nonneg_of_le (fun p => by
      split_ifs
      · exact mul_nonneg (momentWeight_nonneg ha.le _ _) (norm_nonneg _)
      · exact le_rfl)
    (fun p => weight_le ha hc p k₀) ((summable_majorant ha hr k₀).1.mul_left B)

end KernelMoments
include hr

omit [NormedSpace ℂ E] in
/-- The hypothesis of `hasSum_kernelMoment` for coefficients that grow at most like `r^m exp (e^{k a}/5)`. -/
theorem summable_momentWeight : Summable fun p : Bool × ℕ × ℕ =>
    momentWeight a p.2.1 p.2.2 * ‖c p.1 p.2.1 p.2.2‖ := by
  simpa using summable_weight ha hr hc 0

include hν hB

omit [NormedSpace ℂ E] in
/-- **The tail of the assembly.** The words with a time beyond `k₀ a` have total weight at most a constant
times `exp (-e^{k₀ a}/5)`. The constant is uniform in the step `a ≤ 1`. -/
theorem tsum_kernelMoment_tail_le (k₀ : ℕ) :
    Summable (fun p : Bool × ℕ × ℕ =>
      if k₀ ≤ p.2.1 then ‖kernelMoment ν a p.1 p.2.1 p.2.2‖ * ‖c p.1 p.2.1 p.2.2‖ else 0) ∧
    ∑' p : Bool × ℕ × ℕ, (if k₀ ≤ p.2.1 then ‖kernelMoment ν a p.1 p.2.1 p.2.2‖ * ‖c p.1 p.2.1 p.2.2‖
      else 0) ≤
      tailConst * B * (2 * (a + 5)) * Real.exp (a * r) * Real.exp (-(1 / 5) * Real.exp (k₀ * a)) := by
  have h1 : ∀ p : Bool × ℕ × ℕ,
      (if k₀ ≤ p.2.1 then ‖kernelMoment ν a p.1 p.2.1 p.2.2‖ * ‖c p.1 p.2.1 p.2.2‖ else 0) ≤
      tailConst * (B * ((if k₀ ≤ p.2.1 then Real.exp (-(1 / 5) * Real.exp (p.2.1 * a)) else 0) *
        (a ^ (p.2.2 + 1) / (p.2.2 + 1).factorial * r ^ p.2.2))) := by
    intro p
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_le ha hc p k₀) tailConst_pos.le)
    split_ifs with h
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_kernelMoment_le_strong hν ha.le _ _ _) (norm_nonneg _)
    · simp
  obtain ⟨m1, m2⟩ := summable_majorant ha hr k₀
  have h2 := (m1.mul_left B).mul_left tailConst
  have h3 : Summable fun p : Bool × ℕ × ℕ =>
      if k₀ ≤ p.2.1 then ‖kernelMoment ν a p.1 p.2.1 p.2.2‖ * ‖c p.1 p.2.1 p.2.2‖ else 0 :=
    Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) h1 h2
  refine ⟨h3, (h3.tsum_le_tsum h1 h2).trans ?_⟩
  rw [tsum_mul_left, tsum_mul_left]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m2 hB) tailConst_pos.le
  refine h4.trans_eq ?_
  ring

variable [CompleteSpace E]

/-- **Truncation of the time.** The integral against the tail of the kernel, up to the error of
`tsum_kernelMoment_tail_le`, is the sum over the cells below `k₀`. -/
theorem norm_integral_sub_sum_le {F : ℝ → E}
    (hF : ∀ (σ : Bool) (k : ℕ), ∀ v ∈ Set.Ico 0 a, F (timeSign σ * (k * a + v)) =
      ∑' m : ℕ, (((timeSign σ * v) ^ m / m.factorial : ℝ) : ℂ) • c σ k m) (k₀ : ℕ) :
    ‖(∫ t, kernelTail ν t • F t) -
      ∑ σ : Bool, ∑ k ∈ range k₀, ∑' m : ℕ, kernelMoment ν a σ k m • c σ k m‖ ≤
      tailConst * B * (2 * (a + 5)) * Real.exp (a * r) * Real.exp (-(1 / 5) * Real.exp (k₀ * a)) := by
  set u : Bool × ℕ × ℕ → E := fun p => kernelMoment ν a p.1 p.2.1 p.2.2 • c p.1 p.2.1 p.2.2 with hu
  have hI : HasSum u (∫ t, kernelTail ν t • F t) :=
    hasSum_kernelMoment hν ha hF (summable_momentWeight ha hr hc)
  obtain ⟨t1, t2⟩ := tsum_kernelMoment_tail_le hν ha hB hr hc k₀
  -- the words beyond and below `k₀`
  set v : Bool × ℕ × ℕ → E := fun p => if k₀ ≤ p.2.1 then u p else 0 with hv
  set w : Bool × ℕ × ℕ → E := fun p => if k₀ ≤ p.2.1 then 0 else u p with hw
  have nv : ∀ p, ‖v p‖ =
      if k₀ ≤ p.2.1 then ‖kernelMoment ν a p.1 p.2.1 p.2.2‖ * ‖c p.1 p.2.1 p.2.2‖ else 0 := by
    intro p
    simp only [hv, hu]
    split_ifs
    · rw [norm_smul]
    · rw [norm_zero]
  have sv : Summable v := by
    refine Summable.of_norm ?_
    simpa only [nv] using t1
  have huvw : u = fun p => v p + w p := by
    funext p
    simp only [hv, hw]
    split_ifs <;> simp
  have sw : Summable w := by
    have h := hI.summable.sub sv
    refine h.congr fun p => ?_
    rw [huvw]
    simp
  have e1 : (∫ t, kernelTail ν t • F t) = ∑' p, v p + ∑' p, w p := by
    rw [← hI.tsum_eq, huvw, sv.tsum_add sw]
  have e2 : ∑' p, w p = ∑ σ : Bool, ∑ k ∈ range k₀, ∑' m : ℕ, kernelMoment ν a σ k m • c σ k m := by
    rw [sw.tsum_prod, tsum_fintype]
    refine sum_congr rfl fun σ _ => ?_
    rw [(sw.prod_factor σ).tsum_prod, tsum_eq_sum (s := range k₀) fun k hk => ?_]
    · refine sum_congr rfl fun k hk => tsum_congr fun m => ?_
      simp only [hw, hu, if_neg (not_le.mpr (mem_range.mp hk))]
    · simp only [hw, if_pos (not_lt.mp fun h => hk (mem_range.mpr h)), tsum_zero]
  rw [e1, e2, add_sub_cancel_right]
  refine (norm_tsum_le_tsum_norm (by simpa only [nv] using t1)).trans ?_
  simpa only [nv] using t2

end Growth

end Growth

section Taylor

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The commutator with `K`. -/
def adComm (K X : Matrix n n ℂ) : Matrix n n ℂ := K * X - X * K

theorem norm_adComm_iterate_le (K P : Matrix n n ℂ) (m : ℕ) :
    ‖(adComm K)^[m] P‖ ≤ ‖P‖ * (2 * ‖K‖) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', adComm]
    calc ‖K * (adComm K)^[m] P - (adComm K)^[m] P * K‖
        ≤ ‖K‖ * ‖(adComm K)^[m] P‖ + ‖(adComm K)^[m] P‖ * ‖K‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = 2 * ‖K‖ * ‖(adComm K)^[m] P‖ := by ring
      _ ≤ 2 * ‖K‖ * (‖P‖ * (2 * ‖K‖) ^ m) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [pow_succ]; ring

namespace KernelMoments

section Banach
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (L : X →L[ℂ] X) (x : X)

/-- `e^{t L} x`. -/
def expAt (t : ℝ) : X := NormedSpace.exp ((t : ℂ) • L) x

omit [CompleteSpace X] in
theorem expAt_zero : expAt L x 0 = x := by
  rw [expAt, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply]

theorem hasDerivAt_expAt (t : ℝ) : HasDerivAt (expAt L x) (L (expAt L x t)) t := by
  have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • L)) (L * NormedSpace.exp ((t : ℂ) • L)) (t : ℂ) :=
    hasDerivAt_exp_smul_const' L (t : ℂ)
  have h2 := (ContinuousLinearMap.apply ℂ X x).hasFDerivAt.comp_hasDerivAt (t : ℂ) h1
  haveI : IsScalarTower ℝ ℂ X := ⟨fun r z y => by rw [Complex.real_smul, SemigroupAction.mul_smul]; rfl⟩
  have h3 := h2.scomp t (Complex.ofRealCLM.hasDerivAt (x := t))
  rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h3
  exact h3

theorem hasSum_expAt (t : ℝ) :
    HasSum (fun m : ℕ => ((t ^ m / m.factorial : ℝ) : ℂ) • (L ^ m) x) (expAt L x t) := by
  have h := (ContinuousLinearMap.apply ℂ X x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • L))
  have e : (fun m : ℕ => ((t ^ m / m.factorial : ℝ) : ℂ) • (L ^ m) x) = fun m : ℕ =>
      ContinuousLinearMap.apply ℂ X x ((m.factorial : ℂ)⁻¹ • ((t : ℂ) • L) ^ m) := by
    funext m
    rw [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, smul_pow,
      ContinuousLinearMap.smul_apply, smul_smul]
    congr 1
    push_cast
    ring
  rw [e]
  exact h

end Banach

/-- `i [K, ·]` as a bounded operator. -/
def adL (K : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => Complex.I • adComm K X
      map_add' := fun X Y => by
        rw [adComm, adComm, adComm, Matrix.mul_add, Matrix.add_mul, ← smul_add]
        congr 1
        abel
      map_smul' := fun z X => by
        rw [adComm, adComm, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, RingHom.id_apply, smul_comm] }

omit [DecidableEq n] in
theorem adL_apply [DecidableEq n] (K X : Matrix n n ℂ) : adL K X = Complex.I • adComm K X := rfl

theorem adL_pow (K P : Matrix n n ℂ) (m : ℕ) :
    (adL K ^ m) P = Complex.I ^ m • (adComm K)^[m] P := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, adL_apply, Function.iterate_succ_apply',
      smul_smul, pow_succ]

theorem evo_eq_exp (K P : Matrix n n ℂ) (v : ℝ) : evo K v P = expAt (adL K) P v := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun s => evo K (-s) (expAt (adL K) P s)) 0 s := by
    intro s
    have h2 := hasDerivAt_evo_comp (H := K) (hasDerivAt_neg s) (hasDerivAt_expAt (adL K) P s)
    convert h2 using 1
    rw [adL_apply, adComm]
    have : (Complex.I * ((-1 : ℝ) : ℂ)) = -Complex.I := by push_cast; ring
    rw [this, neg_smul, add_neg_cancel, evo_map_zero]
  have h3 := eq_of_deriv_zero h1 v
  simp only [neg_zero, expAt_zero, evo_zero] at h3
  rw [← evo_evo_neg K v (expAt (adL K) P v), h3]

end KernelMoments
open KernelMoments

/-- The Taylor series of the real-time evolution in nested commutators. -/
theorem hasSum_evo (K P : Matrix n n ℂ) (v : ℝ) :
    HasSum (fun m : ℕ => ((v ^ m / m.factorial : ℝ) : ℂ) • Complex.I ^ m • (adComm K)^[m] P) (evo K v P) := by
  rw [evo_eq_exp]
  have h := hasSum_expAt (adL K) P v
  simp only [adL_pow] at h
  exact h

/-- The same series after an evolution for the time `s`. -/
theorem hasSum_evo_add (K P : Matrix n n ℂ) (s v : ℝ) :
    HasSum (fun m : ℕ => ((v ^ m / m.factorial : ℝ) : ℂ) • evo K s (Complex.I ^ m • (adComm K)^[m] P))
      (evo K (s + v) P) := by
  have h := (hasSum_evo K P v).map (evoLin K s).toAddMonoidHom (evoLin K s).continuous_of_finiteDimensional
  have e : ((evoLin K s).toAddMonoidHom ∘ fun m : ℕ =>
      ((v ^ m / m.factorial : ℝ) : ℂ) • Complex.I ^ m • (adComm K)^[m] P) =
      fun m : ℕ => ((v ^ m / m.factorial : ℝ) : ℂ) • evo K s (Complex.I ^ m • (adComm K)^[m] P) :=
    funext fun m => evo_smul K s _ _
  rw [e] at h
  rw [← evo_evo]
  exact h

/-- **The generators as convergent series.** With cells of length `a` in the time, both generators of Eq. (87)
are sums of moments of the kernel and of nested commutators, evolved for a multiple of `a`. -/
theorem hasSum_flowGen {ν : ℝ → ℂ} (hν : RapidKernel ν) {K : Matrix n n ℂ} (hK : K.IsHermitian)
    (P : Matrix n n ℂ) {a : ℝ} (ha : 0 < a) :
    HasSum (fun p : Bool × ℕ × ℕ => kernelMoment ν a p.1 p.2.1 p.2.2 •
      evo K (timeSign p.1 * (p.2.1 * a)) (Complex.I ^ p.2.2 • (adComm K)^[p.2.2] P))
      (Complex.I • flowGen ν K P) := by
  have e : Complex.I • flowGen ν K P = ∫ t, kernelTail ν t • evo K t P := by
    rw [flowGen_eq_integral hν hK, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rw [e]
  -- the coefficients are opaque for the application of the general theorem
  obtain ⟨c, hc⟩ : ∃ c : Bool → ℕ → ℕ → Matrix n n ℂ,
      ∀ σ k m, c σ k m = evo K (timeSign σ * (k * a)) (Complex.I ^ m • (adComm K)^[m] P) :=
    ⟨fun σ k m => evo K (timeSign σ * (k * a)) (Complex.I ^ m • (adComm K)^[m] P), fun _ _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → Matrix n n ℂ, ∀ t, F t = evo K t P := ⟨fun t => evo K t P, fun _ => rfl⟩
  have h1 : ∀ (σ : Bool) (k : ℕ), ∀ v ∈ Set.Ico 0 a, F (timeSign σ * (k * a + v)) =
      ∑' m : ℕ, (((timeSign σ * v) ^ m / m.factorial : ℝ) : ℂ) • c σ k m := by
    intro σ k v _
    rw [hF, mul_add, ← (hasSum_evo_add K P (timeSign σ * (k * a)) (timeSign σ * v)).tsum_eq]
    simp only [hc]
  have h2 : ∀ (σ : Bool) (k m : ℕ),
      ‖c σ k m‖ ≤ ‖P‖ * (2 * ‖K‖) ^ m * Real.exp (1 / 5 * Real.exp (k * a)) := by
    intro σ k m
    rw [hc, norm_evo hK, norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
    exact (norm_adComm_iterate_le K P m).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have h3 := hasSum_kernelMoment hν ha h1 (summable_momentWeight ha (by positivity) h2)
  simp only [hc, hF] at h3
  exact h3

end Taylor

end GibbsDepth
