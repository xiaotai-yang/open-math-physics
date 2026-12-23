import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Contour identities on a strip of width one

The proof of Lemma 18 in the paper bounds an analytic function on a rectangle by the three-lines
theorem and then uses the residue formula (260). Here both conclusions follow from one contour shift
each. For an entire function `g`, bounded on the closed strip `|Im z| ≤ 1/2`, with `g(0) = 0`:

* `value_identity`: if `g(i/2) = g(-i/2) = v`, then `∫ (g(t+i/2) - g(t-i/2)) / sinh(2πt) dt` is a fixed
  nonzero multiple of `v`;
* `slope_identity`: `∫ (g(t+i/2) - g(t-i/2)) / cosh²(πt) dt` is a fixed nonzero multiple of `g'(0)`.

The values of `g` on the boundary may be damped by an entire factor before the identities are used, so
that a crude global bound on `g` is enough.
-/

noncomputable section
open MeasureTheory Filter Complex Set
open scoped Topology Interval

namespace GibbsDepth.Strip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Quotients with simple zeros -/

/-- The quotient `G / H`, with its limit at the simple zeros of `H`. -/
def quot (G : ℂ → E) (H : ℂ → ℂ) (z : ℂ) : E :=
  if H z = 0 then (deriv H z)⁻¹ • deriv G z else (H z)⁻¹ • G z

theorem quot_of_ne {G : ℂ → E} {H : ℂ → ℂ} {z : ℂ} (h : H z ≠ 0) : quot G H z = (H z)⁻¹ • G z :=
  if_neg h

theorem tendsto_quot {G : ℂ → E} {H : ℂ → ℂ} {G' : E} {H' z₀ : ℂ} (hG : HasDerivAt G G' z₀)
    (hH : HasDerivAt H H' z₀) (hG0 : G z₀ = 0) (hH0 : H z₀ = 0) (hH' : H' ≠ 0) :
    Tendsto (fun z => (H z)⁻¹ • G z) (𝓝[≠] z₀) (𝓝 (H'⁻¹ • G')) := by
  have h1 := hasDerivAt_iff_tendsto_slope.mp hG
  have h2 := hasDerivAt_iff_tendsto_slope.mp hH
  refine ((h2.inv₀ hH').smul h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
  rw [slope_def_module, slope_def_module, hG0, hH0, sub_zero, sub_zero, smul_eq_mul, mul_inv, inv_inv,
    smul_smul]
  congr 1
  field_simp

theorem continuousOn_quot {G : ℂ → E} {H : ℂ → ℂ} (hG : Differentiable ℂ G) (hH : Differentiable ℂ H)
    {S : Set ℂ} (h : ∀ z ∈ S, H z = 0 → deriv H z ≠ 0 ∧ G z = 0) : ContinuousOn (quot G H) S := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  by_cases h0 : H z = 0
  · obtain ⟨h1, h2⟩ := h z hz h0
    rw [continuousAt_iff_punctured_nhds]
    have h3 : quot G H z = (deriv H z)⁻¹ • deriv G z := if_pos h0
    rw [h3]
    refine (tendsto_quot (hG z).hasDerivAt (hH z).hasDerivAt h2 h0 h1).congr' ?_
    have h4 := (hH z).hasDerivAt.eventually_ne h1 (c := 0)
    filter_upwards [h4] with w hw
    exact (quot_of_ne hw).symm
  · have h1 : quot G H =ᶠ[𝓝 z] fun w => (H w)⁻¹ • G w := by
      filter_upwards [(hH z).continuousAt.eventually_ne h0] with w hw
      exact quot_of_ne hw
    exact (((hH z).continuousAt.inv₀ h0).smul (hG z).continuousAt).congr h1.symm

theorem differentiableAt_quot {G : ℂ → E} {H : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hH : Differentiable ℂ H) {z : ℂ} (h0 : H z ≠ 0) : DifferentiableAt ℂ (quot G H) z := by
  have h1 : quot G H =ᶠ[𝓝 z] fun w => (H w)⁻¹ • G w := by
    filter_upwards [(hH z).continuousAt.eventually_ne h0] with w hw
    exact quot_of_ne hw
  exact (((hH z).inv h0).smul (hG z)).congr_of_eventuallyEq h1

/-! ### The contour shift -/

theorem integrable_exp_abs : Integrable fun t : ℝ => Real.exp (-|t|) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 one_pos).congr_fun (fun t ht => by
      have h0 : 0 < t := ht
      simp only [abs_of_pos h0, neg_one_mul]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Iic 0) :=
    (integrableOn_exp_Iic 0).congr_fun (fun t ht => by
      have h0 : t ≤ 0 := ht
      simp only [abs_of_nonpos h0, neg_neg]) measurableSet_Iic
  have h3 := h2.union h1
  rw [Iic_union_Ioi, integrableOn_univ] at h3
  exact h3

theorem integrable_line {Φ : ℂ → E} (hc : ContinuousOn Φ {z | |z.im| ≤ 1 / 2}) {C : ℝ}
    (hb : ∀ z : ℂ, |z.im| ≤ 1 / 2 → 1 ≤ |z.re| → ‖Φ z‖ ≤ C * Real.exp (-|z.re|)) {y : ℝ}
    (hy : |y| ≤ 1 / 2) : Integrable fun t : ℝ => Φ (t + y * I) := by
  have him : ∀ t : ℝ, ((t : ℂ) + y * I).im = y := fun t => by simp
  have hre : ∀ t : ℝ, ((t : ℂ) + y * I).re = t := fun t => by simp
  have hcont : Continuous fun t : ℝ => Φ (t + y * I) :=
    hc.comp_continuous (by fun_prop) fun t => by rw [mem_setOf_eq, him]; exact hy
  -- compare with the bound outside `[-1, 1]` and with the maximum inside
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine (integrable_exp_abs.const_mul (max C (M * Real.exp 1))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have hp := Real.exp_pos (-|t|)
  rcases le_or_gt 1 |t| with h | h
  · have h1 := hb (t + y * I) (by rw [him]; exact hy) (by rw [hre]; exact h)
    rw [hre] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
  · have h1 := hM t (abs_le.mp h.le)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans h1
    have h2 : 1 ≤ Real.exp 1 * Real.exp (-|t|) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖Φ (t + y * I)‖ ≤ M * 1 := by rw [mul_one]; exact h1
      _ ≤ M * (Real.exp 1 * Real.exp (-|t|)) := mul_le_mul_of_nonneg_left h2 hM0
      _ = M * Real.exp 1 * Real.exp (-|t|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le

variable [CompleteSpace E]

/-- The integrals over the two boundary lines agree. The function may fail to be differentiable at the
origin, as long as it is continuous on the closed strip. -/
theorem strip_shift {Φ : ℂ → E} (hc : ContinuousOn Φ {z | |z.im| ≤ 1 / 2})
    (hd : ∀ z : ℂ, |z.im| < 1 / 2 → z ≠ 0 → DifferentiableAt ℂ Φ z) {C : ℝ}
    (hb : ∀ z : ℂ, |z.im| ≤ 1 / 2 → 1 ≤ |z.re| → ‖Φ z‖ ≤ C * Real.exp (-|z.re|)) :
    ∫ t : ℝ, Φ (t + (1 / 2 : ℝ) * I) = ∫ t : ℝ, Φ (t + (-(1 / 2) : ℝ) * I) := by
  have hy1 : |(1 / 2 : ℝ)| ≤ 1 / 2 := by rw [abs_of_pos (by norm_num)]
  have hy2 : |(-(1 / 2) : ℝ)| ≤ 1 / 2 := by rw [abs_neg, abs_of_pos (by norm_num)]
  have i1 := integrable_line hc hb hy1
  have i2 := integrable_line hc hb hy2
  have hrect : ∀ T : ℝ, (∫ x : ℝ in (-T)..T, Φ (x + (-(1 / 2) : ℝ) * I)) -
      (∫ x : ℝ in (-T)..T, Φ (x + (1 / 2 : ℝ) * I)) =
      I • (∫ y : ℝ in (-(1 / 2) : ℝ)..(1 / 2), Φ ((-T : ℝ) + y * I)) -
        I • (∫ y : ℝ in (-(1 / 2) : ℝ)..(1 / 2), Φ (T + y * I)) := by
    intro T
    have h := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable Φ
      (((-T : ℝ) : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I) ((T : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) {0}
      (countable_singleton 0)
      (hc.mono fun z hz => by
        have h2 := hz.2
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
          zero_add, mem_preimage] at h2
        rw [uIcc_of_le (by norm_num)] at h2
        rw [mem_setOf_eq, abs_le]; exact ⟨h2.1, h2.2⟩)
      (fun z hz => by
        have h2 := hz.1.2
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
          zero_add, mem_preimage] at h2
        rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at h2
        exact hd z (abs_lt.mpr ⟨h2.1, h2.2⟩) hz.2)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
      add_im, mul_im, zero_add] at h
    have h' := h
    rw [← sub_eq_zero]
    rw [← h']
    abel
  have hside : ∀ s : ℝ, (s = 1 ∨ s = -1) → Tendsto (fun T : ℝ =>
      ∫ y : ℝ in (-(1 / 2) : ℝ)..(1 / 2), Φ ((s * T : ℝ) + y * I)) atTop (𝓝 0) := by
    intro s hs
    have hs1 : ∀ T : ℝ, |s * T| = |T| := fun T => by rcases hs with rfl | rfl <;> simp
    have h1 : ∀ᶠ T : ℝ in atTop, ‖∫ y : ℝ in (-(1 / 2) : ℝ)..(1 / 2), Φ ((s * T : ℝ) + y * I)‖ ≤
        C * Real.exp (-T) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have h2 : ∀ y ∈ Ι (-(1 / 2) : ℝ) (1 / 2), ‖Φ ((s * T : ℝ) + y * I)‖ ≤ C * Real.exp (-T) := by
        intro y hy
        rw [uIoc_of_le (by norm_num)] at hy
        have h3 := hb ((s * T : ℝ) + y * I) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩)
          (by simpa [hs1] using hT.trans (le_abs_self T))
        have e : (((s * T : ℝ) : ℂ) + y * I).re = s * T := by simp
        rwa [e, hs1, abs_of_pos (by linarith)] at h3
      refine (intervalIntegral.norm_integral_le_of_norm_le_const h2).trans_eq ?_
      norm_num
    refine squeeze_zero_norm' h1 ?_
    have h4 : Tendsto (fun T : ℝ => Real.exp (-T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa using h4.const_mul C
  have hL1 := intervalIntegral_tendsto_integral i1 tendsto_neg_atTop_atBot tendsto_id
  have hL2 := intervalIntegral_tendsto_integral i2 tendsto_neg_atTop_atBot tendsto_id
  have hlim := hL2.sub hL1
  have hzero : Tendsto (fun T : ℝ => (∫ x : ℝ in (-T)..T, Φ (x + (-(1 / 2) : ℝ) * I)) -
      (∫ x : ℝ in (-T)..T, Φ (x + (1 / 2 : ℝ) * I))) atTop (𝓝 0) := by
    have h2 := ((hside (-1) (Or.inr rfl)).const_smul I).sub ((hside 1 (Or.inl rfl)).const_smul I)
    simp only [smul_zero, sub_self] at h2
    refine h2.congr fun T => ?_
    rw [hrect T]
    simp only [neg_mul, one_mul]
  have := tendsto_nhds_unique hlim hzero
  exact (sub_eq_zero.mp this).symm

/-! ### Elementary bounds -/

theorem norm_sinh_ge (x y : ℝ) : Real.sinh |x| ≤ ‖sinh ((x : ℂ) + y * I)‖ := by
  have h1 : ‖sinh ((x : ℂ) + y * I)‖ ^ 2 = Real.sinh x ^ 2 + Real.sin y ^ 2 := by
    rw [← normSq_eq_norm_sq, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← ofReal_sinh, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sin, normSq_apply]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, I_im, zero_mul, mul_one,
      add_zero, add_im, mul_im, zero_add]
    have h2 := Real.cosh_sq x
    have h3 := Real.sin_sq_add_cos_sq y
    nlinarith [sq_nonneg (Real.sinh x), sq_nonneg (Real.sin y)]
  have h2 : Real.sinh |x| ^ 2 = Real.sinh x ^ 2 := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; rw [Real.sinh_neg, neg_sq]
  refine abs_le_of_sq_le_sq' (?_ : Real.sinh |x| ^ 2 ≤ ‖sinh ((x : ℂ) + y * I)‖ ^ 2) (norm_nonneg _) |>.2
  rw [h1, h2]; linarith [sq_nonneg (Real.sin y)]

theorem norm_sinh_le (x y : ℝ) : ‖sinh ((x : ℂ) + y * I)‖ ≤ Real.cosh x := by
  have h1 : ‖sinh ((x : ℂ) + y * I)‖ ^ 2 = Real.sinh x ^ 2 + Real.sin y ^ 2 := by
    rw [← normSq_eq_norm_sq, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← ofReal_sinh, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sin, normSq_apply]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, I_im, zero_mul, mul_one,
      add_zero, add_im, mul_im, zero_add]
    have h2 := Real.cosh_sq x
    have h3 := Real.sin_sq_add_cos_sq y
    nlinarith [sq_nonneg (Real.sinh x), sq_nonneg (Real.sin y)]
  refine abs_le_of_sq_le_sq' (?_ : _ ≤ Real.cosh x ^ 2) (Real.cosh_pos x).le |>.2
  rw [h1, Real.cosh_sq]
  linarith [Real.sin_sq_le_one y]

theorem norm_cosh_ge (x y : ℝ) : Real.sinh |x| ≤ ‖cosh ((x : ℂ) + y * I)‖ := by
  have h1 : ‖cosh ((x : ℂ) + y * I)‖ ^ 2 = Real.sinh x ^ 2 + Real.cos y ^ 2 := by
    rw [← normSq_eq_norm_sq, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← ofReal_sinh, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sin, normSq_apply]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, I_im, zero_mul, mul_one,
      add_zero, add_im, mul_im, zero_add]
    have h2 := Real.cosh_sq x
    have h3 := Real.sin_sq_add_cos_sq y
    nlinarith [sq_nonneg (Real.sinh x), sq_nonneg (Real.sin y)]
  have h2 : Real.sinh |x| ^ 2 = Real.sinh x ^ 2 := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; rw [Real.sinh_neg, neg_sq]
  refine abs_le_of_sq_le_sq' (?_ : Real.sinh |x| ^ 2 ≤ ‖cosh ((x : ℂ) + y * I)‖ ^ 2) (norm_nonneg _) |>.2
  rw [h1, h2]; linarith [sq_nonneg (Real.cos y)]

theorem mul_exp_le_sinh {x : ℝ} (hx : 0 ≤ x) : x * Real.exp x ≤ Real.sinh (2 * x) := by
  rw [Real.sinh_two_mul]
  have h1 := Real.self_le_sinh_iff.mpr hx
  have h2 : Real.exp x / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]; have := Real.exp_pos (-x); linarith
  have h3 := Real.exp_pos x
  nlinarith [Real.cosh_pos x]

/-- `1/|sinh(2πt)| ≤ e^{-|t|}/|t|`. -/
theorem mul_exp_le_abs_sinh (t : ℝ) : |t| * Real.exp |t| ≤ |Real.sinh (2 * Real.pi * t)| := by
  have h1 : |Real.sinh (2 * Real.pi * t)| = Real.sinh (2 * Real.pi * |t|) := by
    rcases abs_cases t with ⟨h, h0⟩ | ⟨h, h0⟩
    · rw [h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
    · rw [h, mul_neg, Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le))]
  rw [h1]
  refine (mul_exp_le_sinh (abs_nonneg t)).trans (Real.sinh_le_sinh.mpr ?_)
  have := Real.pi_gt_three
  have := abs_nonneg t
  nlinarith

theorem norm_cosh_le (x y : ℝ) : ‖cosh ((x : ℂ) + y * I)‖ ≤ Real.cosh x := by
  have h1 : ‖cosh ((x : ℂ) + y * I)‖ ^ 2 = Real.sinh x ^ 2 + Real.cos y ^ 2 := by
    rw [← normSq_eq_norm_sq, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← ofReal_sinh, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sin, normSq_apply]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, I_im, zero_mul, mul_one,
      add_zero, add_im, mul_im, zero_add]
    have h2 := Real.cosh_sq x
    have h3 := Real.sin_sq_add_cos_sq y
    nlinarith [sq_nonneg (Real.sinh x), sq_nonneg (Real.sin y)]
  refine abs_le_of_sq_le_sq' (?_ : _ ≤ Real.cosh x ^ 2) (Real.cosh_pos x).le |>.2
  rw [h1, Real.cosh_sq]
  linarith [Real.cos_sq_le_one y]

theorem exp_le_sinh {u : ℝ} (hu : 1 ≤ u) : Real.exp (2 * u) ≤ 4 * Real.sinh (2 * u) := by
  rw [Real.sinh_eq]
  have h1 := Real.add_one_le_exp (2 * u)
  have h2 : Real.exp (-(2 * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

theorem cosh_le_exp {u : ℝ} (hu : 0 ≤ u) : Real.cosh u ≤ Real.exp u := by
  rw [Real.cosh_eq]
  have : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem abs_sinh_mul_exp_le (t : ℝ) : |Real.sinh t| * Real.exp |t| ≤ |Real.sinh (2 * Real.pi * t)| := by
  have h1 : ∀ s : ℝ, |Real.sinh s| = Real.sinh |s| := fun s => (Real.abs_sinh s)
  rw [h1, h1, abs_mul, abs_of_pos Real.two_pi_pos]
  have h0 := abs_nonneg t
  have h2 : Real.sinh |t| * Real.exp |t| ≤ Real.sinh (2 * |t|) := by
    rw [Real.sinh_two_mul]
    have h3 : Real.exp |t| / 2 ≤ Real.cosh |t| := by
      rw [Real.cosh_eq]; have := Real.exp_pos (-|t|); linarith
    have h4 := Real.sinh_nonneg_iff.mpr h0
    nlinarith
  refine h2.trans (Real.sinh_le_sinh.mpr ?_)
  have := Real.pi_gt_three
  nlinarith

/-! ### The value at the edge -/

theorem cos_half_lt_one : Real.cos (1 / 2) < 1 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 1 / 2) le_rfl
    (by linarith [Real.pi_gt_three]) (by norm_num)
  rwa [Real.cos_zero] at h

theorem sin_half_pos : 0 < Real.sin (1 / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

theorem im_line (t y : ℝ) : ((t : ℂ) + y * I).im = y := by simp
theorem re_line (t y : ℝ) : ((t : ℂ) + y * I).re = t := by simp

theorem two_pi_line (x y : ℝ) : 2 * (Real.pi : ℂ) * ((x : ℂ) + y * I) =
    ((2 * Real.pi * x : ℝ) : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I := by push_cast; ring

theorem eq_line (z : ℂ) : z = (z.re : ℂ) + z.im * I := (re_add_im z).symm

theorem sinh_two_pi_edge (t s : ℝ) (hs : s = 1 / 2 ∨ s = -(1 / 2)) :
    sinh (2 * (Real.pi : ℂ) * ((t : ℂ) + s * I)) = -((Real.sinh (2 * Real.pi * t) : ℝ) : ℂ) := by
  rw [two_pi_line, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← ofReal_cos, ← ofReal_sin]
  have h1 : Real.cos (2 * Real.pi * s) = -1 := by
    rcases hs with rfl | rfl
    · rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    · rw [show 2 * Real.pi * -(1 / 2) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
  have h2 : Real.sin (2 * Real.pi * s) = 0 := by
    rcases hs with rfl | rfl
    · rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
    · rw [show 2 * Real.pi * -(1 / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero]
  rw [h1, h2]
  push_cast
  ring

/-- The entire reference function with value `0` at the origin and `1` at `± i/2`. -/
def refVal (z : ℂ) : ℂ := (cosh z - 1) / ((Real.cos (1 / 2) - 1 : ℝ) : ℂ)

theorem differentiable_refVal : Differentiable ℂ refVal :=
  (Complex.differentiable_cosh.sub_const 1).div_const _

theorem refVal_zero : refVal 0 = 0 := by simp [refVal]

theorem refVal_edge {s : ℝ} (hs : s = 1 / 2 ∨ s = -(1 / 2)) : refVal ((0 : ℝ) + s * I) = 1 := by
  have h1 : cosh (((0 : ℝ) : ℂ) + s * I) = ((Real.cos (1 / 2) : ℝ) : ℂ) := by
    rw [ofReal_zero, zero_add, Complex.cosh_mul_I, ← ofReal_cos]
    rcases hs with rfl | rfl
    · rfl
    · rw [Real.cos_neg]
  have h2 : ((Real.cos (1 / 2) - 1 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by linarith [cos_half_lt_one])
  rw [refVal, h1, div_eq_one_iff_eq h2]
  push_cast
  ring

theorem refVal_diff (t : ℝ) : refVal (t + (1 / 2 : ℝ) * I) - refVal (t + (-(1 / 2) : ℝ) * I) =
    -((2 * Real.sin (1 / 2) / (1 - Real.cos (1 / 2)) * Real.sinh t : ℝ) : ℂ) * I := by
  have h2 : ((Real.cos (1 / 2) - 1 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by linarith [cos_half_lt_one])
  have h3 : ((1 - Real.cos (1 / 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by linarith [cos_half_lt_one])
  rw [refVal, refVal, Complex.cosh_add, Complex.cosh_add, Complex.cosh_mul_I, Complex.cosh_mul_I,
    Complex.sinh_mul_I, Complex.sinh_mul_I, ← ofReal_cos, ← ofReal_cos, ← ofReal_sin, ← ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast at h2 h3 ⊢
  field_simp
  ring

theorem norm_refVal_le (x y : ℝ) :
    ‖refVal (x + y * I)‖ ≤ 2 / (1 - Real.cos (1 / 2)) * Real.cosh x := by
  have h1 : (0 : ℝ) < 1 - Real.cos (1 / 2) := by linarith [cos_half_lt_one]
  rw [refVal, norm_div, norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos h1, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ h1.le
  calc ‖cosh ((x : ℂ) + y * I) - 1‖ ≤ ‖cosh ((x : ℂ) + y * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ Real.cosh x + 1 := by rw [norm_one]; exact add_le_add (norm_cosh_le x y) le_rfl
    _ ≤ 2 * Real.cosh x := by linarith [Real.one_le_cosh x]

/-- The multiple of the edge value in `value_identity`. -/
def valueConst : ℂ := ∫ t : ℝ, ((Real.sinh (2 * Real.pi * t) : ℝ) : ℂ)⁻¹ *
  (refVal (t + (1 / 2 : ℝ) * I) - refVal (t + (-(1 / 2) : ℝ) * I))

theorem integrable_sinh_ratio :
    Integrable fun t : ℝ => (Real.sinh (2 * Real.pi * t))⁻¹ * Real.sinh t := by
  refine integrable_exp_abs.mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have h1 := abs_sinh_mul_exp_le t
    have h2 : 0 < |Real.sinh t| := abs_pos.mpr (by rwa [ne_eq, Real.sinh_eq_zero])
    have h3 : 0 < |Real.sinh (2 * Real.pi * t)| := lt_of_lt_of_le (by positivity) h1
    rw [inv_mul_le_iff₀ h3, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h1

theorem ref_integrand (t : ℝ) : ((Real.sinh (2 * Real.pi * t) : ℝ) : ℂ)⁻¹ *
    (refVal (t + (1 / 2 : ℝ) * I) - refVal (t + (-(1 / 2) : ℝ) * I)) =
    -((2 * Real.sin (1 / 2) / (1 - Real.cos (1 / 2)) : ℝ) : ℂ) * I *
      (((Real.sinh (2 * Real.pi * t))⁻¹ * Real.sinh t : ℝ) : ℂ) := by
  rw [refVal_diff]; push_cast; ring

theorem valueConst_ne_zero : valueConst ≠ 0 := by
  have h1 : valueConst = -((2 * Real.sin (1 / 2) / (1 - Real.cos (1 / 2)) : ℝ) : ℂ) * I *
      ((∫ t : ℝ, (Real.sinh (2 * Real.pi * t))⁻¹ * Real.sinh t : ℝ) : ℂ) := by
    rw [valueConst, ← integral_complex_ofReal]
    exact (integral_congr_ae (Eventually.of_forall ref_integrand)).trans (integral_const_mul _ _)
  have h2 : 0 < ∫ t : ℝ, (Real.sinh (2 * Real.pi * t))⁻¹ * Real.sinh t := by
    have hn : ∀ t : ℝ, 0 ≤ (Real.sinh (2 * Real.pi * t))⁻¹ * Real.sinh t := by
      intro t
      rcases le_total 0 t with h | h
      · exact mul_nonneg (inv_nonneg.mpr (Real.sinh_nonneg_iff.mpr (by positivity)))
          (Real.sinh_nonneg_iff.mpr h)
      · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (Real.sinh_nonpos_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))) (Real.sinh_nonpos_iff.mpr h)
    rw [integral_pos_iff_support_of_nonneg hn integrable_sinh_ratio]
    have h3 : Ioi (0 : ℝ) ⊆ Function.support fun t : ℝ =>
        (Real.sinh (2 * Real.pi * t))⁻¹ * Real.sinh t := by
      intro t ht
      have h4 : 0 < t := ht
      have h5 : 0 < Real.sinh (2 * Real.pi * t) := Real.sinh_pos_iff.mpr (by positivity)
      have h6 : 0 < Real.sinh t := Real.sinh_pos_iff.mpr h4
      exact (mul_pos (inv_pos.mpr h5) h6).ne'
    exact lt_of_lt_of_le (by simp) (measure_mono h3)
  rw [h1]
  have h3 : (0 : ℝ) < 2 * Real.sin (1 / 2) / (1 - Real.cos (1 / 2)) :=
    div_pos (mul_pos two_pos sin_half_pos) (by linarith [cos_half_lt_one])
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr h3.ne')) I_ne_zero)
    (ofReal_ne_zero.mpr h2.ne')

theorem norm_line_le {f : ℂ → E} {M : ℝ} (hb : ∀ x y : ℝ, |y| ≤ 1 / 2 → ‖f (x + y * I)‖ ≤ M) (z : ℂ)
    (hz : |z.im| ≤ 1 / 2) : ‖f z‖ ≤ M := by
  have := hb z.re z.im hz; rwa [re_add_im] at this

/-- **The value at the edge.** For an entire `g`, bounded on the strip, with `g(0) = 0` and equal
values `v` at `± i/2`, the integral of the jump against `1/sinh(2πt)` is a fixed multiple of `v`. -/
theorem value_identity {g : ℂ → E} (hg : Differentiable ℂ g) {M : ℝ}
    (hb : ∀ x y : ℝ, |y| ≤ 1 / 2 → ‖g (x + y * I)‖ ≤ M) (h0 : g 0 = 0) {v : E}
    (h1 : g ((0 : ℝ) + (1 / 2 : ℝ) * I) = v) (h2 : g ((0 : ℝ) + (-(1 / 2) : ℝ) * I) = v) :
    ∫ t : ℝ, ((Real.sinh (2 * Real.pi * t) : ℝ) : ℂ)⁻¹ •
      (g (t + (1 / 2 : ℝ) * I) - g (t + (-(1 / 2) : ℝ) * I)) = valueConst • v := by
  set H : ℂ → ℂ := fun z => sinh (2 * (Real.pi : ℂ) * z) with hH
  set G : ℂ → E := fun z => g z - refVal z • v with hGdef
  have hHd : Differentiable ℂ H := by fun_prop
  have hGd : Differentiable ℂ G := hg.sub (differentiable_refVal.smul_const v)
  have hH' : ∀ z, deriv H z = cosh (2 * (Real.pi : ℂ) * z) * (2 * (Real.pi : ℂ)) := by
    intro z
    have h3 : HasDerivAt (fun z : ℂ => 2 * (Real.pi : ℂ) * z) (2 * (Real.pi : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ))
    exact h3.csinh.deriv
  -- the zeros of `H` on the closed strip
  have hzero : ∀ x y : ℝ, |y| ≤ 1 / 2 → H (x + y * I) = 0 → x = 0 ∧ (y = 0 ∨ y = 1 / 2 ∨ y = -(1 / 2)) := by
    intro x y hy h
    have h3 : H (x + y * I) = sinh (((2 * Real.pi * x : ℝ) : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I) := by
      simp only [hH]; rw [two_pi_line]
    have h4 := norm_sinh_ge (2 * Real.pi * x) (2 * Real.pi * y)
    rw [← h3, h, norm_zero] at h4
    have hx : x = 0 := by
      have h5 : |2 * Real.pi * x| ≤ 0 := Real.sinh_nonpos_iff.mp h4
      have h6 := abs_nonpos_iff.mp h5
      have := Real.two_pi_pos
      rcases mul_eq_zero.mp h6 with h7 | h7
      · linarith
      · exact h7
    refine ⟨hx, ?_⟩
    rw [h3, hx, mul_zero, ofReal_zero, zero_add, Complex.sinh_mul_I, ← ofReal_sin] at h
    have h7 : Real.sin (2 * Real.pi * y) = 0 := by
      rcases mul_eq_zero.mp h with h8 | h8
      · exact ofReal_eq_zero.mp h8
      · exact absurd h8 I_ne_zero
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h7
    have hk2 : (k : ℝ) = 2 * y := by
      have := Real.pi_pos
      have h9 : ((k : ℝ) - 2 * y) * Real.pi = 0 := by linarith
      rcases mul_eq_zero.mp h9 with h10 | h10 <;> linarith
    have hk3 : |(k : ℝ)| ≤ 1 := by rw [hk2, abs_mul, abs_two]; linarith
    have hk4 : |k| ≤ 1 := by exact_mod_cast hk3
    have hk5 := abs_le.mp hk4
    have hk6 : k = 0 ∨ k = 1 ∨ k = -1 := by omega
    rcases hk6 with rfl | rfl | rfl
    · left; push_cast at hk2; linarith
    · right; left; push_cast at hk2; linarith
    · right; right; push_cast at hk2; linarith
  have hedge : ∀ {s : ℝ}, (s = 1 / 2 ∨ s = -(1 / 2)) → G ((0 : ℝ) + s * I) = 0 := by
    intro s hs
    simp only [hGdef]
    rw [refVal_edge hs, one_smul]
    rcases hs with rfl | rfl
    · rw [h1, sub_self]
    · rw [h2, sub_self]
  have hsimple : ∀ z ∈ {z : ℂ | |z.im| ≤ 1 / 2}, H z = 0 → deriv H z ≠ 0 ∧ G z = 0 := by
    intro z hz h
    have h3 := hzero z.re z.im hz (by rwa [re_add_im])
    have hz' : z = ((0 : ℝ) : ℂ) + z.im * I := by
      conv_lhs => rw [eq_line z, h3.1]
    constructor
    · rw [hH']
      refine mul_ne_zero ?_ (by simp [Real.pi_ne_zero])
      intro hc
      have h4 := Complex.cosh_sq_sub_sinh_sq (2 * (Real.pi : ℂ) * z)
      have h5 : sinh (2 * (Real.pi : ℂ) * z) = 0 := h
      rw [hc, h5] at h4
      norm_num at h4
    · rcases h3.2 with h4 | h4 | h4
      · rw [hz', h4]
        simp [hGdef, h0, refVal_zero]
      · rw [hz', h4]; exact hedge (Or.inl rfl)
      · rw [hz', h4]; exact hedge (Or.inr rfl)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 0 (by norm_num))
  set c : ℝ := 2 / (1 - Real.cos (1 / 2)) with hc
  have hc0 : 0 ≤ c := div_nonneg zero_le_two (by linarith [cos_half_lt_one])
  have hGb : ∀ z : ℂ, |z.im| ≤ 1 / 2 → ‖G z‖ ≤ (M + c * ‖v‖) * Real.cosh z.re := by
    intro z hz
    have h3 := norm_line_le hb z hz
    have h4 := norm_refVal_le z.re z.im
    rw [re_add_im] at h4
    have h5 := Real.one_le_cosh z.re
    calc ‖G z‖ ≤ ‖g z‖ + ‖refVal z • v‖ := norm_sub_le _ _
      _ ≤ M + c * Real.cosh z.re * ‖v‖ := by rw [norm_smul]; gcongr
      _ ≤ M * Real.cosh z.re + c * Real.cosh z.re * ‖v‖ := by
          have := mul_le_mul_of_nonneg_left h5 hM; linarith
      _ = _ := by ring
  have hbound : ∀ z : ℂ, |z.im| ≤ 1 / 2 → 1 ≤ |z.re| →
      ‖quot G H z‖ ≤ 4 * (M + c * ‖v‖) * Real.exp (-|z.re|) := by
    intro z hz hx
    have h3 : Real.exp (2 * |z.re|) / 4 ≤ ‖H z‖ := by
      have h4 := norm_sinh_ge (2 * Real.pi * z.re) (2 * Real.pi * z.im)
      rw [← two_pi_line, re_add_im] at h4
      refine le_trans ?_ h4
      have h5 := exp_le_sinh hx
      have h6 : Real.sinh (2 * |z.re|) ≤ Real.sinh |2 * Real.pi * z.re| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
        apply Real.sinh_le_sinh.mpr
        have := Real.pi_gt_three
        nlinarith [abs_nonneg z.re]
      linarith
    have h7 : 0 < ‖H z‖ := lt_of_lt_of_le (by positivity) h3
    rw [quot_of_ne (norm_pos_iff.mp h7), norm_smul, norm_inv, inv_mul_le_iff₀ h7]
    have h8 := hGb z hz
    have h9 : Real.cosh z.re ≤ Real.exp |z.re| := by
      rw [← Real.cosh_abs]; exact cosh_le_exp (abs_nonneg _)
    have h10 : 0 ≤ M + c * ‖v‖ := by positivity
    calc ‖G z‖ ≤ (M + c * ‖v‖) * Real.exp |z.re| := h8.trans (mul_le_mul_of_nonneg_left h9 h10)
      _ = Real.exp (2 * |z.re|) / 4 * (4 * (M + c * ‖v‖) * Real.exp (-|z.re|)) := by
          have : Real.exp |z.re| = Real.exp (2 * |z.re|) * Real.exp (-|z.re|) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hcont := continuousOn_quot hGd hHd hsimple
  have hdiff : ∀ z : ℂ, |z.im| < 1 / 2 → z ≠ 0 → DifferentiableAt ℂ (quot G H) z := by
    intro z hz hz0
    refine differentiableAt_quot hGd hHd fun h => hz0 ?_
    have h3 := hzero z.re z.im hz.le (by rwa [re_add_im])
    rw [eq_line z, h3.1]
    rcases h3.2 with h4 | h4 | h4
    · rw [h4]; simp
    · rw [h4, abs_of_pos (by norm_num)] at hz; exact absurd hz (lt_irrefl _)
    · rw [h4, abs_neg, abs_of_pos (by norm_num)] at hz; exact absurd hz (lt_irrefl _)
  have hshift := strip_shift hcont hdiff hbound
  have i1 := integrable_line hcont hbound (y := 1 / 2) (by rw [abs_of_pos (by norm_num)])
  have i2 := integrable_line hcont hbound (y := -(1 / 2)) (by rw [abs_neg, abs_of_pos (by norm_num)])
  have hline : ∀ᵐ t : ℝ, quot G H (t + (1 / 2 : ℝ) * I) - quot G H (t + (-(1 / 2) : ℝ) * I) =
      -(((Real.sinh (2 * Real.pi * t) : ℝ) : ℂ)⁻¹ •
        (g (t + (1 / 2 : ℝ) * I) - g (t + (-(1 / 2) : ℝ) * I))) +
      (((Real.sinh (2 * Real.pi * t) : ℝ) : ℂ)⁻¹ *
        (refVal (t + (1 / 2 : ℝ) * I) - refVal (t + (-(1 / 2) : ℝ) * I))) • v := by
    have h3 : ∀ᵐ t : ℝ, t ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h3] with t ht
    have h4 : Real.sinh (2 * Real.pi * t) ≠ 0 := by
      rw [ne_eq, Real.sinh_eq_zero]
      exact mul_ne_zero Real.two_pi_pos.ne' ht
    have h5 : ∀ {s : ℝ}, (s = 1 / 2 ∨ s = -(1 / 2)) → quot G H (t + s * I) =
        -(((Real.sinh (2 * Real.pi * t) : ℝ) : ℂ)⁻¹ • (g (t + s * I) - refVal (t + s * I) • v)) := by
      intro s hs
      have h6 : H (t + s * I) = -((Real.sinh (2 * Real.pi * t) : ℝ) : ℂ) := sinh_two_pi_edge t s hs
      rw [quot_of_ne (by rw [h6]; exact neg_ne_zero.mpr (ofReal_ne_zero.mpr h4)), h6, inv_neg, neg_smul]
    rw [h5 (Or.inl rfl), h5 (Or.inr rfl)]
    simp only [smul_sub, mul_sub, sub_smul, smul_smul]
    abel
  have i3 : Integrable fun t : ℝ => (((Real.sinh (2 * Real.pi * t) : ℝ) : ℂ)⁻¹ *
      (refVal (t + (1 / 2 : ℝ) * I) - refVal (t + (-(1 / 2) : ℝ) * I))) • v := by
    refine Integrable.smul_const ?_ v
    refine (integrable_sinh_ratio.ofReal.const_mul
      (-((2 * Real.sin (1 / 2) / (1 - Real.cos (1 / 2)) : ℝ) : ℂ) * I)).congr
      (Eventually.of_forall fun t => (ref_integrand t).symm)
  have i4 : Integrable fun t : ℝ => ((Real.sinh (2 * Real.pi * t) : ℝ) : ℂ)⁻¹ •
      (g (t + (1 / 2 : ℝ) * I) - g (t + (-(1 / 2) : ℝ) * I)) := by
    refine (i3.sub (i1.sub i2)).congr ?_
    filter_upwards [hline] with t ht
    simp only [Pi.sub_apply]
    rw [ht]; abel
  have h3 : (0 : E) = ∫ t : ℝ, (quot G H (t + (1 / 2 : ℝ) * I) - quot G H (t + (-(1 / 2) : ℝ) * I)) := by
    rw [integral_sub i1 i2, hshift, sub_self]
  have h4 := integral_add i4.neg i3
  simp only [Pi.neg_apply] at h4
  rw [integral_congr_ae hline, h4, integral_neg, integral_smul_const] at h3
  rw [valueConst]
  exact (neg_add_eq_zero.mp h3.symm)

/-! ### The slope at the origin -/

theorem pi_line (x y : ℝ) : (Real.pi : ℂ) * ((x : ℂ) + y * I) =
    ((Real.pi * x : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * I := by push_cast; ring

theorem sinh_pi_edge (t s : ℝ) (hs : s = 1 / 2 ∨ s = -(1 / 2)) :
    sinh ((Real.pi : ℂ) * ((t : ℂ) + s * I)) ^ 2 = -((Real.cosh (Real.pi * t) ^ 2 : ℝ) : ℂ) := by
  rw [pi_line, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← ofReal_cos, ← ofReal_sin]
  have h1 : Real.cos (Real.pi * s) = 0 := by
    rcases hs with rfl | rfl
    · rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    · rw [show Real.pi * -(1 / 2) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have h2 : Real.sin (Real.pi * s) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (Real.pi * s)
    rw [h1] at this; linarith
  have h3 : Complex.sin ((Real.pi : ℂ) * s) ^ 2 = 1 := by exact_mod_cast h2
  rw [h1, ← ofReal_cosh]
  push_cast
  rw [mul_zero, zero_add]
  linear_combination (Complex.cosh ((Real.pi : ℂ) * t)) ^ 2 * (I ^ 2) * h3 +
    (Complex.cosh ((Real.pi : ℂ) * t)) ^ 2 * I_sq

/-- The multiple of the slope in `slope_identity`. -/
def slopeConst : ℂ := ∫ t : ℝ, ((Real.cosh (Real.pi * t) ^ 2 : ℝ) : ℂ)⁻¹ *
  (sinh (t + (1 / 2 : ℝ) * I) - sinh (t + (-(1 / 2) : ℝ) * I))

theorem sinh_diff (t : ℝ) : sinh (t + (1 / 2 : ℝ) * I) - sinh (t + (-(1 / 2) : ℝ) * I) =
    ((2 * Real.sin (1 / 2) * Real.cosh t : ℝ) : ℂ) * I := by
  rw [Complex.sinh_add, Complex.sinh_add, Complex.cosh_mul_I, Complex.cosh_mul_I,
    Complex.sinh_mul_I, Complex.sinh_mul_I, ← ofReal_cos, ← ofReal_cos, ← ofReal_sin, ← ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

theorem slope_integrand (t : ℝ) : ((Real.cosh (Real.pi * t) ^ 2 : ℝ) : ℂ)⁻¹ *
    (sinh (t + (1 / 2 : ℝ) * I) - sinh (t + (-(1 / 2) : ℝ) * I)) =
    ((2 * Real.sin (1 / 2) : ℝ) : ℂ) * I * (((Real.cosh (Real.pi * t) ^ 2)⁻¹ * Real.cosh t : ℝ) : ℂ) := by
  rw [sinh_diff]; push_cast; ring

theorem exp_le_cosh (u : ℝ) : Real.exp |u| ≤ 2 * Real.cosh u := by
  rw [← Real.cosh_abs, Real.cosh_eq]; have := Real.exp_pos (-|u|); linarith

/-- `cosh t / cosh²(πt) ≤ 4 e^{-|t|}`. -/
theorem cosh_ratio_le (t : ℝ) : (Real.cosh (Real.pi * t) ^ 2)⁻¹ * Real.cosh t ≤ 4 * Real.exp (-|t|) := by
  have h0 := Real.cosh_pos (Real.pi * t)
  rw [inv_mul_le_iff₀ (pow_pos h0 2)]
  have h1 := exp_le_cosh (Real.pi * t)
  have h2 : Real.exp |t| ≤ Real.exp |Real.pi * t| := by
    apply Real.exp_le_exp.mpr
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_gt_three, abs_nonneg t]
  have h3 : Real.cosh t ≤ Real.exp |t| := by
    rw [← Real.cosh_abs]; exact cosh_le_exp (abs_nonneg t)
  have h4 := Real.exp_pos |t|
  have h5 : Real.exp |t| * Real.exp |t| ≤ 4 * Real.cosh (Real.pi * t) ^ 2 := by
    have h6 : Real.exp |t| ≤ 2 * Real.cosh (Real.pi * t) := h2.trans h1
    nlinarith
  calc Real.cosh t ≤ Real.exp |t| := h3
    _ = Real.exp |t| * Real.exp |t| * Real.exp (-|t|) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ 4 * Real.cosh (Real.pi * t) ^ 2 * Real.exp (-|t|) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = _ := by ring

theorem integrable_cosh_ratio :
    Integrable fun t : ℝ => (Real.cosh (Real.pi * t) ^ 2)⁻¹ * Real.cosh t := by
  refine (integrable_exp_abs.const_mul 4).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.cosh_pos t).le)]
  exact cosh_ratio_le t

theorem slopeConst_ne_zero : slopeConst ≠ 0 := by
  have h1 : slopeConst = ((2 * Real.sin (1 / 2) : ℝ) : ℂ) * I *
      ((∫ t : ℝ, (Real.cosh (Real.pi * t) ^ 2)⁻¹ * Real.cosh t : ℝ) : ℂ) := by
    rw [slopeConst, ← integral_complex_ofReal]
    exact (integral_congr_ae (Eventually.of_forall slope_integrand)).trans (integral_const_mul _ _)
  have hp : ∀ t : ℝ, 0 < (Real.cosh (Real.pi * t) ^ 2)⁻¹ * Real.cosh t := fun t =>
    mul_pos (inv_pos.mpr (pow_pos (Real.cosh_pos _) 2)) (Real.cosh_pos t)
  have h2 : 0 < ∫ t : ℝ, (Real.cosh (Real.pi * t) ^ 2)⁻¹ * Real.cosh t := by
    rw [integral_pos_iff_support_of_nonneg (fun t => (hp t).le) integrable_cosh_ratio]
    have h3 : Function.support (fun t : ℝ => (Real.cosh (Real.pi * t) ^ 2)⁻¹ * Real.cosh t) = univ := by
      ext t; simpa using (hp t).ne'
    rw [h3]; simp
  rw [h1]
  exact mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr (mul_pos two_pos sin_half_pos).ne') I_ne_zero)
    (ofReal_ne_zero.mpr h2.ne')

theorem differentiable_dslope {f : ℂ → E} (hf : Differentiable ℂ f) :
    Differentiable ℂ (dslope f 0) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope univ_mem).mpr hf.differentiableOn

/-- **The slope at the origin.** For an entire `g`, bounded on the strip, with `g(0) = 0`, the integral
of the jump against `1/cosh²(πt)` is a fixed multiple of `g'(0)`. -/
theorem slope_identity {g : ℂ → E} (hg : Differentiable ℂ g) {M : ℝ}
    (hb : ∀ x y : ℝ, |y| ≤ 1 / 2 → ‖g (x + y * I)‖ ≤ M) (h0 : g 0 = 0) :
    ∫ t : ℝ, ((Real.cosh (Real.pi * t) ^ 2 : ℝ) : ℂ)⁻¹ •
      (g (t + (1 / 2 : ℝ) * I) - g (t + (-(1 / 2) : ℝ) * I)) = slopeConst • deriv g 0 := by
  set v := deriv g 0 with hv
  set S : ℂ → ℂ := fun z => sinh ((Real.pi : ℂ) * z) with hS
  set k : ℂ → ℂ := dslope S 0 with hk
  set H : ℂ → ℂ := fun z => k z * S z with hH
  set G₀ : ℂ → E := fun z => g z - sinh z • v with hG₀
  set G : ℂ → E := dslope G₀ 0 with hG
  have hSd : Differentiable ℂ S := by fun_prop
  have hG₀d : Differentiable ℂ G₀ := hg.sub (Complex.differentiable_sinh.smul_const v)
  have hkd : Differentiable ℂ k := differentiable_dslope hSd
  have hHd : Differentiable ℂ H := hkd.mul hSd
  have hGd : Differentiable ℂ G := differentiable_dslope hG₀d
  have hS0 : S 0 = 0 := by simp [hS]
  have hS' : HasDerivAt S (Real.pi : ℂ) 0 := by
    have h3 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) (Real.pi : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)
    simpa using h3.csinh
  have hk0 : k 0 = (Real.pi : ℂ) := by rw [hk, dslope_same]; exact hS'.deriv
  have hG₀0 : G₀ 0 = 0 := by simp [hG₀, h0]
  have hG0 : G 0 = 0 := by
    have h3 : HasDerivAt G₀ (v - (1 : ℂ) • v) 0 := by
      have h4 := (hg 0).hasDerivAt.sub ((Complex.hasDerivAt_sinh 0).smul_const v)
      rw [Complex.cosh_zero] at h4
      exact h4
    rw [hG, dslope_same, h3.deriv, one_smul, sub_self]
  have hoff : ∀ z : ℂ, z ≠ 0 → H z = z⁻¹ * S z ^ 2 ∧ G z = z⁻¹ • G₀ z := by
    intro z hz
    constructor
    · simp only [hH]
      rw [hk, dslope_of_ne _ hz, slope_def_module, hS0, sub_zero, sub_zero, smul_eq_mul]; ring
    · rw [hG, dslope_of_ne _ hz, slope_def_module, hG₀0, sub_zero, sub_zero]
  have hSge : ∀ z : ℂ, Real.sinh (Real.pi * |z.re|) ≤ ‖S z‖ := by
    intro z
    have h4 := norm_sinh_ge (Real.pi * z.re) (Real.pi * z.im)
    rw [← pi_line, re_add_im, abs_mul, abs_of_pos Real.pi_pos] at h4
    exact h4
  have hzero : ∀ z : ℂ, |z.im| ≤ 1 / 2 → z ≠ 0 → S z ≠ 0 := by
    intro z hz hz0 h
    apply hz0
    have h4 := hSge z
    rw [h, norm_zero] at h4
    have h5 : Real.pi * |z.re| ≤ 0 := Real.sinh_nonpos_iff.mp h4
    have hx : z.re = 0 := by
      have := Real.pi_pos
      have h6 : |z.re| ≤ 0 := by nlinarith [abs_nonneg z.re]
      exact abs_nonpos_iff.mp h6
    have h7 : S z = sinh (((Real.pi * z.re : ℝ) : ℂ) + ((Real.pi * z.im : ℝ) : ℂ) * I) := by
      simp only [hS]; rw [← pi_line, re_add_im]
    rw [h7, hx, mul_zero, ofReal_zero, zero_add, Complex.sinh_mul_I, ← ofReal_sin] at h
    have h8 : Real.sin (Real.pi * z.im) = 0 := by
      rcases mul_eq_zero.mp h with h9 | h9
      · exact ofReal_eq_zero.mp h9
      · exact absurd h9 I_ne_zero
    have h9 := abs_le.mp hz
    have hy : z.im = 0 := by
      have h10 := (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [Real.pi_pos]) (by
        nlinarith [Real.pi_pos])).mp h8
      rcases mul_eq_zero.mp h10 with h11 | h11
      · exact absurd h11 Real.pi_pos.ne'
      · exact h11
    exact Complex.ext hx hy
  have hsimple : ∀ z ∈ {z : ℂ | |z.im| ≤ 1 / 2}, H z = 0 → deriv H z ≠ 0 ∧ G z = 0 := by
    intro z hz h
    have hz0 : z = 0 := by
      by_contra hne
      rw [(hoff z hne).1] at h
      exact (mul_ne_zero (inv_ne_zero hne) (pow_ne_zero 2 (hzero z hz hne))) h
    subst hz0
    refine ⟨?_, hG0⟩
    have h3 := (hkd 0).hasDerivAt.mul hS'
    have h4 : deriv H 0 = deriv k 0 * S 0 + k 0 * (Real.pi : ℂ) := h3.deriv
    rw [h4, hS0, mul_zero, zero_add, hk0]
    exact mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hquot : ∀ z : ℂ, |z.im| ≤ 1 / 2 → z ≠ 0 → quot G H z = (S z ^ 2)⁻¹ • G₀ z := by
    intro z hz hz0
    obtain ⟨e1, e2⟩ := hoff z hz0
    have h3 : H z ≠ 0 := by
      rw [e1]; exact mul_ne_zero (inv_ne_zero hz0) (pow_ne_zero 2 (hzero z hz hz0))
    rw [quot_of_ne h3, e1, e2, smul_smul, mul_inv, inv_inv]
    congr 1
    field_simp
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 0 (by norm_num))
  have hbound : ∀ z : ℂ, |z.im| ≤ 1 / 2 → 1 ≤ |z.re| →
      ‖quot G H z‖ ≤ 16 * (M + ‖v‖) * Real.exp (-|z.re|) := by
    intro z hz hx
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hx
    have h3 : Real.exp (2 * |z.re|) / 4 ≤ ‖S z‖ := by
      refine le_trans ?_ (hSge z)
      have h5 := exp_le_sinh hx
      have h6 : Real.sinh (2 * |z.re|) ≤ Real.sinh (Real.pi * |z.re|) := by
        apply Real.sinh_le_sinh.mpr
        have := Real.pi_gt_three
        nlinarith [abs_nonneg z.re]
      linarith
    have h7 : 0 < ‖S z‖ := lt_of_lt_of_le (by positivity) h3
    rw [hquot z hz hz0, norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ (pow_pos h7 2)]
    have h8 : ‖G₀ z‖ ≤ (M + ‖v‖) * Real.exp |z.re| := by
      have h9 := norm_line_le hb z hz
      have h10 := norm_sinh_le z.re z.im
      rw [re_add_im] at h10
      have h11 : Real.cosh z.re ≤ Real.exp |z.re| := by
        rw [← Real.cosh_abs]; exact cosh_le_exp (abs_nonneg _)
      have h12 : 1 ≤ Real.exp |z.re| := Real.one_le_exp (abs_nonneg _)
      calc ‖G₀ z‖ ≤ ‖g z‖ + ‖sinh z • v‖ := norm_sub_le _ _
        _ ≤ M + Real.exp |z.re| * ‖v‖ := by rw [norm_smul]; gcongr; exact h10.trans h11
        _ ≤ M * Real.exp |z.re| + Real.exp |z.re| * ‖v‖ := by
            have := mul_le_mul_of_nonneg_left h12 hM; linarith
        _ = _ := by ring
    have h13 : (Real.exp (2 * |z.re|) / 4) ^ 2 ≤ ‖S z‖ ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    have h14 : 0 ≤ M + ‖v‖ := by positivity
    have h15 : Real.exp |z.re| ≤ Real.exp (2 * |z.re|) ^ 2 * Real.exp (-|z.re|) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr; push_cast; linarith
    calc ‖G₀ z‖ ≤ (M + ‖v‖) * Real.exp |z.re| := h8
      _ ≤ (M + ‖v‖) * (Real.exp (2 * |z.re|) ^ 2 * Real.exp (-|z.re|)) :=
          mul_le_mul_of_nonneg_left h15 h14
      _ = (Real.exp (2 * |z.re|) / 4) ^ 2 * (16 * (M + ‖v‖) * Real.exp (-|z.re|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h13 (by positivity)
  have hcont := continuousOn_quot hGd hHd hsimple
  have hdiff : ∀ z : ℂ, |z.im| < 1 / 2 → z ≠ 0 → DifferentiableAt ℂ (quot G H) z := by
    intro z hz hz0
    refine differentiableAt_quot hGd hHd ?_
    rw [(hoff z hz0).1]
    exact mul_ne_zero (inv_ne_zero hz0) (pow_ne_zero 2 (hzero z hz.le hz0))
  have hshift := strip_shift hcont hdiff hbound
  have i1 := integrable_line hcont hbound (y := 1 / 2) (by rw [abs_of_pos (by norm_num)])
  have i2 := integrable_line hcont hbound (y := -(1 / 2)) (by rw [abs_neg, abs_of_pos (by norm_num)])
  have hline : ∀ t : ℝ, quot G H (t + (1 / 2 : ℝ) * I) - quot G H (t + (-(1 / 2) : ℝ) * I) =
      -(((Real.cosh (Real.pi * t) ^ 2 : ℝ) : ℂ)⁻¹ •
        (g (t + (1 / 2 : ℝ) * I) - g (t + (-(1 / 2) : ℝ) * I))) +
      (((Real.cosh (Real.pi * t) ^ 2 : ℝ) : ℂ)⁻¹ *
        (sinh (t + (1 / 2 : ℝ) * I) - sinh (t + (-(1 / 2) : ℝ) * I))) • v := by
    intro t
    have h5 : ∀ {s : ℝ}, (s = 1 / 2 ∨ s = -(1 / 2)) → quot G H (t + s * I) =
        -(((Real.cosh (Real.pi * t) ^ 2 : ℝ) : ℂ)⁻¹ • (g (t + s * I) - sinh (t + s * I) • v)) := by
      intro s hs
      have h6 : S (t + s * I) ^ 2 = -((Real.cosh (Real.pi * t) ^ 2 : ℝ) : ℂ) := sinh_pi_edge t s hs
      have h7 : ((t : ℂ) + s * I) ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        rw [im_line, zero_im] at this
        rcases hs with rfl | rfl <;> norm_num at this
      have h8 : |((t : ℂ) + s * I).im| ≤ 1 / 2 := by
        rw [im_line]
        rcases hs with rfl | rfl
        · rw [abs_of_pos (by norm_num)]
        · rw [abs_neg, abs_of_pos (by norm_num)]
      rw [hquot _ h8 h7, h6, inv_neg, neg_smul]
    rw [h5 (Or.inl rfl), h5 (Or.inr rfl)]
    simp only [smul_sub, mul_sub, sub_smul, smul_smul]
    abel
  have i3 : Integrable fun t : ℝ => (((Real.cosh (Real.pi * t) ^ 2 : ℝ) : ℂ)⁻¹ *
      (sinh (t + (1 / 2 : ℝ) * I) - sinh (t + (-(1 / 2) : ℝ) * I))) • v := by
    refine Integrable.smul_const ?_ v
    refine (integrable_cosh_ratio.ofReal.const_mul (((2 * Real.sin (1 / 2) : ℝ) : ℂ) * I)).congr
      (Eventually.of_forall fun t => (slope_integrand t).symm)
  have i4 : Integrable fun t : ℝ => ((Real.cosh (Real.pi * t) ^ 2 : ℝ) : ℂ)⁻¹ •
      (g (t + (1 / 2 : ℝ) * I) - g (t + (-(1 / 2) : ℝ) * I)) := by
    refine (i3.sub (i1.sub i2)).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply]
    rw [hline t]; abel
  have h3 : (0 : E) = ∫ t : ℝ, (quot G H (t + (1 / 2 : ℝ) * I) - quot G H (t + (-(1 / 2) : ℝ) * I)) := by
    rw [integral_sub i1 i2, hshift, sub_self]
  have h4 := integral_add i4.neg i3
  simp only [Pi.neg_apply] at h4
  rw [integral_congr_ae (Eventually.of_forall hline), h4, integral_neg, integral_smul_const] at h3
  rw [slopeConst]
  exact (neg_add_eq_zero.mp h3.symm)

end GibbsDepth.Strip
