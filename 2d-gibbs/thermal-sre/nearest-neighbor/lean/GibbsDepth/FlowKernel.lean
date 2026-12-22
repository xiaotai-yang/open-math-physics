import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 7.2: the kernel with a doubly exponential tail

`μ(u) = c e^{-cosh u}` is normalized to have integral one. The same function is used on the real
line and on the line shifted by `i/2`. This file proves the scalar identity behind Eq. (88): the two
multipliers obey `e^{-x/2} b(x) - a(x) = -∫₀^{1/2} e^{-xs} ds` for every real energy difference `x`.
-/

noncomputable section
open MeasureTheory Filter Complex Set
open scoped Topology Interval

namespace GibbsDepth.Kernel

/-- `e^{-cosh z}`. -/
def bump (z : ℂ) : ℂ := exp (-cosh z)

theorem differentiable_bump : Differentiable ℂ bump :=
  (Complex.differentiable_cosh.neg).cexp

theorem one_add_sq_le_cosh (x : ℝ) : 1 + x ^ 2 / 4 ≤ Real.cosh x := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  have h2 := Real.add_one_le_exp (-|x|)
  rw [sq_abs] at h1
  linarith

theorem cos_ge {y : ℝ} (h0 : |y| ≤ 1 / 2) : 4 / 5 ≤ Real.cos y := by
  have h := Real.one_sub_sq_div_two_le_cos (x := y)
  have : y ^ 2 ≤ (1 / 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  linarith

/-- The doubly exponential bound, uniform on the strip of width `1/2`. -/
theorem norm_bump_le (x : ℝ) {y : ℝ} (hy : |y| ≤ 1 / 2) :
    ‖bump (x + y * I)‖ ≤ Real.exp (-(4 / 5) * Real.cosh x) := by
  rw [bump, norm_exp]
  apply Real.exp_le_exp.mpr
  have e : (-cosh ((x : ℂ) + y * I)).re = -(Real.cosh x * Real.cos y) := by
    rw [neg_re, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    simp [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [e]
  have := mul_le_mul_of_nonneg_left (cos_ge hy) (Real.cosh_pos x).le
  linarith

theorem norm_bump_le_gauss (x : ℝ) {y : ℝ} (hy : |y| ≤ 1 / 2) :
    ‖bump (x + y * I)‖ ≤ Real.exp (-(1 / 5) * x ^ 2) := by
  refine (norm_bump_le x hy).trans (Real.exp_le_exp.mpr ?_)
  have := one_add_sq_le_cosh x
  nlinarith

/-- The dominating function used for all integrability statements. -/
theorem integrable_dom : Integrable fun x : ℝ => (1 + |x|) * Real.exp (-(1 / 5) * x ^ 2) := by
  have h1 : Integrable fun x : ℝ => Real.exp (-(1 / 5) * x ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h2 : Integrable fun x : ℝ => x * Real.exp (-(1 / 5) * x ^ 2) :=
    integrable_mul_exp_neg_mul_sq (by norm_num)
  refine (h1.add h2.abs).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  ring

/-- Functions of at most linear growth are integrable against the kernel on each line. -/
theorem integrable_bump_mul {f : ℂ → ℂ} (hf : Continuous f) {M : ℝ} {y : ℝ} (hy : |y| ≤ 1 / 2)
    (hb : ∀ x : ℝ, ‖f (x + y * I)‖ ≤ M * (1 + |x|)) :
    Integrable fun x : ℝ => bump (x + y * I) * f (x + y * I) := by
  have hc : Continuous fun x : ℝ => (x : ℂ) + y * I := by fun_prop
  refine (integrable_dom.const_mul M).mono'
    ((differentiable_bump.continuous.comp hc).mul (hf.comp hc)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  have h1 := norm_bump_le_gauss x hy
  have h2 := hb x
  have h3 : 0 ≤ M * (1 + |x|) := (norm_nonneg _).trans h2
  calc ‖bump (x + y * I)‖ * ‖f (x + y * I)‖
      ≤ Real.exp (-(1 / 5) * x ^ 2) * (M * (1 + |x|)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
    _ = M * ((1 + |x|) * Real.exp (-(1 / 5) * x ^ 2)) := by ring

/-- Contour shift by `i/2` against the kernel, for entire functions of linear growth. -/
theorem shift {f : ℂ → ℂ} (hf : Differentiable ℂ f) {M : ℝ}
    (hb : ∀ x y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ‖f (x + y * I)‖ ≤ M * (1 + |x|)) :
    ∫ x : ℝ, bump (x + (1 / 2 : ℝ) * I) * f (x + (1 / 2 : ℝ) * I) =
      ∫ x : ℝ, bump x * f x := by
  set g : ℂ → ℂ := fun z => bump z * f z with hg
  have hgd : Differentiable ℂ g := differentiable_bump.mul hf
  have h0 : Integrable fun x : ℝ => g (x + (0 : ℝ) * I) :=
    integrable_bump_mul hf.continuous (by norm_num) fun x => hb x 0 le_rfl (by norm_num)
  have h1 : Integrable fun x : ℝ => g (x + (1 / 2 : ℝ) * I) :=
    integrable_bump_mul hf.continuous (by norm_num [abs_of_pos]) fun x =>
      hb x (1 / 2) (by norm_num) le_rfl
  have hM : 0 ≤ M := by
    have := (norm_nonneg _).trans (hb 0 0 le_rfl (by norm_num))
    simpa using this
  -- the rectangle identity at height `1/2`
  have hrect : ∀ T : ℝ, (∫ x : ℝ in (-T)..T, g (x + (0 : ℝ) * I)) -
      (∫ x : ℝ in (-T)..T, g (x + (1 / 2 : ℝ) * I)) =
      I * (∫ y : ℝ in (0 : ℝ)..(1 / 2), g (-T + y * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..(1 / 2), g (T + y * I)) := by
    intro T
    have h := integral_boundary_rect_eq_zero_of_differentiableOn g (-T : ℂ) (T + (1 / 2 : ℝ) * I)
      hgd.differentiableOn
    simp only [neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, add_re, mul_re, I_re, mul_zero, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add, smul_eq_mul, ofReal_neg] at h
    linear_combination h
  -- the vertical sides vanish
  have hside : ∀ s : ℝ, (s = 1 ∨ s = -1) → Tendsto (fun T : ℝ =>
      ∫ y : ℝ in (0 : ℝ)..(1 / 2), g ((s * T : ℝ) + y * I)) atTop (𝓝 0) := by
    intro s hs
    have hs1 : ∀ T : ℝ, |s * T| = |T| := fun T => by
      rcases hs with rfl | rfl <;> simp
    have hs2 : ∀ T : ℝ, (s * T) ^ 2 = T ^ 2 := fun T => by
      rcases hs with rfl | rfl <;> ring
    have hbound : ∀ T : ℝ, ‖∫ y : ℝ in (0 : ℝ)..(1 / 2), g ((s * T : ℝ) + y * I)‖ ≤
        M * ((1 + |T|) * Real.exp (-(1 / 5) * T ^ 2)) := by
      intro T
      have h2 : ∀ y ∈ Ι (0 : ℝ) (1 / 2), ‖g ((s * T : ℝ) + y * I)‖ ≤
          M * ((1 + |T|) * Real.exp (-(1 / 5) * T ^ 2)) := by
        intro y hy
        rw [uIoc_of_le (by norm_num)] at hy
        have hy' : |y| ≤ 1 / 2 := by rw [abs_of_pos hy.1]; exact hy.2
        have h3 := norm_bump_le_gauss (s * T) hy'
        have h4 := hb (s * T) y hy.1.le hy.2
        rw [hs1] at h4
        rw [hs2] at h3
        simp only [hg, norm_mul]
        calc _ ≤ Real.exp (-(1 / 5) * T ^ 2) * (M * (1 + |T|)) :=
              mul_le_mul h3 h4 (norm_nonneg _) (Real.exp_pos _).le
          _ = _ := by ring
      refine (intervalIntegral.norm_integral_le_of_norm_le_const h2).trans ?_
      have h5 : 0 ≤ M * ((1 + |T|) * Real.exp (-(1 / 5) * T ^ 2)) := by positivity
      rw [sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    refine squeeze_zero_norm hbound ?_
    rw [show (0 : ℝ) = M * 0 by ring]
    apply Tendsto.const_mul
    -- `(1 + T) e^{-T²/5} → 0`
    have h6 : Tendsto (fun T : ℝ => 25 * (T ^ 2)⁻¹ * 1 + 25 * T⁻¹ * 1) atTop (𝓝 (25 * 0 * 1 + 25 * 0 * 1)) :=
      (((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).const_mul 25).mul_const 1).add
        ((tendsto_inv_atTop_zero.const_mul 25).mul_const 1)
    simp only [mul_zero, zero_mul, add_zero, mul_one] at h6
    refine squeeze_zero' (Eventually.of_forall fun T => by positivity) ?_ h6
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have h7 : Real.exp (-(1 / 5) * T ^ 2) ≤ 25 * (T ^ 2)⁻¹ := by
      have h8 := Real.add_one_le_exp ((1 / 5) * T ^ 2)
      have h9 : (1 / 25) * T ^ 2 ≤ Real.exp ((1 / 5) * T ^ 2) := by nlinarith [sq_nonneg T]
      rw [show -(1 / 5) * T ^ 2 = -((1 / 5) * T ^ 2) by ring, Real.exp_neg]
      have h10 : 0 < (1 / 25) * T ^ 2 := by positivity
      calc (Real.exp ((1 / 5) * T ^ 2))⁻¹ ≤ ((1 / 25) * T ^ 2)⁻¹ := inv_anti₀ h10 h9
        _ = 25 * (T ^ 2)⁻¹ := by rw [mul_inv]; norm_num
    rw [abs_of_pos hT]
    calc (1 + T) * Real.exp (-(1 / 5) * T ^ 2) ≤ (1 + T) * (25 * (T ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h7 (by linarith)
      _ = 25 * (T ^ 2)⁻¹ + 25 * T⁻¹ := by field_simp
  have hL0 := intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
  have hL1 := intervalIntegral_tendsto_integral h1 tendsto_neg_atTop_atBot tendsto_id
  have hlim := hL0.sub hL1
  have hzero : Tendsto (fun T : ℝ => (∫ x : ℝ in (-T)..T, g (x + (0 : ℝ) * I)) -
      (∫ x : ℝ in (-T)..T, g (x + (1 / 2 : ℝ) * I))) atTop (𝓝 0) := by
    have h2 := ((hside (-1) (Or.inr rfl)).const_mul I).sub ((hside 1 (Or.inl rfl)).const_mul I)
    simp only [mul_zero, sub_self] at h2
    refine h2.congr fun T => ?_
    rw [hrect T]
    push_cast
    simp only [neg_mul, one_mul]
  have := tendsto_nhds_unique hlim hzero
  rw [sub_eq_zero] at this
  simp only [hg, ofReal_zero, zero_mul, add_zero] at this
  exact this.symm

/-! ### The primitive of a pure frequency -/

/-- `∫₀^z e^{ixt} dt`, an entire function of `z`. -/
def prim (x : ℝ) (z : ℂ) : ℂ := if x = 0 then z else (exp (I * x * z) - 1) / (I * x)

theorem differentiable_prim (x : ℝ) : Differentiable ℂ (prim x) := by
  unfold prim
  by_cases h : x = 0
  · simp only [h, if_true]; exact differentiable_id
  · simp only [h, if_false]; fun_prop

theorem prim_real (x u : ℝ) : ∫ t in (0 : ℝ)..u, exp (I * x * t) = prim x u := by
  unfold prim
  by_cases h : x = 0
  · have e : (fun t : ℝ => exp (I * (x : ℂ) * t)) = fun _ => (1 : ℂ) := by funext t; simp [h]
    rw [e, intervalIntegral.integral_const, if_pos h]
    change ((u - 0 : ℝ) : ℂ) * 1 = u
    simp
  · rw [if_neg h]
    have hne : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr h)
    have := integral_exp_mul_complex (a := 0) (b := u) hne
    rw [this]; simp

theorem prim_shift (x : ℝ) (v : ℂ) :
    prim x (v - (1 / 2 : ℝ) * I) = prim x (-((1 / 2 : ℝ) * I)) + exp (x / 2) * prim x v := by
  unfold prim
  by_cases h : x = 0
  · simp [h]; ring
  · simp only [h, if_false]
    have hne : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr h)
    have e1 : I * (x : ℂ) * (v - (1 / 2 : ℝ) * I) = x / 2 + I * x * v := by
      push_cast; linear_combination (-(x : ℂ) / 2) * I_mul_I
    have e2 : I * (x : ℂ) * -((1 / 2 : ℝ) * I) = x / 2 := by
      push_cast; linear_combination (-(x : ℂ) / 2) * I_mul_I
    rw [e1, e2, exp_add]
    field_simp
    ring

theorem norm_exp_sub_one_le (w : ℂ) : ‖exp w - 1‖ ≤ ‖w‖ * Real.exp |w.re| := by
  -- `e^w - 1 = ∫₀¹ w e^{sw} ds`
  have h : ∫ s in (0 : ℝ)..1, w * exp (s * w) = exp w - 1 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => exp (s * w)) (w * exp (s * w)) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w s := by
        simpa using (ofRealCLM.hasDerivAt (x := s)).mul_const w
      have := h1.cexp
      rwa [mul_comm] at this
    have hc : Continuous fun s : ℝ => w * exp (s * w) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]
    simp
  rw [← h]
  have hb : ∀ s ∈ Ι (0 : ℝ) 1, ‖w * exp (s * w)‖ ≤ ‖w‖ * Real.exp |w.re| := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    rw [norm_mul, norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    rw [re_ofReal_mul]
    calc s * w.re ≤ s * |w.re| := mul_le_mul_of_nonneg_left (le_abs_self _) hs.1.le
      _ ≤ 1 * |w.re| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
      _ = |w.re| := one_mul _
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq ?_
  simp

theorem norm_prim_le (x : ℝ) (z : ℂ) : ‖prim x z‖ ≤ ‖z‖ * Real.exp (|x| * |z.im|) := by
  unfold prim
  by_cases h : x = 0
  · simp [h]
  · rw [if_neg h, norm_div]
    have hx : 0 < ‖I * (x : ℂ)‖ := norm_pos_iff.mpr (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr h))
    rw [div_le_iff₀ hx]
    refine (norm_exp_sub_one_le _).trans_eq ?_
    have e : |(I * (x : ℂ) * z).re| = |x| * |z.im| := by
      have : (I * (x : ℂ) * z).re = -(x * z.im) := by simp [mul_re, mul_im]
      rw [this, abs_neg, abs_mul]
    rw [e, norm_mul]; ring

/-! ### Normalization and the two multipliers -/

theorem integrable_bump : Integrable fun x : ℝ => bump x := by
  have h := integrable_bump_mul (f := fun _ => 1) continuous_const (M := 1) (y := 0) (by norm_num)
    (fun x => by rw [norm_one]; linarith [abs_nonneg x])
  simpa using h

/-- The normalizing integral. -/
def mass : ℝ := ∫ x : ℝ, Real.exp (-Real.cosh x)

theorem bump_real (x : ℝ) : bump x = (Real.exp (-Real.cosh x) : ℂ) := by
  rw [bump]; push_cast; rfl

theorem integral_bump : ∫ x : ℝ, bump x = (mass : ℂ) := by
  rw [mass, ← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun x => bump_real x)

theorem const_mul_integral (r : ℂ) (f : ℝ → ℂ) : r * ∫ u, f u = ∫ u, r * f u :=
  (integral_const_mul r f).symm

theorem integral_mul_right' (r : ℂ) (f : ℝ → ℂ) : (∫ u, f u) * r = ∫ u, f u * r :=
  (integral_mul_const r f).symm

theorem mass_pos : 0 < mass := by
  have hi : Integrable fun x : ℝ => Real.exp (-Real.cosh x) := by
    have h := integrable_bump.norm
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [bump_real, norm_real, Real.norm_eq_abs, Real.abs_exp]
  rw [mass, integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) hi]
  have : Function.support (fun x : ℝ => Real.exp (-Real.cosh x)) = univ := by
    ext x; simp [Real.exp_ne_zero]
  rw [this]; simp

/-- The kernel on the real line, `μ(u)`. It generates the unitary on the left. -/
def nuA (u : ℝ) : ℂ := (mass : ℂ)⁻¹ * bump u

/-- The kernel on the shifted line, `μ(u + i/2)`. It generates the amplitude on the right. -/
def nuF (u : ℝ) : ℂ := (mass : ℂ)⁻¹ * bump (u + (1 / 2 : ℝ) * I)

theorem continuous_nuA : Continuous nuA :=
  continuous_const.mul (differentiable_bump.continuous.comp continuous_ofReal)

theorem continuous_nuF : Continuous nuF :=
  continuous_const.mul (differentiable_bump.continuous.comp (by fun_prop))

theorem norm_nuA_le (u : ℝ) : ‖nuA u‖ ≤ mass⁻¹ * Real.exp (-(4 / 5) * Real.cosh u) := by
  rw [nuA, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg mass_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr mass_pos.le)
  have := norm_bump_le u (y := 0) (by norm_num)
  simpa using this

theorem norm_nuF_le (u : ℝ) : ‖nuF u‖ ≤ mass⁻¹ * Real.exp (-(4 / 5) * Real.cosh u) := by
  rw [nuF, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg mass_pos.le]
  exact mul_le_mul_of_nonneg_left (norm_bump_le u (by norm_num [abs_of_pos]))
    (inv_nonneg.mpr mass_pos.le)

/-- The multiplier `-i ∫ ν(u) ∫₀^u e^{ixt} dt du` of a kernel. -/
def multiplier (ν : ℝ → ℂ) (x : ℝ) : ℂ := -I * ∫ u : ℝ, ν u * prim x u

/-- **The scalar form of Eq. (88).** -/
theorem multiplier_identity (x : ℝ) :
    exp (-(x / 2)) * multiplier nuF x - multiplier nuA x =
      -∫ s in (0 : ℝ)..(1 / 2), exp (-(x * s)) := by
  -- shift the contour in the second kernel
  set f : ℂ → ℂ := fun z => prim x (z - (1 / 2 : ℝ) * I) with hf
  have hfd : Differentiable ℂ f := (differentiable_prim x).comp (by fun_prop)
  have hfb : ∀ a y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ‖f (a + y * I)‖ ≤ Real.exp |x| * (1 + |a|) := by
    intro a y h0 h1
    have e : (a : ℂ) + y * I - (1 / 2 : ℝ) * I = a + (y - 1 / 2 : ℝ) * I := by push_cast; ring
    simp only [hf, e]
    refine (norm_prim_le _ _).trans ?_
    have him : ((a : ℂ) + ((y - 1 / 2 : ℝ) : ℂ) * I).im = y - 1 / 2 := by simp
    have hab : |y - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have hn : ‖(a : ℂ) + ((y - 1 / 2 : ℝ) : ℂ) * I‖ ≤ 1 + |a| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith
    rw [him, mul_comm]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) hn (norm_nonneg _) (Real.exp_pos _).le
    calc |x| * |y - 1 / 2| ≤ |x| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |x| := mul_one _
  have hshift := shift hfd hfb
  have hint : Integrable fun u : ℝ => bump u * prim x u := by
    have h := integrable_bump_mul (f := prim x) (differentiable_prim x).continuous (M := 1) (y := 0)
      (by norm_num) (fun a => by
        refine (norm_prim_le _ _).trans ?_
        simp only [ofReal_zero, zero_mul, add_zero, ofReal_im, abs_zero, mul_zero, Real.exp_zero,
          mul_one, norm_real, Real.norm_eq_abs]
        linarith [abs_nonneg a])
    simpa using h
  have hF : ∫ u : ℝ, nuF u * prim x u =
      prim x (-((1 / 2 : ℝ) * I)) + exp (x / 2) * ∫ u : ℝ, nuA u * prim x u := by
    have e1 : ∫ u : ℝ, nuF u * prim x u = (mass : ℂ)⁻¹ * ∫ u : ℝ, bump u * f u := by
      rw [← hshift, const_mul_integral]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [nuF, hf, add_sub_cancel_right]
      ring
    have e2 : ∫ u : ℝ, bump u * f u =
        (mass : ℂ) * prim x (-((1 / 2 : ℝ) * I)) + exp (x / 2) * ∫ u : ℝ, bump u * prim x u := by
      rw [← integral_bump, integral_mul_right', const_mul_integral,
        ← integral_add (integrable_bump.mul_const _) (hint.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [hf, prim_shift]
      ring
    have e3 : ∫ u : ℝ, nuA u * prim x u = (mass : ℂ)⁻¹ * ∫ u : ℝ, bump u * prim x u := by
      rw [const_mul_integral]
      exact integral_congr_ae (Eventually.of_forall fun u => by simp only [nuA]; ring)
    have hm : (mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr mass_pos.ne'
    rw [e1, e2, e3]
    field_simp
  have hexp : exp (-((x : ℂ) / 2)) * exp (x / 2) = 1 := by rw [← exp_add]; simp
  have hrhs : -I * (exp (-((x : ℂ) / 2)) * prim x (-((1 / 2 : ℝ) * I))) =
      -∫ s in (0 : ℝ)..(1 / 2), exp (-((x : ℂ) * s)) := by
    unfold prim
    by_cases h : x = 0
    · have e : (fun s : ℝ => exp (-((x : ℂ) * s))) = fun _ => (1 : ℂ) := by funext s; simp [h]
      have e2 : ∫ _s in (0 : ℝ)..(1 / 2), (1 : ℂ) = 1 / 2 := by
        rw [intervalIntegral.integral_const]
        change ((1 / 2 - 0 : ℝ) : ℂ) * 1 = 1 / 2
        push_cast; ring
      rw [e, e2, if_pos h, h]
      push_cast
      simp only [zero_div, neg_zero, exp_zero]
      linear_combination (1 / 2 : ℂ) * I_mul_I
    · rw [if_neg h]
      have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr h
      have h1 : ∫ s in (0 : ℝ)..(1 / 2), exp (-((x : ℂ) * s)) = (1 - exp (-((x : ℂ) / 2))) / x := by
        have h2 := integral_exp_mul_complex (a := 0) (b := 1 / 2) (neg_ne_zero.mpr hxc)
        have h3 : (fun s : ℝ => exp (-((x : ℂ) * s))) = fun s : ℝ => exp (-(x : ℂ) * s) := by
          funext s; ring_nf
        rw [h3, h2]
        push_cast
        rw [mul_zero, exp_zero, show -(x : ℂ) * (1 / 2) = -((x : ℂ) / 2) by ring]
        field_simp
        ring
      have e2 : I * (x : ℂ) * -((1 / 2 : ℝ) * I) = x / 2 := by
        push_cast; linear_combination (-(x : ℂ) / 2) * I_mul_I
      rw [h1, e2]
      have h4 : exp (-((x : ℂ) / 2)) * (exp (x / 2) - 1) = 1 - exp (-((x : ℂ) / 2)) := by
        rw [mul_sub, hexp, mul_one]
      rw [← mul_div_assoc, h4]
      field_simp
  rw [← hrhs, multiplier, multiplier, hF]
  linear_combination (-I * ∫ u : ℝ, nuA u * prim x u) * hexp

end GibbsDepth.Kernel
