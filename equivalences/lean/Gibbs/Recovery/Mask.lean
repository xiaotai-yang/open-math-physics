import Gibbs.Recovery.Strip

/-! # Analytic damping that preserves the two endpoints -/
noncomputable section
open Complex Set
namespace Gibbs.Recovery

def mask (a : ℝ) (z : ℂ) := Complex.exp (-(a:ℂ) * Complex.cos (z-1/2))

lemma mask_diff (a : ℝ) : Differentiable ℂ (mask a) := by unfold mask; fun_prop

lemma mask_end (a : ℝ) : mask a 1 = mask a 0 := by
  rw [mask, mask, zero_sub, cos_neg, show (1:ℂ)-1/2 = 1/2 by norm_num]

lemma mask_real (a x : ℝ) :
    mask a x = (Real.exp (-a * Real.cos (x-1/2)) : ℂ) := by
  simp [mask]

lemma mask_mid (a : ℝ) : mask a (1/2) = (Real.exp (-a) : ℂ) := by simp [mask]

lemma mask_zero (a : ℝ) : mask a 0 = (Real.exp (-a * Real.cos (1/2)) : ℂ) := by
  simpa only [ofReal_zero, zero_sub, Real.cos_neg] using mask_real a 0

lemma mask_exponent (a : ℝ) (z : ℂ) :
    let w := -(a:ℂ)*Complex.cos (z-1/2)
    w.re = -a * Real.cos (z.re-1/2) * Real.cosh z.im ∧
    w.im = a * Real.sin (z.re-1/2) * Real.sinh z.im := by
  rw [Complex.cos_eq, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin, ← ofReal_sinh]
  have hr : (z - 1/2).re = z.re-1/2 := by simp
  have hi : (z - 1/2).im = z.im := by simp
  simp only [hr, hi, neg_re, neg_im, sub_re, sub_im, I_re, I_im,
    mul_re, mul_im, ofReal_re, ofReal_im, neg_zero, mul_zero, zero_mul, add_zero,
    sub_zero, zero_sub, neg_neg, neg_mul, mul_neg, mul_assoc]
  all_goals simp

lemma cos_lower {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1/2 ≤ Real.cos (x-1/2) := by
  apply le_trans _ Real.one_sub_sq_div_two_le_cos
  nlinarith [hx.1, hx.2, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

lemma mask_scale {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z.re ∈ Icc (0:ℝ) 1) :
    ‖mask a z‖ ≤ Real.exp (-(a/4) * Real.exp |z.im|) := by
  rw [mask, norm_exp, (mask_exponent a z).1, Real.exp_le_exp]
  have h : Real.exp |z.im| / 2 ≤ Real.cosh z.im := by
    rw [← Real.cosh_abs z.im, Real.cosh_eq]
    linarith [Real.exp_pos (-|z.im|)]
  have p := mul_le_mul_of_nonneg_left
    (mul_le_mul (cos_lower hz) h (by positivity) (by linarith [cos_lower hz])) ha
  linarith

lemma mask_contract {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z.re ∈ Icc (0:ℝ) 1) :
    ‖mask a z‖ ≤ 1 :=
  (mask_scale ha hz).trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le))

lemma mask_im {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z.re ∈ Icc (0:ℝ) 1) :
    |(mask a z).im| ≤ a * |Real.sinh z.im| := by
  have h := mask_contract ha hz
  rw [mask, norm_exp] at h
  rw [mask, exp_im, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) h).trans
  apply Real.abs_sin_le_abs.trans
  rw [(mask_exponent a z).2, abs_mul, abs_mul, abs_of_nonneg ha]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact mul_le_of_le_one_right ha (Real.abs_sin_le_one _)

lemma mask_near {a : ℝ} (ha : 0 ≤ a) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |Real.exp (-a*Real.cos (x-1/2)) - 1| ≤ a := by
  apply abs_le.mpr
  constructor
  · have h := (Real.one_sub_le_exp_neg a).trans
      (Real.exp_le_exp.mpr (le_mul_of_le_one_right (neg_nonpos.mpr ha) (Real.cos_le_one (x-1/2))))
    linarith
  · have h := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
        (show 0 ≤ Real.cos (x-1/2) by linarith [cos_lower hx]))
    linarith

end Gibbs.Recovery
