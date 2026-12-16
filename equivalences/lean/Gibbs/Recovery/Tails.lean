import Gibbs.Recovery.Mask

/-!
# Long real times and short real times

The exponent L may grow with the size of the cut. It appears linearly
in the rate paid for damping.
-/
noncomputable section
open Complex Set
namespace Gibbs.Recovery

def price (L s : ℝ) := 4 * L * (s+1) * Real.exp (-s)

variable {L s u : ℝ}

lemma price_pos (hl : 1 ≤ L) (hs : 1 ≤ s) : 0 < price L s := by
  have : 0 < L := by linarith
  have : 0 < s := by linarith
  unfold price
  positivity

lemma pay_growth (hl : 1 ≤ L) (hs : 1 ≤ s) (hu : s ≤ u) :
    L * u ≤ price L s / 4 * Real.exp u := by
  have m : u ≤ (s+1)*Real.exp (-s + u) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith :
      0 ≤ s+1))
    nlinarith
  apply (mul_le_mul_of_nonneg_left m (show 0 ≤ L by linarith)).trans
  rw [Real.exp_add,price]
  exact le_of_eq (by ring)

lemma pay_long (hl : 1 ≤ L) (hs : 1 ≤ s) (hu : s ≤ u) :
    1 ≤ price L s * Real.sinh (Real.pi * u) := by
  have hk : 0 ≤ u := by linarith
  have h : Real.exp u ≤ Real.sinh (Real.pi * u) := by
    apply le_trans _ (Real.sinh_le_sinh.mpr
      (mul_le_mul_of_nonneg_right Real.two_le_pi hk))
    rw [Real.sinh_two_mul]
    have m : 1 ≤ Real.sinh u :=
      (hs.trans hu).trans (Real.self_le_sinh_iff.mpr hk)
    have n := mul_le_mul_of_nonneg_right m (Real.cosh_pos u).le
    rw [Real.cosh_eq] at n ⊢
    linarith [Real.exp_pos (-u)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (price_pos hl hs).le)
  have r := pay_growth hl hs hu
  have : 1 ≤ L*u := one_le_mul_of_one_le_of_one_le hl (hs.trans hu)
  linarith

lemma absorb_imag (t : ℝ) :
    |t| ≤ |Real.sinh (Real.pi*t)| ∧ |Real.sinh t| ≤ |Real.sinh (Real.pi*t)| := by
  rw [Real.abs_sinh, Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos]
  have e : |t| ≤ Real.pi*|t| :=
    le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi])
  exact ⟨e.trans (Real.self_le_sinh_iff.mpr (by positivity)), Real.sinh_le_sinh.mpr e⟩


lemma edge_small {b : ℝ} (hl : 1 ≤ L) (hs : 1 ≤ s) (hb : 0 ≤ b)
    (z y : ℂ) (hz : z.re ∈ Icc (0:ℝ) 1) (h : ‖y‖ ≤ 2) (k : |y.im| ≤ b*|z.im|) :
    |(mask (price L s) z * y).im| ≤ (b + 2*price L s) * |Real.sinh (Real.pi*z.im)| := by
  have ha := (price_pos hl hs).le
  rw [mul_im, add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  apply add_le_add
  · apply (mul_le_of_le_one_left (abs_nonneg _)
      ((abs_re_le_norm _).trans (mask_contract ha hz))).trans
    exact k.trans (mul_le_mul_of_nonneg_left (absorb_imag _).1 hb)
  · rw [mul_comm |(mask _ _).im|, mul_assoc]
    exact mul_le_mul ((abs_re_le_norm _).trans h)
      ((mask_im ha hz).trans (mul_le_mul_of_nonneg_left (absorb_imag _).2 ha))
      (abs_nonneg _) (by norm_num)

lemma edge_large {b : ℝ} (hl : 1 ≤ L) (hs : 1 ≤ s) (hb : 0 ≤ b)
    (z y : ℂ) (hz : z.re ∈ Icc (0:ℝ) 1) (hu : s ≤ |z.im|)
    (h : ‖y‖ ≤ Real.exp (L*|z.im|)) :
    |(mask (price L s) z * y).im| ≤ (b + 2*price L s) * |Real.sinh (Real.pi*z.im)| := by
  have ha := (price_pos hl hs).le
  apply (abs_im_le_norm _).trans
  rw [norm_mul, Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos]
  apply le_trans _ ((pay_long hl hs hu).trans (mul_le_mul_of_nonneg_right
    (show price L s ≤ b+2*price L s by linarith)
    (Real.sinh_nonneg_iff.mpr (by positivity))))
  apply (mul_le_mul (mask_scale ha hz) h (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_one_iff,neg_mul]
  linarith [pay_growth hl hs hu]

end Gibbs.Recovery
