import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# A quotient for the recovery estimate

On the two vertical sides the denominator is purely imaginary. Only the
imaginary part of a scalar test enters the boundary bound on its quotient.
-/
noncomputable section
open Complex Set Filter Topology
namespace Gibbs.Recovery

def wave (z : ℂ) := Complex.sin (Real.pi * z)

lemma wave_zero : wave 0 = 0 := by simp [wave]
lemma wave_one : wave 1 = 0 := by simp [wave]
lemma wave_half : wave (1/2) = 1 := by
  rw [wave, ← mul_div_assoc, mul_one, Complex.sin_pi_div_two]

lemma wave_diff (z : ℂ) :
    HasDerivAt wave (Complex.cos (Real.pi*z) * Real.pi) z := by
  simpa [wave, Function.comp_def] using
    (Complex.hasDerivAt_sin _).comp z ((hasDerivAt_id' z).const_mul (Real.pi : ℂ))

lemma wave_ne {z : ℂ} (hz : z.re ∈ Icc (0:ℝ) 1) (he : ¬(z = 0 ∨ z = 1)) :
    wave z ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp h
  have e : z = m := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (hm.trans (mul_comm _ _))
  have hr : (m : ℂ).re = (m : ℝ) := by simp
  rw [e, hr] at hz
  have h₁ : (0:ℤ) ≤ m := by exact_mod_cast hz.1
  have h₂ : m ≤ (1:ℤ) := by exact_mod_cast hz.2
  apply he
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp [e]

lemma im_le_sin (z : ℂ) : |z.im| ≤ ‖Complex.sin z‖ := by
  apply (Real.self_le_sinh_iff.mpr (abs_nonneg z.im)).trans
  rw [← Real.abs_sinh]
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, Complex.sq_norm, Complex.sin_eq, ← ofReal_sin, ← ofReal_cos,
    ← ofReal_cosh, ← ofReal_sinh, ← ofReal_mul, ← ofReal_mul, normSq_apply]
  simp only [add_re, add_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im, neg_zero,
    add_zero, zero_add]
  have h : Real.cosh z.im ^ 2 = 1 + Real.sinh z.im ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq z.im]
  simp only [mul_mul_mul_comm (Real.sin z.re) _ (Real.sin z.re),
    mul_mul_mul_comm (Real.cos z.re) _ (Real.cos z.re), ← sq, h]
  nlinarith [congrArg (fun t => t * Real.sinh z.im ^ 2)
    (Real.sin_sq_add_cos_sq z.re), sq_nonneg (Real.sin z.re)]

lemma im_le_wave (z : ℂ) : |z.im| ≤ ‖wave z‖ := by
  apply le_trans _ (im_le_sin _)
  rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul, abs_of_pos Real.pi_pos]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi])

lemma wave_left (t : ℝ) :
    wave (t*I) = (Real.sinh (Real.pi*t) : ℂ)*I := by
  rw [wave, ← mul_assoc, ← ofReal_mul, sin_mul_I, ofReal_sinh]

lemma wave_right (t : ℝ) :
    wave (1 + t*I) = -((Real.sinh (Real.pi*t) : ℂ)*I) := by
  rw [← wave_left, wave, wave, mul_add, mul_one, add_comm, sin_add_pi]

end Gibbs.Recovery
