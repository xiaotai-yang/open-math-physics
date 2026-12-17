import Magnets.Wave.Residual

/-! # Integrating the real-time loss for a single letter -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

def envelope (t : ℝ) := exp (π * |t| / 2)
def factor := 1 + rms envelope

lemma factor_pos : 0 < factor := add_pos_of_pos_of_nonneg zero_lt_one (rms_pos _)

lemma envelope_bound (t : ℝ) :
    weight t * envelope t ^ 2 ≤ 4 * Rows.tail (2*π) t := by
  have e : exp (2*π*|t|) ≤ exp (2*π*t) + exp (-(2*π*t)) := by
    rcases le_total 0 t with p|p
    · rw [abs_of_nonneg p]
      exact le_add_of_nonneg_right (exp_nonneg _)
    rw [abs_of_nonpos p,mul_neg]
    exact le_add_of_nonneg_left (exp_nonneg _)
  rw [weight,Rows.density]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (exp_pos _) e)
    zero_le_two) (sq_nonneg _)).trans_eq ?_
  rw [envelope,Rows.tail,div_eq_mul_inv,←exp_neg,←exp_nat_mul,
    mul_assoc, mul_assoc,←exp_add]
  push_cast
  ring_nf

lemma envelope_good : good envelope := by
  apply ((Rows.tail_finite (show 0 < 2*π by positivity)).const_mul 4).mono'
  · unfold weight envelope Rows.density
    exact Continuous.aestronglyMeasurable (by fun_prop (disch:=intro; positivity))
  filter_upwards with t
  rw [Real.norm_of_nonneg (mul_nonneg (weight_pos _).le (sq_nonneg _))]
  exact envelope_bound t

lemma defect_cut (q : 0 ≤ t) (l : 4*|s| ≤ 1/2) (h : Rows.energy D A Y ≤ x) :
    defect D s Y (Rows.cut D A t) ≤ factor * (√x * Rows.moveCost t) := by
  have p := mul_nonneg (sqrt_nonneg x) (Rows.moveCost_nonneg q)
  rw [mul_comm factor]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one : rms envelope ≤ factor) p)
  rw [← rms_scale p]
  apply rms_mono (orbit_good _ _ _ _) (envelope_good.scale _) (fun _ => matHsNorm_nonneg _)
  intro u
  have z := Rows.cut_residual q (by norm_num : |(0:ℝ)| ≤ 2) h (4*s*u)
  rw [move,Energy.slide,neg_zero,Energy.power_zero,one_mul,mul_one] at z
  apply z.trans
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) p
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l (abs_nonneg u)) pi_pos.le]
end Magnets.Wave
