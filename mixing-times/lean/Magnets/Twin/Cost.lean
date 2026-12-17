import Magnets.Twin.Combine

/-! # A bandwidth proportional to log volume plus cut width -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Twin
open Magnets.Wave Gibbs.Double
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable [DecidableEq ι] {K : Energy ι} {P Q : Op ι}

open Gibbs.Copy

def bandRate (r : ℝ) := Rows.speed r 8
def fee (r : ℝ) := 3*factor + Rows.costRate (bandRate r)

lemma fee_pos (p : 0 < a) : 0 < fee a :=
  add_pos (mul_pos (by norm_num) factor_pos)
    (Rows.costRate_pos (Rows.speed_pos p (by norm_num)).le)

lemma band_pos (p : 0 < a) (k : 1 ≤ x) : 0 ≤ bandRate a * x :=
  mul_nonneg (Rows.speed_pos p (by norm_num)).le (zero_le_one.trans k)

lemma band_error (p : 0 < a) (k : 1 ≤ x) :
    3 * (Rows.tailCost a * Rows.tail a (bandRate a*x)) ≤ rate 8 x := by
  have h := Rows.error_bound p (show (0:ℝ) ≤ 8 by norm_num) k
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  have u : 3 ≤ exp (2*x) := by linarith [add_one_le_exp (2*x)]
  refine (mul_le_mul_of_nonneg_right u (rate_pos _ _).le).trans_eq ?_
  rw [rate,rate,←exp_add]
  ring_nf

lemma band_defect (p : 0 < a) (k : 1 ≤ x) (y : ℝ) :
    3 * (factor * (√y * Rows.moveCost (bandRate a*x))) ≤ exp (fee a * x)*√y := by
  have b : 0 ≤ bandRate a := (Rows.speed_pos p (by norm_num)).le
  have c := Rows.moveCost_nonneg (band_pos p k)
  have w : Rows.moveCost (bandRate a * x) ≤ exp (Rows.costRate (bandRate a)*x) := by
    apply le_trans _ ((Rows.single_rate b k).trans (exp_le_exp.mpr
      (show (Rows.costRate (bandRate a)-1)*x ≤ Rows.costRate (bandRate a)*x by linarith)))
    unfold Rows.single
    linarith
  have f := factor_pos
  have e : 3 * factor ≤ exp (3*factor*x) := by
    linarith [le_mul_of_one_le_right (show 0 ≤ 3*factor by positivity) k,add_one_le_exp (3*factor*x)]
  rw [fee,add_mul,exp_add]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul e w c (exp_nonneg _)) (sqrt_nonneg _))

end Magnets.Twin
