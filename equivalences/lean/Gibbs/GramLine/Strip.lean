import Gibbs.GramLine.Weight

/-! # Two boundary envelopes on the interpolation strip -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.GramLine
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}
variable (f : ι → ℝ) (Y : ι → Op μ)


open Complex.HadamardThreeLines

def path (t : ℝ) (z : ℂ) := weighted f Y ((2*t:ℝ)*z)

def cap (t : ℝ) := exp (12*t^2+1)

lemma cap_pos (t : ℝ) : 0 < cap t := exp_pos _

lemma path_bound (t : ℝ) (z : ℂ) (p : z ∈ verticalClosedStrip 0 1) :
    ‖path f Y t z‖ ≤ cap t * innerCost f Y (2*t*z.re) := by
  apply (weighted_le f Y _).trans
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,sub_zero]
  apply mul_le_mul_of_nonneg_right _ (inner_nonneg _ _ _)
  have h : 0 ≤ z.re ∧ z.re ≤ 1 := p
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (show z.re^2 ≤ 1 by nlinarith [h.1,h.2])
    (sq_nonneg t)]

lemma path_diff (t : ℝ) : Differentiable ℂ (path f Y t) :=
  (diff f Y).comp (differentiable_const _ |>.mul differentiable_id)

end Gibbs.GramLine
