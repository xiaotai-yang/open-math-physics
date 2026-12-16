import Gibbs.Rows.Shift

/-! # Off-axis pairings of two real Gaussian windows -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.GramLine
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}


def toll (b u : ℝ) := exp (2*b^2 - max (u+1/2) 0 +
  max (u+2*b+1/2) 0 / 2 + max (u-2*b+1/2) 0 / 2)

lemma toll_le (b u : ℝ) : toll b u ≤ exp (3*b^2+1) := by
  have p := accept_shift u (u+2*b)
  have q := accept_shift u (u-2*b)
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at p
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at q
  have h := sq_nonneg (|b|-1)
  rw [sub_sq,sq_abs] at h
  unfold toll
  exact exp_le_exp.mpr (by linarith)

lemma shift_product (b u ν ω : ℝ) :
    integrand ν ω u * exp (-(ω-ν)*b) =
    toll b u * (amplitude (u+2*b) ν * amplitude (u-2*b) ω) := by
  have a := shifted_bare b u ν
  have k := shifted_bare (-b) u ω
  rw [mul_neg,←sub_eq_add_neg] at k
  rw [show -(ω-ν)*b = b*ν + -b*ω by ring,exp_add,integrand]
  simp only [accepted]
  rw [show ∀ a b c d x y : ℝ, (a*b*(c*d))*(x*y) = (a*c)*((b*x)*(d*y)) from
    fun _ _ _ _ _ _ => by ring,a,k]
  rw [mul_mul_mul_comm (exp _) (bare _ _) (exp _) (bare _ _),
    mul_mul_mul_comm (accept _) (bare _ _) (accept _) (bare _ _),
    ←mul_assoc,←mul_assoc (toll _ _)]
  congr 1
  unfold accept toll
  simp only [←exp_add]
  congr 1
  ring

end Gibbs.GramLine
