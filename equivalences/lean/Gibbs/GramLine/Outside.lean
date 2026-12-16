import Gibbs.GramLine.Balance

/-! # Time tails paid by the hyperbolic-secant density -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.GramLine
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}
variable (f : ι → ℝ) (Y : ι → Op μ)


open Parent

lemma envelope (t : ℝ) : Rows.density t ≤ envelopeT t :=
  (le_mul_of_one_le_right (Rows.density_pos t).le
    (one_le_exp (abs_nonneg t))).trans (Parent.density_le _)

lemma estimate {T M : ℝ} (h : ∀ s, innerCost f Y s ≤ M) (t : ℝ) :
    Rows.density t * innerCost f Y t ≤
      envelopeT t * (M * exp (-T) + price T * innerCost f Y 0) := by
  have m := (inner_nonneg _ _ t).trans (h t)
  have n := inner_nonneg f Y 0
  rcases le_total |t| T with p|p
  · exact mul_le_mul (envelope _) ((midpoint f Y h t).trans (pay m n p))
      (inner_nonneg _ _ _) (envelopeT_nonneg _)
  apply (mul_le_mul_of_nonneg_left (h t) (Rows.density_pos _).le).trans
  have s : Rows.density t ≤ envelopeT t * exp (-T) := by
    rw [exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr p)
      (Rows.density_pos _).le).trans (Parent.density_le _)
  apply (mul_le_mul_of_nonneg_right s m).trans
  rw [mul_assoc,mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (price_pos T).le n)) (envelopeT_nonneg t)

def rate := ∫ t, envelopeT t

lemma rate_nonneg : 0 ≤ rate := integral_nonneg envelopeT_nonneg

theorem compare {M : ℝ} (h : ∀ s, innerCost f Y s ≤ M) (T : ℝ) :
    cost f Y ≤ rate * (M * exp (-T) + price T * innerCost f Y 0) := by
  rw [rate,←integral_mul_const]
  exact integral_mono (cost_finite f Y) (envelopeT_int.mul_const _) (estimate f Y h)

end Gibbs.GramLine
