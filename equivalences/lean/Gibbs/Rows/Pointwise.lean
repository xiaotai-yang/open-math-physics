import Gibbs.Rows.Letter

/-! # A uniform estimate at any one frequency and time -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}

lemma unweight (u : ℝ) : 1 ≤ exp (|u|+1) * accept u := by
  rw [accept,←exp_add]
  apply one_le_exp
  have h : max (u+1/2) 0 ≤ |u|+1 :=
    max_le (by linarith [le_abs_self u]) (by positivity)
  linarith [abs_nonneg u]

omit [DecidableEq μ] in
lemma cost_nonneg (a : ι → ℝ) (R : ι → Op μ) : 0 ≤ cost a R := by
  classical
  exact integral_nonneg fun t => mul_nonneg (density_pos t).le (inner_nonneg _ _ _)

omit [DecidableEq μ] in
lemma packet_estimate (a : ι → ℝ) (R : ι → Op μ) (t u : ℝ) :
    matHsNorm (packet a R t u) ≤ exp (|u|+1) *
      (sqrt loss * exp (π*|t|) * sqrt (cost a R)) := by
  have v : matHsNorm (vector a R t u) ≤ sqrt loss * exp (π*|t|) * sqrt (cost a R) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt loss_pos.le,sq_sqrt (cost_nonneg _ _),sq (exp _),
      ←exp_add,show π*|t|+π*|t| = 2*π*|t| by ring]
    exact point_bound a R t u
  rw [vector_norm] at v
  apply le_trans _ (mul_le_mul_of_nonneg_left v (exp_nonneg _))
  rw [←mul_assoc]
  exact le_mul_of_one_le_left (matHsNorm_nonneg _) (unweight u)

theorem pointwise (D : Energy μ) (P Y : Op μ) (t u : ℝ) :
    matHsNorm (Regularization.row D (D.rotate t (band D P u)) Y) ≤
      exp (|u|+1) * (sqrt loss * exp (π*|t|) * sqrt (energy D P Y)) := by
  rw [resolve]
  exact packet_estimate _ _ _ _

end Rows
end Gibbs
