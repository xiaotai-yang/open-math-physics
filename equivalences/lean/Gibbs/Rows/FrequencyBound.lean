import Gibbs.Rows.Scaled

/-! # Frequency estimate after including the acceptance factor -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}
open Ordered
variable (a : ι → ℝ) (R : ι → Op μ) (t u : ℝ)

def sqCost (v : ℝ) := matHsNorm (vector a R t v)^2

omit [DecidableEq μ] in
lemma shifted_bound (v : ℝ) :
    accept u^2 * ‖freqVector a R t u v‖^2 ≤
      gainU * bell (v-u) * (bell (v-u)*sqCost a R t v) := by
  rw [freqVector,norm_smul,Complex.norm_real,Real.norm_of_nonneg (bare_pos _ _).le,
    flat_norm,sqCost,vector_norm,mul_pow,mul_pow,←mul_assoc]
  apply (mul_le_mul_of_nonneg_right (freq_weight u v) (sq_nonneg _)).trans_eq
  ring

omit [DecidableEq μ] in
lemma middle_window :
    accept u^2 * matHsNorm (middle a R t u)^2 ≤
      gainU * mass * window u (sqCost a R t) := by
  have z := scaled_cs (freqVector_finite a R t u) (bell_int.comp_sub_right u)
    (window_finite (F := sqCost a R t) (square_finite _ _ _) u)
    (fun _ => bell_pos _) (sq_pos_of_pos (accept_pos u)) (shifted_bound a R t u)
  rw [freqVector_integral,flat_norm,integral_sub_right_eq_self] at z
  exact z

omit [DecidableEq μ] in
lemma middle_bound :
    accept u^2 * matHsNorm (middle a R t u)^2 ≤
      gainU * mass * innerCost a R t :=
  (middle_window a R t u).trans (mul_le_mul_of_nonneg_left
    (window_le (F := sqCost a R t) (square_finite a R t) (fun _ => sq_nonneg _) u)
    (mul_nonneg gainU_pos.le mass_pos.le))

end Rows
end Gibbs
