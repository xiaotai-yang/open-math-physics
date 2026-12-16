import Gibbs.Rows.Exchange

/-! # The frequency average is summable in both orders -/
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

def blend := gainU * mass * window u (sqCost a R t)
def weighted := density t * blend a R t u

omit [DecidableEq μ] in
lemma square_cont {Z : Type} [TopologicalSpace Z] {f g : Z → ℝ}
    (p : Continuous f) (k : Continuous g) :
    Continuous (fun x => sqCost a R (f x) (g x)) := by
  simp_rw [sqCost,square]
  unfold integrand amplitude phase
  fun_prop

omit [DecidableEq μ] in
lemma weighted_meas : StronglyMeasurable
    (Function.uncurry (fun u t => weighted a R t u)) := by
  have b : Continuous (fun x : (ℝ × ℝ) × ℝ =>
      bell (x.2-x.1.1)*sqCost a R x.1.2 x.2) := by
    apply Continuous.mul
    · unfold bell
      fun_prop
    exact square_cont a R (by fun_prop) (by fun_prop)
  have m := b.stronglyMeasurable.integral_prod_right' (ν := volume)
  have k : Continuous (fun x : ℝ × ℝ => density x.2) := by
    apply Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)
  exact k.stronglyMeasurable.mul ((stronglyMeasurable_const (b := gainU * mass)).mul m)

omit [DecidableEq μ] in
lemma weighted_pos : 0 ≤ weighted a R t u :=
  mul_nonneg (density_pos t).le (mul_nonneg (mul_pos gainU_pos mass_pos).le
    (integral_nonneg fun _ => mul_nonneg (bell_pos _).le (sq_nonneg _)))

omit [DecidableEq μ] in
lemma weighted_time : Integrable (fun t => weighted a R t u) := by
  have k := (weighted_meas a R).comp_measurable
    (show Measurable (fun t : ℝ => (u,t)) by fun_prop)
  apply ((cost_finite a R).const_mul (gainU * mass)).mono' k.aestronglyMeasurable
  apply ae_of_all
  intro s
  change ‖weighted a R s u‖ ≤ gainU * mass * (density s * innerCost a R s)
  rw [Real.norm_of_nonneg (weighted_pos _ _ _ _),weighted,blend,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (window_le
    (F := sqCost a R s) (square_finite _ _ _) (fun _ => sq_nonneg _) u)
    (density_pos _).le) (mul_pos gainU_pos mass_pos).le

end Rows
end Gibbs
