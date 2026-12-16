import Gibbs.Rows.Average

/-! # A real Gaussian proof of the integrated jump estimate -/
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

omit [DecidableEq μ] in
lemma weighted_frequency : Integrable (fun u => weighted a R t u) ∧
    (∫ u, weighted a R t u) = (gainU * mass^2)*(density t * innerCost a R t) := by
  have c : Continuous (sqCost a R t) := square_cont a R (continuous_const (y := t)) continuous_id
  obtain ⟨v,e⟩ := window_mass c (square_finite _ _ _) (fun _ => sq_nonneg _)
  refine ⟨(v.const_mul _).const_mul _,?_⟩
  unfold weighted blend
  rw [integral_const_mul,integral_const_mul,e]
  unfold innerCost sqCost
  ring

omit [DecidableEq μ] in
lemma weighted_total : Integrable (fun u => ∫ t, weighted a R t u) ∧
    (∫ u, ∫ t, weighted a R t u) = (gainU*mass^2)*cost a R := by
  have w : Integrable (fun t => ∫ u, weighted a R t u) := by
    simp_rw [fun t => (weighted_frequency a R t).2]
    exact (cost_finite a R).const_mul _
  obtain ⟨v,e⟩ := swap_nonnegative (weighted_meas a R) (fun _ _ => weighted_pos _ _ _ _)
    (fun t => (weighted_frequency a R t).1) w
  refine ⟨v,e.trans ?_⟩
  simp_rw [fun t => (weighted_frequency a R t).2]
  exact integral_const_mul _ _

omit [DecidableEq μ] in
theorem harnack : innerCost a R 0 ≤ (loss * mass) * cost a R := by
  have v (u : ℝ) : sqCost a R 0 u ≤ timeCost * ∫ s, weighted a R s u := by
    have q := time_bound a R 0 u (F := fun s => blend a R s u)
      (fun s => middle_window a R s u) (weighted_time a R u)
    rw [abs_zero,mul_zero,exp_zero,mul_one] at q
    exact q
  obtain ⟨b,p⟩ := weighted_total a R
  apply (integral_mono (square_finite _ _ 0) (b.const_mul timeCost) v).trans_eq
  rw [integral_const_mul,p]
  unfold loss
  ring

end Rows
end Gibbs
