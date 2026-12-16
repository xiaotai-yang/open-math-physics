import Gibbs.Rows.FrequencyBound

/-! # Time estimate against a general upper bound on the smoothed residual -/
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

def timeCost := base^2*gainT*mass
lemma timeCost_pos : 0 < timeCost := mul_pos (mul_pos (sq_pos_of_pos base_pos) gainT_pos) mass_pos

omit [DecidableEq μ] in
lemma time_point {F : ℝ → ℝ} (b : ∀ y, accept u^2 * matHsNorm (middle a R y u)^2 ≤ F y)
    (s : ℝ) :
    accept u^2 * ‖timeVector a R t u s‖^2 ≤
      gainT * exp (2*π*|t|) * bell s * (density (t+s)*F (t+s)) := by
  rw [timeVector,norm_smul,norm_mul,phase_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (CKG.density_pos _).le,flat_norm,mul_pow,mul_left_comm,
    ←mul_assoc (gainT * _ * _) (density _) _]
  exact mul_le_mul (time_weight s t) (b (t+s)) (by positivity)
    (le_trans (sq_nonneg _) (time_weight s t))

omit [DecidableEq μ] in
theorem time_bound {F : ℝ → ℝ} (b : ∀ y, accept u^2 * matHsNorm (middle a R y u)^2 ≤ F y)
    (f : Integrable (fun y => density y * F y)) :
    sqCost a R t u ≤ timeCost * exp (2*π*|t|) * ∫ y, density y * F y := by
  have h := scaled_cs (timeVector_finite a R t u) bell_int (f.comp_add_left t)
    bell_pos (sq_pos_of_pos (accept_pos _)) (time_point a R t u b)
  rw [integral_add_left_eq_self (fun x => density x*F x) t] at h
  rw [sqCost,vector_norm,←flat_norm,←reproducing,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg base_pos.le,mul_pow,mul_pow,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg base)).trans_eq
  unfold timeCost mass
  ring

def loss := timeCost * gainU * mass
lemma loss_pos : 0 < loss := mul_pos (mul_pos timeCost_pos gainU_pos) mass_pos

omit [DecidableEq μ] in
theorem point_bound : sqCost a R t u ≤ loss * exp (2*π*|t|) * cost a R := by
  have h : Integrable (fun s => density s * (gainU * mass * innerCost a R s)) := by
    simp_rw [mul_left_comm (density _) (gainU * mass)]
    exact (cost_finite a R).const_mul _
  apply (time_bound a R t u (fun s => middle_bound a R s u) h).trans_eq
  simp_rw [mul_left_comm (density _) (gainU * mass)]
  rw [integral_const_mul]
  unfold loss cost
  ring

end Rows
end Gibbs
