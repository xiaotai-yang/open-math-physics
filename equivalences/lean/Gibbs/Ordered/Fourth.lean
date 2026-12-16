import Gibbs.Ordered.Slope

/-! # A fourth moment from two exponential moments -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}
open Matrix CkgGap
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B : Op μ}
  {D X : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}

lemma split_fourth (x l : ℝ) :
    x^4 ≤ 16*l^4 + 384*exp (-l)*(exp x + exp (-x)) := by
  rcases le_total |x| (2*l) with k|k
  · have h := pow_le_pow_left₀ (abs_nonneg _) k 4
    rw [Even.pow_abs (by decide : Even 4) x,
      mul_pow] at h
    norm_num only [show (2:ℝ)^4=16 by norm_num] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  have b := Real.pow_div_factorial_le_exp (|x|/2) (by positivity) 4
  norm_num [Nat.factorial,div_pow] at b
  have j : x^4 ≤ 384 * exp (|x|/2) := by
    rw [Even.pow_abs (by decide : Even 4) x] at b
    linarith
  apply (le_add_of_nonneg_of_le (by positivity) (j.trans ?_))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have z : exp |x| ≤ exp x + exp (-x) := by
    rcases le_total x 0 with a|a
    · rw [abs_of_nonpos a]
      exact le_add_of_nonneg_left (exp_nonneg _)
    rw [abs_of_nonneg a]
    exact le_add_of_nonneg_right (exp_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left z (exp_nonneg _))
  rw [←exp_add]
  exact exp_le_exp.mpr (by linarith)

lemma fourth_bound {l : ℝ} {u : ι → ℂ}
    (h : ∑ i, ‖u i‖^2 = 1)
    (q : ∑ i, (exp (x i) + exp (-x i))*‖u i‖^2 ≤ exp l) :
    ∑ i, (x i)^4*‖u i‖^2 ≤ (4*l^2+20)^2 := by
  calc
    _ ≤ ∑ i, (16*l^4 + 384*exp (-l)*(exp (x i)+exp (-x i)))*‖u i‖^2 :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (split_fourth _ _) (sq_nonneg _)
    _ = 16*l^4 + 384*exp (-l)*∑ i, (exp (x i)+exp (-x i))*‖u i‖^2 := by
      simp only [add_mul,sum_add_distrib,mul_assoc,←Finset.mul_sum,h,mul_one]
    _ ≤ 16*l^4 + 384*exp (-l)*exp l :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left q (by positivity))
    _ ≤ _ := by
      rw [mul_assoc,←exp_add,neg_add_cancel,exp_zero]
      nlinarith [sq_nonneg l]

end Ordered
end Gibbs
