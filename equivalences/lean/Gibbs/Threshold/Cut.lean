import Gibbs.Threshold.Peak

/-! # Normalize the primitive without losing control of its tails -/
noncomputable section
open Polynomial Finset Real Filter
namespace Gibbs.Threshold
variable {p q g h : ℝ[X]} {a b c x y z δ ε ζ L M C : ℝ}

structure Cut (a δ : ℝ) (p : ℝ[X]) : Prop where
  zero : p.eval 0 = 0
  one : p.eval 1 = 1
  increasing : ∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ (derivative p).eval z
  slope : ∀ z ∈ Set.Icc (0:ℝ) 1, a/100 ≤ |z-a| → (derivative p).eval z ≤ min δ 1

theorem choose (u : 0 < a) (v : a ≤ 1/4) (w : 0 < δ) :
    ∃ p : ℝ[X], Cut a δ p := by
  let b := a/100
  have l : 0 < b := by unfold b; positivity
  have k : b < 1 := by unfold b;linarith
  have q : 0 < min δ 1 := by positivity
  obtain ⟨n,f⟩ := power l k q
  obtain ⟨p,e,i⟩ := primitive (bell a n)
  have r := mass u v l k e i
  have g : 0 < 1-(b/2)^2 := by nlinarith
  have t : 0 < p.eval 1 := lt_of_lt_of_le (by positivity) r
  refine ⟨p * Polynomial.C (p.eval 1)⁻¹,?_,?_,?_,?_⟩
  · rw [eval_mul,i,zero_mul]
  · rw [eval_mul,eval_C,mul_inv_cancel₀ t.ne']
  · intro z m
    rw [derivative_mul,derivative_C,mul_zero,add_zero,e,eval_mul,shape,eval_C]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr (unit u v m)) _) (by positivity)
  intro z m j
  rw [derivative_mul,derivative_C,mul_zero,add_zero,e,eval_mul,shape,eval_C,←div_eq_mul_inv,div_le_iff₀ t]
  have d : b^2 ≤ (z-a)^2 := (pow_le_pow_left₀ l.le j 2).trans_eq (sq_abs _)
  apply (pow_le_pow_left₀ (sub_nonneg.mpr (unit u v m)) (sub_le_sub_left d 1) _).trans
  exact f.trans (mul_le_mul_of_nonneg_left r q.le)

end Gibbs.Threshold
