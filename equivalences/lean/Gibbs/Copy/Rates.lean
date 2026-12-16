import Gibbs.Copy.Patch

/-! # Explicit rates for the local equilibrium test -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open Ordered Regularization
namespace Copy

variable {d R n : ℕ} {Λ S : Region d} {a b c p x z J M δ α₀ : ℝ}

def rate (b x : ℝ) := exp (-b*x)
def cutoff (c : ℝ) := 2*(c+2)
def budget (c x : ℝ) := exp (c*x^2)
def noise (c x : ℝ) := exp (-(cutoff c)*x^2)
def width (c x : ℝ) := (cutoff c+4)*x^2

lemma rate_pos (b x : ℝ) : 0 < rate b x := exp_pos _

lemma rate_le (h : b ≤ p) (k : 0 ≤ x) : rate p x ≤ rate b x :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) k)

lemma rate_one (h : 0 ≤ b) (k : 0 ≤ x) : rate b x ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) k)

lemma rate_step (b x : ℝ) : exp x*rate (b+1) x = rate b x := by
  rw [rate,rate,←exp_add]
  ring_nf

lemma noise_pos (c x : ℝ) : 0 < noise c x := exp_pos _

lemma small_noise (h : 0 ≤ c) (x : ℝ) : noise c x ≤ 1 := by
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold cutoff;positivity))
    (sq_nonneg _)

lemma root_noise (c x : ℝ) : sqrt (noise c x) * budget c x = exp (-2*x^2) := by
  have e : noise c x = exp (-(c+2)*x^2)^2 := by
    rw [noise,cutoff,sq (exp _),←exp_add]
    ring_nf
  rw [e,Real.sqrt_sq (exp_nonneg _),budget,←exp_add]
  ring_nf

lemma noise_bound (h : p ≤ x) (k : 0 ≤ x) :
    sqrt (noise c x) * budget c x ≤ rate p x := by
  rw [root_noise,rate]
  exact exp_le_exp.mpr (by nlinarith)

lemma noise_rate (u : 0 ≤ c) (h : p ≤ x) (k : 0 ≤ x) : noise c x ≤ rate p x := by
  have j := small_noise u x
  have t : noise c x ≤ sqrt (noise c x) := by
    exact Real.le_sqrt_of_sq_le (by nlinarith [noise_pos c x])
  exact (t.trans (le_mul_of_one_le_right (sqrt_nonneg _)
    (show 1 ≤ budget c x from one_le_exp (by positivity)))).trans (noise_bound h k)

lemma dim_le (n : ℕ) : (2:ℝ)^n ≤ exp n := by
  have t : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa only [←exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) t n

lemma volume_le (n : ℕ) : (16:ℝ)^n ≤ exp (4*n) := by
  rw [mul_comm,exp_nat_mul]
  apply pow_le_pow_left₀ (by norm_num) _ n
  have h := dim_le 4
  norm_num at h
  exact h

end Copy
end Gibbs
