import Gibbs.Copy.Parameters

/-! # One threshold absorbs the polynomial loss in the derivative -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open Ordered Regularization
namespace Copy

variable {d R n : ℕ} {Λ S : Region d} {a b c p x z J M δ α₀ : ℝ}

def allowance (s c : ℝ) := coefficient + 2*s^2 + 4*(cutoff c+4)^2+20

lemma derivative_scale (h : 1 ≤ x) (k : 120 * allowance z c ≤ x) :
    coefficient + (z^2 * (x+1)*x + (4*(width c x)^2+20)) ≤ exp x := by
  have u := coeff_pos
  have v : 1 ≤ x^4 := one_le_pow₀ h
  have w : (x+1)*x ≤ 2*x^4 := by
    have r := pow_le_pow_right₀ h (show 2 ≤ (4:ℕ) by decide)
    nlinarith
  apply le_trans _ (poly_exp (by linarith) k)
  unfold allowance width
  nlinarith [mul_le_mul_of_nonneg_left v u.le, mul_le_mul_of_nonneg_left w (sq_nonneg z)]

lemma ratio_rate (k : 2*(b+1) ≤ p) (h : 0 ≤ x) :
    rate p x / rate (b+1) x ≤ rate (b+1) x := by
  rw [div_le_iff₀ (rate_pos _ _),rate,rate,←exp_add]
  exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right k h])

theorem defect_bound (h : 1 ≤ (n:ℝ)) (k : 120 * allowance (scale d R J) c ≤ n)
    (p₀ : 2*(b+1) ≤ p) (p₁ : p ≤ n) (m : M ≤ budget c n)
    (d₀ : δ ≤ sqrt (noise c n)*budget c n) (a₀ : α₀ ≤ rate p n) :
    defectCost d R n J (width c n) (rate (b+1) n) (δ + sqrt (noise c n)*M) α₀ ≤
      rate b n := by
  have c₀ := (zero_le_one.trans h)
  have v : pairBound M δ α₀ (noise c n) / rate (b+1) n ≤ coefficient * rate (b+1) n := by
    apply (div_le_div_of_nonneg_right (paired p₁ c₀ m d₀ a₀) (rate_pos _ _).le).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (ratio_rate p₀ c₀) coeff_pos.le
  unfold defectCost
  apply (add_le_add v le_rfl).trans
  rw [←add_mul]
  exact (mul_le_mul_of_nonneg_right (derivative_scale h k) (rate_pos _ _).le).trans_eq
    (rate_step b n)

end Copy
end Gibbs
