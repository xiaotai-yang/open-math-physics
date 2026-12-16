import Gibbs.Copy.Rates

/-! # The logarithm and copy factors are uniform in the exterior -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open Ordered Regularization
namespace Copy

variable {d R n : ℕ} {Λ S : Region d} {a b c p x z J M δ α₀ : ℝ}

def coefficient : ℝ := 12*price + 5

lemma coeff_pos : 0 < coefficient := by
  have v := price_pos
  unfold coefficient
  positivity

lemma width_large (u : 0 ≤ c) (k : S.card ≤ n) (h : (1:ℝ) ≤ n) :
    1+ratio S (noise c n) ≤ exp (width c n) := by
  have e := small_noise u (n:ℝ)
  have p := noise_pos c (n:ℝ)
  have w := one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num) (n := S.card)
  have g : (4:ℝ)^S.card ≤ (4:ℝ)^n := pow_le_pow_right₀ (by norm_num) k
  rw [ratio,←le_sub_iff_add_le',div_le_iff₀ p,sub_mul,one_mul]
  rw [width,noise,←exp_add,show (cutoff c+4)*(n:ℝ)^2 + -(cutoff c)*n^2 =
    4*(n:ℝ)^2 by ring]
  have q : 4*(4:ℝ)^n ≤ exp (4*(n:ℝ)^2) := by
    have r : (4:ℝ) ≤ exp 2 := by have v := dim_le 2; norm_num at v; exact v
    apply (mul_le_mul r (pow_le_pow_left₀ (by norm_num) r n) (by positivity)
      (exp_nonneg _)).trans
    rw [←exp_nat_mul,←exp_add]
    exact exp_le_exp.mpr (by nlinarith)
  unfold noise at e
  linarith

lemma paired (p₀ : p ≤ x) (x₀ : 0 ≤ x) (m : M ≤ budget c x)
    (d₀ : δ ≤ sqrt (noise c x)*budget c x) (a₀ : α₀ ≤ rate p x) :
    pairBound M δ α₀ (noise c x) ≤ coefficient * rate p x := by
  have e := noise_bound (c := c) p₀ x₀
  have v := (mul_le_mul_of_nonneg_left m (sqrt_nonneg (noise c x))).trans e
  have g := price_pos
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (d₀.trans e) v) (show 0 ≤ 6*price by positivity))
    (mul_le_mul_of_nonneg_left a₀ (by norm_num : (0:ℝ) ≤ 5))).trans_eq
    (by unfold coefficient; ring)

lemma poly_exp {A : ℝ} (h : 0 ≤ x) (k : 120*A ≤ x) :
    A*x^4 ≤ exp x := by
  have b := Real.pow_div_factorial_le_exp x h 5
  norm_num [Nat.factorial] at b
  linarith [mul_le_mul_of_nonneg_right k (show 0 ≤ x^4 by positivity)]

end Copy
end Gibbs
