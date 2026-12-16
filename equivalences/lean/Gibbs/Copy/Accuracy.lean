import Gibbs.Copy.Derivative

/-! # Trace error at most the prescribed exponential rate -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open Ordered Regularization
namespace Copy

variable {d R n : ℕ} {Λ S : Region d} {a b c p x z J M δ α₀ : ℝ}

lemma root_step (k : 4*(a+1)+1 ≤ b) (n : ℕ) :
    2*sqrt (2*sqrt ((2:ℝ)^n*rate b n)) ≤ 4*rate (a+1) n := by
  have u : (2:ℝ)^n*rate b n ≤ (rate (a+1) n ^ 2)^2 := by
    apply (mul_le_mul_of_nonneg_right (dim_le n) (rate_pos _ _).le).trans
    rw [rate,rate,sq (exp _ ^2),sq,←exp_add,←exp_add,←exp_add]
    exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right k (Nat.cast_nonneg n)])
  have w := Real.sqrt_le_iff.mpr ⟨sq_nonneg _,u⟩
  have y := rate_pos (a+1) n
  rw [show 4*rate (a+1) n = 2*(2*rate (a+1) n) by ring]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) zero_le_two

lemma volume_step (k : a+5 ≤ p) (n : ℕ) :
    (16:ℝ)^n*rate p n ≤ rate (a+1) n := by
  apply (mul_le_mul_of_nonneg_right (volume_le n) (rate_pos _ _).le).trans
  rw [rate,rate,←exp_add]
  exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right k (Nat.cast_nonneg n)])

theorem amount_bound (k : 4*(a+1)+1 ≤ b) (g : a+5 ≤ p) (s : coefficient+6 ≤ n)
    (p₁ : p ≤ n) (u : 0 ≤ c) (m : M ≤ budget c n)
    (d₀ : δ ≤ sqrt (noise c n)*budget c n) (a₀ : α₀ ≤ rate p n) :
    amount n M δ α₀ (noise c n) (rate b n) ≤ rate a n := by
  have z := Nat.cast_nonneg (α := ℝ) n
  have r := paired p₁ z m d₀ a₀
  have h := coeff_pos
  have o := noise_rate u p₁ z
  have v : pairBound M δ α₀ (noise c n)+2*noise c n ≤ (coefficient+2)*rate p n := by
    linarith
  have q : coefficient+6 ≤ exp n := by linarith [add_one_le_exp n]
  unfold amount
  apply (add_le_add (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (16:ℝ)^n))
    (root_step k n)).trans
  rw [mul_left_comm]
  apply (add_le_add (mul_le_mul_of_nonneg_left (volume_step g n)
    (by positivity : 0 ≤ coefficient+2)) le_rfl).trans
  rw [←add_mul,show coefficient+2+4 = coefficient+6 by ring]
  exact (mul_le_mul_of_nonneg_right q (rate_pos _ _).le).trans_eq (rate_step a n)

end Copy
end Gibbs
