import Gibbs.Insertion.Single

/-! # The cost of a polynomial enlargement is absorbed by two to the n -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Filter
variable {ρ β : ℝ}

lemma pow_two (k : ℕ) (p : 0 < a) :
    ∀ᶠ n : ℕ in atTop, a*(n:ℝ)^k ≤ 2^n := by
  have h := log_pos (show (1:ℝ) < 2 by norm_num)
  obtain ⟨C,c,b⟩ := poly_exp k (show (0:ℝ) ≤ 1 by norm_num) h
  obtain ⟨N,v⟩ := exp_eventually_small (mul_pos p c) (half_pos h) zero_lt_one
  filter_upwards [eventually_ge_atTop N] with n i
  have u := b n (Nat.cast_nonneg _)
  rw [one_mul,neg_mul,mul_comm (log _),exp_neg,exp_nat_mul,exp_log (by norm_num)] at u
  have w : (n:ℝ)^k ≤ (1+n:ℝ)^k := pow_le_pow_left₀ (by positivity) (by linarith) k
  have y := v n i
  rw [mul_assoc] at y
  rw [←div_le_one (by positivity),div_eq_mul_inv,mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right w (by positivity)).trans u) p.le).trans y

lemma growth_cost (d : ℕ) (p : 0 < a) :
    ∀ᶠ n : ℕ in atTop, a*(n:ℝ)^2*vol d (n^4) ≤ 2^n := by
  filter_upwards [pow_two (4*d+2) (show 0 < a*3^d by positivity),
    eventually_ge_atTop 1] with n i j
  have v : vol d (n^4) ≤ (3*(n:ℝ)^4)^d := by
    unfold vol
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (by
      linarith [one_le_pow₀ (Nat.one_le_cast.mpr j : (1:ℝ) ≤ n) (n := 4)]) d
  apply le_trans (mul_le_mul_of_nonneg_left v (by positivity))
  apply le_trans _ i
  rw [mul_pow,pow_add,pow_mul]
  exact le_of_eq (by ring)

end Gibbs.Insertion

