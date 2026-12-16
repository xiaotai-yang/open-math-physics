import Gibbs.Direct.Doubled

/-! # The first level absorbs arbitrary polynomial enlargement -/
noncomputable section
open Real Finset Filter
namespace Gibbs
open Iteration
namespace Direct

variable {d n r s k m N M R : ℕ} {a b c e C D J ε δ : ℝ} {F : Family d}

lemma budget_bound (d : ℕ) (i : 1 ≤ s) (p : 0 < C) (v : 0 < D)
    (h : a ≤ 1) (j : a ≤ c) (l : a ≤ b) :
    budget d s (profile d D b s) C c ≤ profile d (1+D+2*C) a s := by
  have m : (s:ℝ) ≤ countAt d s := Nat.cast_le.mpr (Nat.le_add_right _ _)
  have t : exp (-((countAt d s):ℝ)) ≤ exp (-a*(s:ℝ)^power d) := by
    apply le_trans _ (from_exp d zero_lt_one h i)
    rw [neg_one_mul]
    exact exp_le_exp.mpr (neg_le_neg m)
  unfold budget profile
  rw [add_mul,add_mul,one_mul,mul_assoc (2:ℝ)]
  exact add_le_add (add_le_add t (mul_le_mul_of_nonneg_left (less_decay d s l) v.le))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (less_decay d s j) p.le) (by norm_num))

lemma budget_small (d k : ℕ) (p : 0 < C) (u : 0 < c) (v : 0 < D) (q : 0 < b) :
    ∀ᶠ s : ℕ in atTop, budget d s (profile d D b s) C c * vol d (3*s^k) ≤ 1/4 := by
  let a := min 1 (min c b)
  have i : 0 < a := lt_min zero_lt_one (lt_min u q)
  have r := poly_profile d (k*d)
    (show 0 < (1+D+2*C)*7^d by positivity) i (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [r,eventually_ge_atTop 1] with s x y
  have m := budget_bound d y p v (min_le_left 1 (min c b))
    (le_trans (min_le_right _ _) (min_le_left _ _))
    (le_trans (min_le_right _ _) (min_le_right _ _))
  have z : vol d (3*s^k) ≤ 7^d*(s:ℝ)^(k*d) := by
    unfold vol
    push_cast
    rw [pow_mul,←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith [one_le_pow₀ (Nat.one_le_cast.mpr y : (1:ℝ) ≤ s) (n := k)]
  apply (mul_le_mul m z (vol_pos _ _).le (profile_pos _ (by positivity) _ _).le).trans
  apply le_trans _ x
  unfold profile a
  exact le_of_eq (by ring)

end Direct
end Gibbs
