import Gibbs.Nonvanishing.Price

/-! # The preparation error after summing over the support -/
noncomputable section
open Real Finset Filter
namespace Gibbs.Nonvanishing
open Remote Direct
variable {d R n m k s t : ℕ} {Λ Z B : Region d} {z : Site d} {F : Family d}
  {a b c C A ε J L δ γ x : ℝ}

lemma approx_le (d : ℕ) (p : 0 < C) (q : 0 < c) (i : 1 ≤ n) :
    Triple.approx d C c (n^4) ≤ 2 * scale d n * profile d C c n := by
  have y := pow_le_pow_right₀ i (show 1 ≤ 4 by decide)
  rw [pow_one] at y
  have h : profile d C c (n^4) ≤ profile d C c n := by
    apply mul_le_mul_of_nonneg_left _ p.le
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr y) (Iteration.power_pos d).le)
      (neg_nonpos.mpr q.le))
  have k : (1+(((n^4+0+n^4):ℕ):ℝ))^d = vol d (n^4) := by
    unfold vol
    push_cast
    ring
  have a := (more_vol d (show n^4 ≤ 4*n^4 by omega)).trans (vol_scale _ _)
  have b := (one_vol d _).trans a
  have w := profile_pos d p c n
  rw [Triple.approx,k]
  apply (add_le_add (mul_le_mul h a (vol_pos _ _).le w.le) h).trans
  nlinarith

lemma approx_small (d : ℕ) (p : 0 < C) (q : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Triple.approx d C c (n^4) * scale d n^2 ≤ 1/4 := by
  filter_upwards [fades d 1 3 (show 0 ≤ 2*C by positivity) q
    (show (0:ℝ) < 1/4 by norm_num),eventually_ge_atTop 1] with n h i
  rw [pow_one] at h
  apply (mul_le_mul_of_nonneg_right (approx_le d p q i) (sq_nonneg _)).trans
  apply le_trans _ h
  unfold profile
  exact le_of_eq (by ring)

lemma budget_quarter (d k : ℕ) (p : 0 < C) (q : 0 < c) (u : 0 < A) (v : 0 < a) :
    ∀ᶠ m : ℕ in atTop, budget d m (profile d A a m) C c * scale d (m^k)^2 ≤ 1/4 := by
  have r := lt_min zero_lt_one (lt_min q v)
  filter_upwards [fades d k 2 (show 0 ≤ 1+A+2*C by positivity) r
    (show (0:ℝ) < 1/4 by norm_num),eventually_ge_atTop 1] with m h i
  have z := budget_bound d i p u (min_le_left 1 (min c a))
    (le_trans (min_le_right _ _) (min_le_left _ _))
    (le_trans (min_le_right _ _) (min_le_right _ _))
  apply (mul_le_mul_of_nonneg_right z (sq_nonneg _)).trans
  apply le_trans _ h
  unfold profile
  exact le_of_eq (by ring)

end Gibbs.Nonvanishing
