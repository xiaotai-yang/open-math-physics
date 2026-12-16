import Gibbs.Nonvanishing.Scale

/-! # Stretched decay absorbs every fixed power of the enlarged window -/
noncomputable section
open Real Finset Filter
namespace Gibbs.Nonvanishing
open Remote Direct
variable {d R n m k s t : ℕ} {Λ Z B : Region d} {z : Site d} {F : Family d}
  {a b c C A ε J L δ γ x : ℝ}

lemma scale_polynomial (d k : ℕ) (i : 1 ≤ m) :
    scale d (m^k) ≤ (128*9^d)*(m:ℝ)^(k*4*d) := by
  unfold scale vol
  push_cast
  rw [mul_assoc, pow_mul,←mul_pow,pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  linarith [one_le_pow₀ (one_le_pow₀ (Nat.one_le_cast.mpr i : (1:ℝ) ≤ m) (n := k))
    (n := 4)]

lemma fades (d k t : ℕ) (p : 0 ≤ C) (q : 0 < c) (u : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      C * scale d (m^k)^t * exp (-c * (m:ℝ)^Iteration.power d) ≤ ε := by
  have y := poly_profile d (k*4*d*t)
    (show (0:ℝ) < (C+1)*(128*9^d)^t by positivity) q u
  filter_upwards [y,eventually_ge_atTop 1] with m h i
  rw [pow_mul,mul_assoc (C+1),←mul_pow] at h
  have j := scale_pos d (m^k)
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ j.le (scale_polynomial d k i) _)
    (by positivity) (by positivity)

lemma exp_fades (d t : ℕ) (p : 0 ≤ C) (q : 0 < c) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * scale d n^t * exp (-c * (n:ℝ)) ≤ ε := by
  filter_upwards [fades d 1 t p q u,eventually_ge_atTop 1] with n h i
  rw [pow_one] at h
  have := scale_pos d n
  exact (mul_le_mul_of_nonneg_left (from_exp d q le_rfl i) (by positivity)).trans h

end Gibbs.Nonvanishing
