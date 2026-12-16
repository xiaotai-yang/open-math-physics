import Gibbs.Probe.Criterion

/-! # A single factor controls all the support losses -/
noncomputable section
open Real Finset Filter
namespace Gibbs.Nonvanishing
open Remote Direct
variable {d R n m k s t : ℕ} {Λ Z B : Region d} {z : Site d} {F : Family d}
  {a b c C A ε J L δ γ x : ℝ}

def scale (d n : ℕ) := 128 * vol d (4*n^4)

def toll (d n : ℕ) := 64 / scale d n

lemma more_vol (d : ℕ) (p : m ≤ n) : vol d m ≤ vol d n := by
  unfold vol
  gcongr

lemma one_vol (d n : ℕ) : 1 ≤ vol d n := by
  unfold vol
  exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))

lemma scale_pos (d n : ℕ) : 0 < scale d n := mul_pos (by norm_num) (vol_pos _ _)

lemma vol_scale (d n : ℕ) : vol d (4*n^4) ≤ scale d n :=
  le_mul_of_one_le_left (vol_pos _ _).le (by norm_num)

lemma toll_pos (d n : ℕ) : 0 < toll d n := div_pos (by norm_num) (scale_pos _ _)

lemma toll_le (d n : ℕ) : toll d n ≤ 1 := by
  rw [toll,div_le_iff₀ (scale_pos _ _),scale]
  linarith [one_vol d (4*n^4)]

lemma toll_factor (d n : ℕ) : toll d n / 64 = 1 / scale d n := by
  unfold toll
  ring

lemma toll_vol (d n : ℕ) : toll d n * vol d (4*n^4) ≤ 1/2 := by
  rw [toll,div_mul_eq_mul_div,div_le_iff₀ (scale_pos _ _),scale]
  exact le_of_eq (by ring)

lemma toll_small (d n : ℕ) : toll d n * vol d (n^4) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (more_vol d (show n^4 ≤ 4*n^4 by omega))
    (toll_pos d n).le).trans ((toll_vol _ _).trans (by norm_num))

end Gibbs.Nonvanishing
