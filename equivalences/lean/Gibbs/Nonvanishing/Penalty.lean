import Gibbs.Nonvanishing.Domination

/-! # The large energy coefficient still leaves a vanishing error -/
noncomputable section
open Real Finset Filter
namespace Gibbs.Nonvanishing
open Remote Direct
variable {d R n m k s t : ℕ} {Λ Z B : Region d} {z : Site d} {F : Family d}
  {a b c C A ε J L δ γ x : ℝ}

lemma penalty_small (d R : ℕ) (j : 0 ≤ J) (u : 0 < L) :
    ∀ᶠ m : ℕ in atTop, ∀ B : Region d, (B.card:ℝ) ≤ scale d (m^degree d) →
      Direct.weight d R J (countAt d m) *
        (cutoff (m^degree d) + Probe.mismatch d R J L ((m^degree d)^4) B) *
        scale d (m^degree d)^2 ≤ 1/2 := by
  have g := exp_fades d 2 zero_le_two (half_pos rate_pos) (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [weight_le d R j,(deeper d).eventually g,
    (deeper d).eventually (mismatch_small d R J u)] with m h y r B i
  let n := m^degree d
  have a : 0 < cutoff n := cutoff_pos n
  have b : 0 < Direct.weight d R J (countAt d m) := exp_pos _
  have l := add_le_add_right (r B i) (cutoff n)
  calc
    _ ≤ Direct.weight d R J (countAt d m) * (cutoff n + cutoff n) * scale d n^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l b.le) (sq_nonneg _)
    _ ≤ exp (rate/2*(n:ℝ)) * (cutoff n + cutoff n) * scale d n^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (sq_nonneg _)
    _ = 2 * scale d n^2 * exp (-(rate/2)*(n:ℝ)) := by
      rw [show -(rate/2)*(n:ℝ) = rate/2*(n:ℝ) + -rate*(n:ℝ) by ring,exp_add,cutoff]
      ring
    _ ≤ _ := y

end Gibbs.Nonvanishing
