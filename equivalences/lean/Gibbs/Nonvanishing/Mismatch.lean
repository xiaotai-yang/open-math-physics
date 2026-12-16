import Gibbs.Nonvanishing.Decay

/-! # The omitted real interactions cost less than the projection threshold -/
noncomputable section
open Real Finset Filter
namespace Gibbs.Nonvanishing
open Remote Direct
variable {d R n m k s t : ℕ} {Λ Z B : Region d} {z : Site d} {F : Family d}
  {a b c C A ε J L δ γ x : ℝ}

lemma mismatch_small (d R : ℕ) (J : ℝ) (u : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ B : Region d, (B.card : ℝ) ≤ scale d n →
      Probe.mismatch d R J L (n^4) B ≤ cutoff n := by
  have p := Parent.bound_nonneg d R J
  have v := exp_fades d 1 (mul_nonneg p u.le) rate_pos zero_lt_one
  filter_upwards [tail_small d R J,v] with n i j B k
  rw [pow_one] at j
  have w := scale_pos d n
  calc
    _ ≤ scale d n * (Parent.bound d R J * L * cutoff n^2) :=
      mul_le_mul k (mul_le_mul_of_nonneg_left i (by positivity)) (by positivity) w.le
    _ = (Parent.bound d R J * L * scale d n * cutoff n)*cutoff n := by ring
    _ ≤ cutoff n := mul_le_of_le_one_left (cutoff_pos _).le j

lemma large (d : ℕ) (v : 7*m+R+R ≤ n^4) (Λ : Region d) (z : Site d) :
    ((boxAt Λ z m).card : ℝ) ≤ scale d n := by
  have i : boxAt Λ z m ⊆ hood Λ {z} (4*n^4) := (box_sub Λ z m).trans (hood_mono (by omega))
  exact (Nat.cast_le.mpr (card_le_card i)).trans ((each_vol Λ _ z).trans (vol_scale _ _))

end Gibbs.Nonvanishing
