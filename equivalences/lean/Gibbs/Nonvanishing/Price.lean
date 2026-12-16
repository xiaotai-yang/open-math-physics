import Gibbs.Nonvanishing.Defect

/-! # Both insertions fit inside the available error -/
noncomputable section
open Real Finset Filter
namespace Gibbs.Nonvanishing
open Remote Direct
variable {d R n m k s t : ℕ} {Λ Z B : Region d} {z : Site d} {F : Family d}
  {a b c C A ε J L δ γ x : ℝ}

def coeff (d R : ℕ) (J L : ℝ) :=
  12 * prefactor d * loss J L * Cross.moment (Rows.width d R J)

lemma price_le (p : 0 ≤ J) (u : 0 < L) (i : (B.card:ℝ) ≤ scale d n)
    (v : exp (-Parent.radiusRate d R J*((n^4:ℕ):ℝ)) ≤ cutoff n^2)
    (Λ : Region d) (z : Site d) :
    2 * Probe.price Λ (hood Λ {z} (4*n^4)) B R n (n^4) J L (Insertion.radius J n) ≤
      coeff d R J L * scale d n^2 * cutoff n^2 := by
  have h := charge_le p u v Λ z
  have a := scale_pos d n
  have b := loss_pos p u
  have r : 0 < prefactor d := by unfold prefactor; positivity
  have t := Cross.moment_nonneg (Rows.width d R J)
  rw [Probe.price,Cross.price]
  calc
    _ ≤ 2 * (2 * (scale d n * (3 * ((prefactor d * (scale d n * loss J L * cutoff n^2)) *
        Cross.moment (Rows.width d R J))))) := by
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h t) (by norm_num))
        (Nat.cast_nonneg _)).trans
      exact mul_le_mul_of_nonneg_right i (by positivity)
    _ = _ := by unfold coeff; ring

lemma price_small (d R : ℕ) (p : 0 ≤ J) (u : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ (Λ : Region d) (z : Site d) (B : Region d),
      (B.card:ℝ) ≤ scale d n →
      2 * Probe.price Λ (hood Λ {z} (4*n^4)) B R n (n^4) J L (Insertion.radius J n) ≤
        cutoff n * (toll d n / 64) := by
  have a : 0 ≤ coeff d R J L := by
    have b := loss_pos p u
    have t := Cross.moment_nonneg (Rows.width d R J)
    unfold coeff prefactor
    positivity
  filter_upwards [exp_fades d 3 a rate_pos zero_lt_one,tail_small d R J] with n h v Λ z B i
  apply (price_le p u i v Λ z).trans
  rw [toll_factor,←mul_div_assoc,mul_one,le_div_iff₀ (scale_pos _ _)]
  have y := mul_le_mul_of_nonneg_right h (cutoff_pos n).le
  rw [one_mul] at y
  apply le_trans _ y
  unfold cutoff
  exact le_of_eq (by ring)

end Gibbs.Nonvanishing
