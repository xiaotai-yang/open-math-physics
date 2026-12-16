import Gibbs.Nonvanishing.Growth

/-! # The comparison threshold is the square root of the insertion error -/
noncomputable section
open Real Finset Filter
namespace Gibbs.Nonvanishing
open Remote Direct
variable {d R n m k s t : ℕ} {Λ Z B : Region d} {z : Site d} {F : Family d}
  {a b c C A ε J L δ γ x : ℝ}

def rate := log 2 / 2
def cutoff (n : ℕ) := exp (-rate*(n:ℝ))

lemma rate_pos : 0 < rate := half_pos (log_pos (by norm_num))
lemma cutoff_pos (n : ℕ) : 0 < cutoff n := exp_pos _

lemma cutoff_sq (n : ℕ) : cutoff n^2 = (2^n:ℝ)⁻¹ := by
  rw [cutoff,rate,sq,←exp_add,show -(log 2/2)*(n:ℝ)+ -(log 2/2)*(n:ℝ) =
    -((n:ℝ)*log 2) by ring,exp_neg,exp_nat_mul,exp_log (by norm_num)]

lemma radius_eq (J : ℝ) (n : ℕ) : Insertion.radius J n = (J+1)*cutoff n^2 := by
  rw [Insertion.radius,cutoff_sq,div_eq_mul_inv]

lemma tail_small (d R : ℕ) (J : ℝ) :
    ∀ᶠ n : ℕ in atTop, exp (-Parent.radiusRate d R J*((n^4:ℕ):ℝ)) ≤ cutoff n^2 := by
  let r := Parent.radiusRate d R J
  have p : 0 < r := Parent.radiusRate_pos _ _ _
  obtain ⟨N,t⟩ := exists_nat_gt (2*rate/r)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n i j
  have u := (div_lt_iff₀ p).mp (t.trans_le (Nat.cast_le.mpr i))
  have v := mul_le_mul_of_nonneg_right u.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have w := pow_le_pow_right₀ (Nat.one_le_cast.mpr j : (1:ℝ) ≤ n) (show 2 ≤ 4 by decide)
  rw [cutoff,sq,←exp_add,exp_le_exp,Nat.cast_pow]
  change -r*(n:ℝ)^4 ≤ _
  linarith [mul_le_mul_of_nonneg_left w p.le]

end Gibbs.Nonvanishing
