import Gibbs.Direct.Growth

/-! # Choosing a fixed power large enough to absorb the coefficient -/
noncomputable section
open Real Finset Filter
namespace Gibbs
open Iteration
namespace Direct

variable {d n r s k m N M R : ℕ} {a b c e C D J ε δ : ℝ} {F : Family d}

def Wide (d k : ℕ) := 2 ≤ k ∧ (((d+1)*2+1:ℕ):ℝ) ≤ (k:ℝ)*power d

lemma wide_exists (d : ℕ) : ∃ k, Wide d k := by
  obtain ⟨k,t⟩ := exists_nat_gt ((((d+1)*2+1:ℕ):ℝ)/power d)
  refine ⟨max 2 k,le_max_left _ _,?_⟩
  apply le_trans ((div_lt_iff₀ (power_pos d)).mp t).le
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (power_pos d).le

lemma Wide.dominate (g : Wide d k) (p : 0 < a) (C : ℝ) :
    ∀ᶠ s : ℕ in atTop, ∀ u : ℕ, s^k ≤ u →
      C*(s:ℝ)^((d+1)*2) ≤ a*(u:ℝ)^power d := by
  obtain ⟨N,h⟩ := exists_nat_gt (C/a)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with s i j
  intro u t
  have y : C ≤ a*(s:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ p).mp (h.le.trans (Nat.cast_le.mpr i))
  have z := rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr j : (1:ℝ) ≤ s) g.2
  rw [rpow_natCast,rpow_natCast_mul (by positivity),← Nat.cast_pow s k] at z
  have b := z.trans (rpow_le_rpow (by positivity) (Nat.cast_le.mpr t) (power_pos d).le)
  rw [pow_succ'] at b
  apply (mul_le_mul_of_nonneg_right y (by positivity)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left b p.le

lemma Wide.large (g : Wide d k) (p : 7 ≤ s) : 21*s ≤ 3*s^k := by
  have t := Nat.pow_le_pow_right (show 0 < s by omega) g.1
  have u := Nat.mul_le_mul_right s p
  rw [sq] at t
  omega

end Direct
end Gibbs
