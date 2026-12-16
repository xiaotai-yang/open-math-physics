import Gibbs.Analysis.Absorb
import Gibbs.Analysis.Rates

/-!
# Logarithmic mixing on polynomial windows

Fix the speed once and then choose a positive exponential accuracy exponent.
No global volume appears in the threshold.
-/
noncomputable section
open Real
namespace Gibbs

lemma log_window (a d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ n : ℕ, n ≤ (2*(a*r+r)+1)^d →
      log (2+n) ≤ c*r := by
  obtain ⟨K,hK,h⟩ := bound_from_card (d := d) (show (0:ℝ) < 2 by norm_num) hc (a+1)
  obtain ⟨N,k⟩ := exp_eventually_small hK (by positivity : 0 < c/2) zero_lt_one
  refine ⟨N,fun r hr n hn => ?_⟩
  have hn' : n ≤ (2*((a+1)*r)+1)^d := by
    simpa only [Nat.add_mul, Nat.one_mul] using hn
  have u := (h r n hn').trans (k r hr)
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at u
  rw [log_le_iff_le_exp (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma window_time (a d : ℕ) {A B κ : ℝ} (ha : 0 < A) (hb : 0 < B) (hk : 0 < κ) :
    ∃ (b : ℝ) (N : ℕ), 0 < b ∧ ∀ r : ℕ, N ≤ r → ∀ n : ℕ, n ≤ (2*(a*r+r)+1)^d →
      exp (-b*r) < 1/2 ∧ mixTime A B n (exp (-b*r)) ≤ κ*r := by
  let b := κ/(2*B)
  have p : 0 < b := by unfold b; positivity
  obtain ⟨N,k⟩ := log_window a d (show 0 < κ/(2*A) by positivity)
  obtain ⟨M,m⟩ := exp_eventually_small zero_lt_one p (show (0:ℝ)<1/4 by norm_num)
  refine ⟨b,max N M,p,fun r hr n hn => ?_⟩
  obtain ⟨n₀,m₀⟩ := max_le_iff.mp hr
  constructor
  · linarith [m r m₀]
  rw [mixTime, log_inv, log_exp, neg_mul, neg_neg]
  have u : A * (κ/(2*A) * r) = (κ/2)*r := by field_simp
  have v : B * (b*r) = (κ/2)*r := by unfold b; field_simp
  linarith [mul_le_mul_of_nonneg_left (k r n₀ n hn) ha.le]

lemma window_error {c b C : ℝ} (hc : 0 < c) (hb : 0 < b) (hC : 0 < C) (a d : ℕ) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ r n : ℕ, n ≤ (2*(a*r)+1)^d →
      2*(C*n*exp (-c*r)+exp (-b*r)) ≤ K*exp (-γ*r) := by
  obtain ⟨M,hM,k⟩ := bound_from_card (d := d) hC hc a
  let γ := min (c/2) b
  refine ⟨2*(M+1),γ,by positivity,by unfold γ; positivity,fun r n hn => ?_⟩
  have p : exp (-(c/2)*r) ≤ exp (-γ*r) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity))
  have q : exp (-b*r) ≤ exp (-γ*r) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity))
  have e := (k r n hn).trans (mul_le_mul_of_nonneg_left p hM.le)
  linarith [mul_nonneg hC.le (exp_pos (-c*r)).le]

end Gibbs
