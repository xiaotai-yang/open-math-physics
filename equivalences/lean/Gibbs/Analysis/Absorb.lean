import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Polynomial volume and exponential decay, with explicit uniform constants
-/
noncomputable section
open Real
namespace Gibbs

lemma exp_eventually_small {C c ε : ℝ} (hC : 0 < C) (hc : 0 < c) (he : 0 < ε) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → C * exp (-c*r) ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((log C - log ε) / c)
  refine ⟨N,fun r hr => ?_⟩
  have k := (div_lt_iff₀ hc).mp (hN.trans_le (Nat.cast_le.mpr hr))
  rw [← log_le_log_iff (by positivity) he, log_mul hC.ne' (exp_pos _).ne', log_exp]
  linarith

lemma affine_le_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {r : ℝ} (hr : 0 ≤ r) :
    1 + a*r ≤ (1+a/b) * exp (b*r) := by
  calc
    _ ≤ (1+a/b) * (b*r + 1) := by
      have h : a/b * (b*r) = a*r := by rw [← mul_assoc, div_mul_cancel₀ _ hb.ne']
      have u := div_nonneg ha hb.le
      linarith [mul_nonneg hb.le hr]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)

lemma poly_exp (d : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
      (1 + a*r)^d * exp (-c*r) ≤ C * exp (-(c/2)*r) := by
  let b := c / (2 * (d+1 : ℝ))
  have hb : 0 < b := by unfold b; positivity
  have bd : (d:ℝ)*b ≤ c/2 := by
    have h : ((d:ℝ)+1) * b = c/2 := by unfold b; field_simp
    linarith
  refine ⟨(1+a/b)^d, by positivity, fun r hr => ?_⟩
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (affine_le_exp ha hb hr) d) (exp_pos (-c*r)).le).trans
  rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right bd hr])

lemma bound_from_card {d : ℕ} {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (a : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ r n : ℕ, n ≤ (2*(a*r)+1)^d →
      C * (1+n) * exp (-c*r) ≤ K * exp (-(c/2)*r) := by
  obtain ⟨A,hA,k⟩ := poly_exp d (show (0:ℝ) ≤ 2*a by positivity) hc
  refine ⟨2*C*A, by positivity, fun r n hn => ?_⟩
  have h : (n:ℝ) ≤ (1 + (2*a : ℝ)*r)^d := by
    rw [add_comm, mul_assoc]
    exact_mod_cast hn
  have u : (1:ℝ) ≤ (1 + (2*a : ℝ)*r)^d := one_le_pow₀ (by simp [mul_nonneg])
  calc
    _ ≤ 2*C * ((1 + (2*a : ℝ)*r)^d * exp (-c*r)) := by
      rw [← mul_assoc (2*C)]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add u h) hC.le]
    _ ≤ _ := by rw [mul_assoc (2*C)]; exact mul_le_mul_of_nonneg_left (k r (by positivity)) (by positivity)

end Gibbs
