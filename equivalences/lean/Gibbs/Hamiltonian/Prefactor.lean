import Gibbs.Hamiltonian.Comparison

/-!
# Absorbing the volume of the intermediate core
-/
noncomputable section
open Finset Real
namespace Gibbs

theorem cutoff_bound (d R : ℕ) {J C : ℝ} (hJ : 0 ≤ J) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Λ : Region d) (x : Site d) (s : ℕ),
      2 * cutoffCost J C (hood Λ {x} (s+R)) {x} s ≤
        K * exp (- (1/4) * ((s+R:ℕ):ℝ)) := by
  obtain ⟨K,hK,k⟩ := poly_exp d (show (0:ℝ) ≤ 2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨(32 * J * C * exp (R/2) + 1) * K,by positivity,fun Λ x s => ?_⟩
  let n := s + R
  have h : ((hood Λ {x} (s+R)).card : ℝ) ≤ vol d n := by
    simpa only [card_singleton, Nat.cast_one, one_mul] using vol_hood Λ {x} (s+R)
  have e : exp (-(1/2)*(s:ℝ)) = exp ((R:ℝ)/2) * exp (-(1/2)*(n:ℝ)) := by
    rw [← exp_add]
    congr 1
    unfold n
    push_cast
    ring
  rw [cutoffCost, card_singleton, Nat.cast_one, e]
  calc
    _ = 32 * J * C * exp (R/2) *
        (((hood Λ {x} (s+R)).card : ℝ) * exp (-(1/2)*(n:ℝ))) := by ring
    _ ≤ (32 * J * C * exp (R/2) + 1) * (K * exp (-(1/4)*(n:ℝ))) := by
      apply mul_le_mul (le_add_of_nonneg_right zero_le_one) _ (by positivity) (by positivity)
      apply (mul_le_mul_of_nonneg_right h (exp_nonneg _)).trans
      simpa only [show (1/2:ℝ)/2 = 1/4 by norm_num] using k n (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

end Gibbs
