import Gibbs.Open3.TotalCost

/-! # A complex powerset sum dominated by a dilute family -/
noncomputable section
open Finset Real
open scoped Classical
namespace Gibbs.Open3
variable {α : Type} [DecidableEq α] {A : Finset α} {w : Finset α → ℂ} {f : α → ℝ}
  {b v : ℝ}

omit [DecidableEq α] in
theorem series_upper (k : ∀ x ∈ A, 0 ≤ f x) (q : ∑ x ∈ A, f x ≤ v)
    (h : ∀ U ⊆ A, ‖w U‖ ≤ ‖w ∅‖ * exp b * ∏ x ∈ U, f x) :
    ‖∑ U ∈ A.powerset, w U‖ ≤ ‖w ∅‖ * exp (b+v) := by
  apply (norm_sum_le ..).trans
  refine (sum_le_sum fun _ i => h _ (mem_powerset.mp i)).trans ?_
  rw [← mul_sum,← prod_one_add,exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Optional.prod_bound k).trans (exp_le_exp.mpr q))
    (by positivity)

lemma tail_half (q : v ≤ exp (-10)) : exp 3 * (exp v - 1) ≤ 1/2 := by
  have h := abs_exp_sub_one_le (show |exp (-10)| ≤ 1 by
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]; norm_num)
  rw [abs_of_pos (exp_pos _)] at h
  have t : exp v - 1 ≤ 2 * exp (-10) :=
    (sub_le_sub (exp_le_exp.mpr q) (le_refl (1:ℝ))).trans ((le_abs_self _).trans h)
  refine (mul_le_mul_of_nonneg_left t (exp_pos _).le).trans ?_
  rw [mul_left_comm,← exp_add]
  norm_num
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp 7]

theorem series_lower (k : ∀ x ∈ A, 0 ≤ f x) (q : ∑ x ∈ A, f x ≤ exp (-10))
    (h : ∀ U ⊆ A, ‖w U‖ ≤ ‖w ∅‖ * exp 3 * ∏ x ∈ U, f x) :
    ‖w ∅‖ * exp (-1) ≤ ‖∑ U ∈ A.powerset, w U‖ := by
  have j : ∅ ∈ A.powerset := mem_powerset.mpr (empty_subset _)
  have y : ∑ U ∈ A.powerset.erase ∅, ∏ x ∈ U, f x ≤ exp (∑ x ∈ A, f x) - 1 := by
    have z := Optional.prod_bound k
    rw [prod_one_add,← add_sum_erase _ _ j,prod_empty] at z
    linarith
  have t : ‖∑ U ∈ A.powerset.erase ∅, w U‖ ≤ ‖w ∅‖ * (1/2) := by
    apply (norm_sum_le ..).trans
    refine (sum_le_sum fun _ i => h _ (mem_powerset.mp (mem_of_mem_erase i))).trans ?_
    rw [← mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left y (exp_pos _).le).trans (tail_half q)) (norm_nonneg _)
  rw [← add_sum_erase _ _ j]
  have b := norm_sub_norm_le (w ∅) (-(∑ U ∈ A.powerset.erase ∅, w U))
  rw [norm_neg,sub_neg_eq_add] at b
  have s : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  exact (mul_le_mul_of_nonneg_left s (norm_nonneg _)).trans (by linarith)

end Gibbs.Open3
