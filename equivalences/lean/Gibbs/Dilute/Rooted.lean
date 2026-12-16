import Gibbs.Dilute.Budget

/-! # Rooted connected sums by independent marks, without an infinite series -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}

variable {p m z : α → ℝ}

lemma with_root (a : ∀ x ∈ S, 0 ≤ p x) (i : x ∈ S) :
    ∑ U ∈ S.powerset with x ∈ U, ∏ y ∈ U, p y ≤ p x * ∏ y ∈ S, (1 + p y) := by
  have e := split_Z (fun U => ∏ y ∈ U, p y) x S
  simp only [Z,← prod_one_add] at e
  have h := mul_prod_erase S (fun y => 1 + p y) i
  rw [← h,add_mul,one_mul] at e
  rw [← add_left_cancel e]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod_of_subset_of_one_le (erase_subset _ _)
      (fun y u => add_nonneg zero_le_one (a y (mem_erase.mp u).2))
      (fun y u _ => le_add_of_nonneg_right (a y u))) (a _ i)

lemma Budget.component (b : Budget G S p m) (a : ∀ x ∈ S, 0 ≤ z x)
    (h : ∀ x ∈ S, z x * Real.exp (m x) ≤ p x) (u : C ⊆ S) :
    (∏ x ∈ C, z x) * (∏ y ∈ S, (1 + p y)) ≤
      ∑ V ∈ (far G S C).powerset, ∏ y ∈ C ∪ V, p y := by
  have k (x : α) (i : x ∈ S) := (mul_nonneg (a x i) (Real.exp_pos _).le).trans (h x i)
  apply le_trans (mul_le_mul_of_nonneg_left (b.loss k u) (prod_nonneg fun _ i => a _ (u i)))
  rw [← mul_assoc,Real.exp_sum,← prod_mul_distrib]
  apply le_trans (mul_le_mul_of_nonneg_right
    (prod_le_prod (fun x i => mul_nonneg (a x (u i)) (Real.exp_pos _).le) (fun x i => h x (u i)))
    (prod_nonneg (fun _ i => add_nonneg zero_le_one (k _ (far_sub i)))))
  rw [prod_one_add,mul_sum]
  exact (sum_congr rfl fun _ i =>
    (prod_union (far_remote.shrink (Subset.refl _) (mem_powerset.mp i)).disjoint).symm).le

theorem Budget.rooted (b : Budget G S p m) (a : ∀ x ∈ S, 0 ≤ z x)
    (h : ∀ x ∈ S, z x * Real.exp (m x) ≤ p x) (i : x ∈ S) :
    ∑ C ∈ roots G S x, ∏ y ∈ C, z y ≤ p x := by
  have k (y : α) (j : y ∈ S) := (mul_nonneg (a y j) (Real.exp_pos _).le).trans (h y j)
  apply le_of_mul_le_mul_right _ (prod_pos (s := S) (f := fun y => 1 + p y)
    fun _ j => add_pos_of_pos_of_nonneg zero_lt_one (k _ j))
  apply le_trans _ (with_root k i)
  rw [sum_mul,deletion (G := G)]
  exact sum_le_sum fun _ j => b.component a h (mem_roots.mp j).1


end Gibbs.Dilute
