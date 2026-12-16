import Gibbs.Dilute.Factor
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # An incident budget for polymer weights -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}

open scoped Classical
def touch (G : Graph α) (S : Finset α) (x : α) := S.filter (G.edge x)
def Budget (G : Graph α) (S : Finset α) (p m : α → ℝ) :=
  ∀ x ∈ S, ∑ y ∈ touch G S x, p y ≤ m x

variable {p m : α → ℝ}

omit [DecidableEq α] in
lemma mem_touch : y ∈ touch G S x ↔ y ∈ S ∧ G.edge x y := mem_filter

omit [DecidableEq α] in
lemma Budget.shrink (b : Budget G S p m) (a : ∀ x ∈ S, 0 ≤ p x) (u : T ⊆ S) :
    Budget G T p m := by
  intro x i
  apply le_trans _ (b _ (u i))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ u) fun _ j _ =>
    a _ (mem_touch.mp j).1

lemma Budget.removed (b : Budget G S p m) (a : ∀ x ∈ S, 0 ≤ p x) (u : C ⊆ S) :
    ∑ y ∈ S \ far G S C, p y ≤ ∑ x ∈ C, m x := by
  calc
    _ ≤ ∑ y ∈ S \ far G S C, ∑ x ∈ C, if G.edge x y then p y else 0 := by
      refine sum_le_sum fun y i => ?_
      obtain ⟨v,w⟩ := mem_sdiff.mp i
      have t : ∃ x ∈ C, G.edge x y := by
        by_contra! h
        exact w (mem_filter.mpr ⟨v,h⟩)
      obtain ⟨x,l,r⟩ := t
      simpa only [if_pos r] using single_le_sum
        (f := fun z => if G.edge z y then p y else 0)
        (fun _ _ => by dsimp only; split; exact a _ v; exact le_rfl) l
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun x i => ?_
      apply le_trans _ (b _ (u i))
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sdiff_subset)
        fun _ j _ => a _ (mem_touch.mp j).1

lemma Budget.loss (b : Budget G S p m) (a : ∀ x ∈ S, 0 ≤ p x) (u : C ⊆ S) :
    ∏ y ∈ S, (1 + p y) ≤ Real.exp (∑ x ∈ C, m x) * ∏ y ∈ far G S C, (1 + p y) := by
  have pp (x : α) (i : x ∈ S) : 0 ≤ 1 + p x := add_nonneg zero_le_one (a _ i)
  rw [← prod_sdiff (show far G S C ⊆ S from far_sub)]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ i => pp _ (far_sub i))
  apply le_trans _ (Real.exp_le_exp.mpr (b.removed a u))
  rw [Real.exp_sum]
  exact prod_le_prod (fun _ i => pp _ (mem_sdiff.mp i).1)
    fun x _ => (add_comm _ _).le.trans (Real.add_one_le_exp (p x))


end Gibbs.Dilute
