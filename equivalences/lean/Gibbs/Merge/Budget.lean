import Gibbs.Merge.Kernel

/-! # An incident budget for all admissible groups -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Merge
variable {α : Type} [DecidableEq α] {d b k n m : ℕ} {loc : α → Site d}
  {x y : α} {S T A B C : Finset α} {P Q : Finset (Finset α)} {X Y : Region d}

def contacts (loc : α → Site d) (b k : ℕ) : Graph (Finset α) where
  edge A B := A = B ∨ adjacent loc b k A B
  self _ := Or.inl rfl
  flip := fun e => e.imp Eq.symm adjacent.symm

omit [DecidableEq α] in
lemma impact (a : A.Nonempty) (e : (contacts loc b k).edge A B) :
    ∃ x ∈ A, touches loc b k (loc x) B := by
  rcases e with rfl|⟨x,i,y,j,h⟩
  · obtain ⟨x,i⟩ := a
    exact ⟨x,i,x,i,near_self _ _⟩
  exact ⟨x,i,y,j,h.mono (mono b k (min_le_right _ _))⟩

def price (d b k : ℕ) := base d b k ^ 2

lemma price_pos (d b k : ℕ) : 0 < price d b k := pow_pos (base_pos _ _ _) _

lemma price_le (d b k : ℕ) : price d b k ≤ 1 :=
  pow_le_one₀ (base_pos _ _ _).le (base_le _ _ _)

lemma budget (u : Sparse loc S) (b k : ℕ) :
    Budget (contacts loc b k) (animals loc b k S) (Polymer.weight (price d b k)) Polymer.size := by
  intro A i
  let v := Polymer.weight (α := α) (price d b k)
  have g (B : Finset α) : 0 ≤ v B := pow_nonneg (price_pos _ _ _).le _
  let W (x : α) (B : Finset α) := if touches loc b k (loc x) B then v B else 0
  have n (x B) : 0 ≤ W x B := by unfold W; split; exact g _; exact le_rfl
  calc
    _ ≤ ∑ B ∈ touch (contacts loc b k) (animals loc b k S) A, ∑ x ∈ A, W x B := by
      refine sum_le_sum fun B j => ?_
      obtain ⟨x,o,h⟩ := impact (belonging.mp i).2.some (mem_touch.mp j).2
      apply le_trans _ (single_le_sum (f := fun x => W x B) (fun y _ => n y B) o)
      simp only [W,if_pos h, v,le_refl]
    _ ≤ ∑ x ∈ A, (1:ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => n x _))
      simp only [W,← sum_filter]
      exact count u b k _
    _ = _ := by simp [Polymer.size]


end Gibbs.Merge
