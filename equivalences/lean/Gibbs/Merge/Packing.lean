import Gibbs.Merge.Reserve
import Gibbs.Merge.Partition

/-! # Compatible collections multiply over their labels -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Merge
variable {α : Type} [DecidableEq α] {d b k n m : ℕ} {loc : α → Site d}
  {x y : α} {S T A B C : Finset α} {P Q : Finset (Finset α)} {X Y : Region d}

variable {f : Finset α → ℂ}

omit [DecidableEq α] in
lemma Stable.sub (a : Stable loc b k P) (q : Q ⊆ P) : Stable loc b k Q :=
  fun _ i _ j => a _ (q i) _ (q j)

lemma combine (r : Remote (contacts loc b k) P Q) :
    Stable loc b k (P ∪ Q) ↔ Stable loc b k P ∧ Stable loc b k Q := by
  refine ⟨fun a => ⟨a.sub subset_union_left,a.sub subset_union_right⟩,?_⟩
  rintro ⟨p,q⟩ A i B j n h
  rcases mem_union.mp i with i|i <;> rcases mem_union.mp j with j|j
  · exact p _ i _ j n h
  · exact r _ i _ j (Or.inr h)
  · exact r _ j _ i (Or.inr h.symm)
  · exact q _ i _ j n h

def series (loc : α → Site d) (b k : ℕ) (f : Finset α → ℂ) (P : Finset (Finset α)) :=
  if Stable loc b k P then ∏ A ∈ P, f A else 0

omit [DecidableEq α] in
@[simp] lemma series_empty : series loc b k f ∅ = 1 := by simp [series,Stable]

lemma factors : Factors (contacts loc b k) (animals loc b k S) (series loc b k f) := by
  intro P _ Q _ r
  simp only [series,combine r,prod_union r.disjoint]
  by_cases a : Stable loc b k P <;> by_cases e : Stable loc b k Q <;> simp [a,e]

lemma major (v : ∀ A ⊆ S, ‖f A‖ ≤ Polymer.weight (activity d b k) A) :
    Major (animals loc b k S) (series loc b k f) (Polymer.weight (activity d b k)) := by
  intro P i
  unfold series
  split
  · exact (Finset.norm_prod_le _ _).trans (prod_le_prod (fun _ _ => norm_nonneg _)
      (fun _ j => v _ (belonging.mp (i j)).1))
  · rw [norm_zero]
    exact prod_nonneg fun _ _ => pow_nonneg (activity_pos _ _ _).le _


end Gibbs.Merge
