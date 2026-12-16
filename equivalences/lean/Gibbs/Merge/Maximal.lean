import Gibbs.Merge.Animals

/-! # Maximal sets form a separated cover -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Merge
variable {α : Type} [DecidableEq α] {d b k n m : ℕ} {loc : α → Site d}
  {x y : α} {S T A B C : Finset α} {P Q : Finset (Finset α)} {X Y : Region d}

lemma Animal.extend (v : Animal loc b k B) (u : Animal loc b k A)
    (p : adjacent loc b k A B) : Animal loc b k (A ∪ B) := by
  induction v generalizing A with
  | seed x =>
    by_cases i : x ∈ A
    · rwa [union_eq_left.mpr (singleton_subset_iff.mpr i)]
    · exact u.join (.seed _) (disjoint_singleton_right.mpr i) p
  | @pair D E r s g l a f h =>
    by_cases e : Disjoint A (D ∪ E)
    · exact u.join (.pair r s g l a) e p
    rw [disjoint_union_right] at e
    by_cases k' : Disjoint A D
    · have w := h u (Classical.byContradiction fun j => e ⟨k',separate j⟩)
      rw [union_comm D,← union_assoc]
      exact f w (a.symm.enlarge subset_union_right (Subset.refl _))
    · have w := f u (Classical.byContradiction fun j => k' (separate j))
      rw [← union_assoc]
      exact h w (a.enlarge subset_union_right (Subset.refl _))

def blocks (loc : α → Site d) (b k : ℕ) (S : Finset α) :=
  (animals loc b k S).filter fun A =>
    ∀ B ∈ animals loc b k S, A ⊆ B → B ⊆ A

def Stable (loc : α → Site d) (b k : ℕ) (P : Finset (Finset α)) :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B → ¬adjacent loc b k A B

lemma member (i : A ∈ blocks loc b k S) : A ⊆ S ∧ Animal loc b k A :=
  belonging.mp (mem_filter.mp i).1

lemma stable (loc : α → Site d) (b k : ℕ) (S : Finset α) :
    Stable loc b k (blocks loc b k S) := by
  intro A i B j a h
  have t := member i
  have z := member j
  have w := belonging.mpr ⟨union_subset t.1 z.1,z.2.extend t.2 h⟩
  exact a (Subset.antisymm
    (subset_union_left.trans ((mem_filter.mp j).2 _ w subset_union_right))
    (subset_union_right.trans ((mem_filter.mp i).2 _ w subset_union_left)))

lemma covering (i : x ∈ S) (loc : α → Site d) (b k : ℕ) :
    ∃ A ∈ blocks loc b k S, x ∈ A := by
  let T := (animals loc b k S).filter fun A => x ∈ A
  have t : T.Nonempty := ⟨{x},mem_filter.mpr
    ⟨belonging.mpr ⟨singleton_subset_iff.mpr i,.seed x⟩,mem_singleton_self _⟩⟩
  obtain ⟨A,h,l⟩ := exists_max_image T card t
  obtain ⟨a,j⟩ := mem_filter.mp h
  refine ⟨A,mem_filter.mpr ⟨a,?_⟩,j⟩
  intro B e v
  exact (eq_of_subset_of_card_le v (l B (mem_filter.mpr ⟨e,v j⟩))).ge


end Gibbs.Merge
