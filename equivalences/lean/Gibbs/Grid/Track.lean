import Gibbs.Grid.Front

/-! # Backward supports for one color -/
noncomputable section
open Finset
namespace Gibbs
namespace Grid
variable {d r s z k M : ℕ} {Λ X Y I S P Q : Region d} {x y p q : Site d}

def Separate (Λ : Region d) (z : ℕ) (P : Region d) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (wide Λ z p) (wide Λ z q)

lemma group_sep (h : 0 < z) (c : Color d) : Separate Λ z (group Λ z c) :=
  fun _ i _ j => wide_disjoint h ((mem_filter.mp i).2.trans (mem_filter.mp j).2.symm)

lemma Separate.sub (j : Separate Λ z P) (u : Q ⊆ P) : Separate Λ z Q :=
  fun p i q a => j p (u i) q (u a)

structure Tracks (Λ : Region d) (z r : ℕ) (X P Y : Region d) : Prop where
  covered : Y ⊆ X ∪ P.biUnion (box Λ z)
  keep : ∀ p ∈ P, ∀ x ∈ Y, x ∈ wide Λ z p → x ∈ trim Λ X r ∨ x ∈ box Λ z p

lemma tracks (j : Separate Λ z P)
    (u : Y ⊆ trim Λ X r ∪ P.biUnion (box Λ z)) : Tracks Λ z r X P Y := by
  refine ⟨u.trans (union_subset_union trim_sub (Subset.refl _)),?_⟩
  intro p i x a b
  rcases mem_union.mp (u a) with t|t
  · exact Or.inl t
  obtain ⟨q,g,m⟩ := mem_biUnion.mp t
  by_cases e : p = q
  · exact Or.inr (e.symm ▸ m)
  exact (disjoint_left.mp (j p i q g e) b (box_sub m)).elim

variable {Z : Region d}

lemma Tracks.shrink (t : Tracks Λ z r X (insert p P) Y)
    (j : Separate Λ z (insert p P)) (g : p ∉ P)
    (f : Z ⊆ (Y \ wide Λ z p) ∪ (wide Λ z p ∩ X)) :
    Tracks Λ z r X P Z := by
  constructor
  · intro x i
    rcases mem_union.mp (f i) with a|a
    · obtain ⟨b,m⟩ := mem_sdiff.mp a
      rcases mem_union.mp (t.covered b) with h|h
      · exact mem_union_left _ h
      obtain ⟨q,u,v⟩ := mem_biUnion.mp h
      rcases mem_insert.mp u with e|e
      · subst q
        exact (m (box_sub v)).elim
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,e,v⟩)
    · exact mem_union_left _ (mem_inter.mp a).2
  · intro q h x a b
    rcases mem_union.mp (f a) with u|u
    · exact t.keep q (mem_insert_of_mem h) x (mem_sdiff.mp u).1 b
    · have e : p ≠ q := by rintro rfl; exact g h
      exact (disjoint_left.mp (j p (mem_insert_self _ _) q (mem_insert_of_mem h) e)
        (mem_inter.mp u).1 b).elim

end Grid
end Gibbs
