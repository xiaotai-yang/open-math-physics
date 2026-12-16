import Gibbs.Grid.Boxes

/-! # A protected margin lasts for all the remaining colors -/
noncomputable section
open Finset
namespace Gibbs
namespace Grid
variable {d r s z k M : ℕ} {Λ X Y I S P Q : Region d} {x y p q : Site d}

def trim (Λ X : Region d) (r : ℕ) := Λ \ hood Λ (Λ \ X) r

lemma trim_mem : x ∈ trim Λ X r ↔ x ∈ Λ ∧ ∀ y ∈ Λ, Near r x y → y ∈ X := by
  constructor
  · intro i
    obtain ⟨u,v⟩ := mem_sdiff.mp i
    refine ⟨u,fun y t h => ?_⟩
    by_contra f
    exact v (mem_hood.mpr ⟨u,y,mem_sdiff.mpr ⟨t,f⟩,h.symm⟩)
  · rintro ⟨u,v⟩
    refine mem_sdiff.mpr ⟨u,fun w => ?_⟩
    obtain ⟨_,y,f,g⟩ := mem_hood.mp w
    exact (mem_sdiff.mp f).2 (v y (mem_sdiff.mp f).1 g.symm)

lemma trim_sub : trim Λ X r ⊆ X :=
  fun x i => (trim_mem.mp i).2 x (trim_mem.mp i).1 (near_self _ _)

def group (Λ : Region d) (z : ℕ) (c : Color d) :=
  (Λ.image (index z)).filter fun p => color p = c

def front (Λ : Region d) (z r : ℕ) (C : Finset (Color d)) :=
  hood Λ (Λ.filter fun x => color (index z x) ∈ C) ((4^d-C.card)*r)

lemma front_sub (C : Finset (Color d)) : front Λ z r C ⊆ Λ := hood_sub

lemma front_start : front Λ z r ∅ = ∅ := by
  ext x
  simp [front,mem_hood]

lemma front_end : front Λ z r univ = Λ := by
  apply Subset.antisymm (front_sub _)
  intro x i
  exact mem_hood.mpr ⟨i,x,mem_filter.mpr ⟨i,mem_univ _⟩,near_self _ _⟩

lemma front_next (h : 0 < z) (l : 4^d*r ≤ z)
    {c : Color d} {C : Finset (Color d)} (v : c ∉ C) :
    front Λ z r (insert c C) ⊆ trim Λ (front Λ z r C) r ∪
      (group Λ z c).biUnion (box Λ z) := by
  intro x i
  obtain ⟨u,y,a,b⟩ := mem_hood.mp i
  obtain ⟨j,f⟩ := mem_filter.mp a
  rcases mem_insert.mp f with e|e
  · apply mem_union_right
    refine mem_biUnion.mpr ⟨index z y,mem_filter.mpr ⟨mem_image_of_mem _ j,e⟩,
      box_mem.mpr ⟨u,((index_near h y).trans b).mono ?_⟩⟩
    have m := (Nat.mul_le_mul_right r
      (Nat.sub_le (4^d) (insert c C).card)).trans l
    omega
  · apply mem_union_left
    refine trim_mem.mpr ⟨u,fun w t k => mem_hood.mpr
      ⟨t,y,mem_filter.mpr ⟨j,e⟩,(b.trans k).mono ?_⟩⟩
    have n := card_lt_univ_of_notMem v
    rw [colors] at n
    rw [card_insert_of_notMem v,show 4^d-C.card = 4^d-(C.card+1)+1 by omega,add_mul,one_mul]

end Grid
end Gibbs
