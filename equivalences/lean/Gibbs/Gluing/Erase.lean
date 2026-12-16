import Gibbs.Gluing.Start

/-! # Geometry at the smallest remaining cluster -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Polymer Gibbs.Bicolor
open scoped Classical symmDiff
namespace Gibbs.Gluing
variable {d k a c R L r j : ℕ} {Λ A B C D X Y F G : Region d}
  {P Q U V : Finset (Region d)} {x y : Site d} {Z : Code Λ} {s t u : Bits Λ}
local infixl:64 " ⊻ " => combine

abbrev viewAt (Λ : Region d) (P : Finset (Region d)) (X : Region d) (k : ℕ) :=
  window Λ (flat P) X k

lemma next_sub (i : F ⊆ flat P) : F \ C ⊆ flat (P.erase C) := by
  intro x j
  obtain ⟨D,l,w⟩ := mem_flat.mp (i (mem_sdiff.mp j).1)
  exact mem_flat.mpr ⟨D,mem_erase.mpr ⟨fun e => (mem_sdiff.mp j).2 (e ▸ w),l⟩,w⟩

lemma inspect : viewAt Λ P X k ⊆ viewAt Λ (P.erase C) X k ∪ hood Λ C k := by
  intro x j
  rcases mem_union.mp j with h|h
  · obtain ⟨u,y,v,n⟩ := mem_hood.mp h
    by_cases l : y ∈ C
    · exact mem_union_right _ (mem_hood.mpr ⟨u,y,l,n⟩)
    · exact mem_union_left _ (mem_union_left _
        (mem_hood.mpr ⟨u,y,next_sub (Subset.refl (flat P)) (mem_sdiff.mpr ⟨v,l⟩),n⟩))
  · exact mem_union_left _ (mem_union_right _ h)

lemma Cut.shield (p : Cut Z k a R c L P Q X Y) (i : C ∈ P)
    (h : ∀ D ∈ Q, C.card ≤ D.card) :
    Disjoint (hood Λ C (c*C.card)) (viewAt Λ Q Y k) := by
  have g := Nat.le_mul_of_pos_right c (card_pos.mpr (mem_chunks.mp (p.left.sub i)).2.1)
  have := p.sizes.reach
  have := p.sizes.room
  have := p.sizes.margin
  rw [viewAt,window,disjoint_union_right]
  exact ⟨dismiss (p.distant i h) (by rw [mul_assoc]; omega),
    disjoint (p.left.escape _ i) (by rw [mul_assoc];omega)⟩

lemma Cut.bare (p : Cut Z k a R c L P Q X Y) (i : C ∈ P) (e : Apart a C X) :
    Disjoint (hood Λ C a) (viewAt Λ (P.erase C) X k) :=
  disjoint_union_right.mpr
    ⟨dismiss (p.left.space i) (by have := p.sizes.margin;have := p.sizes.reach;omega),
      disjoint e le_rfl⟩

lemma Cut.small (p : Cut Z k a R c L P Q X Y) (i : C ∈ P) :
    C ⊆ Λ ∧ C.Nonempty ∧ Small C (R*C.card) ∧ a ≤ c*C.card ∧ R ≤ c*C.card := by
  obtain ⟨u,l⟩ := mem_chunks.mp (p.left.sub i)
  have f := Nat.le_mul_of_pos_right c (card_pos.mpr l.1)
  have := p.sizes.margin
  have := p.sizes.room
  exact ⟨u,l.1,fun _ x _ y => Polymer.width l x y,by omega,by omega⟩


end Gibbs.Gluing
