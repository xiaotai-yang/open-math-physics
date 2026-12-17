import Gibbs.Open3.Terminal

/-! # Local factorization for admissible small defects -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity Gibbs.Bicolor Gibbs.Open3
open scoped Classical symmDiff
namespace Gibbs.Gluing
variable {d k a c R L n : ℕ} {Λ A B C D X Y F G Ω : Region d}
  {P Q U V : Finset (Region d)} {Z : Code Λ} {s t u : Bits Λ}

/-- Delete the smaller of the two minimum clusters until all remaining
clusters are large.  The opposite window is preserved at each deletion. -/
lemma Cut.light_split (p : Cut Z k a R c L P Q X Y) (b : Copies Z Ω k a R c n)
    (iP : flat P ⊆ Ω) (iQ : flat Q ⊆ Ω)
    (e : EndCondition Z a L n P Q X Y) (f : F ⊆ flat P) (g : G ⊆ flat Q)
    (r : Light Z (grid id R) c n F) (s : Light Z (grid id R) c n G) :
    CanSplit Z F G (viewAt Λ P X k) (viewAt Λ Q Y k) := by
  suffices aux : ∀ j : ℕ, ∀ {P Q : Finset (Region d)} {F G X Y : Region d},
      P.card + Q.card = j → Cut Z k a R c L P Q X Y →
      flat P ⊆ Ω → flat Q ⊆ Ω → EndCondition Z a L n P Q X Y → F ⊆ flat P → G ⊆ flat Q →
      Light Z (grid id R) c n F → Light Z (grid id R) c n G →
      CanSplit Z F G (viewAt Λ P X k) (viewAt Λ Q Y k) from aux _ rfl p iP iQ e f g r s
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro P Q F G X Y u p iP iQ e f g r s
    have sub {D : Region d} {U : Finset (Region d)} : flat (U.erase D) ⊆ flat U := by
      intro x i
      obtain ⟨A,l,v⟩ := mem_flat.mp i
      exact mem_flat.mpr ⟨A,(mem_erase.mp l).2,v⟩
    by_cases h : Large n (P ∪ Q)
    · exact p.last_split (fun _ i => h _ (mem_union_left _ i))
        (fun _ i => h _ (mem_union_right _ i)) e f g r s
    unfold Large at h
    push Not at h
    obtain ⟨B,i,v⟩ := h
    obtain ⟨C,l,m⟩ := exists_min_image _ Finset.card (show (P ∪ Q).Nonempty from ⟨B,i⟩)
    have w := (m B i).trans v
    rcases mem_union.mp l with o|o
    · apply p.peel_short b (fun _ j => iP (mem_flat.mpr ⟨_,o,j⟩)) w o (fun _ z => m _ (mem_union_right _ z)) r f g
      exact ih _ (by have := card_erase_lt_of_mem o; omega :
        (P.erase C).card + Q.card < j) rfl
        (p.shrink (erase_subset _ _) (Subset.refl _)) (sub.trans iP) iQ
        (e.shrink (erase_subset _ _) (Subset.refl _))
        (next_sub f) g (r.rest (p.left.closed o f)) s
    · refine CanSplit.flip ?_ (p.across.mono f g).symm
      apply p.flip.peel_short b (fun _ j => iQ (mem_flat.mpr ⟨_,o,j⟩)) w o (fun _ z => m _ (mem_union_left _ z)) s g f
      exact ih _ (by have := card_erase_lt_of_mem o; omega :
        (Q.erase C).card + P.card < j) rfl
        (p.flip.shrink (erase_subset _ _) (Subset.refl _))
        (sub.trans iQ) iP (e.flip.shrink (erase_subset _ _) (Subset.refl _))
        (next_sub g) f (s.rest (p.right.closed o g)) r

def LightSplit (Z : Code Λ) (Ω : Region d) (k a R c L n : ℕ) (X Y : Region d) :=
  ∀ A ⊆ Λ, ∀ B ⊆ Λ, A ⊆ Ω → B ⊆ Ω → Separated id R L A B →
    Avoids id R L B X → Avoids id R L A Y →
    (Ground Z a ∨ Small (A ∪ B) (L*(n+1))) →
    ∀ F ⊆ A, ∀ G ⊆ B, Light Z (grid id R) c n F → Light Z (grid id R) c n G →
      CanSplit Z F G (window Λ A X k) (window Λ B Y k)

theorem Copies.gluing (b : Copies Z Ω k a R c n) (m : Sizes k a R c L)
    (x : X ⊆ Λ) (y : Y ⊆ Λ) (p : Apart R X Y) (t : Ground Z a ∨ X = ∅ ∧ Y = ∅) :
    LightSplit Z Ω k a R c L n X Y := by
  intro A f B g a' b' j u v w F i G o r s
  have l := start m x y p t f g j u v
  have e : EndCondition Z a L n (parts (grid id R) A) (parts (grid id R) B)
      (anchor Λ (parts (grid id R) A) X a k) (anchor Λ (parts (grid id R) B) Y a k) := by
    by_cases h : Ground Z a
    · exact Or.inl ⟨h,tests m l.left l.right p⟩
    obtain ⟨rfl,rfl⟩ := t.resolve_left h
    exact Or.inr ⟨anchored_empty _ _ _ _,anchored_empty _ _ _ _,
      by rw [flat_parts,flat_parts]; exact w.resolve_left h⟩
  have z := l.light_split b (by rw [flat_parts]; exact a')
    (by rw [flat_parts]; exact b') e (by rw [flat_parts];exact i : F ⊆ _)
    (by rw [flat_parts];exact o : G ⊆ _) r s
  simp only [viewAt,flat_parts] at z
  exact z.shrink (union_subset_union (Subset.refl _) fixed)
    (union_subset_union (Subset.refl _) fixed)

end Gibbs.Gluing
