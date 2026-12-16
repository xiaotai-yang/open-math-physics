import Gibbs.Gluing.Copy

/-! # Induction by the number of remaining components -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Polymer Gibbs.Bicolor
open scoped Classical symmDiff
namespace Gibbs.Gluing
variable {d k a c R L r j : ℕ} {Λ A B C D X Y F G : Region d}
  {P Q U V : Finset (Region d)} {x y : Site d} {Z : Code Λ} {s t u : Bits Λ}
local infixl:64 " ⊻ " => combine

lemma Cut.split (p : Cut Z k a R c L P Q X Y) (b : Repair Z k a R c)
    (f : F ⊆ flat P) (g : G ⊆ flat Q) :
    CanSplit Z F G (viewAt Λ P X k) (viewAt Λ Q Y k) := by
  suffices aux : ∀ n : ℕ, ∀ {P Q : Finset (Region d)} {F G X Y : Region d},
      P.card + Q.card = n → Cut Z k a R c L P Q X Y →
      F ⊆ flat P → G ⊆ flat Q → CanSplit Z F G (viewAt Λ P X k) (viewAt Λ Q Y k) from
    aux _ rfl p f g
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P Q F G X Y u p f g
    rcases (P ∪ Q).eq_empty_or_nonempty with h|h
    · obtain ⟨rfl,rfl⟩ := union_eq_empty.mp h
      simp [flat] at f g
      rw [f,g]
      simpa [viewAt,window,flat,hood] using p.base
    obtain ⟨C,l,m⟩ := exists_min_image _ Finset.card h
    rcases mem_union.mp l with i|i
    · apply p.peel b i (fun _ j => m _ (mem_union_right _ j)) f g
      exact ih _ (by have := card_erase_lt_of_mem i;omega :
        (P.erase C).card + Q.card < n) rfl
        (p.shrink (erase_subset _ _) (Subset.refl _)) (next_sub f) g
    · refine CanSplit.flip ?_ (p.across.mono f g).symm
      apply p.flip.peel b i (fun _ j => m _ (mem_union_left _ j)) g f
      exact ih _ (by have := card_erase_lt_of_mem i;omega :
        (Q.erase C).card + P.card < n) rfl
        (p.flip.shrink (erase_subset _ _) (Subset.refl _)) (next_sub g) f

theorem Repair.gluing (h : Repair Z k a R c) (m : Sizes k a R c L)
    (x : X ⊆ Λ) (y : Y ⊆ Λ) (p : Apart R X Y) (t : Ground Z a ∨ X = ∅ ∧ Y = ∅) :
    SplitAt Z k R L X Y := by
  intro A f B g j u v F i G o
  have r := start m x y p t f g j u v
  have b := r.split h (by rw [flat_parts];exact i : F ⊆ _) (by rw [flat_parts];exact o : G ⊆ _)
  simp only [viewAt,flat_parts] at b
  exact b.shrink (union_subset_union (Subset.refl _) fixed)
    (union_subset_union (Subset.refl _) fixed)

theorem Repair.strong (h : Repair Z k a R c) (m : Sizes k a R c L)
    (g : Ground Z a) : Strong Z k R L :=
  fun _ x _ y p => h.gluing m x y p (Or.inl g)

theorem Repair.weak (h : Repair Z k a R c) (m : Sizes k a R c L) : SplitAt Z k R L ∅ ∅ :=
  h.gluing m (empty_subset _) (empty_subset _) (fun _ i => (notMem_empty _ i).elim)
    (Or.inr ⟨rfl,rfl⟩)


end Gibbs.Gluing
