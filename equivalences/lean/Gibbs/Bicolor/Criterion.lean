import Gibbs.Bicolor.Separation
import Gibbs.Parity.Columns

/-! # A local splitting condition for a binary linear model -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}
variable {U V P Q : Flags d} {x y : Site d}

def window (Λ U X : Region d) (k : ℕ) := hood Λ U k ∪ X

def SplitAt (Z : Code Λ) (k R L : ℕ) (X Y : Region d) : Prop :=
  ∀ A ⊆ Λ, ∀ B ⊆ Λ, Separated id R L A B →
    Avoids id R L B X → Avoids id R L A Y →
      ∀ F ⊆ A, ∀ G ⊆ B, CanSplit Z F G (window Λ A X k) (window Λ B Y k)

def Strong (Z : Code Λ) (k R L : ℕ) : Prop :=
  ∀ X ⊆ Λ, ∀ Y ⊆ Λ, Apart R X Y → SplitAt Z k R L X Y

lemma window_sub (h : X ⊆ Λ) : window Λ A X k ⊆ Λ := union_subset hood_sub h

lemma window_mask (U : Flags d) (Λ X : Region d) (k : ℕ) :
    hood Λ (mask U) k ⊆ window Λ (cell U) X k := by
  intro x i
  obtain ⟨l,y,m,h⟩ := mem_hood.mp i
  exact mem_union_left _ (mem_hood.mpr ⟨l,y,pick_cell _ _ m,h⟩)

lemma separate_windows (l : k+k ≤ R) (h : Apart R X Y)
    (g : Apart R A B) (q : Apart R X B) (p : Apart R Y A) :
    Disjoint (window Λ A X k) (window Λ B Y k) := by
  refine disjoint_left.mpr fun t i j => ?_
  rcases mem_union.mp i with a|a <;> rcases mem_union.mp j with b|b
  · obtain ⟨_,x,v,e⟩ := mem_hood.mp a
    obtain ⟨_,y,w,f⟩ := mem_hood.mp b
    exact g _ v _ w ((e.trans f.symm).mono l)
  · obtain ⟨_,x,v,e⟩ := mem_hood.mp a
    exact p _ b _ v (e.symm.mono (by omega))
  · obtain ⟨_,y,v,e⟩ := mem_hood.mp b
    exact q _ a _ v (e.symm.mono (by omega))
  · exact h _ a _ b (near_self _ _)

variable {Z : Code Λ}
def flagset (Z : Code Λ) := join Z.cells Λ

lemma within (i : U ⊆ flagset Z) : cell U ⊆ Λ := cell_sub i Z.inside

lemma SplitAt.product (s : SplitAt Z k R L X Y) (l : k+k ≤ R) (r : R ≤ L)
    (i : U ⊆ flagset Z) (j : V ⊆ flagset Z) (m : Separated loc R L U V)
    (a : X ⊆ Λ) (b : Y ⊆ Λ) (h : Apart R X Y) (q : Avoids loc R L V X)
    (p : Avoids loc R L U Y) {P Q : Op (Bits Λ)}
    (e : Supported (window Λ (cell U) X k) P) (f : Supported (window Λ (cell V) Y k) Q) :
    view Z (defects (U ∪ V)) (P*Q) = view Z (defects U) P * view Z (defects V) Q := by
  have v := s _ (within i) _ (within j) (separate m) (avoids q) (avoids p)
    _ (pick_cell false U) _ (pick_cell false V)
  have d := separate_windows (Λ := Λ) l h (far m r) (miss q r) (miss p r)
  rw [defects,pick_join]
  exact v.mul ((disjoint m r).mono (pick_cell _ _) (pick_cell _ _))
    (window_sub a) (window_sub b) d e f


end Gibbs.Bicolor
