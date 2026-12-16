import Gibbs.Gluing.Setup

/-! # Attach clusters near a test to its fixed support -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Polymer Gibbs.Bicolor
open scoped Classical symmDiff
namespace Gibbs.Gluing
variable {d k a c R L r j : ℕ} {Λ A B C D X Y F G : Region d}
  {P Q U V : Finset (Region d)} {x y : Site d} {Z : Code Λ} {s t u : Bits Λ}
local infixl:64 " ⊻ " => combine

def anchor (Λ : Region d) (P : Finset (Region d)) (X : Region d) (a k : ℕ) :=
  X ∪ (P.filter fun C => ¬Apart a C X).biUnion fun C => hood Λ C k

lemma fixed : X ⊆ anchor Λ P X a k := subset_union_left

lemma anchor_sub (h : X ⊆ Λ) : anchor Λ P X a k ⊆ Λ :=
  union_subset h (biUnion_subset.mpr fun _ _ => hood_sub)

lemma anchored (h : x ∈ anchor Λ P X a k) :
    x ∈ X ∨ ∃ C ∈ P, ¬Apart a C X ∧ x ∈ hood Λ C k := by
  refine (mem_union.mp h).imp_right fun i => ?_
  obtain ⟨C,j,v⟩ := mem_biUnion.mp i
  exact ⟨C,(mem_filter.mp j).1,(mem_filter.mp j).2,v⟩

lemma anchored_empty (Λ : Region d) (P : Finset (Region d)) (a k : ℕ) :
    anchor Λ P ∅ a k = ∅ := by simp [anchor,Apart]

lemma buffer (m : Sizes k a R c L) (p : Packed (grid id R) P) (i : C ∈ P) :
    hood Λ C k ⊆ anchor Λ P X a k ∨ Apart a C (anchor Λ P X a k) := by
  by_cases h : Apart a C X
  · right
    intro x u y j n
    rcases anchored j with v|⟨D,l,b,g⟩
    · exact h _ u _ v n
    obtain ⟨_,w,s,o⟩ := mem_hood.mp g
    exact p _ i _ l (fun e => b (e ▸ h)) _ u _ s
      ((n.trans o.symm).mono (by have := m.reach; have := m.margin; omega))
  · left
    exact fun _ j => mem_union_right _ (mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨i,h⟩,j⟩)

lemma contact (h : ¬Apart a C X) : ∃ x ∈ C, ∃ y ∈ X, Near a x y := by
  unfold Apart at h
  push Not at h
  exact h

lemma avoid_cluster (b : Avoids id R L A Y) (i : C ∈ parts (grid id R) A) :
    Apart (L*C.card) C Y :=
  fun x u y v h => b ⟨C,i,y,v,x,u,h.symm⟩


end Gibbs.Gluing
