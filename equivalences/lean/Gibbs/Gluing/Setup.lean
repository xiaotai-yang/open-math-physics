import Gibbs.Gluing.Repair

/-! # Data preserved by deleting the smallest cluster -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Polymer Gibbs.Bicolor
open scoped Classical symmDiff
namespace Gibbs.Gluing
variable {d k a c R L r j : ℕ} {Λ A B C D X Y F G : Region d}
  {P Q U V : Finset (Region d)} {x y : Site d} {Z : Code Λ} {s t u : Bits Λ}
local infixl:64 " ⊻ " => combine

structure Side (Λ : Region d) (k a R c : ℕ) (P : Finset (Region d)) (X Y : Region d) : Prop where
  inside : X ⊆ Λ
  sub : P ⊆ chunks (grid id R) Λ
  pack : Packed (grid id R) P
  buffer : ∀ C ∈ P, hood Λ C k ⊆ X ∨ Apart a C X
  escape : ∀ C ∈ P, Apart (2*c*C.card) C Y

structure Cut (Z : Code Λ) (k a R c L : ℕ) (P Q : Finset (Region d)) (X Y : Region d) : Prop where
  sizes : Sizes k a R c L
  left : Side Λ k a R c P X Y
  right : Side Λ k a R c Q Y X
  apart : Remote (link id L) P Q
  base : CanSplit Z ∅ ∅ X Y

lemma Side.shrink (p : Side Λ k a R c P X Y) (h : U ⊆ P) :
    Side Λ k a R c U X Y :=
  ⟨p.inside,h.trans p.sub,p.pack.shrink h,fun _ i => p.buffer _ (h i),
    fun _ i => p.escape _ (h i)⟩

lemma Cut.shrink (p : Cut Z k a R c L P Q X Y) (i : U ⊆ P) (j : V ⊆ Q) :
    Cut Z k a R c L U V X Y :=
  ⟨p.sizes,p.left.shrink i,p.right.shrink j,fun _ u _ v => p.apart _ (i u) _ (j v),p.base⟩

lemma Cut.flip (p : Cut Z k a R c L P Q X Y) : Cut Z k a R c L Q P Y X :=
  ⟨p.sizes,p.right,p.left,p.apart.symm,p.base.flip (disjoint_empty_left _)⟩

lemma Cut.across (p : Cut Z k a R c L P Q X Y) : Disjoint (flat P) (flat Q) := by
  have h : R ≤ L := by have := p.sizes.room; have := p.sizes.far; omega
  exact (flat_remote (fun _ i _ j => Polymer.remote h (p.apart _ i _ j))).disjoint

lemma Side.space (p : Side Λ k a R c P X Y) (i : C ∈ P) :
    Apart R C (flat (P.erase C)) := by
  intro x u y j
  obtain ⟨B,l,v⟩ := mem_flat.mp j
  exact p.pack _ i _ (mem_erase.mp l).2 (mem_erase.mp l).1.symm _ u _ v

lemma Cut.distant (p : Cut Z k a R c L P Q X Y) (i : C ∈ P)
    (h : ∀ D ∈ Q, C.card ≤ D.card) : Apart (2*c*C.card) C (flat Q) := by
  intro x u y j n
  obtain ⟨B,l,v⟩ := mem_flat.mp j
  refine p.apart _ i _ l (Or.inr ⟨x,u,y,v,?_⟩)
  rw [min_eq_left (h _ l)]
  exact n.mono (Nat.mul_le_mul_right _ (by have := p.sizes.far; omega))


end Gibbs.Gluing
