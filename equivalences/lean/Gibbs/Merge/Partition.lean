import Gibbs.Merge.Maximal

/-! # Every separated list can be recovered from its union -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Merge
variable {α : Type} [DecidableEq α] {d b k n m : ℕ} {loc : α → Site d}
  {x y : α} {S T A B C : Finset α} {P Q : Finset (Finset α)} {X Y : Region d}

lemma belongs (i : P ⊆ animals loc b k S) : flat P ⊆ S := by
  intro x j
  obtain ⟨A,u,v⟩ := mem_flat.mp j
  exact (belonging.mp (i u)).1 v

lemma available (i : T ⊆ S) : blocks loc b k T ⊆ animals loc b k S :=
  fun _ u => belonging.mpr ⟨(member u).1.trans i,(member u).2⟩

@[simp] lemma flatten (loc : α → Site d) (b k : ℕ) (S : Finset α) :
    flat (blocks loc b k S) = S :=
  Subset.antisymm (belongs (available (Subset.refl _))) fun _ i =>
    mem_flat.mpr (covering i loc b k)

lemma Stable.contains (u : Stable loc b k P) (h : Animal loc b k A) (i : A ⊆ flat P) :
    ∃ B ∈ P, A ⊆ B := by
  induction h with
  | seed x =>
    obtain ⟨B,j,p⟩ := mem_flat.mp (i (mem_singleton_self _))
    exact ⟨B,j,singleton_subset_iff.mpr p⟩
  | pair _ _ _ _ a f g =>
    obtain ⟨B,j,r⟩ := f (subset_union_left.trans i)
    obtain ⟨C,l,t⟩ := g (subset_union_right.trans i)
    have w : B = C := Classical.byContradiction fun q => u _ j _ l q (a.enlarge r t)
    subst C
    exact ⟨B,j,union_subset r t⟩

lemma Stable.restore (u : Stable loc b k P) (h : P ⊆ animals loc b k S) :
    blocks loc b k (flat P) = P := by
  have incl (A) (i : A ∈ P) : A ⊆ flat P := fun _ j => mem_flat.mpr ⟨A,i,j⟩
  ext A
  constructor
  · intro i
    obtain ⟨j,p⟩ := member i
    obtain ⟨B,v,w⟩ := u.contains p j
    have l := belonging.mpr ⟨incl B v,(belonging.mp (h v)).2⟩
    rwa [Subset.antisymm w ((mem_filter.mp i).2 _ l w)]
  intro i
  have t := (belonging.mp (h i)).2
  refine mem_filter.mpr ⟨belonging.mpr ⟨incl _ i,t⟩,?_⟩
  intro B j v
  obtain ⟨s,r⟩ := belonging.mp j
  obtain ⟨C,l,w⟩ := u.contains r s
  have e : A = C := by
    obtain ⟨x,m⟩ := t.some
    exact Classical.byContradiction fun e => u _ i _ l e ⟨x,m,x,w (v m),near_self _ _⟩
  exact e.symm ▸ w


end Gibbs.Merge
