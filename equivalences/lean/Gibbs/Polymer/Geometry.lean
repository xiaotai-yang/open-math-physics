import Gibbs.Dilute.Packing
import Gibbs.Geometry.Decay

/-! # Polymer footprints and the distance rule -/
noncomputable section
open Finset Real Gibbs.Dilute
open scoped Classical
namespace Gibbs.Polymer
variable {α : Type} [DecidableEq α] {d R L : ℕ} {loc : α → Site d} {x y : α}
  {S T A B C : Finset α} {P Q U : Finset (Finset α)} {X Y : Region d}

def grid (loc : α → Site d) (R : ℕ) : Graph α :=
  ⟨fun x y => Near R (loc x) (loc y),fun _ => near_self _ _,fun h => Near.symm h⟩

def close (loc : α → Site d) (L : ℕ) (A B : Finset α) :=
  ∃ x ∈ A, ∃ y ∈ B, Near (L * min A.card B.card) (loc x) (loc y)

def link (loc : α → Site d) (L : ℕ) : Graph (Finset α) where
  edge A B := A = B ∨ close loc L A B
  self A := Or.inl rfl
  flip := by
    rintro A B (h|⟨x,u,y,v,l⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨y,v,x,u,by rw [min_comm];exact l.symm⟩

def hits (loc : α → Site d) (L : ℕ) (X : Region d) (A : Finset α) :=
  ∃ v ∈ X, ∃ x ∈ A, Near (L * A.card) v (loc x)

omit [DecidableEq α] in
lemma edge_iff (n : A.Nonempty) : (link loc L).edge A B ↔ close loc L A B := by
  refine ⟨?_,Or.inr⟩
  rintro (rfl|h)
  · obtain ⟨x,i⟩ := n
    exact ⟨x,i,x,i,near_self _ _⟩
  · exact h

omit [DecidableEq α] in
lemma edge_hits (n : A.Nonempty) (h : (link loc L).edge A B) :
    hits loc L (A.image loc) B := by
  obtain ⟨x,u,y,v,e⟩ := (edge_iff n).mp h
  exact ⟨loc x,mem_image_of_mem _ u,y,v,e.mono (Nat.mul_le_mul_left _ (min_le_right _ _))⟩

omit [DecidableEq α] in
lemma remote (n : R ≤ L) (k : ¬ (link loc L).edge A B) : Remote (grid loc R) A B := by
  intro x i y j e
  have h := lt_min (card_pos.mpr ⟨x,i⟩) (card_pos.mpr ⟨y,j⟩)
  exact k (Or.inr ⟨x,i,y,j,(show Near R (loc x) (loc y) from e).mono
    (n.trans (Nat.le_mul_of_pos_right _ h))⟩)

lemma width (h : Linked (grid loc R) C) (i : x ∈ C) (j : y ∈ C) :
    Near (R * C.card) (loc x) (loc y) := by
  induction C using strongInductionOn generalizing x with
  | _ C ih =>
    by_cases e : y = x
    · rw [e]; exact near_self _ _
    obtain ⟨A,v,a,w,z,l,b⟩ := h.next i j e
    have u := ih A (ssubset_iff_exists_subset_erase.mpr ⟨x,i,v⟩) a l w
    apply ((show Near R (loc x) (loc z) from b).trans u).mono
    have k : A.card + 1 ≤ C.card := card_lt_card (ssubset_iff_exists_subset_erase.mpr ⟨x,i,v⟩)
    rw [add_comm,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ k

lemma small (h : Linked (grid loc R) C) : Small (C.image loc) (R*C.card) := by
  intro a i b j
  obtain ⟨x,u,rfl⟩ := mem_image.mp i
  obtain ⟨y,v,rfl⟩ := mem_image.mp j
  exact width h u v


end Gibbs.Polymer
