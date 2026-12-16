import Gibbs.Polymer.Reindex

/-! # Sets formed by joining pieces across a polynomial gap -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Merge
variable {α : Type} [DecidableEq α] {d b k n m : ℕ} {loc : α → Site d}
  {x y : α} {S T A B C : Finset α} {P Q : Finset (Finset α)} {X Y : Region d}

def reach (b k n : ℕ) := b * n^k

lemma mono (b k : ℕ) (h : n ≤ m) : reach b k n ≤ reach b k m :=
  Nat.mul_le_mul_left b (Nat.pow_le_pow_left h k)

def adjacent (loc : α → Site d) (b k : ℕ) (A B : Finset α) :=
  ∃ x ∈ A, ∃ y ∈ B, Near (reach b k (min A.card B.card)) (loc x) (loc y)

omit [DecidableEq α] in
lemma adjacent.symm (h : adjacent loc b k A B) : adjacent loc b k B A := by
  obtain ⟨x,i,y,j,v⟩ := h
  exact ⟨y,j,x,i,by rw [min_comm];exact v.symm⟩

omit [DecidableEq α] in
lemma adjacent.enlarge (h : adjacent loc b k A B) (a : A ⊆ S) (e : B ⊆ T) :
    adjacent loc b k S T := by
  obtain ⟨x,i,y,j,v⟩ := h
  exact ⟨x,a i,y,e j,v.mono (mono _ _ (min_le_min (card_le_card a) (card_le_card e)))⟩

omit [DecidableEq α] in
lemma separate (h : ¬adjacent loc b k A B) : Disjoint A B :=
  disjoint_left.mpr fun x i j => h ⟨x,i,x,j,near_self _ _⟩

inductive Animal (loc : α → Site d) (b k : ℕ) : Finset α → Prop
  | seed (x) : Animal loc b k {x}
  | pair {A B} : Animal loc b k A → Animal loc b k B →
    Disjoint A B → A.card ≤ B.card → adjacent loc b k A B → Animal loc b k (A ∪ B)

lemma Animal.join (u : Animal loc b k A) (v : Animal loc b k B)
    (p : Disjoint A B) (q : adjacent loc b k A B) : Animal loc b k (A ∪ B) := by
  rcases le_total A.card B.card with h|h
  · exact .pair u v p h q
  · rw [union_comm]
    exact .pair v u p.symm h q.symm

lemma Animal.some (u : Animal loc b k A) : A.Nonempty := by
  cases u with
  | seed x => exact singleton_nonempty _
  | pair _ _ _ _ h =>
    obtain ⟨x,i,_⟩ := h
    exact ⟨x,mem_union_left _ i⟩

def animals (loc : α → Site d) (b k : ℕ) (S : Finset α) :=
  S.powerset.filter (Animal loc b k)

lemma belonging : A ∈ animals loc b k S ↔ A ⊆ S ∧ Animal loc b k A := by
  simp [animals]


end Gibbs.Merge
