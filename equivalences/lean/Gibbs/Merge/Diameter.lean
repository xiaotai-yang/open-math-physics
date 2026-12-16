import Gibbs.Merge.Animals

/-! # The diameter is bounded by a power of the number of marks -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Merge
variable {α : Type} [DecidableEq α] {d b k n m : ℕ} {loc : α → Site d}
  {x y : α} {S T A B C : Finset α} {P Q : Finset (Finset α)} {X Y : Region d}

lemma binomial (e : n ≤ m) (k : ℕ) : k*n^k + m^k ≤ (n+m)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have l := Nat.mul_le_mul_right n (Nat.pow_le_pow_left e k)
    rw [pow_succ (n+m)]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    rw [pow_succ n,pow_succ m]
    nlinarith [Nat.zero_le (k*n^k*m)]

lemma step (e : n ≤ m) (p : b+1 ≤ k) :
    n^k + reach b k n + m^k ≤ (n+m)^k := by
  apply le_trans _ (binomial e k)
  unfold reach
  have := Nat.mul_le_mul_right (n^k) p
  rw [Nat.add_mul,one_mul] at this
  omega

lemma Animal.diameter (h : Animal loc b k A) (p : b+1 ≤ k) :
    ∀ x ∈ A, ∀ y ∈ A, Near (A.card^k) (loc x) (loc y) := by
  induction h with
  | seed z =>
    intro x i y j
    rw [mem_singleton.mp i,mem_singleton.mp j]
    exact near_self _ _
  | @pair A B _ _ dis l ad a e =>
    obtain ⟨u,o,v,t,w⟩ := ad
    rw [min_eq_left l] at w
    have s := step l p
    have cross (x) (i : x ∈ A) (y) (j : y ∈ B) :=
      (((a _ i _ o).trans w).trans (e _ t _ j)).mono s
    intro x i y j
    rw [card_union_of_disjoint dis]
    rcases mem_union.mp i with i|i <;> rcases mem_union.mp j with j|j
    · exact (a _ i _ j).mono (by omega)
    · exact cross _ i _ j
    · exact (cross _ j _ i).symm
    · exact (e _ i _ j).mono (by omega)

lemma Animal.small (h : Animal loc b k A) (p : b+1 ≤ k) :
    Small (A.image loc) (A.card^k) := by
  rintro _ i _ j
  obtain ⟨x,i',rfl⟩ := mem_image.mp i
  obtain ⟨y,j',rfl⟩ := mem_image.mp j
  exact h.diameter p _ i' _ j'


end Gibbs.Merge
