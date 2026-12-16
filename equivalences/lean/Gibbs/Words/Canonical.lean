import Gibbs.Words.Paths

/-! # Canonical choices and the agreement of small observations -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit Gibbs.Tiles
open scoped Classical
namespace Gibbs.Words
local notation "𝔹" => ZMod 2
variable {p q : Dir} {a b : Bool} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {e : Edge} {i j n k : ℕ}
variable {v u : Tape} {z h : 𝔹} {s : Shares}

def regular (n : ℕ) (p : Dir) (z : 𝔹) : Tape :=
  if z = 0 then 0 else path n p (fun _ => false)

lemma binary (z : 𝔹) : z = 0 ∨ z = 1 := by decide +revert

lemma regular_word (n : ℕ) (p : Dir) (z : 𝔹) :
    Word n p (regular n p z) z := by
  rcases binary z with rfl|rfl
  · simp [regular]
  · simp [regular,path_word]

@[simp] lemma regular_zero (n : ℕ) (p : Dir) : regular n p 0 = 0 := if_pos rfl

lemma path_count (n : ℕ) : Fintype.card (Path n) = 2^n := by
  unfold Path
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

theorem private_word {X : Finset ℤ} (h : X.card < 2^n) (p : Dir) :
    ∃ v : Tape, Word n p v 1 ∧ ∀ x ∈ X, v x = 0 := by
  by_contra! e
  have f (l : Path n) := e (path n p l) (path_word _ _ l)
  choose a b c using f
  have t := card_le_card_of_injOn (s := univ) (t := X) a
    (fun l _ => b l) (fun l _ k _ g => distinct (c l)
      (show path n p k (a l) ≠ 0 by rw [g];exact c _))
  rw [card_univ,path_count] at t
  omega


end Gibbs.Words
