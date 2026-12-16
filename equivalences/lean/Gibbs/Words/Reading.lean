import Gibbs.Words.Positions
import Gibbs.Relay.Shares

/-! # Parity followed by majority at each length scale -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit Gibbs.Tiles
open scoped Classical
namespace Gibbs.Words
local notation "𝔹" => ZMod 2
variable {p q : Dir} {a b : Bool} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {e : Edge} {i j n k : ℕ}
variable {v u : Tape} {z h : 𝔹} {s : Shares}

def read : ℕ → Dir → Tape → 𝔹
  | 0,_,v => v 0
  | n+1,p,v => vote fun i => ∑ j, read n (nextTag p) (batch n p v (i,j))

def shares (n : ℕ) (p : Dir) (v : Tape) : Shares :=
  fun i => read n (nextTag p) (batch n p v i)

/-- All subwords are well formed and all their row totals agree. -/
def Word : ℕ → Dir → Tape → 𝔹 → Prop
  | 0,_,v,z => v 0 = z
  | n+1,p,v,z => Encodes (shares n p v) z ∧
      ∀ i, Word n (nextTag p) (batch n p v i) (shares n p v i)

lemma Word.value (a : Word n p v z) : read n p v = z := by
  cases n with
  | zero => exact a
  | succ n =>
    rw [Word] at a
    exact a.1.vote

lemma Word.unique (a : Word n p v z) (b : Word n p v h) : z = h :=
  a.value.symm.trans b.value

lemma from_shares (m : Encodes s z) (a : ∀ i, Word n (nextTag p) (batch n p v i) (s i)) :
    Word (n+1) p v z := by
  have e : shares n p v = s := funext fun i => (a i).value
  rw [Word,e]
  exact ⟨m,a⟩

lemma Word.shift (a : Word n p v z) (u : Tape) : read n p (u+v) = read n p u + z := by
  induction n generalizing p v z u with
  | zero => exact congrArg (u 0 + ·) a
  | succ n ih =>
    rw [Word] at a
    have l (i : Row) : ∑ j, read n (nextTag p) (batch n p (u+v) (i,j)) =
        (∑ j, read n (nextTag p) (batch n p u (i,j))) + z := by
      rw [← a.1 i,← sum_add_distrib]
      exact sum_congr rfl fun j _ => ih (a.2 (i,j)) (batch n p u (i,j))
    rw [read,read]
    simp only [l,vote_add]

@[simp] lemma Word.zero (n : ℕ) (p : Dir) : Word n p 0 0 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact from_shares encodes_zero fun i => ih _

@[simp] lemma read_zero (n : ℕ) (p : Dir) : read n p 0 = 0 := (Word.zero _ _).value


end Gibbs.Words
