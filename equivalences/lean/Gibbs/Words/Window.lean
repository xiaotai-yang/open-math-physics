import Gibbs.Words.Reading

/-! # A word uses only its actual edge segment -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit Gibbs.Tiles
open scoped Classical
namespace Gibbs.Words
local notation "𝔹" => ZMod 2
variable {p q : Dir} {a b : Bool} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {e : Edge} {i j n k : ℕ}
variable {v u : Tape} {z h : 𝔹} {s : Shares}

def On (L : ℤ) (v u : Tape) := ∀ y, 0 ≤ y → y < L → v y = u y
lemma On.refl (L : ℤ) (v : Tape) : On L v v := fun _ _ _ => rfl
lemma On.symm (g : On L v u) : On L u v := fun _ h i => (g _ h i).symm
lemma On.trans {a : Tape} (g : On L v u) (r : On L u a) : On L v a :=
  fun _ h i => (g _ h i).trans (r _ h i)

lemma On.batch (g : On (length (n+1)) v u) (p : Dir) (i : Index) :
    On (length n) (Words.batch n p v i) (Words.batch n p u i) := by
  intro y l r
  have h := around l r i p
  exact g _ h.1 h.2

lemma Word.change (a : Word n p v z) (e : On (length n) v u) : Word n p u z := by
  induction n generalizing p v u z with
  | zero =>
    rw [Word,← e 0 le_rfl (len_pos _)]
    exact a
  | succ n ih =>
    rw [Word] at a
    exact from_shares a.1 fun i => ih (a.2 _) (e.batch p i)

lemma On.read (h : On (length n) v u) (p : Dir) :
    Words.read n p v = Words.read n p u := by
  induction n generalizing p v u with
  | zero => exact h _ le_rfl (len_pos _)
  | succ n ih =>
    rw [Words.read,Words.read]
    exact congrArg vote (funext fun i => sum_congr rfl fun j _ =>
      ih (h.batch p (i,j)) _)

def assemble (n : ℕ) (p : Dir) (f : Index → Tape) : Tape := fun y =>
  if h : ∃ i, digit p i = y / length n then f h.choose (y % length n) else 0

lemma project (n : ℕ) (p : Dir) (f : Index → Tape) (i : Index) :
    On (length n) (batch n p (assemble n p f) i) (f i) := by
  intro x l r
  rw [batch,piece,assemble]
  let e : ∃ j, digit p j = (length n * digit p i + x) / length n :=
    ⟨i,(divide _ _ l r).symm⟩
  rw [dif_pos e,reduce _ _ l r,digit_inj _ (e.choose_spec.trans (divide _ _ l r))]

lemma from_tapes {f : Index → Tape} (a : Encodes s z)
    (v : ∀ i, Word n (nextTag p) (f i) (s i)) : Word (n+1) p (assemble n p f) z :=
  from_shares a fun i => (v i).change (project _ _ _ _).symm


end Gibbs.Words
