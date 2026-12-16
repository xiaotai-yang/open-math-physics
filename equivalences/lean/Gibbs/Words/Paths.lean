import Gibbs.Words.Window

/-! # Exponentially many disjoint words representing one -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit Gibbs.Tiles
open scoped Classical
namespace Gibbs.Words
local notation "𝔹" => ZMod 2
variable {p q : Dir} {a b : Bool} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {e : Edge} {i j n k : ℕ}
variable {v u : Tape} {z h : 𝔹} {s : Shares}

abbrev Path (n : ℕ) := Fin n → Bool
def branch (b : Bool) : Share := if b then 1 else 0
lemma branch_inj : Function.Injective branch := by
  intro a b
  cases a <;> cases b <;> decide

def rest (l : Path (n+1)) : Path n := fun i => l i.succ

def path : (n : ℕ) → Dir → Path n → Tape
  | 0,_,_ => fun _ => 1
  | n+1,p,l => assemble n p fun i =>
      if i.2 = branch (l 0) then path n (nextTag p) (rest l) else 0

theorem path_word (n : ℕ) (p : Dir) (l : Path n) : Word n p (path n p l) 1 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [path]
    apply from_tapes (sparse_word (branch (l 0)) 1)
    intro i
    rw [sparse]
    split
    · exact ih _ _
    · exact Word.zero _ _

lemma assembled {f : Index → Tape} (h : assemble n p f x ≠ 0) :
    ∃ i, digit p i = x / length n ∧ f i (x % length n) ≠ 0 := by
  unfold assemble at h
  split at h
  · rename_i e
    exact ⟨_,e.choose_spec,h⟩
  exact (h rfl).elim

theorem distinct {l m : Path n} (a : path n p l x ≠ 0) (b : path n p m x ≠ 0) : l = m := by
  induction n generalizing p x with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [path] at a b
    obtain ⟨i,u,h⟩ := assembled a
    obtain ⟨j,v,k⟩ := assembled b
    obtain rfl := digit_inj p (u.trans v.symm)
    split at h
    · rename_i s
      split at k
      · rename_i t
        have f := branch_inj (s.symm.trans t)
        have g := ih h k
        funext z
        exact Fin.cases f (fun i => congrFun g i) z
      · exact (k rfl).elim
    · exact (h rfl).elim


end Gibbs.Words
