import JointAreaLaws.Code.Compile

/-! Bounded execution on arbitrary stack tails. Every subroutine preserves the caller's unused bits on all four stacks. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Script
variable {P Q : Script} {x y z : Store} {a b c d w u v : Word} {n m : ℕ}

def Steps (P : Script) (x y : Store) (n : ℕ) := ∃ t,t ≤ n ∧ P.Runs x t y

theorem Script.Runs.bounded (h : P.Runs x n y) : Steps P x y n := ⟨n,le_rfl,h⟩

theorem Steps.mono (h : Steps P x y m) (hm : m ≤ n) : Steps P x y n :=
  let ⟨t,ht,he⟩ := h;⟨t,ht.trans hm,he⟩

theorem Steps.seq (h : Steps P x y m) (g : Steps Q y z n) : Steps (P ;;ₛ Q) x z (m+n) := by
  obtain ⟨i,hi,he⟩ := h;obtain ⟨j,hj,hg⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,he.seq hg⟩

theorem Steps.again (h : Steps P x y m) {test : Top → Bool} (ht : test (top x) = true)
    (g : Steps (loop test P) y z n) : Steps (loop test P) x z (m+n+1) := by
  obtain ⟨i,hi,he⟩ := h;obtain ⟨j,hj,hg⟩ := g
  exact ⟨i+j+1,by omega,he.again ht hg⟩

theorem Steps.yes (h : Steps P x y m) (Q : Script) {test : Top → Bool} (ht : test (top x) = true) :
    Steps (branch test P Q) x y (m+1) := by
  obtain ⟨i,hi,he⟩ := h;exact ⟨_,Nat.succ_le_succ hi,he.yes _ ht⟩
theorem Steps.no (h : Steps Q x y m) (P : Script) {test : Top → Bool} (ht : test (top x) = false) :
    Steps (branch test P Q) x y (m+1) := by
  obtain ⟨i,hi,he⟩ := h;exact ⟨_,Nat.succ_le_succ hi,he.no _ ht⟩

theorem instruction (f : Top → Acts) (a b c d : Word) :
    let g := f (top (state a b c d))
    Steps (single f) (state a b c d)
      (state ((g 0).apply a) ((g 1).apply b) ((g 2).apply c) ((g 3).apply d)) 1 :=
  (at_state f a b c d).bounded

def nil : Script := single (fun _ => idle)
def push (b : Bool) : Script := single (fun _ => bank (.push b) .keep .keep .keep)
def pop : Script := single (fun _ => bank .pop .keep .keep .keep)
def peek (u : Top) : Bool := (u 0).getD false

def Prefix (P : Script) (x y : Word) (n : ℕ) :=
  ∀ a b c d, Steps P (state (x++a) b c d) (state (y++a) b c d) n

theorem Prefix.seq (h : Prefix P u v m) (g : Prefix Q v w n) :
    Prefix (P ;;ₛ Q) u w (m+n) := fun _ _ _ _ => (h _ _ _ _).seq (g _ _ _ _)

theorem Prefix.mono (h : Prefix P u v m) (hn : m ≤ n) : Prefix P u v n :=
  fun _ _ _ _ => (h _ _ _ _).mono hn

theorem Prefix.suffix (h : Prefix P u v m) (w : Word) : Prefix P (u++w) (v++w) m := by
  intro a b c d
  rw [List.append_assoc,List.append_assoc]
  exact h _ _ _ _

theorem Prefix.identity (w : Word) : Prefix nil w w 1 :=
  fun _ _ _ _ => instruction _ _ _ _ _

theorem Prefix.drop (b : Bool) : Prefix pop [b] [] 1 :=
  fun _ _ _ _ => instruction _ _ _ _ _

theorem Prefix.prepend (b : Bool) : Prefix (push b) [] [b] 1 :=
  fun _ _ _ _ => instruction _ _ _ _ _

theorem Prefix.whenTrue (h : Prefix P u v m) (Q : Script) :
    Prefix (branch peek (pop ;;ₛ P) (pop ;;ₛ Q)) (true::u) v (1+m+1) := by
  intro a b c d
  exact ((instruction (fun _ => bank .pop .keep .keep .keep) (true::(u++a)) b c d).seq
    (h a b c d)).yes _ rfl

theorem Prefix.whenFalse (h : Prefix Q u v m) (P : Script) :
    Prefix (branch peek (pop ;;ₛ P) (pop ;;ₛ Q)) (false::u) v (1+m+1) := by
  intro a b c d
  exact ((instruction (fun _ => bank .pop .keep .keep .keep) (false::(u++a)) b c d).seq
    (h a b c d)).no _ rfl

def print : Word → Script
  | [] => nil
  | b::w => print w ;;ₛ push b

theorem print_correct (w : Word) : Prefix (print w) [] w (w.length+1) := by
  induction w with
  | nil => exact Prefix.identity _
  | cons b w ih =>
    have h := (Prefix.prepend b).suffix w
    rw [List.nil_append,List.singleton_append] at h
    exact ih.seq h

theorem Prefix.machine (h : Prefix P u v m) :
    ∃ t, P.output.Runs u v t ∧ t ≤ m + (4*v.length+2) := by
  have he := h [] [] [] []
  rw [List.append_nil,List.append_nil] at he
  obtain ⟨n,hn,hr⟩ := he
  exact ⟨_,hr.output,Nat.add_le_add_right hn _⟩


end JointAreaLaws.Code
