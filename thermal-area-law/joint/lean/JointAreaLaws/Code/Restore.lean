import JointAreaLaws.Code.Scanner

/-! Copying and interchanging variable-length fields. The two auxiliary stacks may already contain saved fields belonging to enclosing loops. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Script
variable {u v w : Word} {P Q : Script} {m n : ℕ}

def mark (l r : Bool) := single fun _ => bank .keep (write l false) (write r false) .keep

def onB (x : Top) := (x 1).getD false
def onC (x : Top) := (x 2).getD false
def popB := single fun _ => bank .keep .pop .keep .keep
def popC := single fun _ => bank .keep .keep .pop .keep
def backB := single fun x => bank (.push (onB x)) .pop .keep .keep
def backC := single fun x => bank (.push (onC x)) .keep .pop .keep
def loadB := loop onB (popB ;;ₛ backB) ;;ₛ popB
def loadC := loop onC (popC ;;ₛ backC) ;;ₛ popC
def slot (w v : Word) := saved true w (false::v)

theorem loadB_steps (x a b c d : Word) :
    Steps loadB (state a (slot x b) c d) (state (x++a) b c d) (3*x.length+2) := by
  have hh (w a : Word) :
      Steps (loop onB (popB ;;ₛ backB)) (state a (tag w ++ false::b) c d)
        (state (w.reverse++a) (false::b) c d) (3*w.length+1) := by
    induction w generalizing a with
    | nil => exact (stop _ (test := onB) rfl).bounded
    | cons i w ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      have h₁ : Steps popB (state a (true::i::(tag w++false::b)) c d)
          (state a (i::(tag w++false::b)) c d) 1 := instruction _ _ _ _ _
      have h₂ : Steps backB (state a (i::(tag w++false::b)) c d)
          (state (i::a) (tag w++false::b) c d) 1 := instruction _ _ _ _ _
      exact ((h₁.seq h₂).again (test := onB) rfl (ih (i::a))).mono (by omega)
  have h := hh x.reverse a
  rw [List.reverse_reverse,List.length_reverse] at h
  exact h.seq (instruction (fun _ => bank .keep .pop .keep .keep) _ _ _ _)

theorem loadC_steps (x a b c d : Word) :
    Steps loadC (state a b (slot x c) d) (state (x++a) b c d) (3*x.length+2) := by
  have hh (w a : Word) :
      Steps (loop onC (popC ;;ₛ backC)) (state a b (tag w ++ false::c) d)
        (state (w.reverse++a) b (false::c) d) (3*w.length+1) := by
    induction w generalizing a with
    | nil => exact (stop _ (test := onC) rfl).bounded
    | cons i w ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      have h₁ : Steps popC (state a b (true::i::(tag w++false::c)) d)
          (state a b (i::(tag w++false::c)) d) 1 := instruction _ _ _ _ _
      have h₂ : Steps backC (state a b (i::(tag w++false::c)) d)
          (state (i::a) b (tag w++false::c) d) 1 := instruction _ _ _ _ _
      exact ((h₁.seq h₂).again (test := onC) rfl (ih (i::a))).mono (by omega)
  have h := hh x.reverse a
  rw [List.reverse_reverse,List.length_reverse] at h
  exact h.seq (instruction (fun _ => bank .keep .keep .pop .keep) _ _ _ _)

def duplicate (P : Script) := mark true true ;;ₛ P ;;ₛ loadB ;;ₛ loadC
def under (P Q : Script) := mark true false ;;ₛ P ;;ₛ Q ;;ₛ loadB
def exchange (P Q : Script) := mark true true ;;ₛ P ;;ₛ Q ;;ₛ loadB ;;ₛ loadC

theorem Grab.duplicate (h : Grab P true true u n) :
    Prefix (Code.duplicate P) u (u++u) (n+6*u.length+5) := by
  intro a b c d
  have ht : Steps (mark true true) (state (u++a) b c d)
      (state (u++a) (false::b) (false::c) d) 1 := instruction _ _ _ _ _
  rw [List.append_assoc]
  exact (ht.seq ((h a _ _ d).seq ((loadB_steps u a b (slot u c) d).seq
    (loadC_steps u (u++a) b c d)))).mono (by omega)

theorem Grab.under (h : Grab P true false u n) (g : Prefix Q v w m) :
    Prefix (Code.under P Q) (u++v) (u++w) (n+m+3*u.length+3) := by
  intro a b c d
  rw [List.append_assoc,List.append_assoc]
  have ht : Steps (mark true false) (state (u++(v++a)) b c d)
      (state (u++(v++a)) (false::b) c d) 1 := instruction _ _ _ _ _
  exact (ht.seq ((h (v++a) _ c d).seq ((g a (slot u b) c d).seq
    (loadB_steps u (w++a) b c d)))).mono (by omega)

theorem Grab.exchange (h : Grab P true false u n) (g : Grab Q false true v m) :
    Prefix (Code.exchange P Q) (u++v) (v++u) (n+m+3*u.length+3*v.length+5) := by
  intro a b c d
  rw [List.append_assoc,List.append_assoc]
  have ht : Steps (mark true true) (state (u++(v++a)) b c d)
      (state (u++(v++a)) (false::b) (false::c) d) 1 := instruction _ _ _ _ _
  exact (ht.seq ((h (v++a) _ _ d).seq ((g a (slot u b) (false::c) d).seq
    ((loadB_steps u a b (slot v c) d).seq
      (loadC_steps v (u++a) b c d))))).mono (by omega)


end JointAreaLaws.Code
