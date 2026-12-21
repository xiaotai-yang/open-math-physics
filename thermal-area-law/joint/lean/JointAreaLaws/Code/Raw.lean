import JointAreaLaws.Code.Tabulate

/-! Converting a self-delimiting value to a list of individual bits. The machine never needs to know the format of the remaining tape. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Script
variable {I A : Type} [Format A] {C : Context I} {x : I → A}
    {P : Script} {w : Word} {m : ℕ}

def unpackB := loop onB (popB ;;ₛ backB ;;ₛ push true) ;;ₛ popB

theorem unpack_steps (x a b c d : Word) :
    Steps unpackB (state a (slot x b) c d) (state (tag x++a) b c d) (4*x.length+2) := by
  have hh' (w a : Word) :
      Steps (loop onB (popB ;;ₛ backB ;;ₛ push true)) (state a (tag w ++ false::b) c d)
        (state (tag w.reverse++a) (false::b) c d) (4*w.length+1) := by
    induction w generalizing a with
    | nil => exact (stop _ (test := onB) rfl).bounded
    | cons i w ih =>
      rw [List.reverse_cons,List.length_cons]
      have eq : tag (w.reverse++[i]) = tag w.reverse ++ [true,i] := by simp [tag]
      rw [eq,List.append_assoc]
      have h₁ : Steps popB (state a (true::i::(tag w++false::b)) c d)
          (state a (i::(tag w++false::b)) c d) 1 := instruction _ _ _ _ _
      have h₂ : Steps backB (state a (i::(tag w++false::b)) c d)
          (state (i::a) (tag w++false::b) c d) 1 := instruction _ _ _ _ _
      have ht := h₁.seq (h₂.seq (Prefix.prepend true (i::a) _ _ _))
      exact (ht.again (test := onB) rfl (ih (true::i::a))).mono (by omega)
  have h := hh' x.reverse a
  rw [List.reverse_reverse,List.length_reverse] at h
  exact h.seq (instruction (fun _ => bank .keep .pop .keep .keep) _ _ _ _)

def unpack (P : Script) := mark true false ;;ₛ P ;;ₛ push false ;;ₛ unpackB

theorem Grab.raw (h : Grab P true false w m) :
    Prefix (unpack P) w (bits w) (m+4*w.length+4) := by
  intro a b c d
  rw [bool_bits,List.append_assoc]
  have ht : Steps (mark true false) (state (w++a) b c d)
      (state (w++a) (false::b) c d) 1 := instruction _ _ _ _ _
  exact (ht.seq ((h a _ c d).seq ((Prefix.prepend false a (slot w b) c d).seq
    (unpack_steps w (false::a) b c d)))).mono (by omega)

theorem Calc.raw (h : Calc C x) : Calc C fun i => bits (x i) := by
  obtain ⟨P,k,hp⟩ := scanner x true false
  exact h.apply ⟨_,_,(((Small.add_right h.size 1).scale k).add (Small.scale h.size 4)).add_right 4,
    fun i => (hp i).raw⟩

def send := loop peek (pop ;;ₛ take true false) ;;ₛ pop

theorem send_steps (x a b c d : Word) :
    Steps send (state (bits x ++ a) b c d) (state a (saved true x b) c d) (4*x.length+2) := by
  have hh (w b : Word) :
      Steps (loop peek (pop ;;ₛ take true false)) (state (bits w ++ a) b c d)
        (state (false::a) (saved true w b) c d) (4*w.length+1) := by
    induction w generalizing b with
    | nil =>
      rw [empty_save]
      exact (stop _ (test := peek) rfl).bounded
    | cons i w ih =>
      rw [List.length_cons,show i::w = [i]++w from rfl,saved_append]
      have he := (Prefix.drop true (i::(bits w ++ a)) b c d).seq
        (grab_bit true false i (bits w++a) _ _ _)
      exact (he.again (test := peek) rfl (ih _)).mono (by omega)
  exact (hh x b).seq (Prefix.drop false a _ _ _)


end JointAreaLaws.Code
