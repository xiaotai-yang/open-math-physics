import JointAreaLaws.Code.Scan

/-! A linear-time reverse transfer for right-to-left scans and cached suffixes. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Script
variable {I : Type} {P : Script} {m : ℕ} {x y u : Word}
    {r n : I → ℕ} {X Y U : I → Word}

def relay :=
  popB ;;ₛ single (fun v => bank .keep .pop (.push (onB v)) .keep) ;;ₛ
    single (fun _ => bank .keep .keep (.push true) .keep)
def rewind := mark false true ;;ₛ loop onB relay ;;ₛ popB ;;ₛ loadC

theorem rewind_steps (x a b c d : Word) :
    Steps rewind (state a (slot x b) c d) (state (x.reverse++a) b c d) (7*x.length+5) := by
  have hh (w c : Word) :
      Steps (loop onB relay) (state a (tag w++false::b) c d)
        (state a (false::b) (saved true w c) d) (4*w.length+1) := by
    induction w generalizing c with
    | nil =>
      rw [empty_save];exact (stop _ (test := onB) rfl).bounded
    | cons i w ih =>
      have he : Steps popB (state a (true::i::(tag w++false::b)) c d)
          (state a (i::(tag w++false::b)) c d) 1 := instruction _ _ _ _ _
      have hf := instruction (fun v => bank .keep .pop (.push (onB v)) .keep)
        a (i::(tag w++false::b)) c d
      have hg := instruction (fun _ => bank .keep .keep (.push true) .keep)
        a (tag w++false::b) (i::c) d
      have ht : Steps relay (state a (true::i::(tag w++false::b)) c d)
          (state a (tag w++false::b) (saved true [i] c) d) (1+(1+1)) :=
        he.seq (hf.seq hg)
      rw [List.length_cons,show i::w = [i]++w from rfl,saved_append]
      exact (ht.again (test := onB) rfl (ih _)).mono (by omega)
  have hi : Steps (mark false true) (state a (slot x b) c d)
      (state a (slot x b) (false::c) d) 1 := instruction _ _ _ _ _
  have hv : Steps popB (state a (false::b) (slot x.reverse c) d)
      (state a b (slot x.reverse c) d) 1 := instruction _ _ _ _ _
  exact (hi.seq ((hh x.reverse (false::c)).seq (hv.seq (loadC_steps x.reverse a b c d)))).mono
    (by rw [List.length_reverse];omega)

def backwards (P : Script) := mark true false ;;ₛ P ;;ₛ rewind

theorem Spill.backwards (h : Spill P x y u m) :
    Prefix (Code.backwards P) x (u.reverse++y) (m+7*u.length+6) := by
  intro a b c d
  rw [List.append_assoc]
  have ht : Steps (mark true false) (state (x++a) b c d)
      (state (x++a) (false::b) c d) 1 := instruction _ _ _ _ _
  exact (ht.seq ((h a _ c d).seq (rewind_steps u (y++a) b c d))).mono (by omega)

theorem Streams.backwards (h : Streams r n X Y U) :
    Pass r n X (fun i => (U i).reverse ++ Y i) := by
  obtain ⟨P,t,ht,hp⟩ := h
  have hu := ht.mono (a := fun i => (U i).length) fun i => (hp i).length
  exact ⟨_,_,(ht.add (hu.scale 7)).add_right 6,fun i => (hp i).backwards⟩

variable {A : Type} [Format A]

def piece (x : A) : Word := true :: bits x
def pieces (L : List A) := L.flatMap piece

theorem Calc.piece {C : Context I} {x : I → A} (h : Calc C x) :
    Calc C fun i => Code.piece (x i) := (Calc.const _ true).cons h.raw

theorem pieces_bits (L : List A) : bits L = pieces L ++ [false] := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [bit_cons,ih];simp [pieces,piece]

theorem Calc.pieces {C : Context I} {L : I → List A} (h : Calc C L) :
    Calc C fun i => Code.pieces (L i) := by
  apply (h.raw.reverse.tail.reverse).congr
  intro i;rw [pieces_bits];simp

def byIndex {A B : Type} (L : List A) (f : ℕ → A → List B) (k : ℕ) :=
  if h : k < L.length then f k L[k] else []

omit [Format A] in
theorem range_flat {A B : Type} (L : List A) (f : A → List B) :
    (List.range L.length).flatMap (byIndex L fun _ => f) = L.flatMap f := by
  have he : (List.range L.length).flatMap (byIndex L fun _ => f) =
      (List.ofFn fun k : Fin L.length => f (L.get k)).flatten := by
    rw [List.flatMap_def]
    congr 1
    apply List.ext_getElem <;> simp [byIndex]
    intro i h _;rw [dif_pos h]
  rw [he]
  have hg := List.map_ofFn (f := L.get) (g := f)
  rw [List.ofFn_get] at hg
  exact (congrArg List.flatten hg.symm).trans List.flatMap_def.symm


end JointAreaLaws.Code
