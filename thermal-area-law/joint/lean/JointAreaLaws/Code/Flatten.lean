import JointAreaLaws.Code.Check

/-! Flattening locally held lists. Copying a growing prefix is polynomial in its total bit length. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I A B : Type} [Format A] [Format B] {C : Context I}
    {L : I → List (List A)} {U : I → List B}

theorem flatten_bits (l : List (List A)) : (bits l.flatten).length ≤ (bits l).length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.flatten_cons,bit_cons,List.length_append,List.length_cons]
    rw [pieces_bits (a++_),pieces,List.flatMap_append,List.length_append,List.length_append]
    rw [pieces_bits a,List.length_append]
    rw [pieces_bits l.flatten,List.length_append] at ih
    unfold pieces at *;omega

theorem Calc.flatten (h : Calc C L) : Calc C fun i => (L i).flatten := by
  let S i n := ((L i).take n).flatten
  have ht : Sized C.r (fun i => (L i).length) S := by
    apply Sized.of_bound h.size
    intro i k _
    exact (flatten_bits _).trans (sublist_len (List.take_sublist _ _))
  apply (h.fold S (Calc.const _ []) ht ?_).congr fun _ => by simp [S]
  intro J D f k _ _ hx hs
  exact (hs.append hx).congr fun j => by
    unfold S;rw [List.take_succ_eq_append_getElem (k j).isLt,List.flatten_append,
      List.flatten_singleton];rfl

theorem Calc.flatMap (h : Calc C U) {F : I → B → List A}
    (hf : ∀ (J : Type) (D : Context J) (f : J → I) (y : J → B),
      Extension C D f → Calc D y → (∀ j,y j ∈ U (f j)) → Calc D (fun j => F (f j) (y j))) :
    Calc C fun i => (U i).flatMap (F i) :=
  (h.map (F := F) hf).flatten.congr fun _ => List.flatMap_def.symm


end JointAreaLaws.Code
