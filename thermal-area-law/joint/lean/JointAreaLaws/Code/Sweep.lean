import JointAreaLaws.Code.TraverseFin
import JointAreaLaws.Code.Radix

/-! Repeating a near-linear pass, with the local context available at every repetition. The state may contain the entire line. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I J A : Type} [Format A] {C : Context I} {T : Tape I}
    {n : I → ℕ} {S : I → ℕ → A} {L : I → List A} {r : I → ℕ}

theorem Supply.repeat (h : Supply C T) (hn : Calc C n) (hs : Small C.r n)
    (S : I → ℕ → A) (h₀ : Reads T fun i => S i 0)
    (hb : Capacity (T.pull (owner (n := n))) (fun j => S (owner j) (turn j)))
    (step : ∀ (J : Type) (E : Tape J) (f : J → I) (k : J → ℕ),
      Supply (C.pull f) E → E.n = (fun j => T.n (f j)) →
      (∀ j,k j < n (f j)) → Reads E k → Reads E (fun j => S (f j) (k j)) →
      Reads E (fun j => S (f j) (k j+1))) :
    Reads T fun i => S i (n i) := by
  rw [h.size] at hs
  have hw : Capacity (T.pull (owner (n := n))) (fun j => C.data (owner j)) :=
    (h.pull _).raw.capacity
  have he : Reads T (fun i => (C.data i,S i (n i))) := by
    apply (h.read hn).counted hs (fun i k => (C.data i,S i k)) (h.raw.pair h₀) (hw.prod hb)
    intro J E f k hr ht hk hc hq
    have hu : Supply (C.pull f) E := by
      refine ⟨?_,hq.fst⟩
      change (fun j => C.r (f j)) = E.r
      rw [h.size,hr]
    exact hq.fst.pair (step J E f k hu ht hk hc hq.snd)
  exact he.snd

theorem Capacity.list (h : Items T.r L)
    (hl : Linear T.r T.n (fun i => (L i).length)) : Capacity T L := h.room hl

theorem Supply.map (h : Supply C T) (hl : Reads T L) (hi : Items C.r L)
    {B : Type} [Format B] (F : I → A → B)
    (g : ∀ (J : Type) (D : Context J) (f : J → I) (x : J → A),Extension C D f →
      Calc D x → (∀ j,x j ∈ L (f j)) → Calc D fun j => F (f j) (x j)) :
    Reads T fun i => (L i).map (F i) := by
  rw [h.size] at hi
  apply (hl.flatWith hi h.raw h.ok (fun i x => [F i x]) (fun _ _ _ _ hr hc hx hm =>
    (g _ _ _ _ (h.extend hr hc) hx hm).cons (Calc.const _ []))).congr
  intro i;induction L i <;> simp_all only [List.flatMap_cons,List.flatMap_nil,List.map_cons,
    List.map_nil,List.singleton_append]


end JointAreaLaws.Code
