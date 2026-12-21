import JointAreaLaws.Code.Optional

/-! Keeping a small local context across a long scan. The context can itself be produced by an earlier pass. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I J A B E : Type} [Format A] [Format B] [Format E] {C : Context I} {D : Context J}
    {T : Tape I} {r : I → ℕ} {X : I → Word} {y : I → A} {f : J → I}

theorem Context.raw (C : Context I) : Calc C C.data := by
  obtain ⟨P,k,hp⟩ := C.scan true false
  exact ⟨_,_,(((Small.add_right C.small 1).scale k).add (Small.scale C.small 4)).add_right 4,
    fun i => (hp i).raw⟩

theorem Executes.decode (h : Fits r X) :
    Executes r (fun i => bits (X i)) X := by
  have hs (i) : Spill send (bits (X i)) [] (X i) (4*(X i).length+2) :=
    fun _ _ _ _ => send_steps _ _ _ _ _
  refine ⟨collect send,_,((((Small.scale h 4).add_right 2).add (Small.scale h 3)).add_right 3),?_⟩
  intro i;simpa using (hs i).collect

theorem Extension.raw (h : Small D.r (fun j => C.r (f j)))
    (hx : Calc D (fun j => C.data (f j))) : Extension C D f :=
  ⟨h,Executes.trans hx (Executes.decode (h.trans (C.small.reindex f)))⟩

structure Supply (C : Context I) (T : Tape I) : Prop where
  size : C.r = T.r
  raw : Reads T C.data

namespace Supply
theorem pull (h : Supply C T) (f : J → I) : Supply (C.pull f) (T.pull f) :=
  ⟨congrArg (fun a : I → ℕ => fun j => a (f j)) h.size,h.raw.pull _⟩

theorem of_pass (h : C.r = T.r) (hx : Pass T.r T.n T.data C.data) : Supply C T := by
  have he := Executes.weaken C.raw T.n
  rw [h] at he
  exact ⟨h,hx.trans he⟩

theorem typed (h : Size T.r y) (hy : Reads T y) : Supply (Context.encoded T.r y h) T :=
  of_pass rfl hy

theorem read (h : Supply C T) (hy : Calc C y) : Reads T y := by
  have he : Executes C.r (fun i => bits (C.data i)) (fun i => bits (y i)) :=
    (Executes.decode C.small).trans hy
  rw [h.size] at he
  exact h.raw.apply (he.weaken _)

theorem extend (h : Supply C T) (hr : Small D.r (fun j => T.r (f j)))
    (hc : Calc D (fun j => C.data (f j))) : Extension C D f :=
  Extension.raw (by rw [h.size];exact hr) hc

theorem ok (h : Supply C T) : Size T.r C.data :=
  h.size ▸ C.raw.size

theorem localize (h : Supply C T) (hy : Reads T y) (hs : Size T.r y) {z : I → B}
    (g : ∀ (J : Type) (D : Context J) (f : J → I),Extension C D f →
      Calc D (fun j => y (f j)) → Calc D (fun j => z (f j))) : Reads T z :=
  (h.raw.pair hy).localize (h.ok.prod hs) fun J D f hr hc =>
    g J D f (h.extend hr hc.fst) hc.snd

variable {L : I → List A}
theorem scan (h : Supply C T) (hl : Reads T L) (hi : Items T.r L)
    (S : I → ℕ → B) (U : I → ℕ → List E) (h₀ : Reads T (fun i => S i 0))
    (hs : Sized T.r (fun i => (L i).length) S)
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (k : ∀ j,Fin (L (f j)).length),
      Extension C D f → Calc D (fun j => S (f j) (k j).val) →
      Calc D (fun j => (L (f j)).get (k j)) →
      Calc D (fun j => (U (f j) (k j).val,S (f j) ((k j).val+1)))) :
    Reads T (fun i => ((List.range (L i).length).flatMap (U i),S i (L i).length)) := by
  have he := hl.scan hi (fun i k => (C.data i,S i k)) U (h.raw.pair h₀)
    ((Sized.const _ h.ok).pair hs) fun J D f k hr hv hx =>
      let a := body J D f k (h.extend hr hv.fst) hv.snd hx
      a.fst.pair (hv.fst.pair a.snd)
  exact he.fst.pair he.snd.snd

theorem run (h : Supply C T) (hl : Reads T L) (hi : Items T.r L)
    (S : I → ℕ → B) (U : I → ℕ → List E) (h₀ : Reads T (fun i => S i 0))
    (hs : Sized T.r (fun i => (L i).length) S)
    (hn : Size T.r (fun i => (L i).length))
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (k : ∀ j,Fin (L (f j)).length),
      Extension C D f → Calc D (fun j => (k j).val) →
      Calc D (fun j => S (f j) (k j).val) → Calc D (fun j => (L (f j)).get (k j)) →
      Calc D (fun j => (U (f j) (k j).val,S (f j) ((k j).val+1)))) :
    Reads T (fun i => ((List.range (L i).length).flatMap (U i),S i (L i).length)) := by
  have he := hl.run hi (fun i k => (C.data i,S i k)) U (h.raw.pair h₀)
    ((Sized.const _ h.ok).pair hs) hn fun J D f k hr hk hv hx =>
      let a := body J D f k (h.extend hr hv.fst) hk hv.snd hx
      a.fst.pair (hv.fst.pair a.snd)
  exact he.fst.pair he.snd.snd

end Supply


end JointAreaLaws.Code
