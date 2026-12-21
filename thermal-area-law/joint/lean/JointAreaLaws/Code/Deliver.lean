import JointAreaLaws.Code.Packets

/-! Reading an array of records assembled from several streams. The records can have empty fields. Only the individual fragments must fit in the local workspace. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I A B : Type} [Format A] [Format B] {C : Context I} {T : Tape I}
    {m p : I → ℕ} {L : I → List A} {V : ∀ i,Fin (m i) → A}

theorem Feed.distribute (h : Feed T L) (hc : Supply C T) (F : I → A → ℕ)
    (G : I → A → Word) (hb : ∀ i,∀ a ∈ L i,F i a < m i)
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (x : J → A),
      Extension C D f → Calc D x → (∀ j,x j ∈ L (f j)) →
      Calc D fun j => (F (f j) (x j),G (f j) (x j))) :
    Routed T m fun i j => (fiber (F i) (L i) j.val).flatMap (G i) := by
  refine ⟨_,h.map hc (fun i a => (F i a,G i a)) body,?_,fun _ _ => receive_map _ _ _ _⟩
  intro i a ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha;exact hb i y hy

theorem Feed.eachList (h : Feed T L) (hc : Supply C T)
    (hn : Feed T fun i => List.range (m i))
    (F : I → A → ℕ) (G : I → A → B) (hb : ∀ i,∀ a ∈ L i,F i a < m i)
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (x : J → A),
      Extension C D f → Calc D x → (∀ j,x j ∈ L (f j)) →
      Calc D fun j => (F (f j) (x j),G (f j) (x j))) :
    Routed T m fun i j => bits ((fiber (F i) (L i) j.val).map (G i)) := by
  have hd := h.distribute hc F (fun i x => piece (G i x)) hb fun _ _ _ _ he hx hm =>
    let a := body _ _ _ _ he hx hm
    a.fst.pair a.snd.piece
  apply (hd.append (Routed.constant hc hn [false])).congr
  intro i j;rw [pieces_bits,pieces,List.flatMap_map]

theorem Feed.release {D : I → List Packet} (h : Feed T D) :
    Pass T.r T.n T.data fun i => (D i).flatMap Prod.snd ++ [false] := by
  have he := h.read.emit h.size (fun _ _ => false)
    (fun i => byIndex (D i) fun _ => Prod.snd)
    (Reads.const _ _) (Sized.const _ (Size.const _ _))
    fun J E f k hr _ hx => (hx.snd.congr (g' := fun j =>
      byIndex (D (f j)) (fun _ => Prod.snd) (k j)) (fun j => by
        simp [byIndex,(k j).isLt])).pair (Calc.const _ false)
  simpa only [range_flat,bit_bool] using he

theorem Routed.deliver (h : Routed T m fun i j => piece (V i j))
    (hn : Reads T p) (hp : Small T.r p) (hm : ∀ i,m i ≤ 2^(p i)) :
    Reads T fun i => List.ofFn (V i) := by
  obtain ⟨L,hl,hb,he⟩ := h
  have hs : Feed T (fun i => radix Prod.fst (L i) (p i)) :=
    ⟨hl.read.radix hl.size hn hp (fun _ => Prod.fst) (fun _ _ _ _ _ hx _ => hx.fst),
      hl.size.of_mem fun _ _ h => (radix_perm _ _ _).mem_iff.mp h⟩
  refine Pass.congr hs.release (fun _ => rfl) ?_
  intro i
  rw [radix_eq (hb i) (hm i),List.flatMap_assoc,← indices_eq,pieces_bits,
    pieces,List.flatMap_def,List.flatMap_def,List.map_ofFn,List.map_ofFn]
  congr 3
  exact funext (he i)

theorem Routed.array (h : Routed T m fun i j => bits (V i j)) (hc : Supply C T)
    (hr : Feed T fun i => List.range (m i))
    (hn : Calc C p) (hp : Small C.r p) (hm : ∀ i,m i ≤ 2^(p i)) :
    Reads T fun i => List.ofFn (V i) :=
  ((Routed.constant hc hr [true]).append h).deliver (hc.read hn) (hc.size ▸ hp) hm


end JointAreaLaws.Code
