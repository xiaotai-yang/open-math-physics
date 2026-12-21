import JointAreaLaws.Code.Backwards

/-! Stateful transducers on encoded lists. Position counters and local input records may have different bit lengths. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I J A B E : Type} [Format A] [Format B] [Format E]
    {C : Tape I} {L : I → List A} {x : I → A} {p : I → A × B}

theorem Capacity.fst (h : Capacity C p) : Capacity C (fun i => (p i).1) :=
  Linear.mono h fun _ => by simp [pair_length]
theorem Capacity.snd (h : Capacity C p) : Capacity C (fun i => (p i).2) :=
  Linear.mono h fun _ => by simp [pair_length]

theorem Reads.fst (h : Reads C p) : Reads C fun i => (p i).1 := by
  have hg := (Pass.erase (scanner (fun i => (p i).2)) h.capacity.snd).under
    (scanner (fun i => (p i).1)) h.capacity.fst
  simp only [List.append_nil] at hg
  exact h.apply hg

theorem Reads.snd (h : Reads C p) : Reads C fun i => (p i).2 :=
  h.apply ((Pass.erase (scanner (fun i => (p i).1)) h.capacity.fst).suffix _)

theorem Reads.length_bound (h : Reads C L) : Linear C.r C.n (fun i => (L i).length) :=
  Linear.mono h.capacity fun i => by rw [list_length];omega

/-- The result is allowed to be an arbitrary concatenation, even if it lacks a scanner. -/
theorem Reads.emit (h : Reads C L) (hi : Items C.r L)
    (S : I → ℕ → B) (U : I → ℕ → Word) (h₀ : Reads C (fun i => S i 0))
    (hs : Sized C.r (fun i => (L i).length) S)
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (k : ∀ j,Fin (L (f j)).length),
      Small D.r (fun j => C.r (f j)) → Calc D (fun j => S (f j) (k j).val) →
      Calc D (fun j => (L (f j)).get (k j)) →
      Calc D (fun j => (U (f j) (k j).val,S (f j) ((k j).val+1)))) :
    Pass C.r C.n C.data
      (fun i => (List.range (L i).length).flatMap (U i) ++ bits (S i (L i).length)) :=
  Pass.trans (h₀.pair h) (Streams.scan h.length_bound hi S U hs body).collect

theorem Reads.scan (h : Reads C L) (hi : Items C.r L)
    (S : I → ℕ → B) (U : I → ℕ → List E) (h₀ : Reads C (fun i => S i 0))
    (hs : Sized C.r (fun i => (L i).length) S)
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (k : ∀ j,Fin (L (f j)).length),
      Small D.r (fun j => C.r (f j)) → Calc D (fun j => S (f j) (k j).val) →
      Calc D (fun j => (L (f j)).get (k j)) →
      Calc D (fun j => (U (f j) (k j).val,S (f j) ((k j).val+1)))) :
    Reads C (fun i => ((List.range (L i).length).flatMap (U i),S i (L i).length)) := by
  have he := Streams.scan h.length_bound hi S (fun i k => pieces (U i k)) hs
    fun J D f k hr hv hx => let e := body J D f k hr hv hx;e.fst.pieces.pair e.snd
  have hv := he.after ((Executes.const _ [false]).suffix (fun i => bits (S i (L i).length)))
  have hg := hv.collect
  have eq : (fun i => (List.range (L i).length).flatMap (fun k => pieces (U i k)) ++
      ([false] ++ bits (S i (L i).length))) =
      (fun i => bits ((List.range (L i).length).flatMap (U i),S i (L i).length)) := by
    funext i;rw [bit_pair,pieces_bits];simp only [pieces,List.flatMap_assoc,List.append_assoc]
  rw [eq] at hg
  exact (h₀.pair h).apply hg

theorem Reads.run (h : Reads C L) (hi : Items C.r L)
    (S : I → ℕ → B) (U : I → ℕ → List E) (h₀ : Reads C (fun i => S i 0))
    (hs : Sized C.r (fun i => (L i).length) S)
    (hl : Size C.r (fun i => (L i).length))
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (k : ∀ j,Fin (L (f j)).length),
      Small D.r (fun j => C.r (f j)) → Calc D (fun j => (k j).val) →
      Calc D (fun j => S (f j) (k j).val) → Calc D (fun j => (L (f j)).get (k j)) →
      Calc D (fun j => (U (f j) (k j).val,S (f j) ((k j).val+1)))) :
    Reads C (fun i => ((List.range (L i).length).flatMap (U i),S i (L i).length)) := by
  have hb : Sized C.r (fun i => (L i).length) (fun _ k => k) :=
    Sized.bounded hl fun _ _ hk => hk
  have he := h.scan hi (fun i k => (k,S i k)) U ((const C 0).pair h₀) (hb.pair hs)
    fun J D f k hr hv hx => let e := body J D f k hr hv.fst hv.snd hx;e.fst.pair (hv.fst.succ.pair e.snd)
  exact he.fst.pair he.snd.snd

theorem Reads.flatMap (h : Reads C L) (hi : Items C.r L) (F : I → A → List B)
    (hf : ∀ (J : Type) (D : Context J) (f : J → I) (y : J → A),
      Small D.r (fun j => C.r (f j)) → Calc D y → (∀ j,y j ∈ L (f j)) →
      Calc D (fun j => F (f j) (y j))) :
    Reads C fun i => (L i).flatMap (F i) := by
  have he := h.scan hi (fun _ _ => ()) (fun i => byIndex (L i) fun _ => F i)
    (const _ ()) (Sized.const _ (Size.const _ ())) fun J D f k hr _ hy =>
      ((hf _ _ _ _ hr hy (fun _ => List.get_mem _ _)).congr (g' := fun j => byIndex (L (f j)) (fun _ => F (f j)) (k j)) (fun j => by
        simp [byIndex,(k j).isLt])).pair (Calc.const _ ())
  exact he.fst.congr fun i => range_flat _ _

theorem Reads.map (h : Reads C L) (hi : Items C.r L) (F : I → A → B)
    (hf : ∀ (J : Type) (D : Context J) (f : J → I) (y : J → A),
      Small D.r (fun j => C.r (f j)) → Calc D y → (∀ j,y j ∈ L (f j)) →
      Calc D (fun j => F (f j) (y j))) :
    Reads C fun i => (L i).map (F i) := by
  apply (h.flatMap hi (fun i y => [F i y]) fun J D f y hr hy hm =>
    (hf J D f y hr hy hm).cons (Calc.const _ [])).congr
  intro i;induction L i <;> simp_all only [List.flatMap_cons,List.flatMap_nil,List.map_cons,
    List.map_nil,List.singleton_append]

theorem Reads.reverse (h : Reads C L) (hi : Items C.r L) : Reads C fun i => (L i).reverse := by
  let F (x : A) := (piece x).reverse
  have he := Streams.scan h.length_bound hi (fun _ _ => ()) (fun i => byIndex (L i) fun _ => F)
    (Sized.const _ (Size.const _ ())) fun J D f k hr _ hy =>
      (hy.piece.reverse.congr (g' := fun j => byIndex (L (f j)) (fun _ => F) (k j)) (fun j => by simp [byIndex,F,(k j).isLt])).pair
        (Calc.const _ ())
  have hg := (he.after (Executes.const _ [false])).backwards
  have eq : (fun i => ((List.range (L i).length).flatMap
      (byIndex (L i) fun _ => F)).reverse ++ [false]) = (fun i => bits (L i).reverse) := by
    funext i
    rw [range_flat,List.reverse_flatMap,pieces_bits]
    simp [F,pieces,Function.comp_def]
  rw [eq] at hg
  exact h.apply hg


end JointAreaLaws.Code
