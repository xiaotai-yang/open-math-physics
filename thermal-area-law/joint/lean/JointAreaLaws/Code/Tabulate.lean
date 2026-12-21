import JointAreaLaws.Code.Array

/-! Reading a table by index in a loop, with resource estimates for arbitrary subarrays and for lists of results. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I A B : Type} [Format A] [Format B] {C : Context I} {r n : I → ℕ}
    {L : I → List A} {x : I → A}

theorem item_length {x : A} {l : List A} (h : x ∈ l) :
    (bits x).length ≤ (bits l).length := by
  have hh := sublist_len (List.singleton_sublist.mpr h)
  simp only [bit_cons,List.length_append,List.length_cons] at hh;omega

theorem Size.sub {u : I → List A} (h : Size r L) (hu : ∀ i,(u i).Sublist (L i)) :
    Size r u := Small.mono h fun _ => sublist_len (hu _)

theorem Calc.indexed {n : I → ℕ} (hs : Calc C n)
    (S : I → ℕ → A) (h0 : Calc C (fun i => S i 0)) (hn : Small C.r n)
    (hb : Sized C.r n S)
    (step : ∀ (K : Type) (D : Context K) (f : K → I) (k : ∀ j,Fin (n (f j))),
      Extension C D f → Calc D (fun j => (k j).val) →
      Calc D (fun j => S (f j) (k j).val) → Calc D (fun j => S (f j) ((k j).val+1))) :
    Calc C fun i => S i (n i) := by
  apply hs.counted hn S h0 hb
  intro K D f k h hk hg ht
  exact step K D f (fun j => ⟨k j,hk j⟩) h hg ht

theorem Calc.fold (h : Calc C L) (S : I → ℕ → B) (h0 : Calc C (fun i => S i 0))
    (hb : Sized C.r (fun i => (L i).length) S)
    (step : ∀ (K : Type) (D : Context K) (f : K → I) (k : ∀ j,Fin (L (f j)).length),
      Extension C D f → Calc D (fun j => (k j).val) →
      Calc D (fun j => (L (f j)).get (k j)) → Calc D (fun j => S (f j) (k j).val) →
      Calc D (fun j => S (f j) ((k j).val+1))) :
    Calc C fun i => S i (L i).length :=
  h.length.indexed S h0 h.size.magnitudes hb fun K D f k he hk =>
    step K D f k he hk (h.indices _ _ f k he hk)

theorem Calc.foldl (h : Calc C L) (F : I → B → A → B)
    {init : I → B} (h0 : Calc C init)
    (hb : Sized C.r (fun i => (L i).length)
      (fun i k => ((L i).take k).foldl (F i) (init i)))
    (step : ∀ (K : Type) (D : Context K) (f : K → I) (k : ∀ j,Fin (L (f j)).length),
      Extension C D f → Calc D (fun j => (k j).val) →
      Calc D (fun j => (L (f j)).get (k j)) →
      Calc D (fun j => ((L (f j)).take (k j).val).foldl (F (f j)) (init (f j))) →
      Calc D (fun j => F (f j) (((L (f j)).take (k j).val).foldl (F (f j)) (init (f j)))
        ((L (f j)).get (k j)))) :
    Calc C fun i => (L i).foldl (F i) (init i) := by
  have he := h.fold (fun i k => ((L i).take k).foldl (F i) (init i)) h0 hb
    (fun K D f k hE hk hL hT => (step K D f k hE hk hL hT).congr fun j => by
      dsimp only;rw [List.take_succ_eq_append_getElem (k j).isLt,List.foldl_append];rfl)
  simpa using he

theorem Calc.filter (h : Calc C L) {p : I → A → Bool}
    (hp : ∀ (K : Type) (D : Context K) (f : K → I) (y : K → A),Extension C D f →
      Calc D y → (∀ j,y j ∈ L (f j)) → Calc D (fun j => p (f j) (y j))) :
    Calc C fun i => (L i).filter (p i) := by
  let S i k := ((L i).take k).filter (p i)
  have hb : Sized C.r (fun i => (L i).length) S :=
    (h.size.reindex owner).sub fun j => List.filter_sublist.trans (List.take_sublist _ _)
  have h₀ : Calc C fun i => S i 0 := const _ []
  have he : Calc C (fun i => S i (L i).length) := by
    apply h.fold S h₀ hb
    intro K D f k he hk hL hS
    have ht := hp K D f _ he hL fun _ => List.get_mem _ _
    apply (ht.ite (hS.append (hL.cons (const _ []))) hS).congr
    intro j
    simp only [S,List.take_succ_eq_append_getElem (k j).isLt,List.filter_append,
      List.filter_cons,List.filter_nil,List.get_eq_getElem]
    split <;> simp
  simpa [S] using he


end JointAreaLaws.Code
