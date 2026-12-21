import JointAreaLaws.Code.Stable
import JointAreaLaws.Code.TraverseFin

/-! A readable long list with uniformly small entries. Mapping one record at a time gives an independent bound on the size of every output record. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I A B : Type} [Format A] [Format B] {C : Context I}
    {T : Tape I} {L R : I → List A} {r n : I → ℕ}

theorem Items.append (h : Items r L) (g : Items r R) : Items r (fun i => L i ++ R i) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨a+b,fun i x hx => ?_⟩
  rcases List.mem_append.mp hx with e|e
  · exact (ha _ _ e).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact (hb _ _ e).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem Items.all (h : ∀ (J : Type) (f : J → I) (x : J → A), (∀ j,x j ∈ L (f j)) →
    Size (fun j => r (f j)) x) : Items r L := by
  obtain ⟨k,hk⟩ := h (Σ i,{x // x ∈ L i}) Sigma.fst (fun j => j.2.val) (fun j => j.2.property)
  exact ⟨k,fun i x hx => hk ⟨i,x,hx⟩⟩

structure Feed (T : Tape I) (L : I → List A) : Prop where
  read : Reads T L
  size : Items T.r L

namespace Feed
theorem append (h : Feed T L) (g : Feed T R) : Feed T (fun i => L i ++ R i) :=
  ⟨h.read.append g.read h.size,h.size.append g.size⟩

theorem congr (h : Feed T L) (he : ∀ i,L i = R i) : Feed T R := funext he ▸ h

theorem map (h : Feed T L) (hc : Supply C T) (F : I → A → B)
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (x : J → A),
      Extension C D f → Calc D x → (∀ j,x j ∈ L (f j)) → Calc D fun j => F (f j) (x j)) :
    Feed T fun i => (L i).map (F i) := by
  constructor
  · have ha := h.read.flatWith h.size hc.raw hc.ok (fun i x => [F i x])
      fun _ _ _ _ hr hu hx hm =>
        (body _ _ _ _ (hc.extend hr hu) hx hm).cons (Calc.const _ [])
    exact ha.congr fun i => by induction L i <;> simp_all
  apply Items.all
  intro J f y hy
  choose x hx he using fun j => List.mem_map.mp (hy j)
  have hs := (hc.ok.reindex f).prod ((h.size.reindex f).size hx)
  have hd := Calc.input hs
  exact (body J _ f x (hc.extend (Small.bound _) hd.fst) hd.snd hx).congr he |>.size

theorem filter (h : Feed T L) (hc : Supply C T) (F : I → A → Bool)
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (x : J → A),
      Extension C D f → Calc D x → (∀ j,x j ∈ L (f j)) → Calc D fun j => F (f j) (x j)) :
    Feed T fun i => (L i).filter (F i) :=
  ⟨h.read.filterWith h.size hc.raw hc.ok F fun _ _ _ _ hr hu hx hm =>
    body _ _ _ _ (hc.extend hr hu) hx hm,h.size.of_mem fun _ _ hx => (List.mem_filter.mp hx).1⟩

variable {X : ∀ i, Fin (n i) → A}
theorem listed (h : Feed T (fun i => List.ofFn (X i))) (hc : Supply C T) (hn : Size C.r n)
    (Y : ∀ i,Fin (n i) → B)
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (k : ∀ j,Fin (n (f j))),
      Extension C D f → Calc D (fun j => (k j).val) → Calc D (fun j => X (f j) (k j)) →
      Calc D fun j => Y (f j) (k j)) : Feed T fun i => List.ofFn (Y i) := by
  have hi := h.size
  rw [← hc.size] at hi
  constructor
  · exact (hc.indexed X Y (fun _ _ => ()) h.read hi hn (Reads.const T ())
      (Sized.const _ (Size.const _ ())) fun J D f k he hk _ hx =>
        (body J D f k he hk hx).pair (Calc.const _ ())).fst
  rw [← hc.size]
  apply Items.ofFn
  let f : Tick n → I := Sigma.fst
  have hs := ((hn.reindex f).below (fun j => j.2.isLt.le)).prod
    ((hi.reindex f).size (x := fun j => X j.1 j.2) fun j => List.mem_ofFn.mpr ⟨j.2,rfl⟩)
  have hv := ((C.raw.size.reindex f).prod hs)
  have hd := Calc.input hv
  exact (body _ _ f (fun j => j.2) (Extension.raw (Small.bound _) hd.fst)
    hd.snd.fst hd.snd.snd).size

end Feed


end JointAreaLaws.Code
