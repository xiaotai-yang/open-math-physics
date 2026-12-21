import JointAreaLaws.Code.Stream

/-! Repeated scans, including stable splitting and concatenation without visiting a long list once for every element. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Script
variable {I J A B : Type} [Format A] [Format B]
    {C : Tape I} {L R : I → List A} {x : I → A} {y : I → B}
    {n : I → ℕ} {S : I → ℕ → A}

def Tape.encoded (r n : I → ℕ) (x : I → A) (hx : Room r n (fun i => bits (x i))) : Tape I :=
  ⟨r,n,_,scanner x,hx⟩

theorem Reads.input {r n : I → ℕ} (h : Room r n (fun i => bits (x i))) :
    Reads (Tape.encoded r n x h) x := Pass.refl _ _ _

theorem Reads.cases {b : I → Bool} (h : Reads C b) (f : I → A)
    (ht : Reads (C.pull (@Subtype.val I (fun i => b i = true))) (fun i => f i.val))
    (hf : Reads (C.pull (@Subtype.val I (fun i => b i ≠ true))) (fun i => f i.val)) :
    Reads C f := by
  obtain ⟨P,t,⟨p,hp⟩,ht⟩ := ht
  obtain ⟨Q,u,⟨q,hq⟩,hf⟩ := hf
  have hh := Pass.pair h (Pass.refl C.r C.n C.data) C.scan C.room (scanner b)
  have hn : Linear C.r C.n (fun i => (C.n i+1)*(C.r i+2)^(p+q)) :=
    ⟨p+q,fun _ => le_rfl⟩
  refine Pass.trans hh ⟨branch peek (pop ;;ₛ P) (pop ;;ₛ Q),_,
    ((Linear.small (Small.const _ 1)).add hn).add_right 1,?_⟩
  intro i
  change Prefix _ (b i :: C.data i) _ _
  by_cases he : b i = true
  · rw [he]
    exact ((ht ⟨i,he⟩).whenTrue Q).mono (Nat.succ_le_succ (Nat.add_le_add_left
      ((hp _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))) _))
  rw [Bool.eq_false_iff.mpr he]
  exact ((hf ⟨i,he⟩).whenFalse P).mono (Nat.succ_le_succ (Nat.add_le_add_left
    ((hq _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))) _))

theorem Reads.append (h : Reads C L) (g : Reads C R) (hi : Items C.r L) :
    Reads C fun i => L i ++ R i := by
  have he := Streams.scan h.length_bound hi (fun _ _ => ()) (fun i => byIndex (L i) fun _ => piece)
    (Sized.const _ (Size.const _ ())) fun J D f k hr _ hy =>
      (hy.piece.congr (g' := fun j => byIndex (L (f j)) (fun _ => piece) (k j))
        (fun j => by simp [byIndex,(k j).isLt])).pair (Calc.const _ ())
  have hg := he.collect.suffix (fun i => bits (R i))
  apply Pass.trans (h.pair g)
  have eq : (fun i => ((List.range (L i).length).flatMap
      (byIndex (L i) fun _ => piece) ++ bits ()) ++ bits (R i)) = (fun i => bits (L i ++ R i)) := by
    funext i
    rw [range_flat,pieces_bits (R i),pieces_bits (L i ++ R i)]
    simp [pieces]
  rw [eq] at hg
  exact hg

theorem Reads.filter (h : Reads C L) (hi : Items C.r L) (F : I → A → Bool)
    (hf : ∀ (J : Type) (D : Context J) (f : J → I) (y : J → A),
      Small D.r (fun j => C.r (f j)) → Calc D y → (∀ j,y j ∈ L (f j)) →
      Calc D (fun j => F (f j) (y j))) :
    Reads C fun i => (L i).filter (F i) := by
  apply (h.flatMap hi (fun i y => if F i y then [y] else []) fun J D f y hr hy hm =>
    (hf J D f y hr hy hm).ite (hy.cons (Calc.const _ [])) (Calc.const _ [])).congr
  intro i
  induction L i with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.filter_cons,ih]
    split <;> simp

theorem Reads.expand (h : Reads C x) (hs : Size C.r x)
    (g : Calc (Context.encoded C.r x hs) y) : Reads C y :=
  h.apply (Executes.weaken g _)

theorem Capacity.prod (h : Capacity C x) (g : Capacity C y) :
    Capacity C fun i => (x i,y i) := Room.append h g

theorem Reads.counted (h : Reads C n) (hs : Small C.r n) (S : I → ℕ → A)
    (h₀ : Reads C (fun i => S i 0))
    (hb : Capacity (C.pull (owner (n := n))) (fun j => S (owner j) (turn j)))
    (body : ∀ (J : Type) (D : Tape J) (f : J → I) (k : J → ℕ),
      D.r = (fun j => C.r (f j)) → D.n = (fun j => C.n (f j)) →
      (∀ j,k j < n (f j)) → Reads D k → Reads D (fun j => S (f j) (k j)) →
      Reads D (fun j => S (f j) (k j+1))) :
    Reads C fun i => S i (n i) := by
  let V (i : I) k := ((k,n i),S i k)
  have hv : Reads C (fun i => V i 0) := ((const C (0:ℕ)).pair h).pair h₀
  have hv' : Reads C (fun i => V i (n i)) := by
    apply hv.apply
    apply Pass.loop hs (fun i k => bits (V i k))
    let E := C.pull (owner (n := n))
    have hq : Size E.r (fun j => n (owner j)) := hs.encoded.reindex owner
    have hw : Size E.r (fun j => (turn j,n (owner j))) :=
      (hq.below (fun j => j.property)).prod hq
    have ha : Capacity E (fun j => V (owner j) (turn j)) := Capacity.prod (Fits.room hw _) hb
    let D := Tape.encoded E.r E.n _ ha
    have ht : Reads D (fun j => V (owner j) (turn j)) := Reads.input ha
    have hc : Reads D (fun j => token (turn j) (n (owner j))) :=
      ht.fst.expand hw ((Calc.input hw).fst.lt (Calc.input hw).snd)
    have hu : Reads D (fun j => V (owner j) (next (turn j) (n (owner j)))) := by
      apply hc.cases
      · let p (j : Time n) := token (turn j) (n (owner j)) = true
        have hh (j : Subtype p) : turn j.val < n (owner j.val) := of_decide_eq_true j.property
        have hg := ht.pull (@Subtype.val _ p)
        have hk := hg.fst.fst.expand (hw.fst.reindex _) (Calc.input _).succ
        have hm := body (Subtype p) (D.pull Subtype.val) (fun j => owner j.val) (fun j => turn j.val) rfl rfl hh hg.fst.fst hg.snd
        apply ((hk.pair hg.fst.snd).pair hm).congr
        intro j
        rw [next,min_eq_left (hh j)]
      apply (ht.pull _).congr
      intro j
      have hj : ¬ turn j.val < n (owner j.val) := fun h => j.property (decide_eq_true h)
      have hz : turn j.val ≤ n (owner j.val) := j.val.property
      rw [show next (turn j.val) (n (owner j.val)) = turn j.val by unfold next;omega]
    have e := hc.pair hu
    unfold Reads at e
    simp only [bit_pair,bit_bool,List.singleton_append] at e
    exact e
  exact hv'.snd


end JointAreaLaws.Code
