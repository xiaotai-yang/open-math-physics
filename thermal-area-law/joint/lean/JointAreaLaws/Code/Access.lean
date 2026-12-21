import JointAreaLaws.Code.Rational

/-! Uniform list length, indexed access and polynomially sized table construction. Elements need not have equal binary lengths. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I A B : Type} [Format A] [Format B] {C : Context I} {n r : I → ℕ}
    {L : I → List A} {F : ∀ i,Fin (n i) → A}

theorem Size.drop (h : Size r L) (n : I → ℕ) : Size r fun i => (L i).drop (n i) :=
  Small.mono h fun _ => sublist_len (List.drop_sublist _ _)

theorem Size.drops (h : Size r L) (n : I → ℕ) : Sized r n (fun i k => (L i).drop k) :=
  (h.reindex owner).drop turn

theorem Size.many (h : Small r n) (hs :
    Size (fun j : (i : I) × Fin (n i) => r j.1) (fun j => F j.1 j.2)) :
    Size r fun i => List.ofFn (F i) := by
  obtain ⟨k,hk⟩ := hs
  refine Size.of_list h (b := fun i => (r i+2)^k) ⟨k,fun _ => le_rfl⟩
    (fun _ => List.length_ofFn.le) ?_
  intro i a ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  exact hk ⟨i,j⟩

theorem Calc.length (h : Calc C L) : Calc C fun i => (L i).length := by
  let n := fun i => (L i).length
  have hn : Small C.r n := h.size.magnitudes
  have hv : Calc C (fun i => ((L i).drop (n i),n i)) := by
    apply Calc.while hn (fun i k => ((L i).drop k,k))
      (h.pair (const _ 0)) ((h.size.drops n).pair (count_bounded hn))
    · intro J D f k he hk hu
      refine hu.fst.full.congr fun j => ?_
      apply Bool.eq_iff_iff.mpr
      simp [ahead,token,n]
    intro J D f k he hk hu
    exact (hu.fst.tail.pair hu.snd.succ).congr fun _ => by rw [List.tail_drop]
  exact hv.snd

theorem Calc.drop (h : Calc C L) (g : Calc C n) : Calc C fun i => (L i).drop (n i) := by
  let m := fun i => Nat.min (n i) (L i).length
  have hm : Small C.r m := h.size.magnitudes.mono fun _ => min_le_right _ _
  have he := (g.min h.length).counted hm (fun i k => (L i).drop k) h (h.size.drops m)
    (fun _ _ _ _ _ _ _ hu => hu.tail.congr (fun _ => List.tail_drop))
  refine he.congr fun i => ?_
  rcases le_total (n i) (L i).length with hh|hh
  · rw [min_eq_left hh]
  simp only [min_eq_right hh,List.drop_length,List.drop_eq_nil_of_le hh]

theorem Calc.get (h : Calc C L) (g : Calc C n) (hn : ∀ i,n i < (L i).length) :
    Calc C fun i => (L i)[n i]'(hn i) := by
  have hl (i) : (L i).drop (n i) ≠ [] := by rw [ne_eq,List.drop_eq_nil_iff];exact (hn i).not_ge
  exact ((h.drop g).first hl).congr fun _ => List.head_drop _

theorem Calc.atIndex (h : Calc C (fun i => List.ofFn (F i))) {k : ∀ i, Fin (n i)}
    (g : Calc C (fun i => (k i).val)) : Calc C (fun i => F i (k i)) := by
  have hh (i : I) : (k i).val < (List.ofFn (F i)).length := by simp
  exact (h.get g hh).congr fun _ => List.getElem_ofFn _

theorem Calc.build (hc : Calc C n) (hn : Small C.r n)
    (step : ∀ (J : Type) (D : Context J) (f : J → I) (k : ∀ j,Fin (n (f j))),
      Extension C D f → Calc D (fun j => (k j).val) →
      Calc D (fun j => F (f j) (k j))) :
    Calc C fun i => List.ofFn (F i) := by
  let J := (i : I) × Fin (n i)
  let l (j : J) := j.2.val
  have hl : Size (C.pull (@Sigma.fst _ _)).r l :=
    (hn.encoded.reindex Sigma.fst).below fun j => j.2.isLt.le
  let D := (C.pull Sigma.fst).add l hl
  have he : Extension C D Sigma.fst :=
    (Extension.pull C Sigma.fst).trans ((C.pull Sigma.fst).extendsBy _ hl)
  have hv := step J D Sigma.fst Sigma.snd he ((C.pull Sigma.fst).read l hl)
  have hb : Size C.r (fun i => List.ofFn (F i)) := Size.many hn hv.size
  let S (i : I) (k : ℕ) := (List.ofFn (F i)).drop (n i-k)
  have hh : Calc C (fun i => S i (n i)) := by
    apply hc.counted hn S ((const _ []).congr (fun _ => by simp [S])) (hb.drops n).reverse
    intro K E f k he' hk hk' h
    let t (j : K) : Fin (n (f j)) := ⟨n (f j)-(k j+1),by have := hk j;omega⟩
    have ht : Calc E (fun j => (t j).val) := (he'.lift hc).sub hk'.succ
    apply ((step K E f t he' ht).cons h).congr
    intro j
    have hg : (t j).val < (List.ofFn (F (f j))).length := by simp
    have hu : n (f j)-k j = (t j).val + 1 := by unfold t;dsimp;have := hk j;omega
    unfold S
    rw [hu]
    have hw := List.drop_eq_getElem_cons hg
    rw [List.getElem_ofFn] at hw
    exact hw.symm
  simpa [S] using hh


end JointAreaLaws.Code
