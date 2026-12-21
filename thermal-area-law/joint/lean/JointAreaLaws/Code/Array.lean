import JointAreaLaws.Code.Access

/-! Lists as uniform arrays. Lookup and construction are inverse interfaces and output length control follows from the estimated work. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I A B : Type} [Format A] [Format B] {C : Context I}
    {n : I → ℕ} {L R : I → List A} {x : I → A}

def Indexed (C : Context I) (n : I → ℕ) (F : ∀ i,Fin (n i) → A) : Prop :=
  ∀ (J : Type) (D : Context J) (f : J → I) (k : ∀ j,Fin (n (f j))),
    Extension C D f → Calc D (fun j => (k j).val) → Calc D (fun j => F (f j) (k j))

theorem Calc.tabulate (h : Calc C n) (hn : Small C.r n)
    (F : ∀ i,Fin (n i) → A) (hf : Indexed C n F) :
    Calc C fun i => List.ofFn (F i) := h.build hn hf

theorem Calc.array (hn : Calc C n) (hs : Small C.r n)
    (l : I → List A) (hl : ∀ i,(l i).length = n i)
    (hf : ∀ (J : Type) (D : Context J) (f : J → I) (k : J → ℕ),
      Extension C D f → Calc D k → ∀ h : ∀ j,k j < (l (f j)).length,
      Calc D (fun j => (l (f j))[k j]'(h j))) :
    Calc C l := by
  have ht : Calc C (fun i => (l i).length) := hn.congr fun _ => (hl _).symm
  have hz : Small C.r (fun i => (l i).length) := hs.mono fun _ => (hl _).le
  apply (ht.tabulate hz (fun i k => (l i).get k) ?_).congr fun _ => List.ofFn_get _
  exact fun J D f k he hk => hf J D f _ he hk fun j => (k j).isLt

theorem Calc.indices (h : Calc C L) :
    Indexed C (fun i => (L i).length) (fun i j => (L i).get j) :=
  fun _ _ _ k he hk => (he.lift h).get hk (fun j => (k j).isLt)

theorem Indexed.bound {F : ∀ i,Fin (n i) → A} (h : Indexed C n F) (hn : Small C.r n) :
    ∃ k : ℕ, ∀ i j,(bits (F i j)).length ≤ (C.r i+2)^k := by
  let J := (i : I) × Fin (n i)
  let g (j : J) := j.2.val
  have hg : Size (C.pull (@Sigma.fst _ _)).r g :=
    (hn.encoded.reindex Sigma.fst).below fun j => j.2.isLt.le
  let D := (C.pull Sigma.fst).add g hg
  have he : Extension C D Sigma.fst :=
    (Extension.pull C Sigma.fst).trans ((C.pull Sigma.fst).extendsBy _ hg)
  obtain ⟨k,hk⟩ := (h J D Sigma.fst Sigma.snd he ((C.pull Sigma.fst).read g hg)).size
  exact ⟨k,fun i j => hk ⟨i,j⟩⟩

namespace Calc

theorem append (h : Calc C L) (g : Calc C R) : Calc C fun i => L i ++ R i := by
  apply array (h.length.add g.length) (h.size.magnitudes.add g.size.magnitudes) _
    (fun _ => List.length_append)
  intro J D f k he hk hl
  have hu := he.lift h
  refine (hk.lt hu.length).cases _ ?_ ?_
  · have hj (j : {j // decide (k j < (L (f j)).length) = true}) :
        k j.val < (L (f j.val)).length := of_decide_eq_true j.property
    exact ((hu.restrict _).get (hk.restrict _) hj).congr fun _ =>
      (List.getElem_append_left (hj _)).symm
  let p j := decide (k j < (L (f j)).length) ≠ true
  have hj (j : Subtype p) : (L (f j.val)).length ≤ k j.val := by simpa [p] using j.property
  have hm (j : Subtype p) : k j.val - (L (f j.val)).length < (R (f j.val)).length := by
    have ht := hl j.val
    rw [List.length_append] at ht;have := hj j;omega
  exact (((he.lift g).restrict p).get ((hk.sub hu.length).restrict p) hm).congr fun j =>
    (List.getElem_append_right (hj j)).symm

theorem reverse (h : Calc C L) : Calc C fun i => (L i).reverse := by
  apply array h.length h.size.magnitudes _ (fun _ => List.length_reverse)
  intro J D f k he hk hl
  have hu := he.lift h
  have hm (j) : (L (f j)).length - 1 - k j < (L (f j)).length := by
    have ht := hl j;rw [List.length_reverse] at ht;omega
  exact (hu.get (hu.length.pred.sub hk) hm).congr fun _ => (List.getElem_reverse _).symm

theorem take (h : Calc C L) (g : Calc C n) : Calc C fun i => (L i).take (n i) := by
  apply array (g.min h.length) (h.size.magnitudes.mono fun _ => min_le_right _ _)
    _ (fun _ => List.length_take)
  intro J D f k he hk hl
  exact ((he.lift h).get hk (fun j => by
    have ht := hl j;rw [List.length_take] at ht;omega)).congr fun _ => List.getElem_take.symm

theorem map (h : Calc C L) {F : I → A → B}
    (hf : ∀ (J : Type) (D : Context J) (f : J → I) (y : J → A),
      Extension C D f → Calc D y → (∀ j,y j ∈ L (f j)) → Calc D (fun j => F (f j) (y j))) :
    Calc C fun i => (L i).map (F i) := by
  apply array h.length h.size.magnitudes _ (fun _ => List.length_map _)
  intro J D f k he hk hl
  have ht (j) : k j < (L (f j)).length := by simpa using hl j
  exact (hf _ _ _ _ he ((he.lift h).get hk ht) (fun j => List.getElem_mem (ht _))).congr
    fun _ => (List.getElem_map _).symm

theorem range (h : Calc C n) (hn : Small C.r n) : Calc C fun i => List.range (n i) := by
  apply array h hn _ (fun _ => List.length_range)
  intro J D f k he hk hl
  exact hk.congr fun _ => (List.getElem_range _).symm

end Calc


end JointAreaLaws.Code
