import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union

/-! # A component as the smallest closed set containing a point -/
noncomputable section
open Finset
namespace Gibbs.Dilute

structure Graph (α : Type) where
  edge : α → α → Prop
  self : ∀ x, edge x x
  flip : ∀ {x y}, edge x y → edge y x

variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}

def Remote (G : Graph α) (A B : Finset α) := ∀ x ∈ A, ∀ y ∈ B, ¬G.edge x y
def Closed (G : Graph α) (S A : Finset α) :=
  ∀ x ∈ A, ∀ y ∈ S, G.edge x y → y ∈ A
def Linked (G : Graph α) (A : Finset α) :=
  A.Nonempty ∧ ∀ T ⊆ A, T.Nonempty → Closed G A T → A ⊆ T
def Piece (G : Graph α) (S C : Finset α) :=
  C ⊆ S ∧ Closed G S C ∧ Linked G C

omit [DecidableEq α] in
lemma Remote.symm (h : Remote G A B) : Remote G B A :=
  fun _ b _ a z => h _ a _ b (G.flip z)

omit [DecidableEq α] in
lemma Remote.shrink (h : Remote G A B) (u : S ⊆ A) (v : T ⊆ B) : Remote G S T :=
  fun _ a _ b => h _ (u a) _ (v b)

omit [DecidableEq α] in
lemma Remote.disjoint (h : Remote G A B) : Disjoint A B :=
  disjoint_left.mpr fun x a b => h x a x b (G.self x)

lemma Remote.closed (h : Remote G A B) : Closed G (A ∪ B) A := by
  intro x hx y hy e
  exact (mem_union.mp hy).resolve_right (fun b => h x hx y b e)

lemma Closed.remote (h : Closed G S A) : Remote G A (S \ A) :=
  fun x a y b e => (mem_sdiff.mp b).2 (h x a y (mem_sdiff.mp b).1 e)

omit [DecidableEq α] in
lemma Closed.shrink (h : Closed G S A) (u : T ⊆ S) : Closed G T A :=
  fun x a y b => h x a y (u b)

lemma Closed.inter (h : Closed G S A) (k : Closed G S B) : Closed G S (A ∩ B) :=
  fun x a y b e => mem_inter.mpr ⟨h x (mem_inter.mp a).1 y b e,k x (mem_inter.mp a).2 y b e⟩

lemma Closed.complement (h : Closed G S A) : Closed G S (S \ A) := by
  intro x a y b e
  exact mem_sdiff.mpr ⟨b,fun z =>
    (mem_sdiff.mp a).2 (h _ z _ (mem_sdiff.mp a).1 (G.flip e))⟩

omit [DecidableEq α] in
lemma Closed.trans (h : Closed G S A) (k : Closed G A B) (v : B ⊆ A) :
    Closed G S B :=
  fun x a y b e => k x a y (h _ (v a) _ b e) e

lemma Linked.sub (h : Linked G A) (c : Closed G A B)
    (p : (A ∩ B).Nonempty) : A ⊆ B :=
  (h.2 _ inter_subset_left p
    ((show Closed G A A from fun _ _ _ y _ => y).inter c)).trans inter_subset_right

lemma Piece.sub (h : Piece G S A) (c : Closed G S B)
    (p : (A ∩ B).Nonempty) : A ⊆ B :=
  h.2.2.sub (c.shrink h.1) p

lemma Piece.unique (h : Piece G S A) (k : Piece G S B) (a : x ∈ A) (b : x ∈ B) :
    A = B :=
  Subset.antisymm (h.sub k.2.1 ⟨x,mem_inter.mpr ⟨a,b⟩⟩)
    (k.sub h.2.1 ⟨x,mem_inter.mpr ⟨b,a⟩⟩)

theorem piece (G : Graph α) (hx : x ∈ S) : ∃ C, Piece G S C ∧ x ∈ C := by
  classical
  let D := S.powerset.filter fun A => Closed G S A ∧ x ∈ A
  have j : S ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fun _ _ _ y _ => y,hx⟩
  obtain ⟨C,m,l⟩ := exists_min_image D card ⟨S,j⟩
  obtain ⟨u,c,b⟩ := mem_filter.mp m
  have s := mem_powerset.mp u
  have v (A : Finset α) (p : A ⊆ C) (k : Closed G C A) (a : x ∈ A) : C ⊆ A :=
    (eq_of_subset_of_card_le p (l A (mem_filter.mpr
      ⟨mem_powerset.mpr (p.trans s),c.trans k p,a⟩))).ge
  refine ⟨C,⟨s,c,⟨x,b⟩,?_⟩,b⟩
  intro T w n d
  by_cases a : x ∈ T
  · exact v T w d a
  · obtain ⟨y,g⟩ := n
    exact ((mem_sdiff.mp (v _ sdiff_subset d.complement (mem_sdiff.mpr ⟨b,a⟩) (w g))).2 g).elim


end Gibbs.Dilute
