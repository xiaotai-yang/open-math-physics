import Gibbs.Open3.Representatives
import Gibbs.Gluing.Erase

/-!
# Repair with a cutoff

A configuration in the light gas already has representatives for each
individual component.  Only the flat-field copy on a short cluster needs
to be supplied by the geometry of the slab.
-/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity Gibbs.Bicolor Gibbs.Open3
open scoped Classical symmDiff
namespace Gibbs.Gluing
variable {d k a c R L n : ℕ} {Λ A B C D X Y F G Ω : Region d}
  {P Q U V : Finset (Region d)} {Z : Code Λ} {s t u : Bits Λ}
local infixl:64 " ⊻ " => combine

def Copies (Z : Code Λ) (Ω : Region d) (k a R c n : ℕ) :=
  ∀ C ⊆ Λ, C ⊆ Ω → C.Nonempty → Small C (R*C.card) → C.card ≤ n → Room Λ C (c*C.card) →
    ∀ s, Disjoint (Z.read s) (hood Λ C (c*C.card)) →
    ∃ t, Z.read t = ∅ ∧ Match (hood Λ C k) t s ∧ Lives (hood Λ C a) t

lemma Side.closed (p : Side Λ k a R c P X Y) (i : C ∈ P) (f : F ⊆ flat P) :
    Closed (grid id R) F C := by
  intro x j y l e
  by_contra o
  exact p.space i _ j _ (next_sub f (mem_sdiff.mpr ⟨l,o⟩)) e

lemma representative_inter (v : Light Z (grid id R) c n F)
    (j : Closed (grid id R) F C) :
    ∃ s, Z.read s = F ∩ C ∧ Lives (hood Λ C (c*C.card)) s := by
  have z : Light Z (grid id R) c C.card (F ∩ C) := by
    intro D i
    have u := Every.closed v inter_subset_left
      ((show Closed (grid id R) F F from fun _ _ _ h _ => h).inter j)
    exact ⟨card_le_card ((mem_parts.mp i).1.trans inter_subset_right),(u _ i).2⟩
  obtain ⟨s,e,p⟩ := z.rep
  refine ⟨s,e,fun x i => p _ (fun h => i ?_)⟩
  obtain ⟨l,y,t,w⟩ := mem_hood.mp h
  exact mem_hood.mpr ⟨l,y,(mem_inter.mp t).2,w⟩

lemma Cut.take_light (p : Cut Z k a R c L P Q X Y) (v : Light Z (grid id R) c n F)
    (i : C ∈ P) (h : ∀ D ∈ Q, C.card ≤ D.card)
    (f : F ⊆ flat P) (g : G ⊆ flat Q) (e : Z.read s = F ∪ G) :
    ∃ t, Z.read t = (F \ C) ∪ G ∧ Match (viewAt Λ Q Y k) t s := by
  obtain ⟨u,l,r⟩ := representative_inter v (p.left.closed i f)
  refine ⟨s ⊻ u,?_,fun x m => by simp [(r.avoid (p.shield i h)) x m]⟩
  have q := p.across.mono f g
  have b : Disjoint ((F \ C) ∪ G) (F ∩ C) :=
    disjoint_union_left.mpr ⟨disjoint_sdiff_inter _ _,q.symm.mono_right inter_subset_left⟩
  have z : ((F \ C) ∪ G) ∪ (F ∩ C) = F ∪ G := by
    rw [union_right_comm,sdiff_union_inter]
  rw [Z.plus,l,e,← z,peel_right b]

/- The restoration and exchange steps are adapted from Gluing.Copy. -/
lemma Cut.restore_short (p : Cut Z k a R c L P Q X Y) (b : Copies Z Ω k a R c n) (loc : C ⊆ Ω) (w' : C.card ≤ n)
    (i : C ∈ P) (h : ∀ D ∈ Q, C.card ≤ D.card) (z : Room Λ C (c*C.card))
    (g : G ⊆ flat Q) (l : Z.read t = G)
    (m : Match (viewAt Λ (P.erase C) X k) t (Parity.zeros Λ))
    (q : Match (viewAt Λ Q Y k) t s) :
    Split Z G (viewAt Λ P X k) (viewAt Λ Q Y k) s := by
  rcases p.left.buffer _ i with u|u
  · exact ⟨t,l,(m.union (m.shrink (u.trans subset_union_right))).shrink inspect,q⟩
  obtain ⟨j,n,v,r,_⟩ := p.small i
  have w := p.shield i h
  have o : Disjoint (Z.read t) (hood Λ C (c*C.card)) := by
    rw [l]
    exact w.symm.mono_left
      (g.trans ((sub_hood (flat_sub p.right.sub)).trans subset_union_left))
  obtain ⟨a',e,f,t'⟩ := b C j loc n v w' z t o
  have o' := t'.avoid (p.bare i u)
  have r' := t'.avoid (w.mono_left (hood_mono r))
  refine ⟨t ⊻ a',by rw [Z.plus,e]; exact (symmDiff_bot _).trans l,?_,?_⟩
  · have d : Match (viewAt Λ (P.erase C) X k) (t ⊻ a') (Parity.zeros Λ) :=
      fun x y => by simp [m x y,o' x y]
    exact (d.union f.symm.diff).shrink inspect
  · exact fun x y => by simp [r' x y,q x y]

lemma Cut.peel_short (p : Cut Z k a R c L P Q X Y) (b : Copies Z Ω k a R c n) (loc : C ⊆ Ω) (w' : C.card ≤ n)
    (i : C ∈ P) (h : ∀ D ∈ Q, C.card ≤ D.card)
    (v' : Light Z (grid id R) c n F) (f : F ⊆ flat P) (g : G ⊆ flat Q)
    (ih : CanSplit Z (F \ C) G (viewAt Λ (P.erase C) X k) (viewAt Λ Q Y k)) :
    CanSplit Z F G (viewAt Λ P X k) (viewAt Λ Q Y k) := by
  intro s e
  rcases (viewAt Λ Q Y k).eq_empty_or_nonempty with u|⟨y,j⟩
  · have t : G = ∅ := Subset.antisymm (u ▸
      show G ⊆ viewAt Λ Q Y k from
        g.trans ((sub_hood (flat_sub p.right.sub)).trans subset_union_left)) (empty_subset _)
    rw [u,t]
    exact ⟨Parity.zeros _,Z.zero,fun _ _ => rfl,fun _ v => (notMem_empty _ v).elim⟩
  have y' : y ∈ Λ := window_sub p.right.inside j
  have z : Room Λ C (c*C.card) := ⟨y,y',fun x m n => disjoint_left.mp (p.shield i h)
    (mem_hood.mpr ⟨y',x,m,n⟩) j⟩
  obtain ⟨s',l,q⟩ := p.take_light v' i h f g e
  obtain ⟨t,u,v,r⟩ := ih s' l
  exact p.restore_short b loc w' i h z g u v (r.trans q)

end Gibbs.Gluing
