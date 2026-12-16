import Gibbs.Gluing.Remove

/-! # Restore the readings on a peeled cluster without disturbing either remaining window -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Polymer Gibbs.Bicolor
open scoped Classical symmDiff
namespace Gibbs.Gluing
variable {d k a c R L r j : ℕ} {Λ A B C D X Y F G : Region d}
  {P Q U V : Finset (Region d)} {x y : Site d} {Z : Code Λ} {s t u : Bits Λ}
local infixl:64 " ⊻ " => combine

lemma Cut.restore (p : Cut Z k a R c L P Q X Y) (b : Repair Z k a R c)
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
  obtain ⟨a',e,f,t'⟩ := b.copy C j n v z t o
  have o' := t'.avoid (p.bare i u)
  have r' := t'.avoid (w.mono_left (hood_mono r))
  refine ⟨t ⊻ a',by rw [Z.plus,e]; exact (symmDiff_bot _).trans l,?_,?_⟩
  · have d : Match (viewAt Λ (P.erase C) X k) (t ⊻ a') (Parity.zeros Λ) :=
      fun x y => by simp [m x y,o' x y]
    exact (d.union f.symm.diff).shrink inspect
  · exact fun x y => by simp [r' x y,q x y]

lemma Cut.peel (p : Cut Z k a R c L P Q X Y) (b : Repair Z k a R c)
    (i : C ∈ P) (h : ∀ D ∈ Q, C.card ≤ D.card)
    (f : F ⊆ flat P) (g : G ⊆ flat Q)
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
  obtain ⟨s',l,q⟩ := p.remove b i h z f g e
  obtain ⟨t,u,v,r⟩ := ih s' l
  exact p.restore b i h z g u v (r.trans q)


end Gibbs.Gluing
