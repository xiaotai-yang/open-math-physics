import Gibbs.Gluing.Erase

/-! # The deleted defects have a representative invisible on the far window -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Polymer Gibbs.Bicolor
open scoped Classical symmDiff
namespace Gibbs.Gluing
variable {d k a c R L r j : ℕ} {Λ A B C D X Y F G : Region d}
  {P Q U V : Finset (Region d)} {x y : Site d} {Z : Code Λ} {s t u : Bits Λ}
local infixl:64 " ⊻ " => combine

lemma Cut.isolated (p : Cut Z k a R c L P Q X Y) (i : C ∈ P)
    (h : ∀ D ∈ Q, C.card ≤ D.card) (f : F ⊆ flat P) (g : G ⊆ flat Q)
    (e : Z.read s = F ∪ G) : Z.read s ∩ hood Λ C R ⊆ C := by
  have w := (p.small i).2.2.2.2
  have y := p.shield i h
  intro x j
  obtain ⟨m,r⟩ := mem_inter.mp j
  by_contra a'
  rw [e] at m
  rcases mem_union.mp m with t|t
  · exact disjoint_left.mp (disjoint (p.left.space i) le_rfl)
      r (next_sub f (mem_sdiff.mpr ⟨t,a'⟩))
  · exact disjoint_left.mp y (hood_mono w r)
      (mem_union_left _ (sub_hood (flat_sub p.right.sub) (g t)))

lemma Cut.remove (p : Cut Z k a R c L P Q X Y) (b : Repair Z k a R c)
    (i : C ∈ P) (h : ∀ D ∈ Q, C.card ≤ D.card) (z : Room Λ C (c*C.card))
    (f : F ⊆ flat P) (g : G ⊆ flat Q) (e : Z.read s = F ∪ G) :
    ∃ t, Z.read t = (F \ C) ∪ G ∧ Match (viewAt Λ Q Y k) t s := by
  obtain ⟨j,n,v,_⟩ := p.small i
  obtain ⟨u,l,r⟩ := b.remove C j n v z s (p.isolated i h f g e)
  refine ⟨s ⊻ u,?_,fun x m => by simp [(r.avoid (p.shield i h)) x m]⟩
  rw [Z.plus,l,
    show Z.read s ∆ (Z.read s ∩ C) = Z.read s \ C by
      simpa only [sdiff_union_inter] using peel_right (disjoint_sdiff_inter (Z.read s) C)]
  rw [e]
  ext x
  have a : x ∈ G → x ∉ C := fun m q =>
    disjoint_left.mp p.across (mem_flat.mpr ⟨C,i,q⟩) (g m)
  simp only [mem_union,mem_sdiff]
  tauto


end Gibbs.Gluing
