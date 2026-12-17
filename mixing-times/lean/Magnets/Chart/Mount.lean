import Magnets.Chart.Links

/-! # Lifting a drawing to the final physical routing problem -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

namespace Chiral
namespace Tile
namespace Chart

open AxisOrder Tiny
variable {n k N : ℕ} {t u a x y : Site 2} {s s' : Slot} {b b' : Bool}
  {Λ : Region 2}

variable [Nonempty Λ] {i j : Λ}

variable {F : Λ → Finset Λ}

variable {G : Λ → Λ → Prop} {J : Λ → Finset Λ} {c : Cells Λ (box 2 n)}

structure Mounted (c : Cells Λ (box 2 n)) (a : Site 2) : Prop where
  inside : ∀ t ∈ tiles n, ∀ s, ∀ i ∈ foot Λ a t s, i.val ∈ c.blocks (box 2 n)
  free : ∀ t ∈ tiles n, ∀ s, ∀ i ∈ foot Λ a t s, i.val ∉ c.pins
  localize : ∀ t ∈ tiles n, ∀ s, ∀ i ∈ foot Λ a t s, home c i = home c (device Λ a t s)

namespace Mounted
variable (p : Mounted c a)
include p
lemma placed : Placed c (all (tiles n) (device Λ a)) := by
  constructor
  · intro i h
    obtain ⟨_,k,s,rfl⟩ := member h
    exact p.free _ k s _ (root_mem _)
  intro i h
  obtain ⟨_,k,s,rfl⟩ := member h
  exact p.inside _ k s _ (root_mem _)

lemma cover (m : Marked Λ a n F) :
    Placed c (expand (all (tiles n) (device Λ a)) F) := by
  constructor
  · intro i h
    obtain ⟨j,t,g⟩ := mem_biUnion.mp h
    obtain ⟨u,k,s,rfl⟩ := member t
    rw [m _ k _] at g
    exact p.free _ k _ _ g
  intro i h
  obtain ⟨j,t,g⟩ := mem_biUnion.mp h
  obtain ⟨u,k,s,rfl⟩ := member t
  rw [m _ k _] at g
  exact p.inside _ k _ _ g

lemma drawn (f : Fits Λ a n) (m : Marked Λ a n F) :
    Drawn c (tiles n) (device Λ a) (netgraph Λ a n F) := by
  refine ⟨middle_edges,fun _ t => m.diagram f t,F,⟨p.cover m,?_,?_,?_⟩,?_,middle_reaches⟩
  · intro i h
    obtain ⟨_,k,s,rfl⟩ := member h
    rw [m _ k _];exact root_mem _
  · intro i h j k d
    obtain ⟨u,H,x,rfl⟩ := member h
    obtain ⟨v,K,y,rfl⟩ := member k
    rw [m _ H,m _ K]
    refine disjoint_left.mpr fun w e t => ?_
    obtain ⟨rfl,rfl⟩ := f.foot_unique H K e t
    exact d rfl
  · intro i h j k
    obtain ⟨_,t,s,rfl⟩ := member h
    rw [m _ t _] at k
    exact p.localize _ t _ _ k
  intro i h
  obtain ⟨_,t,s,rfl⟩ := member h
  rw [m _ t _];exact f.tract t s

end Mounted
end Chart
end Tile
end Chiral
end Magnets
