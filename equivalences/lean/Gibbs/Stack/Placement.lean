import Gibbs.Stack.Site
import Gibbs.Stack.Slab

/-! # A register occupying whole vertical columns over its logical sites -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Stack
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {N : Op (Patch.Rep Λ)} {W : Op (D.V Λ)}

lemma slab_mono (i : I ⊆ Λ) : slab I s m ⊆ slab Λ s m := by
  intro z t
  obtain ⟨k,a,b,x,g,rfl⟩ := member.mp t
  exact member.mpr ⟨k,a,b,x,i g,rfl⟩

lemma floor_mem (h : z ∈ slab Λ s m) : base z ∈ Λ := by
  obtain ⟨i,_,_,x,g,rfl⟩ := member.mp h
  simpa using g

lemma lift_inside (h : slab Λ s 1 ⊆ Q) : Λ.map (slice d s) ⊆ Q := by rwa [one] at h

structure Placement (D : Layout d) (Λ : Region d) (Q : Region (d+1)) (s m : ℕ) where
  inside : slab Λ s m ⊆ Q
  map : Op (D.V Λ) →⋆ₐ[ℂ] Op (Patch.Rep Q)
  direct : ∀ {I : Region d} {i : I ⊆ Λ} {A : Op (D.V Λ)}, Local D i A →
    Here ((slab_mono i).trans inside) (map A)
  cover : ∀ {z} (u : z ∈ slab Λ s m) {Y}, Here (singleton_subset_iff.mpr (inside u)) Y →
    ∃ A, Local D (singleton_subset_iff.mpr (floor_mem u)) A ∧ map A = Y

lemma Placement.range (l : Placement D Λ Q s m) (A : Op (D.V Λ)) :
    Here l.inside (l.map A) := l.direct (LocalTest.full _ _)

lemma compatible (l : Placement D Λ Q s m) (g : Placement G Λ Q (s+m) k) :
    Together l.map g.map := fun A B => (l.range A).commutes (g.range B) (disjoint Λ le_rfl)


end Gibbs.Stack
