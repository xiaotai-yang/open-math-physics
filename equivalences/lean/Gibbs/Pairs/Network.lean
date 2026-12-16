import Gibbs.Pairs.Shift

/-! # A disjoint family of local involutions indexed by the host cube -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pairs
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {ρ : State μ} {τ : State ι} {σ : State κ}
  {f g : Op ι →⋆ₐ[ℂ] Op μ} {u v : K.sites} {w : Site (d+1)}

def edge (H : Sample d) (z : Site (d+1)) : Region (d+1) :=
  if z ∈ Src H then {z,shift z} else ∅

lemma mem_edge : w ∈ edge H z ↔ z ∈ Src H ∧ (w = z ∨ w = shift z) := by
  unfold edge
  split <;> simp_all

lemma edge_subset (l : Layers H K) (u : K.sites) :
    edge H u.val ⊆ Direct.each K.sites (Stack.width d) u.val := by
  intro y t
  obtain ⟨g,rfl|rfl⟩ := mem_edge.mp t
  · exact mem_hood.mpr ⟨u.property,_,mem_singleton_self _,near_self _ _⟩
  exact mem_hood.mpr ⟨l.dst (lands g),_,mem_singleton_self _,nearby _⟩

lemma edge_disjoint (H : Sample d) (h : u ≠ v) : Disjoint (edge H u.val) (edge H v.val) := by
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨i,c|c⟩ := mem_edge.mp a <;> obtain ⟨j,e|e⟩ := mem_edge.mp b
  · exact h (Subtype.ext (c.symm.trans e))
  · exact separate i j (c.symm.trans e)
  · exact separate j i (e.symm.trans c)
  exact h (Subtype.ext (shift_injective (c.symm.trans e)))

structure Network (K : Sample n) (m : ℕ) where
  area : K.sites → Region n
  around : ∀ u, area u ⊆ Direct.each K.sites m u.val
  disjoint : ∀ {u v}, u ≠ v → Disjoint (area u) (area v)
  gate : K.sites → Op (Block K)
  unit : ∀ u, gate u ∈ unitary _
  herm : ∀ u, (gate u)ᴴ = gate u
  fixed : ∀ u, gate u * (reference K).mat = (reference K).mat
  localize : ∀ u, Here ((around u).trans hood_sub) (gate u)

end Gibbs.Pairs
