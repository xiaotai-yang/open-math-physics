import Gibbs.Stack.Destination

/-! # An arbitrary local test is placed on the projection of its support -/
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

def down (Λ : Region d) (U : Region (d+1)) : Region d := Λ ∩ U.image base

lemma down_sub : down Λ U ⊆ Λ := inter_subset_left

lemma down_small (h : Small U n) : Small (down Λ U) n := by
  intro x v y t
  obtain ⟨z,u,rfl⟩ := mem_image.mp (mem_inter.mp v).2
  obtain ⟨w,a,rfl⟩ := mem_image.mp (mem_inter.mp t).2
  exact horizontal (h z u w a)

lemma idle {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} (i : I ⊆ Λ) (h : Fixed f A) :
    Placed D f i A := by
  have v := Placed.term (identity D i) h
  rwa [map_one,Matrix.one_mul] at v

lemma Closed.placed (f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ) (i : I ⊆ Λ) :
    Closed (Placed D f i) where
  scalar z := idle i fun _ => (Commute.one_left _).smul_left z
  plus _ _ a b := .add a b
  times _ _ a b := LocalTest.times a b

lemma Placement.placed (l : Placement D Λ Q s m) {j : U ⊆ Q} {X}
    (t : Here j X) : Placed D l.map (down_sub : down Λ U ⊆ Λ) X := by
  refine (Closed.placed _ _).doubled ?_ t
  intro z v Y a
  by_cases g : z ∈ slab Λ s m
  · obtain ⟨A,b,rfl⟩ := l.cover g a
    apply Refinement.placed
    exact b.up (singleton_subset_iff.mpr
      (mem_inter.mpr ⟨floor_mem g,mem_image_of_mem _ v⟩)) down_sub
  exact idle _ fun X => a.commutes (l.range X) (disjoint_singleton_left.mpr g)

end Gibbs.Stack
