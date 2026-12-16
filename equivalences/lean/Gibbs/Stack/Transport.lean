import Gibbs.Stack.Spectator

/-! # A horizontal range bound costs at most the thickness vertically -/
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

lemma slab_hood (l : Placement D Λ Q s m) (h : z ∈ slab Λ s m)
    (u : z ∈ U) (t : m ≤ n) (g : r ≤ n) :
    slab (hood Λ {base z} r) s m ⊆ hood Q U n := by
  intro y v
  obtain ⟨_,x,w,k⟩ := mem_hood.mp (floor_mem v)
  rw [mem_singleton.mp w] at k
  have a := height_mem h
  have b := height_mem v
  exact mem_hood.mpr ⟨l.inside (slab_mono hood_sub v),z,u,vertical (k.mono g)
    (by omega) (by omega)⟩

lemma Placement.transport (l : Placement D Λ Q s m) (w : W ∈ unitary _)
    (v : Travels D W r) (t : m ≤ n) (g : r ≤ n) :
    Travels (Layout.data (d+1)) (Λ:=Q) (l.map W) n := by
  intro U j A a
  let u := map_unitary l.map w
  erw [←Triple.pull_apply u]
  refine (Closed.direct _ _ _).doubled ?_ a
  intro z b Y y
  erw [Triple.pull_apply u Y]
  by_cases h : z ∈ slab Λ s m
  · obtain ⟨B,k,rfl⟩ := l.cover h y
    erw [back_map l.map W B]
    exact (l.direct (v _ k)).up (slab_hood l h b t g) _
  erw [back_fixed u ((l.range W).commutes y (disjoint_singleton_right.mpr h))]
  exact y.up (singleton_subset_iff.mpr (sub_hood j b)) _

lemma Placement.reach (l : Placement D Λ Q s m) (v : Range D W r)
    (t : m ≤ n) (g : r ≤ n) :
    Range (Layout.data (d+1)) (Λ:=Q) (l.map W) n := by
  refine ⟨map_unitary _ v.unit,l.transport v.unit v.pull t g,?_⟩
  erw [← embed_star l.map W]
  exact l.transport (Unitary.star_mem v.unit) v.push t g

end Gibbs.Stack
