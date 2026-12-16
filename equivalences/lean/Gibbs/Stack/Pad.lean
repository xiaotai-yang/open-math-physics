import Gibbs.Stack.Layers

/-! # One open cube can hold all three registers -/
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

lemma enclose (h : IsCube Λ) (n : ℕ) :
    ∃ Q, IsCube Q ∧ slab Λ 0 n ⊆ Q := by
  obtain ⟨u,r,rfl⟩ := h
  refine ⟨cube (lift 0 u) (r+n),⟨_,_,rfl⟩,?_⟩
  intro z a
  obtain ⟨i,_,b,x,c,rfl⟩ := member.mp a
  apply mem_cube.mpr
  intro j
  cases j using Fin.cases with
  | zero =>
    rw [height,height];omega
  | succ j =>
    have e := mem_cube.mp c j
    change base (lift 0 u) j ≤ base (lift i x) j ∧
      base (lift i x) j ≤ base (lift 0 u) j + ((r+n : ℕ) : ℤ)
    rw [foot,foot];omega

lemma pad (H : Sample d) :
    ∃ (Q : Region (d+1)) (u : IsCube Q), Layers H (pack H (slice d 0) u) := by
  obtain ⟨Q,u,h⟩ := enclose H.cube (1+width d+width d)
  have i : H.sites.map (slice d 0) ⊆ Q := lift_inside ((sub (by omega)).trans h)
  exact ⟨Q,u,copy (metric d 0) i u,(sub (by omega)).trans h,(sub le_rfl).trans h⟩

lemma src_idle (l : Layers H K) : Src H ⊆ rest H K (slice d 0) := by
  apply subset_sdiff.mpr
  refine ⟨l.src,?_⟩
  rw [←one]
  exact (disjoint (s:=0) (m:=1) (k:=1) (r:=width d) H.sites le_rfl).symm

lemma dst_idle (l : Layers H K) : Dst H ⊆ rest H K (slice d 0) := by
  apply subset_sdiff.mpr
  refine ⟨l.dst,?_⟩
  rw [←one]
  exact (disjoint (s:=0) (m:=1) (k:=1+width d) (r:=width d) H.sites (by omega)).symm

end Gibbs.Stack
