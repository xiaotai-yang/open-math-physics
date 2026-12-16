import Gibbs.Pairs.Network

/-! # All source sites are exchanged and every other index contributes identity -/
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

def gates (l : Layers H K) (u : K.sites) : Op (Block K) :=
  if h : u.val ∈ Src H then swap (distinct l h) else 1

def matching (l : Layers H K) : Network K (Stack.width d) where
  area u := edge H u.val
  around := edge_subset l
  disjoint := edge_disjoint H
  gate := gates l
  unit u := by
    unfold gates
    split
    · exact swap_unit _
    exact one_mem _
  herm u := by
    unfold gates
    split
    · exact swap_herm _
    exact conjTranspose_one
  fixed u := by
    unfold gates
    split
    · rename_i h
      exact swap_fixed l _ (src_idle l h) (dst_idle l (lands h))
    exact Matrix.one_mul _
  localize u := by
    unfold gates
    split
    · rename_i h
      exact swap_local _ _ (mem_edge.mpr ⟨h,.inl rfl⟩) (mem_edge.mpr ⟨h,.inr rfl⟩)
    exact Stack.identity _ _

lemma carry (l : Layers H K) (h : u.val ∈ Src H) {A : Op (Block K)}
    (t : Here (singleton_subset_iff.mpr u.property) A) :
    Here l.dst (back ((matching l).gate u) A) := by
  change Here l.dst (back (gates l u) A)
  rw [gates,dif_pos h]
  exact (swap_move (distinct l h) t).up (singleton_subset_iff.mpr (lands h)) _

end Gibbs.Pairs
