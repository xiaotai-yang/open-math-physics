import Gibbs.Cascade.Placed
import Gibbs.Interchange.Geometry

/-! # The bare transposition is strictly local in the stack -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cascade
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack Sandwich Direct
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {A : Op μ} {F : Family d}
variable {W Y Z : Op (D.V Λ)} {N : ℕ}
  {f g : Op (D.V Λ) →⋆ₐ[ℂ] Op (D.V Λ)}

open Interchange
lemma swap_range (D G : Layout d) (Λ : Region d) :
    Range (D.pair (D.pair G)) (Λ:=Λ) (transposer (D.V Λ) (G.V Λ)) 0 := by
  refine ⟨trans_unit,unchanged D G Λ,?_⟩
  erw [trans_herm (μ:=D.V Λ) (κ:=G.V Λ)]
  exact unchanged D G Λ

lemma split_change {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op (ι × κ) →⋆ₐ[ℂ] Op μ}
    (h : Together f g) (Z : Op (ι × κ)) :
    h.joint (change Z) = (g Z)ᴴ * h.joint (transposer ι κ) * g Z := by
  rw [Interchange.change,back,map_mul,map_mul,embed_star,mounted,right_test,h.right]

lemma bare (l : Layers H K) (v : Cutoff d N p C c) :
    Both (Layout.data (d+1)) (Λ:=K.sites)
      (l.disjoint.joint (transposer (Block H) ((Stack.spare d).V H.sites))) p (gain N p) := by
  have j := (join l.first l.second).reach
    (swap_range (Layout.data d) (Stack.spare d) H.sites) v.big (Nat.zero_le N)
  exact strict j le_rfl v.one p

end Gibbs.Cascade
