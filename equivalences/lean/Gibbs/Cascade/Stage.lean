import Gibbs.Cascade.Permutation

/-! # Both directions of the prepared exchange have uniform moments -/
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
variable {V : Op (Block H × (Stack.spare d).V H.sites)} {τ : State ((Stack.spare d).V H.sites)}

def cost (N p : ℕ) := gain N p * gain N p * gain N p
lemma cost_positive (N p : ℕ) : 0 < cost N p :=
  mul_pos (mul_pos (positive _ _) (positive _ _)) (positive _ _)

theorem control (l : Layers H K) (v : Direct.Frame (origin d) V (reference H) τ C c)
    (h : Cutoff d N p C c) :
    Both (Layout.data (d+1)) (Λ:=K.sites) (l.flip V) p (cost N p) := by
  have j : Stack.width d ≤ N := by have := h.big;omega
  have y := embedded l.second j v.unit v.quasi h
  have e : l.flip V =
      (l.second.map V)ᴴ * l.disjoint.joint (transposer (Block H) ((Stack.spare d).V H.sites)) *
      l.second.map V :=
    split_change (ι:=Block H) (κ:=(Stack.spare d).V H.sites) l.disjoint V
  rw [e]
  exact (y.adjoint.compose (bare l h)).compose y

end Gibbs.Cascade
