import Gibbs.Pairs.Swap

/-! # A swap inside commuting subalgebras -/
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

lemma captured (h : Together f g) (p : Alignment.Pure τ)
    (l : Sees ρ f τ) (r : Sees ρ g τ) :
    h.joint (exchange ι) * ρ.mat = ρ.mat := by
  have e := Idle.captured (S:=ρ) (f:=h.joint) (Patch.product_pure p p) (l.pair r p h)
  calc
    _ = h.joint (exchange ι) * (h.joint (τ.prod τ).mat * ρ.mat) := by rw [e]
    _ = _ := by rw [←Matrix.mul_assoc,←map_mul,fixes p,e]

lemma flip (h : Together f g) (A : Op ι) :
    back (h.joint (exchange ι)) (f A) = g A := by
  rw [←h.left A,back_map,moves,h.right]

lemma localize {f g : Op ι →⋆ₐ[ℂ] Op (Patch.Rep Λ)}
    (h : Together f g) (l : ∀ A, Here i (f A)) (r : ∀ A, Here i (g A))
    (A : Op (ι × ι)) : Here i (h.joint A) := by
  induction A using tensor_induction with
  | zero => rw [map_zero];exact Local.zero _ _
  | add A B x y => rw [map_add];exact x.add y
  | tensor A B => rw [Together.test];exact (l A).mul (r B)

end Gibbs.Pairs
