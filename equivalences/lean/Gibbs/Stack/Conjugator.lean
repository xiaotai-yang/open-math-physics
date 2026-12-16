import Gibbs.Stack.Pad
import Gibbs.Interchange.Action

/-! # The first exchange is an embedded involution fixing the reference -/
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
open Rotation Interchange
variable {V : Op (Block H × (spare d).V H.sites)} {τ : State ((spare d).V H.sites)}
lemma commutes_of_act (u : A ∈ unitary _) {X : Op μ} (e : Rotation.act A X = X) :
    Commute A X := by
  have i : Aᴴ * A = 1 := u.1
  have m := congrArg (· * A) e
  change A * X * Aᴴ * A = X * A at m
  rwa [Matrix.mul_assoc,i,Matrix.mul_one] at m

def Layers.flip (l : Layers H K) (V : Op (Block H × (spare d).V H.sites)) :
    Op (Block K) := l.disjoint.joint (change V)

lemma Layers.unit (l : Layers H K) (w : V ∈ unitary _) :
    l.flip V ∈ unitary _ := map_unitary _ (Interchange.unit w)

lemma Layers.herm (l : Layers H K) (V : Op (Block H × (spare d).V H.sites)) :
    (l.flip V)ᴴ = l.flip V := by
  erw [flip,←embed_star,Interchange.herm V]
  rfl

lemma Layers.involutive (l : Layers H K) (w : V ∈ unitary _) :
    l.flip V * l.flip V = 1 := by
  erw [flip,←map_mul,involution w,map_one]

lemma restrict_change {f : Op (ι × ι × κ) →⋆ₐ[ℂ] Op μ}
    {ρ : State μ} {σ : State ι} {η : State (ι × κ)}
    {Z : Op (ι × κ)} {T : Op κ}
    (r : Sees ρ f (σ.prod η)) (p : Alignment.Pure σ) (q : Alignment.Pure η)
    (u : Z ∈ unitary _) (e : Rotation.act Z η.mat = σ.mat ⊗ₖ T) :
    Commute (f (change Z)) ρ.mat := by
  have h := preserves_reference (Ω:=η.mat) (B:=σ.mat) (T:=T) u e
  have y := commutes_of_act (Interchange.unit u) h
  rw [← State.prod_mat] at y
  exact r.commutes (Patch.product_pure p q) y

lemma Layers.fixes (l : Layers H K) (v : Direct.Frame (origin d) V (reference H) τ C c) :
    Commute (l.flip V) (reference K).mat := by
  exact restrict_change (ι:=Block H) (κ:=(spare d).V H.sites) (μ:=Block K)
    (f:=l.disjoint.joint) (ρ:=reference K) (Z:=V) (T:=τ.mat) (σ:=reference H) (η:=(origin d).state H.sites) l.read (pure_purification H.target)
    ((origin d).pure _) v.unit v.out

end Gibbs.Stack
