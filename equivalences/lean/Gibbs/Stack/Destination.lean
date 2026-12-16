import Gibbs.Stack.Transfer
import Gibbs.Idle.Joint

/-! # The terminal condition reduces to swaps between two idle registers -/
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
lemma Layers.outside (l : Layers H K) (w : V ∈ unitary _) {X : Op (Block K)}
    (t : Here l.dst X) : back (l.flip V) X = X := by
  have m : Here (join l.first l.second).inside (l.flip V) :=
    (join l.first l.second).range _
  exact back_fixed (l.unit w) (m.commutes t
    (Stack.disjoint (s:=0) (m:=1+width d) (k:=1+width d) H.sites (by omega)))

lemma physical_local (i : I ⊆ Λ) (A : Op (Bits I)) : Here i (Lift.row (localOp i A)) := by
  refine ⟨A ⊗ₖ (1 : Op (Bits I)),?_⟩
  change tensorOp (localOp _) (localOp _) _ = Lift.row _
  rw [tensor_test,map_one,Lift.row,left_test]

def Delivers (l : Layers H K) (U : Op (Block K)) : Prop :=
  ∀ {X}, Here l.src X → Here l.dst (back U X)

lemma Layers.sends (l : Layers H K) (w : V ∈ unitary _) {U : Op (Block K)}
    (u : Delivers l U) (e : l.flip V * U * l.flip V ∈ unitary _) :
    Idle.Sends l.copy.incl e := by
  intro X
  have t := u (l.move w (physical_local l.copy.incl X))
  rw [Triple.pull_apply,back_mul,back_mul,l.outside w t]
  exact t.up (dst_idle l) _

end Gibbs.Stack
