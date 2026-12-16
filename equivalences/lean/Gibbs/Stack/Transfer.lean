import Gibbs.Stack.Conjugator
import Gibbs.Contract.Transform

/-! # Conjugation moves the original algebra into the second register -/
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
lemma mirror {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op (ι × κ) →⋆ₐ[ℂ] Op μ}
    (h : Together f g) {Z : Op (ι × κ)} (w : Z ∈ unitary _) (X : Op ι) :
    ∃ Y, back (h.joint (change Z)) (f X) = g Y := by
  refine ⟨back Z (leftOp ι κ X),?_⟩
  have m : back (change Z) (leftOp ι (ι × κ) X) = mounted (back Z (leftOp ι κ X)) := by
    rw [←Contract.primitive w,back,Rotation.act,Interchange.herm]
  rw [←h.left X,back_map,m,mounted,right_test,h.right]

lemma Layers.move (l : Layers H K) (w : V ∈ unitary _) {X : Op (Block K)}
    (t : Here l.copy.incl X) : Here l.src (back (l.flip V) X) := by
  obtain ⟨A,_,a⟩ := reverse l.copy.incl (Subset.refl _) t
  have e : l.first.map A = X := a
  obtain ⟨Y,r⟩ := mirror (ι:=Block H) (κ:=(spare d).V H.sites) l.disjoint w A
  rw [←e,Layers.flip]
  erw [r]
  exact l.second.range Y

end Gibbs.Stack
