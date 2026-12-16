import Gibbs.SwapPath.Insert

/-! # Forward and backward evolution leave each edge algebra invariant -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.SwapPath
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack Pairs
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {R : Op μ} {t : ℝ} {B : Network H m} {u v : H.sites} {E : Finset H.sites}
  {L : Op (Block H)} {O : Op (D.V Λ)} {g : ℝ → Op (Block H)}

structure Guards (B : Network H m) (L : Op (Block H)) : Prop where
  unit : L ∈ unitary _
  inside : ∀ u, ∀ {X}, Here ((B.around u).trans hood_sub) X →
    Here ((B.around u).trans hood_sub) (back L X)
  away : ∀ {I : Region d} {i : I ⊆ H.sites} {Y}, Here i Y →
    (∀ u, Disjoint (B.area u) I) → back L Y = Y

lemma backward (h : Circuit B univ g) (t : ℝ) : Guards B (g t) := by
  refine ⟨h.unit t,?_,?_⟩
  · intro u X x
    rw [h.active t u (mem_univ _) x]
    exact (path_local (B.localize u) t).back x
  intro I i Y y a
  exact h.idle t y fun _ _ => a _

lemma onward (h : Circuit B univ g) (t : ℝ) : Guards B (g t)ᴴ := by
  refine ⟨Unitary.star_mem (h.unit t),?_,?_⟩
  · intro u X x
    have a := path_local (B.localize u) t
    have r : Here ((B.around u).trans hood_sub) (Rotation.act (path (B.gate u) t) X) :=
      (a.mul x).mul a.adjoint
    have e := h.active t u (mem_univ _) r
    rw [Direct.undo_act (unitary_path (projection (B.unit u) (B.herm u)) t)] at e
    have f := congrArg (Rotation.act (g t)) e
    rw [Rotation.undo (h.unit t)] at f
    rw [back,conjTranspose_conjTranspose,←Rotation.act,←f]
    exact r
  intro I i Y y a
  have e := congrArg (Rotation.act (g t)) ((backward h t).away y a)
  rw [Rotation.undo (h.unit t)] at e
  rw [back,conjTranspose_conjTranspose,←Rotation.act,←e]

end Gibbs.SwapPath
