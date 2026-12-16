import Gibbs.Cascade.Gain

/-! # Forward and backward propagation and its composition -/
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

structure Both (D : Layout d) {Λ : Region d} (W : Op (D.V Λ)) (p : ℕ) (b : ℝ) : Prop where
  unit : W ∈ unitary _
  pull : Controls D (Triple.pull unit) p b
  turn : Controls D (Triple.turn unit) p b

lemma Both.compose (v : Both D W p a) (w : Both D Y p b) :
    Both D (W*Y) p (a*b) := by
  refine ⟨mul_mem v.unit w.unit,?_,?_⟩
  · intro x q r A k t
    have h := (Controls.comp v.pull w.pull) k t
    rw [StarAlgHom.comp_apply,Triple.pull_apply,Triple.pull_apply] at h
    rw [Triple.pull_apply,back_mul]
    exact h
  intro x q r A k t
  have h := (Controls.comp w.turn v.turn) k t
  rw [StarAlgHom.comp_apply,Triple.turn_apply,Triple.turn_apply,mul_comm b a] at h
  rw [Triple.turn_apply,Rotation.act_mul]
  exact h

lemma Both.adjoint (v : Both D W p b) : Both D Wᴴ p b := by
  refine ⟨Unitary.star_mem v.unit,?_,v.pull⟩
  intro x q r A k t
  rw [Triple.pull_apply,back,conjTranspose_conjTranspose]
  exact v.turn k t

lemma accurate_exact (v : Range D W r) (l : r ≤ N) (p : ℕ) :
    Accurate D (Triple.pull v.unit) N p := by
  intro x m A h a
  refine ⟨_,(v.pull _ a).up (double_hood (by omega)) _,?_⟩
  rw [Triple.pull_apply,sub_self,norm_zero,zero_mul]
  exact norm_nonneg _

lemma strict (v : Range D W r) (l : r ≤ N) (i : 1 ≤ N) (p : ℕ) :
    Both D W p (gain N p) := by
  have y : Range D Wᴴ r := ⟨Unitary.star_mem v.unit,v.push,by rw [conjTranspose_conjTranspose];exact v.pull⟩
  have q : Controls D (Triple.pull y.unit) p (gain N p) := Accurate.controls (accurate_exact y l p) i
  refine ⟨v.unit,Accurate.controls (accurate_exact v l p) i,?_⟩
  intro x j a A b t
  have u := q b t
  rw [Triple.pull_apply,back,conjTranspose_conjTranspose] at u
  exact u

end Gibbs.Cascade
