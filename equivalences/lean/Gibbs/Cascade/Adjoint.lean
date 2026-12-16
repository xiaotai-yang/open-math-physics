import Gibbs.Cascade.Cutoff

/-! # The truncation estimate is invariant under taking adjoints -/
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

lemma range_star (v : Range D W r) : Range D Wᴴ r :=
  ⟨Unitary.star_mem v.unit,v.push,by rw [conjTranspose_conjTranspose];exact v.pull⟩

lemma opposite (h : QuasiLocal D W C c) : QuasiLocal D Wᴴ C c := by
  intro m
  obtain ⟨V,u,a⟩ := h m
  refine ⟨Vᴴ,range_star u,?_⟩
  intro μ _ _ f I i A n t l
  have b := a f t l
  rw [embed_star,embed_star,Rotation.act,Rotation.act,back,back,conjTranspose_conjTranspose,
    conjTranspose_conjTranspose]
  exact b.symm

lemma forward (u : W ∈ unitary _) (v : Controls D (Triple.pull
    (show Wᴴ ∈ unitary _ from Unitary.star_mem u)) p b) :
    Controls D (Triple.turn u) p b := by
  intro x j a A k t
  have m := v k t
  rw [Triple.pull_apply,back,conjTranspose_conjTranspose] at m
  exact m

end Gibbs.Cascade
