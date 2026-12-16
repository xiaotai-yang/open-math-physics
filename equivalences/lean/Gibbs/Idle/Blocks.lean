import Gibbs.Idle.Joint

/-! # Memory blocks of an observable invariant under the idle resets -/
noncomputable section
open Finset Real MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Idle
open Alignment Purity CompactChange Double CkgGap Layer
variable {d n : ℕ} {H : Sample d} {K : Sample n} {φ : Site d ↪ Site n}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {C P A : Op μ} {W : Op (μ × μ)} {S : State μ}
  {z y : K.sites} {j : Axis} {t : ℝ} {ρ : State (H.Space × κ)} {σ : State κ}
  {R : State (Block K × κ)} {Ξ : ℝ → State (Block K × κ)}
  {Λ : Region n} {x : Λ}
open Rotation
open Register Remote Recovery
variable {I : Region n} {e : I ⊆ K.sites} {V : Op (Block K)} {v : V ∈ unitary _}

omit [DecidableEq μ] in
lemma expand (X : Op (μ × κ)) :
    X = ∑ a, ∑ b, blockMap a b X ⊗ₖ Matrix.single a b (1 : ℂ) := by
  apply block_ext
  intro a b
  simp [map_sum,blockMap_tensor,Matrix.single_apply,ite_and]

lemma reduce (e : I ⊆ K.sites) {R T : State (K.Space × κ)}
    (w : ∀ A B, R.mean (localOp e A ⊗ₖ B) = T.mean (localOp e A ⊗ₖ B))
    (X : Op (K.Space × κ)) (h : ∀ z ∈ extra K I, amplify (twirl z) κ X = X) :
    R.mean X = T.mean X := by
  have u (a b : κ) : Supported I (blockMap a b X) := by
    intro z f
    have q : twirl z (blockMap a b X) = blockMap a b X := by
      rw [←amplify_block,h z (extra_iff.mpr (mem_sdiff.mp f).2)]
    exact q ▸ twirl_central z _
  rw [expand X]
  change R.meanMap _ = T.meanMap _
  simp only [map_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  obtain ⟨A,m⟩ := Central.support (u a b) e
  rw [←m]
  exact w A _


end Gibbs.Idle
