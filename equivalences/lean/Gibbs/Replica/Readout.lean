import Gibbs.Replica.Retained
import Gibbs.Double.Distance
import Gibbs.Remote.Embedding

/-! # Pull a distant test back to the separating layer -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

variable {ι κ μ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype α] [DecidableEq α]
  {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ} {e : Op α →⋆ₐ[ℂ] Op μ}
  {D E : Energy μ} {X Y : Op μ} {δ ε : ℝ}

open Contraction Double

lemma send_pair (P : Channel j f) (ω : State μ) (U : Op ι) (B : Op μ) :
    (P.send (ω.onAlgebra f)).mean (f (j U)*B) = ω.mean (f (j U)*f (P.pull B)) := by
  rw [← map_mul,← State.onAlgebra_mean]
  simp only [State.mean,P.sent,← Matrix.mul_assoc,← P.right,← P.adjoint]

lemma readout [Nonempty μ] (P : Channel j f) (h : Layer j f e) (ω : State μ)
    (a : Within ω (P.send (ω.onAlgebra f)) ε) (b : Contraction.Remote j f X)
    (x : X.IsHermitian) (n : ‖X‖ ≤ 1) {Z : Op μ} (z : ‖Z‖ ≤ 1)
    (c : ∃ U, Z = f (j U)) :
    ∃ Y, Y.IsHermitian ∧ ‖Y‖ ≤ 1 ∧ ‖ω.mean (Z*X) - ω.mean (Z*e Y)‖ ≤ ε := by
  obtain ⟨Y,y,t⟩ := h.test P b x
  have p := (P.pull_bound x).trans n
  have q := (Gibbs.Remote.norm_of e (embed_hermitian e y))
  rw [← t] at q
  refine ⟨Y,y,q.trans ((embed_norm f _).trans p),?_⟩
  have l := (a.tests (Z*X)).trans (mul_le_of_le_one_right a.nonneg
    ((norm_mul_le _ _).trans (mul_le_one₀ z (norm_nonneg _) n)))
  obtain ⟨U,rfl⟩ := c
  rwa [send_pair,t] at l

end Gibbs.Replica
