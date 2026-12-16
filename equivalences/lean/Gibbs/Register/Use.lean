import Gibbs.Register.Fresh

/-! # Realizing a new gate on data and an initialized part of the auxiliary register -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Register
variable {μ κ ι ν γ ω : Type} [Fintype μ] [DecidableEq μ]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [Fintype ν] [DecidableEq ν] [Fintype γ] [DecidableEq γ] [Fintype ω] [DecidableEq ω]

variable {η : State ν} {U : Op (μ × ν)} {F : State μ → State μ}
  {j : Op γ →⋆ₐ[ℂ] Op ν} {L : Op (μ × κ)}

lemma Implements.gate (h : Implements η U F)
    (m : Op κ →⋆ₐ[ℂ] Op ν) (f : Op ι →⋆ₐ[ℂ] Op κ)
    (V : Op ν) (τ : State κ) (l : L ∈ unitary _)
    (w : ∃ A, mount μ f A = L) (a : Unused η U j) (u : U ∈ unitary _)
    (b : ∀ Y, ∃ Z, j Z = back V (m (f Y)))
    (k : ∀ Y, η.mean (back V (m (f Y))) = τ.mean (f Y)) :
    Implements η ((mount μ m L * rightOp μ ν V)*U) (applyGate τ l ∘ F) := by
  obtain ⟨Z,rfl⟩ := w
  intro ρ X
  have t := h.fresh (m.comp f) f V τ a u b k ρ (back Z (leftOp μ ι X))
  rw [← back_map,mount_left,← back_map,mount_left] at t
  rw [back_mul,back_mul,mount_comp,Function.comp_apply,applyGate,
    State.onAlgebra_mean,state_mean]
  exact t

end Register
end Gibbs
