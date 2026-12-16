import Gibbs.Register.Bell
import Gibbs.Register.Rotate

/-! # Initialize a pair of unused systems to purify a specified marginal -/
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

lemma supply [Nonempty ι] (f : Op (ι × ι) →⋆ₐ[ℂ] Op μ) {ρ : State μ}
    {η : State (ι × ι)} (p : Alignment.Pure η) (b : Within (ρ.onAlgebra f) η 0)
    (σ : State ι) :
    ∃ W : Op (ι × ι), W ∈ unitary _ ∧
      ∀ Y, ρ.mean (back (f W) (f (leftOp ι ι Y))) = σ.mean Y := by
  obtain ⟨W,u,h⟩ := rotate_to p (pure_purification σ)
  refine ⟨W,u,fun Y => ?_⟩
  have a := same_tests h (leftOp ι ι Y)
  rw [state_mean,purification_left] at a
  rw [back_map]
  have t := same_tests b (back W (leftOp ι ι Y))
  rw [State.onAlgebra_mean] at t
  exact t.trans a

end Register
end Gibbs
