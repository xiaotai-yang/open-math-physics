import Gibbs.Quantum.Dual
import Gibbs.Quantum.Memory
import Gibbs.CKG.Positive

/-!
# The exact sampler has a physical output for every input

All lists of seeds work for existence. Hermiticity of the seeds is used for
stationarity in the separate balance theorem.
-/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
namespace Gibbs

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The memory marginal always exists, independently of any choice of purification. -/
theorem State.has_marginal (ρ : State (ι × κ)) : ∃ η : State κ, ρ.Marginal η := by
  let T : Op κ →L[ℂ] Op (ι × κ) := LinearMap.toContinuousLinearMap
    { toFun := fun B => (1 : Op ι) ⊗ₖ B
      map_add' := fun _ _ => kronecker_add _ _ _
      map_smul' := fun _ _ => kronecker_smul _ _ _ }
  have hu : T 1 = 1 := one_kronecker_one
  have hp : ∀ B : Op κ, B.PosSemidef → 0 ≤ ρ.meanMap (T B) :=
    fun _ hB => ρ.mean_nonneg (PosSemidef.one.kronecker hB)
  obtain ⟨η, hη⟩ := state_of_positive (ρ.meanMap.comp T) (by simp [hu]) hp
  exact ⟨η, fun B => (hη B).symm⟩

namespace CKG
variable [Fintype μ] (D : Energy ι) (P : μ → Op ι)

theorem output (ρ : State ι) {t : ℝ} (ht : 0 ≤ t) :
    ∃ σ : State ι, Evolves (generator D P) t ρ σ :=
  positive_unital_output (positive D P ht) (flow_unital _ (unital D P) t) ρ

theorem output_memory (ρ : State (ι × κ)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ σ : State (ι × κ), Evolves (amplify (generator D P) κ) t ρ σ ∧
      ∀ η : State κ, ρ.Marginal η → σ.Marginal η := by
  have hp : Positive (flow (amplify (generator D P) κ) t) := by
    rw [flow_amplify]
    exact completely_positive D P ht
  have hu : flow (amplify (generator D P) κ) t 1 = 1 := by
    rw [← one_kronecker_one (m := ι) (n := κ), flow_tensor, flow_unital _ (unital D P)]
  obtain ⟨σ, hσ⟩ := positive_unital_output hp hu ρ
  exact ⟨σ, hσ, fun η hη => Evolves.marginal hσ (unital D P) hη⟩

end CKG
end Gibbs
