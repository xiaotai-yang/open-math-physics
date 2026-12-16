import Gibbs.Decay.Integral
import Gibbs.Decay.Complete

/-! # Integrated CKG energy at arbitrary input rank -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

open Production
variable {d : ℕ}

theorem trajectory (H : Sample d) {ρ : State (H.Space × κ)} {R : ℝ → State (H.Space × κ)}
    (g : Run (amplify H.sampler κ) ρ R) (m : ∀ s, 0 ≤ s → (R s).Marginal η) (p : 0 ≤ t) :
    π * (∫ s in (0:ℝ)..t, withMemory H ((R s).eval sqrt)) ≤
      ρ.entropy (H.target.prod η) - (R t).entropy (H.target.prod η) := by
  rw [←intervalIntegral.integral_const_mul]
  exact integrate (D := H.energy) (f := fun Y => π * withMemory H Y)
    g m H.stationary p (continuous_const.mul (memory_cont H))
    (fun _ _ b q => Production.complete H b q)

theorem integrated (H : Sample d) {ρ : State (H.Space × κ)} (m : ρ.Marginal η) :
    ∃ R : ℝ → State (H.Space × κ), Run (amplify H.sampler κ) ρ R ∧
      ∀ t : ℝ, 0 ≤ t → (R t).Marginal η ∧
      π * (∫ s in (0:ℝ)..t, withMemory H ((R s).eval sqrt)) ≤
        ρ.entropy (H.target.prod η) - (R t).entropy (H.target.prod η) := by
  obtain ⟨R,g,h⟩ := orbit H.energy (onsite H.sites) m
  exact ⟨R,g,fun t i => ⟨h t i,trajectory H g h i⟩⟩

end Gibbs.Decay
