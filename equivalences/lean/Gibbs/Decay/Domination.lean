import Gibbs.Decay.Amplitude
import Gibbs.Decay.ContinuousCost

/-! # Passing an integrated continuous cost to singular input -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

open Metric MeasureTheory
variable {R : ℝ → State μ} {f : Op μ → ℝ}

lemma cost_bound (S : State μ) (c : Continuous f) :
    ∃ C : ℝ, ∀ T : State μ, ‖f (T.eval sqrt)‖ ≤ C := by
  have i (T : State μ) : T.eval sqrt ∈ closedBall (0:Op μ) ‖unflat μ‖ := by
    rw [mem_closedBall,dist_zero_right]
    exact root_norm T
  obtain ⟨Y,_,h⟩ := (isCompact_closedBall (0:Op μ) ‖unflat μ‖).exists_isMaxOn
    ⟨_,i S⟩ c.norm.continuousOn
  exact ⟨_,fun T => h (i T)⟩

lemma integral_lim (g : Run L S R) (h : Stationary L B) (c : Continuous f) (t : ℝ) :
    Tendsto (fun a => ∫ s in (0:ℝ)..t, f (amp (fun x => mix B (R x) a) s))
      (𝓝[>] 0) (𝓝 (∫ s in (0:ℝ)..t, f (amp R s))) := by
  obtain ⟨C,b⟩ := cost_bound S c
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · filter_upwards [small_pos] with a k
    exact (c.comp (amp_cont (mix_run g h ⟨k.1.le,k.2⟩))).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ => b _
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun s _ => (c.tendsto _).comp (amp_mix R B s)

end Gibbs.Decay
