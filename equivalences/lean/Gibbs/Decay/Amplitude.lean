import Gibbs.Decay.Root
import Gibbs.Decay.Orbit

/-! # Continuity in time and in the weight of the faithful component -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

variable {R : ℝ → State μ}

def amp (R : ℝ → State μ) (t : ℝ) := (R (max 0 t)).eval sqrt

lemma op_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → E →L[ℂ] E) (c : Continuous f) (t : ℝ) :
    Continuous (fun u => 2*‖f u - f t‖) := continuous_const.mul (c.sub continuous_const).norm

lemma amp_cont (g : Run L S R) : Continuous (amp R) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have d : Continuous (fun u : ℝ => 2*‖flow L u - flow L (max 0 t)‖) :=
    op_cont (flow L) (flow_cont L) (max 0 t)
  have c : Continuous (fun s : ℝ => 2*‖flow L (max 0 s)-flow L (max 0 t)‖) :=
    d.comp (continuous_const.max continuous_id)
  have e := c.tendsto t
  simp only [sub_self,ContinuousLinearMap.opNorm_zero,mul_zero] at e
  exact root_limit (R := fun s => R (max 0 s)) e (Eventually.of_forall fun s =>
    variation g (le_max_left _ _) (le_max_left _ _))

lemma amp_mix (R : ℝ → State μ) (T : State μ) (t : ℝ) :
    Tendsto (fun a => amp (fun s => mix T (R s) a) t) (𝓝[>] 0) (𝓝 (amp R t)) := by
  have e : Tendsto (fun a => 2*a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (2:ℝ)
  exact root_limit (R := mix T (R (max 0 t))) e (small_pos.mono fun _ i =>
    change _ _ ⟨i.1.le,i.2⟩)

end Gibbs.Decay
