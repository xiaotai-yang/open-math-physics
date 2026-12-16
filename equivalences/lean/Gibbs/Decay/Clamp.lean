import Gibbs.Decay.Domination
import Gibbs.Decay.Primitive

/-! # Integrating along the positively parametrized path -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

variable {R : ℝ → State μ} {f : Op μ → ℝ}

lemma amp_integral (R : ℝ → State μ) (f : Op μ → ℝ) (p : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, f ((R s).eval sqrt)) =
      ∫ s in (0:ℝ)..t, f (amp R s) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le p]
  intro s l
  change f ((R s).eval sqrt) = f (amp R s)
  rw [amp,max_eq_right l.1]

lemma cost_run (g : Run L S R) (p : 0 ≤ t) (c : Continuous f)
    (k : ContinuousOn (fun s => (R s).entropy B) (Icc 0 t))
    (q : ∀ s, (R s).Faithful)
    (d : ∀ T : State μ, T.Faithful → f (T.eval sqrt) ≤ Production.rate L B T) :
    (∫ s in (0:ℝ)..t, f (amp R s)) ≤ S.entropy B - (R t).entropy B := by
  refine spent (f := f ∘ amp R) g p k (c.comp (amp_cont g)) (fun s _ => q s) ?_
  intro s l
  rw [Function.comp_apply,amp,max_eq_right l.1.le]
  exact d _ (q s)

end Gibbs.Decay
