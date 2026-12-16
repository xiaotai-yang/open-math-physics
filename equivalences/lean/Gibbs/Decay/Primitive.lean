import Gibbs.Decay.Support

/-! # Integrating a continuous lower bound on entropy production -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

open MeasureTheory

lemma primitive {f : ℝ → ℝ} (c : Continuous f) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in (0:ℝ)..s, f x) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem spent {R : ℝ → State μ} {f : ℝ → ℝ} (g : Run L S R) (p : 0 ≤ t)
    (c : ContinuousOn (fun s => (R s).entropy B) (Icc 0 t)) (k : Continuous f)
    (r : ∀ s ∈ Ioc 0 t, (R s).Faithful)
    (d : ∀ s ∈ Ioc 0 t, f s ≤ Production.rate L B (R s)) :
    (∫ s in (0:ℝ)..t, f s) ≤ S.entropy B - (R t).entropy B := by
  let F := fun s => ∫ x in (0:ℝ)..s, f x
  have j : Continuous F := continuous_iff_continuousAt.mpr fun s => (primitive k s).continuousAt
  have a : Supported (fun s => (R s).entropy B + F s) t := by
    intro s i
    refine ⟨_,_,(support_has g i.1.le B).add (primitive k s),?_,?_,fun v l => ?_⟩
    · linarith only [d s i]
    · exact congrArg (· + F s) (support_at g i.1.le B)
    · exact add_le_add_left (support_le g l.1 (r s i) B) _
  have u := compare p (c.add j.continuousOn) a
  simp only [Pi.add_apply,g.start,F,intervalIntegral.integral_same,add_zero] at u
  exact le_sub_iff_add_le'.mpr u

end Gibbs.Decay
