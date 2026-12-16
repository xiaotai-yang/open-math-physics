import Gibbs.Decay.Integrating
import Gibbs.Ordered.Taylor
import Gibbs.Propagation.Trajectory

/-! # Lower supporting functions for relative entropy along a physical orbit -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

variable {R : ℝ → State μ}

structure Run (L : Generator μ) (S : State μ) (R : ℝ → State μ) : Prop where
  start : R 0 = S
  map : ∀ t : ℝ, 0 ≤ t → Evolves L t S (R t)

def support (L : Generator μ) (S T B : State μ) (s : ℝ) :=
  (S.mean (flow L s (T.eval log - B.eval log))).re

lemma support_at (g : Run L S R) (p : 0 ≤ t) (B : State μ) :
    support L S (R t) B t = (R t).entropy B := (congrArg Complex.re (g.map t p _)).symm

lemma support_le (g : Run L S R) (p : 0 ≤ t) (q : T.Faithful) (B : State μ) :
    support L S T B t ≤ (R t).entropy B := by
  have h := (R t).entropy_nonneg T q
  rw [support,←g.map t p _,State.entropy,State.mean_diff,Complex.sub_re,
    State.mean_diff,Complex.sub_re]
  rw [State.entropy,State.mean_diff,Complex.sub_re] at h
  linarith

lemma support_has (g : Run L S R) (p : 0 ≤ t) (B : State μ) :
    HasDerivAt (support L S (R t) B) (-Production.rate L B (R t)) t := by
  rw [Production.rate,neg_neg,g.map t p]
  let A := (R t).eval log - B.eval log
  have c : Commute L (flow L t) := Ordered.evo_comm _ _
  have v := DFunLike.congr_fun c.eq A
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply] at v
  have h := observed_deriv L S.meanMap A t
  rw [v] at h
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem along (g : Run L S R) (p : 0 ≤ t)
    (c : ContinuousOn (fun s => (R s).entropy B) (Icc 0 t))
    (r : ∀ s ∈ Ioc 0 t, (R s).Faithful)
    (d : ∀ s ∈ Ioc 0 t, α * (R s).entropy B ≤ Production.rate L B (R s)) :
    (R t).entropy B ≤ exp (-α*t) * S.entropy B := by
  have h := integrating (α := α) p c
  rw [←g.start]
  apply h
  intro s k
  exact ⟨_,_,support_has g k.1.le B,by rw [neg_neg]; exact d s k,support_at g k.1.le B,
    fun _ i => support_le g i.1 (r s k) B⟩

end Gibbs.Decay
