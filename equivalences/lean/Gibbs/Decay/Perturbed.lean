import Gibbs.Decay.Clamp

/-! # The cost of a regularized trajectory -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

variable [Nonempty μ] {R : ℝ → State (μ × κ)} {f : Op (μ × κ) → ℝ}

lemma perturbed (g : Run (amplify L κ) ρ R) (m : ∀ s, 0 ≤ s → (R s).Marginal η)
    (w : Stationary L D.gibbs) (p : 0 ≤ t) (c : Continuous f)
    (d : ∀ (T : State κ) (S : State (μ × κ)), T.Faithful → S.Faithful →
      f (S.eval sqrt) ≤ Production.rate (amplify L κ) (D.gibbs.prod T) S)
    {T : State κ} (b : T.Faithful) (k : a ∈ Ioc (0:ℝ) 1) :
    (∫ s in (0:ℝ)..t, f (amp (fun x => mix (D.gibbs.prod T) (R x) a) s)) ≤
      (mix (D.gibbs.prod T) ρ a).entropy (D.gibbs.prod (mix T η a)) -
      (mix (D.gibbs.prod T) (R t) a).entropy (D.gibbs.prod (mix T η a)) := by
  have e : a ∈ Icc 0 1 := ⟨k.1.le,k.2⟩
  have r := mix_run g (station_mem w T) e
  have h := fun s (l : 0 ≤ s) => mix_mem D.gibbs T (m s l) e
  exact cost_run r p c (run_cont D r h)
    (fun s => mix_faithful (D.gibbs.prod_faithful T D.faithful b) (R s) k)
    (fun _ => d _ _ (mix_faithful b η k))

end Gibbs.Decay
