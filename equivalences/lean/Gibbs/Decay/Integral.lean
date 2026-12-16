import Gibbs.Decay.Perturbed


/-! # A general integrated estimate with no rank assumption -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

variable [Nonempty μ] {R : ℝ → State (μ × κ)} {f : Op (μ × κ) → ℝ}

theorem integrate (g : Run (amplify L κ) ρ R) (m : ∀ s, 0 ≤ s → (R s).Marginal η)
    (w : Stationary L D.gibbs) (p : 0 ≤ t) (c : Continuous f)
    (d : ∀ (T : State κ) (S : State (μ × κ)), T.Faithful → S.Faithful →
      f (S.eval sqrt) ≤ Production.rate (amplify L κ) (D.gibbs.prod T) S) :
    (∫ s in (0:ℝ)..t, f ((R s).eval sqrt)) ≤
      ρ.entropy (D.gibbs.prod η) - (R t).entropy (D.gibbs.prod η) := by
  obtain ⟨T,b⟩ := standard η
  have i := m 0 le_rfl
  rw [g.start] at i
  rw [amp_integral R f p]
  exact le_of_tendsto_of_tendsto (integral_lim g (station_mem w T) c t)
    ((limit_mix D T i).sub (limit_mix D T (m t p)))
    (small_pos.mono fun _ k => perturbed g m w p c d b k)

end Gibbs.Decay
