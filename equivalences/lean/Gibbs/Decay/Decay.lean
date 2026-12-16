import Gibbs.Decay.Orbit

/-! # A faithful-state production inequality suffices even for singular input and memory -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

variable [Nonempty μ]

def Pointwise (D : Energy μ) (L : Generator μ) (κ : Type) [Fintype κ] [DecidableEq κ]
    (α : ℝ) : Prop :=
  ∀ (η : State κ) (ρ : State (μ × κ)), η.Faithful → ρ.Faithful → ρ.Marginal η →
    α * ρ.entropy (D.gibbs.prod η) ≤
      Production.rate (amplify L κ) (D.gibbs.prod η) ρ

theorem extend {R : ℝ → State (μ × κ)}
    (g : Run (amplify L κ) ρ R) (m : ∀ s, 0 ≤ s → (R s).Marginal η)
    (w : Stationary L D.gibbs) (p : 0 ≤ t) (d : Pointwise D L κ α) :
    (R t).entropy (D.gibbs.prod η) ≤ exp (-α*t) * ρ.entropy (D.gibbs.prod η) := by
  obtain ⟨T,f⟩ := standard η
  have i := m 0 le_rfl
  rw [g.start] at i
  apply le_of_tendsto_of_tendsto (limit_mix D T (m t p))
    ((limit_mix D T i).const_mul (exp (-α*t)))
  filter_upwards [small_pos] with a k
  have e : a ∈ Icc 0 1 := ⟨k.1.le,k.2⟩
  have b := station_mem w T
  have r := mix_run g b e
  have h := fun s (l : 0 ≤ s) => mix_mem D.gibbs T (m s l) e
  have q := fun s => mix_faithful (D.gibbs.prod_faithful T D.faithful f) (R s) k
  exact along r p (run_cont D r h) (fun s _ => q s)
    fun s l => d _ _ (mix_faithful f η k) (q s) (h s l.1.le)

end Gibbs.Decay
