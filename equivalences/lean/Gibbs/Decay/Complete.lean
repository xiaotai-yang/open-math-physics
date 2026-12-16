import Gibbs.Decay.Decay
import Gibbs.Tables.Model

/-! # Reduction of complete MLSI to faithful inputs at a single time -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

variable {d : ℕ} {ι : Type} [Fintype ι]

theorem pointwise_complete [Nonempty μ] (D : Energy μ) {P : ι → Op μ}
    (w : ∀ i, (P i).IsHermitian)
    (h : ∀ n : ℕ, Pointwise D (CKG.generator D P) (Fin n) α) :
    CompleteAt (CKG.generator D P) D.gibbs α := by
  intro n η ρ j t p
  obtain ⟨R,g,m⟩ := orbit D P j
  exact ⟨R t,g.map t p,m t p,extend g m (CKG.stationary D P w) p (h n)⟩

theorem complete (H : Sample d) (h : ∀ n : ℕ,
    Pointwise H.energy H.sampler (Fin n) α) :
    CompleteAt H.sampler H.target α :=
  pointwise_complete H.energy (onsite_hermitian H.sites) h

end Gibbs.Decay
