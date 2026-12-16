import Gibbs.Lift.Path
import Gibbs.Decay.Energy

/-! # The exact CKG lift with arbitrary memory, from the given initial state -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Lift
open Alignment CkgGap Double Production Binning
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {L : Generator μ} {A B C P X Y G : Op μ} {V : ι → Op μ}
  {M N Z : Op (μ × μ)}

variable {d : ℕ}

theorem exact_sampler (H : Sample d) :
    ∃ T, Doubled H.energy H.sampler T :=
  sampler H.energy (onsite_hermitian H.sites)

theorem trajectory (H : Sample d) [Nonempty κ] (S : State (H.Space × κ)) {η : State κ}
    (m : S.Marginal η) :
    ∃ T R, Doubled H.energy H.sampler T ∧
      Decay.Run (amplify T κ) (initial S) R ∧
      ∀ t : ℝ, 0 ≤ t → Evolves (amplify H.sampler κ) t S (physical (R t)) ∧
        (physical (R t)).Marginal η ∧
        ∃ Y : Matrix (H.Space × κ) (H.Space × ((H.Space × H.Space) × κ)) ℂ,
          Amplitude (R t) Y ∧ (physical (R t)).mat = Y*Yᴴ := by
  obtain ⟨T,h⟩ := exact_sampler H
  obtain ⟨R,k⟩ := h.run (initial S)
  refine ⟨T,R,h,k,fun t a => ?_⟩
  have u := h.reproduces (k.map t a)
  obtain ⟨Y,w⟩ := purify (R t)
  exact ⟨u,u.marginal H.unital m,Y,w,w.physical⟩

end Gibbs.Lift
