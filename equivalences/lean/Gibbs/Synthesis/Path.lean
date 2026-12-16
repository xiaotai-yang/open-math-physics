import Gibbs.Synthesis.Exact

/-! # The specified integral lift realizes every memory-extended trajectory -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Synthesis
open Alignment CkgGap Double Production Binning CKG
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {a : ι → ℝ} {R : Op ι} {D : Energy μ} {P : Op μ} {V : ι → Op μ}

variable {d : ℕ}

def sampler (H : Sample d) :=
  ∑ j, lifted H.energy (onsite H.sites j)

theorem doubled (H : Sample d) : Lift.Doubled H.energy H.sampler (sampler H) :=
  all _ _ (onsite_hermitian _)

theorem trajectory (H : Sample d) [Nonempty κ] (S : State (H.Space × κ)) {η : State κ}
    (m : S.Marginal η) :
    ∃ R, Decay.Run (amplify (sampler H) κ) (Lift.initial S) R ∧
      ∀ t : ℝ, 0 ≤ t → Evolves (amplify H.sampler κ) t S (Lift.physical (R t)) ∧
        (Lift.physical (R t)).Marginal η ∧
        ∃ Y : Matrix (H.Space × κ) (H.Space × ((H.Space × H.Space) × κ)) ℂ,
          Lift.Amplitude (R t) Y ∧ (Lift.physical (R t)).mat = Y*Yᴴ := by
  obtain ⟨R,k⟩ := (doubled H).run (Lift.initial S)
  refine ⟨R,k,fun t a => ?_⟩
  have u := (doubled H).reproduces (k.map t a)
  obtain ⟨Y,w⟩ := Lift.purify (R t)
  exact ⟨u,u.marginal H.unital m,Y,w,w.physical⟩

end Gibbs.Synthesis
