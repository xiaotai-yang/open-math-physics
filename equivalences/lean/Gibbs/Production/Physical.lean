import Gibbs.Production.Scale
import Gibbs.Production.Sampler
import Gibbs.Rows.Energy

/-! # Entropy production dominates the full CKG patch energy -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

open CKG
variable {d : ℕ} {Λ : Region d}

lemma patch_trace (D : Energy (Bits Λ)) (A : Op (Bits Λ)) :
    -(trace ((wrap D.gibbs A)ᴴ * wrap D.gibbs (generator D (onsite Λ) A))).re =
      Rows.patch D Λ (wrap D.gibbs A) := by
  obtain ⟨C,h,k⟩ := rescale D (generator D (onsite Λ)) A
  rw [h,k,Rows.patch_full,Rows.total_energy D _ (onsite_hermitian Λ),Energy.quarter_inner]

lemma physical_mid (H : Sample d) {ρ : State H.Space} (p : ρ.Faithful) :
    mid H.sampler H.target ρ = Rows.patch H.energy H.sites (ρ.eval sqrt) := by
  have h := patch_trace H.energy (X H.energy.gibbs ρ (1/2))
  rw [mid_trace H.faithful p]
  rw [wrap_mid H.energy.gibbs p] at h
  exact h

theorem physical (H : Sample d) {ρ : State H.Space} (p : ρ.Faithful) :
    π * Rows.patch H.energy H.sites (ρ.eval sqrt) ≤ rate H.sampler H.target ρ := by
  rw [←physical_mid H p]
  exact ckg H.energy (onsite_hermitian H.sites) p

end Gibbs.Production
