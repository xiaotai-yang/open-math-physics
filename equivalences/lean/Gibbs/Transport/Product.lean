import Gibbs.Transport.Physical

/-! # Physical information is bounded by the entropy gain of decorrelation -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
lemma Ensemble.clear (p : Ensemble H j ρ) {ω : State p.μ}
    (g : Push (replace (onFactor p.e) (Marginals.sub ρ j)) p.D.gibbs ω) :
    Push (Pieces.clear ρ j) ρ (ω.onAlgebra p.f) := by
  intro A
  rw [State.onAlgebra_mean,g,replace_apply,←p.factor,reset_embed,
    ←p.physical,Pieces.clear,replace_apply]
  rfl

lemma Ensemble.decorrelate (p : Ensemble H j ρ) (a : ρ.Faithful) :
    ∃ σ, Push (Pieces.clear ρ j) ρ σ ∧ Marginals.info ρ I ≤
      (σ.mean H.energy.mat).re - (ρ.mean H.energy.mat).re := by
  obtain ⟨ω,g⟩ := (unital (onFactor p.e) (Marginals.sub ρ j)).process.output p.D.gibbs
  have o (Y : Op p.μ) (c : ∀ A, Commute Y (onFactor p.e A)) :
      ω.mean Y = p.D.gibbs.mean Y := by rw [g,fixed c]
  let σ := ω.onAlgebra p.f
  have w : Reads p.f ω σ := reads _ _
  have q := p.clear g
  have b : (Marginals.sub ρ j).Faithful := State.onAlgebra_faithful a _
  have h := (restrict_entropy p.f (State.covered_of_faithful _ _
    (keeps_positive p.D.faithful b g)) p.physical w).2
  refine ⟨σ,q,?_⟩
  rw [←Marginals.divergence q a,←p.energy w o]
  apply h.trans
  rw [cost p.read b g,←replacement_entropy g]
  have v := p.D.entropy_formula p.D.gibbs
  have m := ω.entropy_nonneg _ p.D.faithful
  rw [p.D.entropy_formula] at m
  rw [State.entropy_self] at v
  unfold State.vonNeumann
  linarith only [m,v]

end Gibbs.Transport
