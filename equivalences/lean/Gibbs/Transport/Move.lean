import Gibbs.Transport.Physical

/-! # The variational bound for one local change -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
structure Moves (j : I ⊆ H.sites) (T : Generator (Bits I)) (ρ σ : State H.Space) : Prop where
  test : ∀ A X, (∀ Z, Commute X (localOp j Z)) →
    σ.mean (localOp j A * X) = ρ.mean (localOp j (T A) * X)
  outside : ∀ X, (∀ Z, Commute X (localOp j Z)) → σ.mean X = ρ.mean X

lemma Moves.inside (p : Moves (H := H) j T ρ σ)
    (k : Push T (Marginals.sub ρ j) (Marginals.sub ν j)) (A : Op (Bits I)) :
    σ.mean (localOp j A) = ν.mean (localOp j A) := by
  have h := k A
  rw [Marginals.sub_test,Marginals.sub_test] at h
  simpa only [mul_one,h] using p.test A 1 (fun _ => Commute.one_left _)

theorem Ensemble.move (p : Ensemble H j ρ) (t : UCP T)
    (k : Push T (Marginals.sub ρ j) (Marginals.sub ν j))
    (a : ρ.Faithful) (b : ν.Faithful) :
    ∃ σ, Moves (H := H) j T ρ σ ∧
      σ.entropy ρ ≤ (σ.mean H.energy.mat).re - (ρ.mean H.energy.mat).re -
        ((Marginals.sub ν j).vonNeumann - (Marginals.sub ρ j).vonNeumann) := by
  obtain ⟨L,l⟩ := lift (onFactor p.e) t
  obtain ⟨ω,g⟩ := l.ucp.process.output p.D.gibbs
  let σ := ω.onAlgebra p.f
  have w : Reads p.f ω σ := reads _ _
  have o (Y : Op p.μ) (c : ∀ A, Commute Y (onFactor p.e A)) :
      ω.mean Y = p.D.gibbs.mean Y := by rw [g,l.exterior t c]
  refine ⟨σ,⟨p.interior l g w,fun X c => ?_⟩,?_⟩
  · rw [w,p.physical,o _ (p.commute c)]
  apply (restrict_entropy p.f (State.covered_of_faithful ω _ p.D.faithful) w p.physical).2.trans
  have h := gain l t p.read k g p.D.faithful
    (State.onAlgebra_faithful a _) (State.onAlgebra_faithful b _)
  have v := p.D.entropy_formula p.D.gibbs
  rw [State.entropy_self] at v
  rw [p.D.entropy_formula,←p.energy w o]
  unfold State.vonNeumann at h ⊢
  linarith only [h,v]

end Gibbs.Transport
