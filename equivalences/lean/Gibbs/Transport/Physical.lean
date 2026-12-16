import Gibbs.Transport.Ensemble

/-! # Reading the interior marginal, with and without a bath -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
lemma Ensemble.read (p : Ensemble H j ρ) :
    Reads (onFactor p.e) p.D.gibbs (Marginals.sub ρ j) := by
  intro A
  rw [← p.factor,Marginals.sub_test,p.physical]
  rfl

lemma Ensemble.energy (p : Ensemble H j ρ) {ω : State p.μ}
    (w : Reads p.f ω σ)
    (h : ∀ Y, (∀ A, Commute Y (onFactor p.e A)) → ω.mean Y = p.D.gibbs.mean Y) :
    (ω.mean p.D.mat).re - (p.D.gibbs.mean p.D.mat).re =
      (σ.mean H.energy.mat).re - (ρ.mean H.energy.mat).re := by
  have a := congrArg Complex.re (h _ p.exterior)
  rw [State.mean_diff,State.mean_diff,Complex.sub_re,Complex.sub_re] at a
  rw [w,p.physical]
  linarith

lemma Ensemble.commute (p : Ensemble H j ρ) {X : Op H.Space}
    (c : ∀ A, Commute X (localOp j A)) : ∀ A, Commute (p.f X) (onFactor p.e A) := by
  intro A
  rw [←p.factor]
  exact (c A).map p.f

lemma Ensemble.interior (p : Ensemble H j ρ) {ω : State p.μ} {L : Generator p.μ}
    (l : Lift (onFactor p.e) T L) (g : Push L p.D.gibbs ω)
    (w : Reads p.f ω σ)
    (A : Op (Bits I)) (X : Op H.Space) (c : ∀ Z, Commute X (localOp j Z)) :
    σ.mean (localOp j A * X) = ρ.mean (localOp j (T A) * X) := by
  rw [w,p.physical,g,map_mul p.f,map_mul p.f]
  have h (B) : p.f (localOp j B) = onFactor p.e B := DFunLike.congr_fun p.factor B
  rw [h,h,l.test A _ (p.commute c)]

end Gibbs.Transport
