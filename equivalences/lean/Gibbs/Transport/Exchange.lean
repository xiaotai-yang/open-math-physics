import Gibbs.Transport.Total

/-! # Cancellation of interior energies and entropy changes -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
def Prepared (j : I ⊆ H.sites) (ρ ν : State H.Space) (R : ℕ) (Z : Region d) (δ : ℝ) : Prop :=
  ∃ T S, Link (Marginals.sub ρ j).mat (Marginals.sub ν j).mat T S ∧
    Safe (H := H) j ρ T R Z δ ∧ Safe (H := H) j ν S R Z δ

theorem Prepared.exchange (p : Ensemble H j ρ) (q : Ensemble H j ν)
    (a : ρ.Faithful) (h : ν.Faithful) (z : 0 ≤ δ)
    (g : Prepared (H := H) j ρ ν R Z δ)
    (r : RangeOn H.sites H.D R) (s : Incident H.sites H.D b)
    (e : Edge H.sites I R V) (v : V ⊆ H.sites) (m : Z ⊆ H.sites) :
    ∃ σ : State H.Space, (∀ A, σ.mean (localOp j A) = ν.mean (localOp j A)) ∧
      σ.entropy ρ ≤ 2 * price d R b δ V Z := by
  obtain ⟨T,S,l,x,y⟩ := g
  have f : Push T (Marginals.sub ρ j) (Marginals.sub ν j) :=
    push_eq.mpr (l.push (State.psd _) (State.psd _))
  have k : Push S (Marginals.sub ν j) (Marginals.sub ρ j) :=
    push_eq.mpr (l.flip.push (State.psd _) (State.psd _))
  obtain ⟨σ,u,i⟩ := p.move l.fwd f a h
  obtain ⟨τ,w,t⟩ := q.move l.rev k h a
  refine ⟨σ,u.inside f,?_⟩
  have i₁ := u.energy a z x r s e v m f
  have i₂ := w.energy h z y r s e v m k
  unfold change at i₁ i₂
  linarith only [i,t,i₁,i₂,τ.entropy_nonneg ν h]

theorem exchange (H : Sample d) (a : I ⊆ U) (u : U ⊆ H.sites)
    (E : Exterior H.sites U) (z : 0 ≤ δ)
    (g : Prepared (H := H) (a.trans u) H.target (changed H E) R Z δ)
    (r : RangeOn H.sites H.D R) (s : Incident H.sites H.D b)
    (e : Edge H.sites I R V) (v : V ⊆ H.sites) (m : Z ⊆ H.sites) :
    ∃ σ : State H.Space, Extends H E (a.trans u) σ ∧
      σ.entropy H.target ≤ 2 * price d R b δ V Z := by
  obtain ⟨σ,w,l⟩ := g.exchange (original H _) (disturbed H a u E)
    H.faithful (State.onAlgebra_faithful (E.energy _).faithful _) z r s e v m
  exact ⟨σ,fun X => (w X).trans (changed_mean _ _ _),l⟩

end Gibbs.Transport
