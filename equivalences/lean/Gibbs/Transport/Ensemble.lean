import Gibbs.Transport.Gain
import Gibbs.Crossing.Reference

/-! # A physical marginal with an arbitrary exterior Hamiltonian -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
structure Ensemble (H : Sample d) (j : I ⊆ H.sites) (ρ : State H.Space) where
  μ : Type
  κ : Type
  [fin : Fintype μ]
  [dec : DecidableEq μ]
  [nonempty : Nonempty μ]
  [fk : Fintype κ]
  [dk : DecidableEq κ]
  D : Energy μ
  f : Op H.Space →⋆ₐ[ℂ] Op μ
  e : μ ≃ Bits I × κ
  physical : Reads f D.gibbs ρ
  factor : f.comp (localOp j) = onFactor e
  exterior : ∀ A, Commute (D.mat - f H.energy.mat) (onFactor e A)

attribute [instance] Ensemble.fin Ensemble.dec Ensemble.nonempty Ensemble.fk Ensemble.dk

def original (H : Sample d) (j : I ⊆ H.sites) : Ensemble H j H.target where
  μ := H.Space
  κ := Bits (H.sites \ I)
  D := H.energy
  f := StarAlgHom.id ℂ _
  e := split j
  physical := fun _ => rfl
  factor := rfl
  exterior := fun A => by simp

def disturbed (H : Sample d) {U : Region d} (w : I ⊆ U) (u : U ⊆ H.sites)
    (E : Exterior H.sites U) : Ensemble H (w.trans u) (changed H E) where
  μ := H.Space × Bath E.m
  κ := Bits (H.sites \ I) × Bath E.m
  D := E.energy H.energy
  f := leftOp H.Space (Bath E.m)
  e := Crossing.order (w.trans u) E.m
  physical := reads _ _
  factor := DFunLike.ext _ _ (fun X => (Crossing.inside (w.trans u) E.m X).symm)
  exterior := fun A => by
    rw [onFactor_apply,Crossing.inside,Exterior.energy_mat]
    change Commute (_ + E.V - (H.energy.mat ⊗ₖ (1 : Op (Bath E.m)))) _
    rw [add_sub_cancel_left]
    exact (E.off.mono w u) _ A

end Gibbs.Transport
