import Gibbs.Transport.Layout

/-! # The cut criterion, uniform in the lattice, exterior and bath dimension -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
/-- The tolerance is fixed before choosing the number, sizes and positions
of the pieces or the Hamiltonian. Only the cut size and the exceptional
sites appear in the error. -/
theorem criterion (z : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {d R : ℕ} {H : Sample d} {I U V Z : Region d} {b : ℝ}
      (a : I ⊆ U) (u : U ⊆ H.sites) (E : Exterior H.sites U),
      Arranged (a.trans u) H.target (changed H E) R Z ε →
      RangeOn H.sites H.D R → Incident H.sites H.D b → Edge H.sites I R V →
      V ⊆ H.sites → Z ⊆ H.sites →
      ∃ σ : State H.Space, Extends H E (a.trans u) σ ∧
        σ.entropy H.target ≤ 2 * price d R b δ V Z := by
  obtain ⟨ε,h,k⟩ := prepare z
  refine ⟨ε,h,?_⟩
  intro d R H I U V Z b a u E f
  exact exchange H a u E z.le
    (k H.faithful (State.onAlgebra_faithful (E.energy H.energy).faithful _) f)

end Gibbs.Transport
