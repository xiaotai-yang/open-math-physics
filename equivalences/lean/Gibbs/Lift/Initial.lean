import Gibbs.Lift.Amplitude

/-! # Start with the square-root amplitude and retain the physical memory -/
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
variable {ρ σ : State ((μ × μ) × κ)} {S : State (μ × κ)}
  {Y : Matrix (μ × κ) (μ × ν) ℂ}
open FirstOrder

def initial (S : State (μ × κ)) : State ((μ × μ) × κ) :=
  LocalError.restrict (view μ κ κ) (vec_unit S)

lemma start (S : State (μ × κ)) : Amplitude (initial S) (S.eval sqrt) where
  unit := vec_unit S
  read A := by
    rw [initial,LocalError.restrict,State.onAlgebra_mean,(renders_state _).mean]

lemma original (S : State (μ × κ)) : (physical (initial S)).mat = S.mat := by
  rw [(start S).physical,S.sqrt_hermitian.eq,S.sqrt_square]

lemma Amplitude.restriction (h : Amplitude ρ Y) :
    (ρ.onAlgebra (leftOp (μ × μ) κ)).mat =
      (LocalError.restrict (tensorOp (leftOp μ κ) (leftOp μ ν)) h.unit).mat := by
  apply State.mat_ext
  intro A
  rw [State.onAlgebra_mean,h.read,double_test,LocalError.restrict,State.onAlgebra_mean,
    (renders_state _).mean]

lemma same_mean (q : ρ.mat = σ.mat) (X : Op ((μ × μ) × κ)) : ρ.mean X = σ.mean X := by
  rw [State.mean,State.mean,q]

end Gibbs.Lift
