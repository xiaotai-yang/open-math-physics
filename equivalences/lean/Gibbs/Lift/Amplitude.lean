import Gibbs.Lift.Memory
import Gibbs.LocalError.Restriction

/-! # A purification can be chosen independently at every instant -/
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

structure Amplitude (ρ : State ((μ × μ) × κ)) (Y : Matrix (μ × κ) (μ × ν) ℂ) : Prop where
  unit : unitVec (vec Y)
  read : ∀ A, ρ.mean A = trace ((vec Y)ᴴ * (view μ κ ν A * vec Y))

theorem purify [Nonempty μ] [Nonempty κ] (ρ : State ((μ × μ) × κ)) :
    ∃ Y : Matrix (μ × κ) (μ × ((μ × μ) × κ)) ℂ, Amplitude ρ Y := by
  let e := order μ κ ((μ × μ) × κ)
  obtain ⟨v,h⟩ := pure_relabel (pure_purification ρ) e
  let Y : Matrix (μ × κ) (μ × ((μ × μ) × κ)) ℂ := Matrix.of fun i j => v (i,j) ()
  have k : vec Y = v := by ext i a : 1;cases a;rfl
  refine ⟨Y,k.symm ▸ h.unit,fun A => ?_⟩
  rw [k,←h.mean]
  exact (purification_left ρ A).symm.trans
    ((purification ρ).relabel_mean e (leftOp _ _ A)).symm

lemma Amplitude.physical (h : Amplitude ρ Y) :
    (Lift.physical ρ).mat = Y*Yᴴ := by
  have a (X : Op (μ × κ)) : (Lift.physical ρ).mean X = trace (Y*Yᴴ*X) := by
    rw [Lift.physical,State.onAlgebra_mean,h.read,row_test,left_test,vec_action,
      transpose_one,Matrix.mul_one,vec_inner,trace_mul_cycle',Matrix.mul_assoc]
  ext i j : 1
  simpa only [State.mean,trace_mul_comm _ (Matrix.single _ _ _),trace_single_mul,one_smul]
    using a (Matrix.single j i 1)

end Gibbs.Lift
