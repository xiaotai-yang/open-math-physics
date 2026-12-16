import Gibbs.TraceDual.Input

/-! # Compute the two-sided input on a single purification -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.TraceDual
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
variable {L : Op κ →L[ℂ] Op μ} {f : Op κ →⋆ₐ[ℂ] Op μ}
variable {ν : Type} [Fintype ν] [DecidableEq ν]
  {ρ : State ((μ × μ) × κ)} {P : Matrix (μ × κ) (μ × ν) ℂ}

lemma of_vector (Y : Matrix μ κ ℂ) (B C : Op (μ × κ)) (A : Op μ) :
    trace ((vec Y)ᴴ * ((Cᴴ * leftOp μ κ A * B)*vec Y)) =
      trace ((act B Y * (act C Y)ᴴ)*A) := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,←Matrix.mul_assoc (vec Y)ᴴ,
    ←conjTranspose_mul,←vec_act,←vec_act,←vec_act,act_left,vec_inner]
  rw [←Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

abbrev channel (μ κ : Type) [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] :=
  FirstOrder.extend (leftOp μ μ) κ

def block (κ : Type) [Fintype κ] [DecidableEq κ] (B C : Op (μ × μ)) :=
  input (channel μ κ) (leftOp _ κ B) (leftOp _ κ C)

theorem test (h : Lift.Amplitude ρ P) (B C : Op (μ × μ)) :
    block κ B C ρ.mat = act (Flux.place μ κ ν B) P * (act (Flux.place μ κ ν C) P)ᴴ := by
  apply Recovery.trace_identifies
  intro A
  rw [block,input_read,←State.mean,h.read,map_mul,map_mul,embed_star,
    Lift.double_test,Lift.double_test,channel,Lift.row_test]
  exact of_vector _ _ _ _

end Gibbs.TraceDual
