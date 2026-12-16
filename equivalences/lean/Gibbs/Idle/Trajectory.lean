import Gibbs.Idle.Start

/-! # Persistence at all nonnegative times, without assumptions on the input rank -/
noncomputable section
open Finset Real MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Idle
open Alignment Purity CompactChange Double CkgGap Layer
variable {d n : ℕ} {H : Sample d} {K : Sample n} {φ : Site d ↪ Site n}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {C P A : Op μ} {W : Op (μ × μ)} {S : State μ}
  {z y : K.sites} {j : Axis} {t : ℝ} {ρ : State (H.Space × κ)} {σ : State κ}
  {R : State (Block K × κ)} {Ξ : ℝ → State (Block K × κ)}
  {Λ : Region n} {x : Λ}
open Rotation

theorem passes (w : Copy H K φ) (g : z.val ∉ H.sites.map φ)
    (y : Transit.Run K (input w.incl ρ) Ξ) (e : 0 ≤ t) : Pass z (Ξ t) :=
  persist (w.free g) y (start w g ρ) e

lemma pass_reference (h : Free K z) (σ : State κ) :
    Pass z ((reference K).prod σ) := by
  have b := project h 1
  have q : twirl z 1 = 1 := CentralAt.fixed ⟨Commute.one_left _,Commute.one_left _⟩
  rw [q,Lift.ket,Matrix.one_mul] at b
  have t : test z * (reference K).mat = (reference K).mat := by
    rw [←show _ = (reference K).mat from vec_density K.target,←Matrix.mul_assoc]
    exact congrArg (· * _) b
  rw [Pass,left_test,State.prod_mat,←mul_kronecker_mul,t,Matrix.one_mul]

lemma vacuum (h : Free K z) (j : Option Axis) :
    Pulse.displace (Pulse.site z j) * (reference K).mat = 0 := by
  have w : Pulse.site z j ∈ unitary _ := by
    cases j with
    | none => exact one_mem _
    | some a => exact onsite_unitary _ (z,a)
  have b : Commute K.energy.mat (Pulse.site z j) := by
    cases j with
    | none => exact Commute.one_right _
    | some a => exact h a
  have q : Pulse.site z j * (Pulse.site z j)ᴴ = 1 := w.2
  rw [←show _ = (reference K).mat from vec_density K.target,←Matrix.mul_assoc,
    Pulse.displace,Matrix.sub_mul,Matrix.one_mul,vec_action,transpose_transpose,
    (commute K.target w (density b) sqrt).eq,Matrix.mul_assoc,q,Matrix.mul_one,sub_self,Matrix.zero_mul]


end Gibbs.Idle
