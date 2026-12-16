import Gibbs.Idle.Persist
import Gibbs.Layer.Complete

/-! # Idle spins commute with the extended input, including its memory -/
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

lemma idle_tensor (w : Copy H K φ) (g : z.val ∉ H.sites.map φ) (j : Axis)
    (X : Op (H.Space × κ)) :
    Commute (liftOp w.incl κ X) (leftOp K.Space κ (onsite K.sites (z,j))) := by
  induction X using Remote.tensor_induction with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add X Y a b => rw [map_add];exact a.add_left b
  | tensor A B =>
    have l : Commute (put w.incl A) (onsite K.sites (z,j)) := onsite_disjoint z j w.incl g _
    rw [lift_tensor,left_test,Commute,SemiconjBy,←mul_kronecker_mul,←mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul,l.eq]

lemma tracial (w : Copy H K φ) (g : z.val ∉ H.sites.map φ) (j : Axis)
    (ρ : State (H.Space × κ)) :
    Commute (leftOp K.Space κ (onsite K.sites (z,j))) (input w.incl ρ).mat := by
  rw [input,State.relabel_mat,State.prod_mat,show (CKG.flat (Bits (rest H K φ))).gibbs.mat = _
    from Pulse.flat _ id,
    kronecker_smul,submatrix_smul,Pi.smul_apply,Pi.smul_apply]
  exact (idle_tensor w g j ρ.mat).symm.smul_right _


end Gibbs.Idle
