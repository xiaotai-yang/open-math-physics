import Gibbs.Grow.Evolution

/-! # Block decomposition for the initial purification with idle memory -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Grow
open Alignment Double Register Direct Purity CompactChange Rotation Sandwich Weight
open Smear Nearest
variable {d p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {C K b c a r u v : ℝ} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {U : Op (Block H × G.V H.sites)}
  {τ : State (G.V H.sites)} {M : H.sites → Op (Block H)} {ρ : State (Block H)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]

lemma blocks (Y : Op (μ × κ)) (A : Op (μ × μ)) :
    trace ((vec Y)ᴴ * (tensorOp (leftOp μ κ) (leftOp μ κ) A * vec Y)) =
      ∑ i, ∑ j, trace ((vec (blockMap i j Y))ᴴ * (A * vec (blockMap i j Y))) := by
  induction A using Remote.tensor_induction with
  | zero => simp
  | add A B l m =>
    simp only [map_add,Matrix.add_mul,Matrix.mul_add,trace_add,Finset.sum_add_distrib,l,m]
  | tensor A B =>
    rw [tensor_test,left_test,left_test,vec_action,vec_inner,trans_tensor,
      transpose_one,Recovery.trace_blocks]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [block_right,block_left,vec_action,vec_inner]
    rfl


end Gibbs.Grow
