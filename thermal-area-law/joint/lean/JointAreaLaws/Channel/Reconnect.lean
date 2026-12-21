import JointAreaLaws.Channel.Parallel
import JointAreaLaws.Channel.Wings

/-! The buffer matching may be any permutation. An open chain is obtained by using an uncoupled buffer at the two free ends. -/
noncomputable section
namespace JointAreaLaws.Channel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Kernel
variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {n : ℕ}

def crossing (p : Perm I) (X Y : Type) : (I → X × Y) ≃ (I → Y × X) where
  toFun a i := ((a i).2,(a (p i)).1)
  invFun a i := ((a (p.symm i)).2,(a i).1)
  left_inv a := by funext i;simp
  right_inv a := by funext i;simp

def pairGates (p : Perm I) (B : I → Op (Y × X)) := renameOp (crossing p X Y) (tensor B)

def bridge (B : Op (Y × X)) (V : Op (Fin n → Y)) (U : Op (Fin n → X)) :=
  parallel n B (joint V U)

theorem cross_history (p : Perm I) (U : I → Op (Fin n → X)) (V : I → Op (Fin n → Y)) :
    renameOp (swapTime I n (X × Y)) (tensor (fun i => joint (U i) (V i))) =
      renameOp (acrossTime n (crossing p X Y))
        (renameOp (swapTime I n (Y × X)) (tensor (fun i => joint (V i) (U (p i))))) := by
  ext x y
  change tensor (fun i => joint (U i) (V i)) (fun i t => x t i) (fun i t => y t i) =
    tensor (fun i => joint (V i) (U (p i))) (fun i t => ((x t i).2,(x t (p i)).1))
      (fun i t => ((y t i).2,(y t (p i)).1))
  simp only [tensor_entry,joint_entry,Function.comp_def,prod_mul_distrib]
  rw [mul_comm]
  congr 1
  exact (Equiv.prod_comp p (fun i => U i (fun t => (x t i).1) (fun t => (y t i).1))).symm

theorem reconnect (p : Perm I) (B : I → Op (Y × X))
    (U : I → Op (Fin n → X)) (V : I → Op (Fin n → Y)) :
    connect (pairGates p B) n (fun i => joint (U i) (V i)) =
      pairGates p (fun i => bridge (B i) (V i) (U (p i))) := by
  rw [pairGates,interlace _ _ _ _ (cross_history p U V),together];rfl

theorem bridge_pure (B : Op (Y × X)) (V : Fin n → Op Y) (U : Fin n → Op X) :
    bridge B (tensor V) (tensor U) =
      (List.ofFn (fun i => B * matKron (V i) (U i))).prod := by
  rw [bridge,← joint_tensor,parallel_tensor]


end JointAreaLaws.Channel
