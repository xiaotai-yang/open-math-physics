import JointAreaLaws.Loop.Trace
import JointAreaLaws.Stitch.Bridge

/-! Algebra of closed operator-valued transfer matrices, with products and adjoints on the physical sites. -/
noncomputable section
namespace JointAreaLaws.Loop
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Channel
variable {I J K X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

abbrev Tile (J X : Type) := J → J → Op X

def evaluate (p : Perm I) (T : I → Tile J X) :=
  ∑ f : I → J,tensor (fun i => T i (f i) (f (p i)))

def transfer (T : Tile J X) : Op J := Matrix.of fun j k => trace (T j k)

def adj (T : Tile J X) : Tile J X := fun i j => (T i j)ᴴ

def product (T : Tile J X) (S : Tile K X) : Tile (J × K) X :=
  fun a b => T a.1 b.1 * S a.2 b.2

omit [DecidableEq X] in
theorem evaluate_trace (p : Perm I) (T : I → Tile J X) :
    trace (evaluate p T) = value p (fun i => transfer (T i)) := by
  simp only [evaluate,trace_sum,Replica.tensor_trace,transfer,of_apply,value]

omit [Fintype X] [DecidableEq X] in
theorem evaluate_adj (p : Perm I) (T : I → Tile J X) :
    evaluate p (fun i => adj (T i)) = (evaluate p T)ᴴ := by
  simp only [evaluate,adj,conjTranspose_sum,tensor_star]

omit [DecidableEq X] in
theorem evaluate_product (p : Perm I) (T : I → Tile J X) (S : I → Tile K X) :
    evaluate p (fun i => product (T i) (S i)) = evaluate p T * evaluate p S := by
  let e : (I → J × K) ≃ (I → J) × (I → K) := arrowProdEquivProdArrow _ _ _
  rw [evaluate,← e.symm.sum_comp,Fintype.sum_prod_type,evaluate,evaluate]
  simp only [Matrix.sum_mul,Matrix.mul_sum,tensor_mul]
  rw [sum_comm];rfl

def pair (S T : Tile J X) := transfer (product (adj S) T)

omit [DecidableEq X] in
theorem evaluate_pair (p : Perm I) (S T : I → Tile J X) :
    value p (fun i => pair (S i) (T i)) = trace ((evaluate p S)ᴴ*evaluate p T) := by
  unfold pair
  rw [← evaluate_trace,evaluate_product,evaluate_adj]

omit [DecidableEq X] in
theorem evaluate_hs (p : Perm I) (T : I → Tile J X) :
    (value p (fun i => pair (T i) (T i))).re = matHsNorm (evaluate p T)^2 := by
  rw [evaluate_pair,matHsNorm_sq];rfl

def order (p : Perm I) (X Y Z : Type) : (I → X × Y × Z) ≃ (I → X × Z × Y) where
  toFun a i := ((a i).1,(a i).2.2,(a (p i)).2.1)
  invFun a i := ((a i).1,(a (p.symm i)).2.2,(a i).2.1)
  left_inv := by intro a;funext i;simp
  right_inv := by intro a;funext i;simp

def site (P : J → Op X) (Q : J → J → Op (Z × Y)) : Tile J (X × Z × Y) :=
  fun a b => matKron (P a) (Q a b)

theorem assemble_eq (p : Perm I) (P : I → J → Op X) (Q : I → J → J → Op (Z × Y)) :
    assemble p P Q = renameOp (order p X Y Z) (evaluate p (fun i => site (P i) (Q i))) := by
  ext x y
  rw [assemble_entry,Stitch.relabel_entry,evaluate,Matrix.sum_apply]
  exact sum_congr rfl fun _ _ => rfl

theorem hs_rename (e : Y ≃ X) (M : Op X) : matHsNorm (renameOp e M) = matHsNorm M := by
  rw [← sx_half,← sx_half];exact sx_relabel _ M e

theorem trace_rename (e : Y ≃ X) (M : Op X) : trace (renameOp e M) = trace M :=
  trace_relabel e M


end JointAreaLaws.Loop
