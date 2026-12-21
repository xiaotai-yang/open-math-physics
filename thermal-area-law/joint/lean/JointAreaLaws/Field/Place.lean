import JointAreaLaws.Field.Shift

/-! Two adjacent window potentials enter each buffer. Reindexing the tensor product restores the on-site potential exactly, including at the seam. -/
noncomputable section
namespace JointAreaLaws.Field
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Step Channel Cells Stitch Search
variable {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

theorem lay_product (p : Perm I) (U : I → Op Y) (V : I → Op Z) :
    lay X p (tensor (fun i => V i ⊗ₖ U (p i))) =
      tensor (fun i => rightOp X _ (U i ⊗ₖ V i)) := by
  rw [← buffer_eq,buffer]
  ext x y
  rw [joint_entry,tensor_entry]
  change (1:Op (I → X)) _ _ *
    (∏ i,V i (x i).2.2 (y i).2.2 * U (p i) (x (p i)).2.1 (y (p i)).2.1) = _
  rw [← tensor_one]
  simp only [right_eq,tensor_entry,kroneckerMap_apply,prod_mul_distrib,Function.comp_def]
  rw [← Equiv.prod_comp p (fun i => U i (x i).2.1 (y i).2.1)]
  ring

theorem lay_left (p : Perm I) (i : I) (V : Op Z) :
    lay X p (oneFactor i (leftOp Z Y V)) =
      oneFactor i (rightOp X (Y × Z) (rightOp Y Z V)) := by
  have he := lay_product (X := X) p (fun _ => (1:Op Y)) (fun j => if j=i then V else 1)
  have ht (j) : (if j=i then V else 1) ⊗ₖ (1:Op Y) = if j=i then leftOp _ _ V else 1 := by
    split <;> simp [left_eq]
  have hu (j) : rightOp X _ ((1:Op Y) ⊗ₖ (if j=i then V else 1)) =
      if j=i then rightOp X (Y × Z) (rightOp Y Z V) else 1 := by
    split <;> simp [right_eq]
  simpa only [ht,hu,oneFactor] using he

theorem lay_right (p : Perm I) (i : I) (U : Op Y) :
    lay X p (oneFactor i (rightOp Z Y U)) =
      oneFactor (p i) (rightOp X (Y × Z) (leftOp Y Z U)) := by
  have he := lay_product (X := X) p (fun j => if j=p i then U else 1) (fun _ => (1:Op Z))
  have ht (j) : (1:Op Z) ⊗ₖ (if p j=p i then U else 1) = if j=i then rightOp _ _ U else 1 := by
    simp only [p.injective.eq_iff];split <;> simp [right_eq]
  have hu (j) : rightOp X _ ((if j=p i then U else 1) ⊗ₖ (1:Op Z)) =
      if j=p i then rightOp X (Y × Z) (leftOp Y Z U) else 1 := by
    split <;> simp [left_eq]
  simpa only [ht,hu,oneFactor] using he

theorem factor_add (i : I) (A B : Op X) : oneFactor i (A+B) = oneFactor i A + oneFactor i B := by
  simp only [Replica.single_map,map_add]

theorem bonds_combine (p : Perm I) (U : I → Op Y) (V : I → Op Z) :
    bonds X p (fun i => combine (V i) (U (p i))) =
      ∑ i,oneFactor i (rightOp X _ (combine (U i) (V i))) := by
  have ha (i) : lay X p (oneFactor i (combine (V i) (U (p i)))) =
      oneFactor i (rightOp X _ (rightOp Y Z (V i))) +
      oneFactor (p i) (rightOp X _ (leftOp Y Z (U (p i)))) := by
    rw [combine,factor_add,map_add,lay_left,lay_right]
  rw [bonds,map_sum]
  simp only [ha,sum_add_distrib]
  rw [Equiv.sum_comp p (fun i => oneFactor i (rightOp X _ (leftOp Y Z (U i)))),
    add_comm,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [combine,Replica.single_map,map_add]


end JointAreaLaws.Field
