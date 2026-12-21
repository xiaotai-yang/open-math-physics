import JointAreaLaws.Walk.Evaluator

/-! Splitting a line into its two children. Both the physical basis and the classical flags use the same index bijection. -/
noncomputable section
namespace JointAreaLaws.Merge
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Cells
variable {I J K X : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype X]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq X]

def split (e : (J ⊕ K) ≃ I) (X : Type) : (I → X) ≃ (J → X) × (K → X) :=
  (Equiv.arrowCongr e.symm (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def flags (e : (J ⊕ K) ≃ I) : Finset I ≃ Finset J × Finset K :=
  ((Loop.bits I).trans (split e Bool)).trans
    ((Loop.bits J).symm.prodCongr (Loop.bits K).symm)

variable (e : (J ⊕ K) ≃ I)

theorem flag_left (F : Finset I) (j : J) : j ∈ (flags e F).1 ↔ e (.inl j) ∈ F := by
  change j ∈ univ.filter (fun t => decide (e (.inl t) ∈ F)) ↔ _
  simp

theorem flag_right (F : Finset I) (k : K) : k ∈ (flags e F).2 ↔ e (.inr k) ∈ F := by
  change k ∈ univ.filter (fun t => decide (e (.inr t) ∈ F)) ↔ _
  simp

theorem empty : flags e ∅ = (∅,∅) := by
  apply Prod.ext <;> ext <;> simp [flag_left,flag_right]

theorem card (F : Finset I) : F.card = (flags e F).1.card+(flags e F).2.card := by
  have ht := Equiv.sum_comp e (fun i => if i ∈ F then (1:ℕ) else 0)
  rw [Fintype.sum_sum_type] at ht
  simpa only [← flag_left e F,← flag_right e F,sum_boole,filter_mem_eq_inter,univ_inter,
    Nat.cast_id] using ht.symm

def west (e : (J ⊕ K) ≃ I) (X : Type) [Fintype X] [DecidableEq X] :=
  (renameOp (split e X)).comp (leftOp (J → X) (K → X))

def east (e : (J ⊕ K) ≃ I) (X : Type) [Fintype X] [DecidableEq X] :=
  (renameOp (split e X)).comp (Cells.rightOp (J → X) (K → X))

theorem tensor_split (M : I → Op X) :
    tensor M = renameOp (split e X) (tensor (fun j => M (e (.inl j))) ⊗ₖ
      tensor (fun k => M (e (.inr k)))) := by
  ext x y
  rw [Stitch.relabel_entry,kroneckerMap_apply,tensor_entry,tensor_entry,tensor_entry,
    ← Equiv.prod_comp e (fun i => M i (x i) (y i)),Fintype.prod_sum_type]
  rfl

theorem west_one (j : J) (M : Op X) :
    west e X (oneFactor j M) = oneFactor (e (.inl j)) M := by
  rw [west,StarAlgHom.comp_apply,left_eq,oneFactor,oneFactor,tensor_split e]
  simp [tensor_one]

theorem east_one (j : K) (M : Op X) :
    east e X (oneFactor j M) = oneFactor (e (.inr j)) M := by
  rw [east,StarAlgHom.comp_apply,Cells.right_eq,oneFactor,oneFactor,tensor_split e]
  simp [tensor_one]

theorem pair [Nonempty X] (D : Energy (J → X)) (G : Energy (K → X)) :
    ((D.pair G).relabel (split e X)).mat = west e X D.mat + east e X G.mat := by
  rw [Energy.relabel_mat,Energy.pair_mat,west,east,StarAlgHom.comp_apply,StarAlgHom.comp_apply,
    Cells.left_eq,Cells.right_eq,← map_add]
  rfl


end JointAreaLaws.Merge
