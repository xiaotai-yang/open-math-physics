import JointAreaLaws.Segment.Accessible

/-! The center matrices in the window comparison agree with the physical endpoint decomposition used to build the circuit. -/
noncomputable section
namespace JointAreaLaws.Segment
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Cells Step Stitch Search
variable {X Y Z A B C D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def flip (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :=
  renameOp (prodComm X Y)

theorem flip_pair (P : Op X) (Q : Op Y) : flip Y X (P ⊗ₖ Q) = Q ⊗ₖ P := by
  ext ⟨y,x⟩ ⟨y',x'⟩;exact mul_comm _ _

theorem flip_flip (P : Op (X × Y)) : flip X Y (flip Y X P) = P := by ext;rfl

def edge (e : X ≃ A × B) (f : Y ≃ C × D) :=
  (extend X f).comp ((flip X C).comp ((extend C e).comp (flip C A)))

theorem edge_pair (e : X ≃ A × B) (f : Y ≃ C × D) (P : Op A) (Q : Op C) :
    edge e f (P ⊗ₖ Q) = onFactor e P ⊗ₖ onFactor f Q := by
  simp only [edge,StarAlgHom.comp_apply,flip_pair,extend_pair]

theorem edge_reverse (e : X ≃ A × B) (f : Y ≃ C × D) (M : Op (A × C)) :
    edge e f M = flip X Y (edge f e (flip C A M)) := by
  obtain ⟨P,Q,he,_⟩ := schmidt_decomposition M
  rw [he,map_sum,map_sum,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [edge_pair,flip_pair,edge_pair,flip_pair]

theorem center_eq (L : Op (X × Y)) (R : Op (X × Z)) :
    center L R = extend X (Equiv.refl (Y × Z)) L + extend X (prodComm Y Z) R := by
  ext ⟨a,x,y⟩ ⟨a',x',y'⟩
  simp only [Search.center,padded,placeL,extend,left_eq,onFactor_apply,submatrix_apply,Prod.swap,
    relabel_entry,move,prodAssoc_apply,prodCongr_apply,prodComm_apply,prodAssoc_symm_apply,
    Prod.map_apply,Equiv.refl_apply,Equiv.trans_apply,kroneckerMap_apply,Matrix.add_apply]
  abel

theorem center_add (M : Op X) (L : Op (X × Y)) (R : Op (X × Z)) :
    center (leftOp _ _ M + L) R = center L R + leftOp X _ M := by
  rw [center_eq,center_eq,map_add,extend_left];abel

theorem compose (e : X ≃ A × B) (f : Y ≃ C × D) (M : Op Y) (N : Op (A × C)) :
    flip X Y (extend Y e (leftOp Y A M + flip Y A (extend A f N))) =
      couple (edge e f N) M := by
  rw [map_add,map_add,extend_left,left_eq,flip_pair,couple,right_eq,add_comm]
  congr 1
  rw [edge_reverse e f,edge,StarAlgHom.comp_apply,StarAlgHom.comp_apply,
    StarAlgHom.comp_apply,flip_flip]

variable {k : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]

theorem center_piece (U : Op (Y × A)) (V : Op (Z × B)) (M : Op (Space A B W)) :
    center (leftOp (Space A B W) Y M + flip _ _ (extend Y (fstView A B W) U))
      (flip _ _ (extend Z (sndView A B W) V)) = piece U V M := by
  rw [center_add,center_eq,piece]
  congr 2


end JointAreaLaws.Segment
