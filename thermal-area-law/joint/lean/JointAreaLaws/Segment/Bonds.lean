import JointAreaLaws.Segment.Factor

/-! Separated bond actions and the two possible ways that an incident bond reaches a window. -/
noncomputable section
namespace JointAreaLaws.Segment
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Step Cells Stitch
variable {I X Y Z : Type} [LinearOrder I] [Fintype I] (i : I)
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

abbrev West (i : I) (X Y Z : Type) := L i (X × Y × Z)
abbrev East (i : I) (X Y Z : Type) := R i (X × Y × Z)

variable (H : Line I X Y Z)

def action (j : I) := (cut i X Y Z).comp ((lay X H.p).comp (factor j (Z × Y)))

theorem send (j : I) (M : Op Z) :
    action i H j (leftOp Z Y M) = cut i X Y Z (oneFactor j (rightOp X _ (rightOp Y Z M))) := by
  rw [action,StarAlgHom.comp_apply,StarAlgHom.comp_apply,factor_eq,lay_left]

theorem receive (j : I) (M : Op Y) :
    action i H j (rightOp Z Y M) = cut i X Y Z (oneFactor (H.p j) (rightOp X _ (leftOp Y Z M))) := by
  rw [action,StarAlgHom.comp_apply,StarAlgHom.comp_apply,factor_eq,lay_right]

def wp : Op (West i X Y Z) →⋆ₐ[ℂ] Op (S i X Y Z) := farL (West i X Y Z) (East i X Y Z) X Y Z
def ep : Op (East i X Y Z) →⋆ₐ[ℂ] Op (S i X Y Z) := farR (West i X Y Z) (East i X Y Z) X Y Z

theorem inside_past {j : I} (hj : j < i) (M : Op (X × Y × Z)) :
    Inside (wp (X := X) (Y := Y) (Z := Z) i) (cut i X Y Z (oneFactor j M)) :=
  ⟨_,(cut_past i ⟨j,hj⟩ M).symm⟩

theorem inside_future {j : I} (hj : i < j) (M : Op (X × Y × Z)) :
    Inside (ep (X := X) (Y := Y) (Z := Z) i) (cut i X Y Z (oneFactor j M)) :=
  ⟨_,(cut_future i ⟨j,hj⟩ M).symm⟩

theorem earlier {j : I} (hj : j < i) (ht : H.p j < i) :
    Inside (wp (X := X) (Y := Y) (Z := Z) i) (action i H j (H.edge j)) := by
  apply Inside.pair
  · intro P;rw [send];exact inside_past i hj _
  intro P;rw [receive];exact inside_past i ht _

theorem later {j : I} (hj : i < j) (ht : i < H.p j) :
    Inside (ep (X := X) (Y := Y) (Z := Z) i) (action i H j (H.edge j)) := by
  apply Inside.pair
  · intro P;rw [send];exact inside_future i hj _
  intro P;rw [receive];exact inside_future i ht _

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def edgeL (e : Y ≃ A × B) :=
  (LL (West i X Y Z) (East i X Y Z) X Y Z).comp (extend (West i X Y Z) e)

def edgeR (e : Z ≃ A × B) :=
  (RR (West i X Y Z) (East i X Y Z) X Y Z).comp (extend (East i X Y Z) e)

theorem extend_left (e : Y ≃ A × B) (M : Op C) :
    extend C e (leftOp _ _ M) = leftOp _ _ M := by
  rw [left_eq,extend_pair,map_one,left_eq]

theorem extend_right (e : Y ≃ A × B) (M : Op A) :
    extend C e (rightOp _ _ M) = rightOp _ _ (onFactor e M) := by
  rw [right_eq,extend_pair,right_eq]

theorem reach_left {j : I} (hj : j < i) (ht : H.p j = i)
    (e : Y ≃ A × B) (M : Op (Z × A)) :
    Inside (edgeL (X := X) (Z := Z) i e) (action i H j (extend Z e M)) := by
  apply Inside.pair ((action i H j).comp (extend Z e))
  · intro P
    rw [StarAlgHom.comp_apply,extend_left,send]
    obtain ⟨N,he⟩ := inside_past i hj (rightOp X _ (rightOp Y Z P))
    exact ⟨leftOp _ _ N,by rw [edgeL,StarAlgHom.comp_apply,extend_left];exact he⟩
  intro Q
  rw [StarAlgHom.comp_apply,extend_right,receive,ht,cut_here,leftAt]
  exact ⟨rightOp _ _ Q,by rw [edgeL,StarAlgHom.comp_apply,extend_right]⟩

theorem reach_right (ht : i < H.p i)
    (e : Z ≃ A × B) (M : Op (Y × A)) :
    Inside (edgeR (X := X) (Y := Y) i e)
      (action i H i (renameOp (prodComm Z Y) (extend Y e M))) := by
  apply Inside.pair ((action i H i).comp ((renameOp (prodComm Z Y)).comp (extend Y e)))
  · intro P
    rw [StarAlgHom.comp_apply,StarAlgHom.comp_apply,extend_left]
    change Inside _ (action i H i (rightOp _ _ P))
    rw [receive]
    obtain ⟨N,he⟩ := inside_future i ht (rightOp X _ (leftOp Y Z P))
    exact ⟨leftOp _ _ N,by rw [edgeR,StarAlgHom.comp_apply,extend_left];exact he⟩
  intro Q
  rw [StarAlgHom.comp_apply,StarAlgHom.comp_apply,extend_right]
  have hf : renameOp (prodComm Z Y) (rightOp Y Z (onFactor e Q)) =
      leftOp Z Y (onFactor e Q) := by ext ⟨z,y⟩ ⟨z',y'⟩;rfl
  rw [hf,send,cut_here,rightAt]
  exact ⟨rightOp _ _ Q,by rw [edgeR,StarAlgHom.comp_apply,extend_right]⟩


end JointAreaLaws.Segment
