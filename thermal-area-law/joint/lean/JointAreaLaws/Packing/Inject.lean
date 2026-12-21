import JointAreaLaws.Packing.Ports

/-! Embedding the three cell energies and three couplings into the complete tensor product. The ordering of the two factors is fixed by the two gate interfaces. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Lower Segment Stitch Cells Field
variable {k m : ℕ} {A : Type} [Fintype A] [DecidableEq A]

def inner (A : Type) [Fintype A] [DecidableEq A] (k : ℕ) (j : Fin m) (w : Fin 3) :
    Op (Reg A k) →⋆ₐ[ℂ] Op (Whole A k m) :=
  let X := Reg A k
  (factor j _).comp (if w = 0 then (rightOp X _).comp (leftOp X X)
    else if w = 1 then leftOp X _ else (rightOp X _).comp (rightOp X X))

def west (A : Type) [Fintype A] [DecidableEq A] (k : ℕ) (j : Fin m) :
    Op (A × A) →⋆ₐ[ℂ] Op (Whole A k m) :=
  let X := Reg A k
  (factor j _).comp ((extend X (Equiv.refl (X × X))).comp
    (edge (front A k) (rear A k)))

def east (A : Type) [Fintype A] [DecidableEq A] (k : ℕ) (j : Fin m) :
    Op (A × A) →⋆ₐ[ℂ] Op (Whole A k m) :=
  let X := Reg A k
  (factor j _).comp ((extend X (prodComm X X)).comp (edge (rear A k) (rear A k)))

def across (A : Type) [Fintype A] [DecidableEq A] (k : ℕ) (j : Fin m) :
    Op (A × A) →⋆ₐ[ℂ] Op (Whole A k m) :=
  let X := Reg A k
  (Step.lay X (finRotate m)).comp ((factor j _).comp (edge (front A k) (front A k)))

def towardsWest (V : Family A k m) (j : Fin m) := V j 1 0 ⊗ₖ V j 0 (Fin.last _)
def towardsEast (V : Family A k m) (j : Fin m) := V j 1 (Fin.last _) ⊗ₖ V j 2 0
def bridge (V : Family A k m) (j : Fin m) := V j 2 (Fin.last _) ⊗ₖ V (finRotate m j) 0 0

theorem west_pair (j : Fin m) (X Y : Op A) :
    west A k j (X ⊗ₖ Y) = factor j _ (onFactor (front A k) X ⊗ₖ
      (onFactor (rear A k) Y ⊗ₖ (1 : Op (Reg A k)))) := by
  simp only [west,StarAlgHom.comp_apply,edge_pair,extend_pair]
  rfl

theorem east_pair (j : Fin m) (X Y : Op A) :
    east A k j (X ⊗ₖ Y) = factor j _ (onFactor (rear A k) X ⊗ₖ
      ((1 : Op (Reg A k)) ⊗ₖ onFactor (rear A k) Y)) := by
  simp only [east,StarAlgHom.comp_apply,edge_pair,extend_pair]
  have he : onFactor (prodComm (Reg A k) (Reg A k)) (onFactor (rear A k) Y) =
      (1 : Op (Reg A k)) ⊗ₖ onFactor (rear A k) Y := by
    ext x y;exact mul_comm _ _
  rw [he]

theorem across_pair (j : Fin m) (X Y : Op A) :
    across A k j (X ⊗ₖ Y) =
      tensor (fun i => ((1:Op (Reg A k)) ⊗ₖ
        ((if i = finRotate m j then onFactor (front A k) Y else 1) ⊗ₖ
          (if i = j then onFactor (front A k) X else 1)))) := by
  simp only [across,StarAlgHom.comp_apply,edge_pair,factor_eq,oneFactor]
  have he := lay_product (X := Reg A k) (finRotate m)
    (fun i => if i=finRotate m j then onFactor (front A k) Y else 1)
    (fun i => if i=j then onFactor (front A k) X else 1)
  have ht (i : Fin m) :
      ((if i=j then onFactor (front A k) X else 1) ⊗ₖ
        (if finRotate m i=finRotate m j then onFactor (front A k) Y else 1)) =
      (if i=j then (onFactor (front A k) X ⊗ₖ onFactor (front A k) Y) else 1) := by
    by_cases h : i=j <;> simp [h]
  simpa only [ht,right_eq] using he

private theorem interleave {X : Type} [AddCommMonoid X] (a b c d e : X) :
    ((b+a)+(d+e))+c = a+b+c+d+e := by abel

theorem contribution (r : Row A (fun _ : Fin k => A)) (j : Fin m) :
    factor j _ r.group.value = inner A k j 0 (Step.mat r.first) +
      west A k j r.west + inner A k j 1 (Step.mat r.core) + east A k j r.east +
      inner A k j 2 (Step.mat r.last) := by
  let X := Reg A k
  have he (M : Op X) : extend X (Equiv.refl (X × X)) (rightOp X X M) =
      rightOp X _ (leftOp X X M) := by rw [right_eq,extend_pair,right_eq];rfl
  have hh (M : Op X) : extend X (prodComm X X) (rightOp X X M) =
      rightOp X _ (rightOp X X M) := by
    rw [right_eq,extend_pair,right_eq]
    congr 1
    ext x y;exact mul_comm _ _
  rw [Row.value,Row.left,Row.right,center_add,center_eq,couple,couple]
  simp only [map_add]
  rw [he,hh]
  exact interleave (inner A k j 0 (Step.mat r.first)) (west A k j r.west)
    (inner A k j 1 (Step.mat r.core)) (east A k j r.east) (inner A k j 2 (Step.mat r.last))

end JointAreaLaws.Packing
