import JointAreaLaws.Segment.Range

/-! Algebras of the two exteriors, their adjoining windows, and the central group in a single tensor ordering. -/
noncomputable section
namespace JointAreaLaws.Segment
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Cells Stitch Search Field
variable {A B X Y Z T : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype T] [DecidableEq T]

abbrev Full (A B X Y Z : Type) := ((A × B) × X) × Y × Z

def LL (A B X Y Z : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] :
    Op (A × Y) →⋆ₐ[ℂ] Op (Full A B X Y Z) :=
  (placeL _ _ _).comp (onFactor (interchange A B Y Z))

def RR (A B X Y Z : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] :
    Op (B × Z) →⋆ₐ[ℂ] Op (Full A B X Y Z) :=
  (placeL _ _ _).comp ((renameOp (interchange A B Y Z)).comp (rightOp _ _))

abbrev CC (A B X Y Z : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] :=
  placeR (A × B) X (Y × Z)

abbrev farL (A B X Y Z : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] :=
  (LL A B X Y Z).comp (leftOp A Y)
abbrev farR (A B X Y Z : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] :=
  (RR A B X Y Z).comp (leftOp B Z)

theorem assemble (L : Op (A × Y)) (R : Op (B × Z)) (K : Op (X × Y × Z)) :
    shared (outside L R) K = LL A B X Y Z L + RR A B X Y Z R + CC A B X Y Z K := by
  rw [shared,outside,combine,map_add,map_add];rfl

theorem farL_entry (P : Op A) (a a' : A) (b b' : B) (t t' : X × Y × Z) :
    farL A B X Y Z P (((a,b),t.1),t.2) (((a',b'),t'.1),t'.2) =
      P a a' * (1:Op B) b b' * (1:Op (X × Y × Z)) t t' := by
  rcases t with ⟨x,y,z⟩;rcases t' with ⟨x',y',z'⟩
  simp only [farL,LL,StarAlgHom.comp_apply,placeL,left_eq,onFactor_apply,submatrix_apply,
    move,interchange,prodProdProdComm_apply,prodAssoc_apply,prodAssoc_symm_apply,prodCongr_apply,
    prodComm_apply,Prod.swap,Prod.map_apply,Equiv.refl_apply,Equiv.trans_apply,kroneckerMap_apply]
  simp only [one_apply,Prod.mk.injEq,mul_ite,mul_one,mul_zero,← ite_and,and_comm,and_left_comm]

theorem farR_entry (P : Op B) (a a' : A) (b b' : B) (t t' : X × Y × Z) :
    farR A B X Y Z P (((a,b),t.1),t.2) (((a',b'),t'.1),t'.2) =
      (1:Op A) a a' * P b b' * (1:Op (X × Y × Z)) t t' := by
  rcases t with ⟨x,y,z⟩;rcases t' with ⟨x',y',z'⟩
  simp only [farR,RR,StarAlgHom.comp_apply,placeL,left_eq,right_eq,relabel_entry,onFactor_apply,
    submatrix_apply,move,interchange,prodProdProdComm_apply,prodAssoc_apply,prodAssoc_symm_apply,
    prodCongr_apply,prodComm_apply,Prod.swap,Prod.map_apply,Equiv.refl_apply,Equiv.trans_apply,kroneckerMap_apply]
  simp only [one_apply,Prod.mk.injEq,mul_ite,ite_mul,mul_one,mul_zero,one_mul,zero_mul,← ite_and,
    and_comm,and_assoc,and_left_comm]

theorem CC_entry (P : Op (X × Y × Z)) (a a' : A) (b b' : B) (t t' : X × Y × Z) :
    CC A B X Y Z P (((a,b),t.1),t.2) (((a',b'),t'.1),t'.2) =
      (1:Op A) a a' * (1:Op B) b b' * P t t' := by
  change P t t' * (1:Op (A × B)) (a,b) (a',b') = _
  rw [← one_kronecker_one (m := A) (n := B),kroneckerMap_apply,mul_comm]

theorem leftAt (U : Op Y) : CC A B X Y Z (rightOp X _ (leftOp Y Z U)) =
    LL A B X Y Z (rightOp A Y U) := by
  rw [CC,LL,StarAlgHom.comp_apply,Cells.right_eq,Cells.right_eq,placeR_pair,map_one]
  ext ⟨⟨⟨a,b⟩,x⟩,y,z⟩ ⟨⟨⟨a',b'⟩,x'⟩,y',z'⟩
  simp only [placeL,left_eq,onFactor_apply,submatrix_apply,
    move,interchange,prodProdProdComm_apply,prodAssoc_apply,prodAssoc_symm_apply,prodCongr_apply,
    prodComm_apply,Prod.swap,Prod.map_apply,Equiv.refl_apply,Equiv.trans_apply,kroneckerMap_apply]
  simp only [one_apply,Prod.mk.injEq,mul_ite,ite_mul,mul_one,mul_zero,one_mul,zero_mul,← ite_and,
    and_comm,and_assoc,and_left_comm]

theorem rightAt (V : Op Z) : CC A B X Y Z (rightOp X _ (rightOp Y Z V)) =
    RR A B X Y Z (rightOp B Z V) := by
  rw [CC,RR,StarAlgHom.comp_apply,StarAlgHom.comp_apply,right_eq X,right_eq B,placeR_pair,map_one]
  ext ⟨⟨⟨a,b⟩,x⟩,y,z⟩ ⟨⟨⟨a',b'⟩,x'⟩,y',z'⟩
  simp only [placeL,right_eq,relabel_entry,onFactor_apply,submatrix_apply,
    move,interchange,prodProdProdComm_apply,prodAssoc_apply,prodAssoc_symm_apply,prodCongr_apply,
    prodComm_apply,Prod.swap,Prod.map_apply,Equiv.refl_apply,Equiv.trans_apply,kroneckerMap_apply]
  simp only [one_apply,Prod.mk.injEq,mul_ite,ite_mul,mul_one,mul_zero,one_mul,zero_mul,← ite_and,
    and_comm,and_assoc,and_left_comm]

variable [Nonempty A] [Nonempty B] [Nonempty X] [Nonempty Y] [Nonempty Z]

theorem ll_exact : Exact (LL A B X Y Z) :=
  (Exact.on _).comp (Exact.on _)

theorem rr_exact : Exact (RR A B X Y Z) :=
  (Exact.on _).comp ((Exact.rename _).comp (Exact.on _))

theorem left_exact (A B : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B] : Exact (leftOp A B) := Exact.on (Equiv.refl _)


end JointAreaLaws.Segment
