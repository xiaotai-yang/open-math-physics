import JointAreaLaws.Search.Window

/-! Split the two disjoint windows one after the other. The same bounded cost works even when the exterior contains classical control flags. -/
noncomputable section
namespace JointAreaLaws.Search
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Stitch Cells
variable {A B C X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype C] [DecidableEq C] [Nonempty C]
  (L : Op (A × X)) (R : Op (C × X)) (N : Op (B × Y)) (S : Op (C × Y))

def outside (L : Op (A × X)) (N : Op (B × Y)) :=
  renameOp (interchange A B X Y) (combine L N)

def center (R : Op (C × X)) (S : Op (C × Y)) :=
  renameOp (prodAssoc C X Y).symm (padded S R)

def rest (S : Op (C × Y)) (N : Op (B × Y)) :=
  renameOp (prodAssoc C B Y).symm (shared S N)

def second (B C X Y : Type) : (C × B × Y) × X ≃ (B × C × X) × Y where
  toFun z := ((z.1.2.1,z.1.1,z.2),z.1.2.2)
  invFun z := ((z.1.2.1,z.1.1,z.2),z.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def first (A B C X Y : Type) : (A × C × B × Y) × X ≃ ((A × B) × C) × X × Y where
  toFun z := (((z.1.1,z.1.2.2.1),z.1.2.1),z.2,z.1.2.2.2)
  invFun z := ((z.1.1.1,z.1.2,z.1.1.2,z.2.2),z.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [Nonempty C] in
theorem unsplit : shared L (padded R (rest S N)) =
    renameOp (first A B C X Y) (shared (outside L N) (center R S)) := by
  ext ⟨⟨a,c,b,y⟩,x⟩ ⟨⟨a',c',b',y'⟩,x'⟩
  simp only [first,outside,center,rest,shared,padded,combine,placeL,placeR,
    left_eq,right_eq,onFactor_apply,submatrix_apply,Prod.swap,relabel_entry,move,
    prodAssoc_apply,prodCongr_apply,prodComm_apply,prodAssoc_symm_apply,Prod.map_apply,
    Equiv.refl_apply,Equiv.trans_apply,kroneckerMap_apply,interchange,
    Equiv.prodProdProdComm_apply,coe_fn_mk,Matrix.add_apply,
    add_mul]
  simp only [one_apply,Prod.mk.injEq,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,one_mul,
    ← ite_and,and_comm,and_left_comm,and_assoc]
  abel

omit [Nonempty X] [Nonempty Y] [Nonempty B] [Nonempty C] in
theorem halfway : padded R (rest S N) = renameOp (second B C X Y) (shared N (padded S R)) := by
  ext ⟨⟨c,b,y⟩,x⟩ ⟨⟨c',b',y'⟩,x'⟩
  simp only [second,rest,shared,padded,placeL,placeR,
    left_eq,onFactor_apply,submatrix_apply,Prod.swap,relabel_entry,move,
    prodAssoc_apply,prodCongr_apply,prodComm_apply,prodAssoc_symm_apply,Prod.map_apply,
    Equiv.refl_apply,Equiv.trans_apply,kroneckerMap_apply,
    coe_fn_mk,Matrix.add_apply,
    add_mul]
  simp only [one_apply,Prod.mk.injEq,mul_ite,mul_zero,mul_one,
    ← ite_and,and_comm]
  abel

omit [Nonempty X] [Nonempty Y] [Nonempty C] in
theorem inside (U : Op X) (V : Op Y) :
    couple (center R S) (-(combine U V)) = center (couple R (-U)) (couple S (-V)) := by
  ext ⟨c,x,y⟩ ⟨c',x',y'⟩
  simp only [center,padded,couple,combine,placeL,
    left_eq,right_eq,onFactor_apply,submatrix_apply,Prod.swap,relabel_entry,move,
    prodAssoc_apply,prodCongr_apply,prodComm_apply,prodAssoc_symm_apply,Prod.map_apply,
    Equiv.refl_apply,Equiv.trans_apply,kroneckerMap_apply,
    Matrix.add_apply,Matrix.neg_apply,
    mul_add,add_mul,mul_neg,neg_mul]
  simp only [one_apply,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,one_mul,
    ← ite_and,and_comm]
  abel

omit [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] in
theorem external (U : Op X) (V : Op Y) :
    couple (outside L N) (combine U V) = outside (couple L U) (couple N V) := by
  ext ⟨⟨a,b⟩,x,y⟩ ⟨⟨a',b'⟩,x',y'⟩
  simp only [outside,couple,combine,
    left_eq,right_eq,relabel_entry,
    kroneckerMap_apply,interchange,
    Equiv.prodProdProdComm_apply,Matrix.add_apply,
    mul_add,add_mul]
  simp only [one_apply,Prod.mk.injEq,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,one_mul,
    ← ite_and,and_comm,and_left_comm,and_assoc]
  abel

variable {L R N S}

omit [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] in
theorem outside_h (hl : L.IsHermitian) (hn : N.IsHermitian) : (outside L N).IsHermitian :=
  embed_hermitian _ (combine_h hl hn)
omit [Nonempty X] [Nonempty Y] [Nonempty C] in
theorem center_h (hr : R.IsHermitian) (hs : S.IsHermitian) : (center R S).IsHermitian :=
  embed_hermitian _ (padded_h hs hr)

theorem double {c d : ℝ} (h₁ : Window L R c) (h₂ : Window N S d) :
    ∃ (U : Op X) (V : Op Y),U.IsHermitian ∧ V.IsHermitian ∧
    loss (outside L N) (center R S) (combine U V) ≤
      pressure (shared (outside L N) (center R S)) + (c+d) := by
  obtain ⟨U,hu,he⟩ := h₁.2.2 _ (rest S N) (embed_hermitian _ (shared_h h₂.2.1 h₂.1))
  have hru := couple_h h₁.2.1 hu.neg
  obtain ⟨V,hv,hg⟩ := h₂.2.2 _ (couple R (-U)) hru
  rw [unsplit,pressure_rename (shared_h (outside_h h₁.1 h₂.1) (center_h h₁.2.1 h₂.2.1)),halfway,
    pressure_rename (shared_h h₂.1 (padded_h h₂.2.1 hru))] at he
  refine ⟨U,V,hu,hv,?_⟩
  rw [loss,inside,external,outside,pressure_rename (combine_h (couple_h h₁.1 hu) (couple_h h₂.1 hv)),
    pressure_combine (couple_h h₁.1 hu) (couple_h h₂.1 hv),center,pressure_rename
      (padded_h (couple_h h₂.2.1 hv.neg) hru)]
  linarith


end JointAreaLaws.Search
