import JointAreaLaws.Stitch.Endpoints

/-! The single and doubled overlaps are the same slab system with different endpoint identifications. -/
noncomputable section
namespace JointAreaLaws.Stitch
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {X Y V : Type} {k : ℕ} {W : Fin k → Type}
abbrev Aux (V X Y : Type) {k : ℕ} (W : Fin k → Type) := Space (V × X) Y W

def fstView (X Y : Type) (W : Fin k → Type) : Space X Y W ≃ X × (Y × Layer W) :=
  prodAssoc _ _ _

def sndView (X Y : Type) (W : Fin k → Type) : Space X Y W ≃ Y × (X × Layer W) :=
  (prodCongr (prodComm _ _) (Equiv.refl _)).trans (prodAssoc _ _ _)

def oneView (V X Y : Type) (W : Fin k → Type) : Aux V X Y W ≃ V × Space X Y W where
  toFun z := (z.1.1.1,(z.1.1.2,z.1.2),z.2)
  invFun z := (((z.1,z.2.1.1),z.2.1.2),z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def twoView (V X Y : Type) (W : Fin k → Type) :
    Aux V X Y W × Aux V X Y W ≃ ((V × V) × Space X Y W) × Space X Y W where
  toFun z := (((z.1.1.1.1,z.2.1.1.1),(z.1.1.1.2,z.2.1.2),z.1.2),
    (z.2.1.1.2,z.1.1.2),z.2.2)
  invFun z := ((((z.1.1.1,z.1.2.1.1),z.2.1.2),z.1.2.2),
    ((z.1.1.2,z.2.1.1),z.1.2.1.2),z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]

def widen (V : Type) [Fintype V] [DecidableEq V] (X Y : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (W : Fin k → Type) [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] :=
  (renameOp (oneView V X Y W)).comp (Cells.rightOp V (Space X Y W))

theorem link_widen (V : Type) [Fintype V] [DecidableEq V] {M : Op (Space X Y W)}
    (h : Net.Link M) : Net.Link (widen V X Y W M) := by
  obtain ⟨Q,j,hl,hr,hm,h₀,he⟩ := h
  let P : Net (V × X) Y W Bool :=
    ⟨fun s => Cells.rightOp V X (Q.left s),Q.right,Q.mid⟩
  have ht (s) : P.term s = widen V X Y W (Q.term s) := by
    ext ⟨⟨⟨v,x⟩,y⟩,z⟩ ⟨⟨⟨v',x'⟩,y'⟩,z'⟩
    simp only [P,Net.term,word,Cells.right_eq,of_apply,kroneckerMap_apply,widen,
      StarAlgHom.comp_apply]
    change _ = (1:Op V) v v' * (Q.left (s 0) x x' * Q.right (s (Fin.last _)) y y' *
      ∏ i,Q.mid i (s i.castSucc) (s i.succ) (z i) (z' i))
    ring
  exact ⟨P,j,fun s => (embed_norm (Cells.rightOp _ _) _).trans (hl s),hr,hm,
    by rw [ht,h₀,map_one],by rw [ht,he]⟩

theorem widen_local (V : Type) [Fintype V] [DecidableEq V] {M : Op (Space X Y W)} {b : ℝ}
    (h : Net.LocalSum M b) : Net.LocalSum (widen V X Y W M) b := by
  induction h with
  | zero => rw [map_zero];exact .zero
  | single hx c => rw [map_smul];exact .single (link_widen _ hx) _
  | add _ _ ih ik => rw [map_add];exact .add ih ik
  | mono _ h ih => exact .mono ih h

def openEnd (L : Op (V × X)) (R : Op (V × Y)) (M : Op (Space X Y W)) :=
  extend V (fstView X Y W) L + extend V (sndView X Y W) R + Cells.rightOp V _ M

def splitEnd (L : Op (V × X)) (R : Op (V × Y)) (M : Op (Space X Y W)) :=
  total (extend V (fstView X Y W) L) (extend V (sndView X Y W) R) M

variable (L : Op (V × X)) (R : Op (V × Y)) (M : Op (Space X Y W))

theorem share_left :
    leftOp _ (Layer W) (leftOp _ Y L) =
    renameOp (oneView V X Y W) (extend V (fstView X Y W) L) := by
  ext ⟨⟨⟨a,b⟩,c⟩,d⟩ ⟨⟨⟨i,j⟩,u⟩,v⟩
  change (L (a,b) (i,j)*(1:Op Y) c u)*(1:Op (Layer W)) d v =
    L (a,b) (i,j)*(1:Op (Y × Layer W)) (c,d) (u,v)
  rw [← one_kronecker_one,kroneckerMap_apply,mul_assoc]

theorem share_right :
    leftOp _ (Layer W) (placeL V X Y R) =
    renameOp (oneView V X Y W) (extend V (sndView X Y W) R) := by
  ext ⟨⟨⟨a,b⟩,c⟩,d⟩ ⟨⟨⟨i,j⟩,u⟩,v⟩
  change (R (a,c) (i,u)*(1:Op X) b j)*(1:Op (Layer W)) d v =
    R (a,c) (i,u)*(1:Op (X × Layer W)) (b,d) (j,v)
  rw [← one_kronecker_one,kroneckerMap_apply,mul_assoc]

theorem shared_eq :
    Replica.shared (widen V X Y W M) (leftOp _ Y L) (placeL V X Y R) =
      renameOp (oneView V X Y W) (openEnd L R M) := by
  rw [Replica.shared,map_add,share_left,share_right,openEnd,map_add,map_add];rfl

theorem relabel_entry {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (Z : Op B) (i j : A) : renameOp e Z i j = Z (e i) (e j) := rfl

theorem separate_eq :
    Replica.separate (widen V X Y W M) (leftOp _ Y L) (placeL V X Y R) =
      onFactor (twoView V X Y W) (splitEnd L R M) := by
  rw [Replica.separate,splitEnd,total,map_add,map_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals
    ext ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,⟨⟨e,f⟩,g⟩,h⟩ ⟨⟨⟨⟨a',b'⟩,c'⟩,d'⟩,⟨⟨e',f'⟩,g'⟩,h'⟩
    simp only [placeL,placeR,extend,Cells.left_eq,Cells.right_eq,onFactor_apply,submatrix_apply,
      Prod.swap,relabel_entry,move,prodAssoc_apply,prodCongr_apply,prodComm_apply,prodAssoc_symm_apply,Prod.map_apply,
      Equiv.refl_apply,Equiv.trans_apply,kroneckerMap_apply,twoView,fstView,sndView,
      Equiv.coe_fn_mk,widen,StarAlgHom.comp_apply,oneView,Replica.sw]
    simp only [one_apply,Prod.mk.injEq,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,one_mul,
      ← ite_and,and_comm,and_left_comm,and_assoc]


end JointAreaLaws.Stitch
