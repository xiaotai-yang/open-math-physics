import JointAreaLaws.Decode.Product

/-! Selecting a row commutes with taking a partial trace, and products
remain products. These identities also cover non-identical rows. -/
noncomputable section
namespace JointAreaLaws.Decode
open Gibbs Matrix Real Finset Lower Equiv CkgGap
open scoped Kronecker ComplexOrder MatrixOrder
variable {I X Y : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

def separate (ρ : State (I → X × Y)) := ρ.relabel (together I X Y)
def front (ρ : State (I → X × Y)) := left (separate ρ)
def back (ρ : State (I → X × Y)) := right (separate ρ)

omit [Fintype X] [DecidableEq I] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem tensor_pair (M : I → Op X) (N : I → Op Y) :
    (tensor (fun i => M i ⊗ₖ N i)).submatrix (together I X Y) (together I X Y) =
      tensor M ⊗ₖ tensor N := by
  ext x y
  simp only [submatrix_apply,tensor_entry,together,coe_fn_mk,kroneckerMap_apply,prod_mul_distrib]

omit [Fintype X] [Fintype Y] in
theorem factor_first (M : Op X) (i : I) :
    (oneFactor i (M ⊗ₖ (1:Op Y))).submatrix (together I X Y) (together I X Y) =
      oneFactor i M ⊗ₖ (1:Op (I → Y)) := by
  have ht (j : I) :
      (if j = i then M ⊗ₖ (1:Op Y) else 1) = (if j = i then M else 1) ⊗ₖ (1:Op Y) := by
    split <;> simp
  simp only [oneFactor,ht,tensor_pair,tensor_one]

omit [Fintype X] [Fintype Y] in
theorem factor_second (M : Op Y) (i : I) :
    (oneFactor i ((1:Op X) ⊗ₖ M)).submatrix (together I X Y) (together I X Y) =
      (1:Op (I → X)) ⊗ₖ oneFactor i M := by
  have ht (j : I) :
      (if j = i then (1:Op X) ⊗ₖ M else 1) = (1:Op X) ⊗ₖ (if j = i then M else 1) := by
    split <;> simp
  simp only [oneFactor,ht,tensor_pair,tensor_one]

theorem row_front (ρ : State (I → X × Y)) (i : I) :
    (row (front ρ) i).mat = (left (row ρ i)).mat := by
  apply State.mat_ext; intro M
  rw [row_mean,front,left_mean,← factor_first,separate,State.relabel_mean,left_mean,row_mean]

theorem row_back (ρ : State (I → X × Y)) (i : I) :
    (row (back ρ) i).mat = (right (row ρ i)).mat := by
  apply State.mat_ext; intro M
  rw [row_mean,back,right_mean,← factor_second,separate,State.relabel_mean,right_mean,row_mean]

theorem ensemble_front (f : I → State (X × Y)) :
    (front (ensemble f)).mat = (ensemble fun i => left (f i)).mat := by
  rw [front,left_mat,separate,State.relabel_mat,ensemble_mat,ensemble_mat]
  ext x y
  simp only [matPtrace2,submatrix_apply,tensor_entry,left_mat,together,coe_fn_mk,Fintype.prod_sum]

theorem ensemble_back (f : I → State (X × Y)) :
    (back (ensemble f)).mat = (ensemble fun i => right (f i)).mat := by
  rw [back,right_mat,separate,State.relabel_mat,ensemble_mat,ensemble_mat]
  ext x y
  simp only [matPtrace1,submatrix_apply,tensor_entry,right_mat,together,coe_fn_mk,Fintype.prod_sum]

theorem row_ensemble (f : I → State X) (i : I) :
    (row (ensemble f) i).mat = (f i).mat := by
  apply State.mat_ext
  intro M
  rw [row_mean,State.mean,State.mean,ensemble_mat,oneFactor,tensor_mul]
  have he (j : I) : ((f j).mat * (if j = i then M else 1)).trace =
      if j = i then ((f j).mat*M).trace else 1 := by split <;> simp
  have ht (A : I → Op X) : (tensor A).trace = ∏ i,(A i).trace := by
    simp only [Matrix.trace,Matrix.diag_apply,tensor_entry,Fintype.prod_sum]
  rw [ht]
  simp only [he,prod_ite_eq',mem_univ,if_true]

def copies (I : Type) (e : X ≃ Y) : (I → X) ≃ (I → Y) :=
  Equiv.arrowCongr (Equiv.refl _) e

theorem row_relabel (ρ : State (I → Y)) (e : X ≃ Y) (i) :
    (row (ρ.relabel (copies I e)) i).mat = ((row ρ i).relabel e).mat := by
  apply State.mat_ext
  intro M
  let B := M.submatrix e.symm e.symm
  have he : (oneFactor i B).submatrix (copies I e) (copies I e) = oneFactor i M := by
    ext x y
    simp [factor_entry,copies,B]
  have hM : B.submatrix e e = M := by ext;simp [B]
  rw [row_mean,← he,State.relabel_mean,← row_mean,← State.relabel_mean (row ρ i) e B,hM]

theorem ensemble_relabel (f : I → State Y) (e : X ≃ Y) :
    ((ensemble f).relabel (copies I e)).mat = (ensemble fun i => (f i).relabel e).mat := by
  rw [State.relabel_mat,ensemble_mat,ensemble_mat]
  ext x y;simp [tensor_entry,copies]

end JointAreaLaws.Decode
