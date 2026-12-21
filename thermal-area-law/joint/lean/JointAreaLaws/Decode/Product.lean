import JointAreaLaws.Lower.ProductForms
import JointAreaLaws.Plane.Dilute

/-! Product reference states and single-row measurements. -/
noncomputable section
namespace JointAreaLaws.Decode
open Gibbs Matrix Real Finset Lower Equiv
open scoped Kronecker ComplexOrder MatrixOrder
variable {I X Y : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

def together (I X Y : Type) : ((I → X) × (I → Y)) ≃ (I → X × Y) where
  toFun x i := (x.1 i,x.2 i)
  invFun y := (fun i => (y i).1,fun i => (y i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def row (ρ : State (I → X)) (i : I) := left (ρ.relabel (funSplitAt i X).symm)

theorem row_faithful [Nonempty X] {ρ : State (I → X)} (h : ρ.Faithful) (i : I) :
    (row ρ i).Faithful := Plane.faithful_left fun _ => h _

omit [Fintype X] in
theorem factor_entry (i : I) (M : Op X) (x y : I → X) :
    oneFactor i M x y = if ∀ j,j ≠ i → x j = y j then M (x i) (y i) else 0 := by
  rw [oneFactor,tensor_entry,← mul_prod_erase _ _ (mem_univ i),if_pos rfl]
  by_cases h : ∀ j,j ≠ i → x j = y j
  · rw [if_pos h,prod_eq_one (fun j hj => ?_),mul_one]
    have he := (mem_erase.mp hj).1
    rw [if_neg he,h j he,one_apply_eq]
  · rw [if_neg h]
    push Not at h;obtain ⟨j,hj,he⟩ := h
    rw [prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ _⟩) (by rw [if_neg hj,one_apply_ne he]),mul_zero]

theorem factor_ident (i : I) (M : Op X) :
    oneFactor i M = onFactor (funSplitAt i X) M := by
  ext x y
  rw [factor_entry,onFactor_apply,submatrix_apply,kroneckerMap_apply,one_apply]
  have h : (funSplitAt i X x).2 = (funSplitAt i X y).2 ↔ ∀ j,j ≠ i → x j = y j :=
    ⟨fun h j hj => congrFun h ⟨j,hj⟩,fun h => funext fun j => h j j.property⟩
  simp only [h,mul_ite,mul_one,mul_zero]
  rfl

theorem row_mean (ρ : State (I → X)) (i : I) (M : Op X) :
    (row ρ i).mean M = ρ.mean (oneFactor i M) := by
  rw [row,left_mean,factor_ident]
  have he := ρ.relabel_mean (funSplitAt i X).symm (onFactor (funSplitAt i X) M)
  simpa [onFactor_apply,submatrix_submatrix] using he

def ensemble (f : I → State X) : State (I → X) where
  U := tensor (fun i => (f i).U)
  unit := by
    apply mem_unitaryGroup_iff.mpr
    rw [star_eq_conjTranspose,tensor_star,tensor_mul]
    simp only [State.U_mul_star,tensor_one]
  p x := ∏ i, (f i).p (x i)
  pos _ := prod_nonneg fun _ _ => State.pos _ _
  sum := by
    rw [← Fintype.prod_sum (κ := fun _ => X) (fun i x => (f i).p x)]
    simp only [State.sum,prod_const_one]

theorem ensemble_faithful {f : I → State X} (h : ∀ i, (f i).Faithful) :
    (ensemble f).Faithful := fun _ => prod_pos fun i _ => h i _

theorem ensemble_mat (f : I → State X) :
    (ensemble f).mat = tensor (fun i => (f i).mat) := by
  simp only [State.mat,State.eval,ensemble,id_eq,Complex.ofReal_prod]
  rw [← tensor_diag (fun i x => ((f i).p x:ℂ)),tensor_star,tensor_mul,tensor_mul]

theorem ensemble_log (f : I → State X) (h : ∀ i,(f i).Faithful) :
    (ensemble f).eval log = ∑ i, oneFactor i ((f i).eval log) := by
  let U := (ensemble f).U
  let D (i : I) := diagonal (fun x => (log ((f i).p x):ℂ))
  have hd : diagonal (fun x => (log ((ensemble f).p x):ℂ)) =
      ∑ i, oneFactor i (D i) := by
    simp only [ensemble,log_prod (fun i _ => (h i _).ne'),Complex.ofReal_sum]
    have he (i : I) : oneFactor i (D i) =
        diagonal (fun x : I → X => (log ((f i).p (x i)):ℂ)) := by
      let d j (a : X) := if j = i then (log ((f i).p a):ℂ) else 1
      have hj (j) : (if j = i then D i else 1) = diagonal (d j) := by
        by_cases hh : j = i <;> simp [d,D,hh]
      simp only [oneFactor,hj,tensor_diag,d,prod_ite_eq',mem_univ,if_true]
    ext x y
    by_cases hxy : x = y <;> simp [he,Matrix.sum_apply,hxy]
  rw [State.eval,hd,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  change tensor (fun j => (f j).U) * oneFactor i (D i) * (tensor (fun j => (f j).U))ᴴ = _
  rw [oneFactor,tensor_star,tensor_mul,tensor_mul,oneFactor]
  congr 1
  funext j
  split
  · subst j;rfl
  rw [mul_one,State.U_mul_star]

theorem entropy_ensemble (ρ : State (I → X)) (f : I → State X) (h : ∀ i, (f i).Faithful) :
    ρ.entropy (ensemble f) = -S ρ - ∑ i, ((row ρ i).mean ((f i).eval log)).re := by
  rw [State.entropy,State.mean_diff,Complex.sub_re,ρ.log_self,S,neg_neg,ensemble_log _ h]
  simp only [row_mean]
  simp only [State.mean,Matrix.mul_sum,trace_sum,Complex.re_sum]

end JointAreaLaws.Decode
