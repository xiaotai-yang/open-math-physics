import JointAreaLaws.Lower.Products

/-! Quadratic forms of sums of independent on-site terms. -/
noncomputable section
namespace JointAreaLaws.Lower
open Finset Matrix Gibbs Real
open scoped Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem insert_entry (M : Op X) (i : I) (x : I → X) (y : X) :
    oneFactor i M x (Function.update x i y) = M (x i) y := by
  rw [oneFactor,tensor_entry,prod_eq_single i]
  · simp
  · intro j _ hj;rw [if_neg hj,Function.update_of_ne hj,one_apply_eq]
  · simp

theorem oneFactor_apply (M : Op X) (i : I) (v : (I → X) → ℂ) (x : I → X) :
    (oneFactor i M *ᵥ v) x = (M *ᵥ (fun a => v (Function.update x i a))) (x i) := by
  symm
  refine Fintype.sum_of_injective (Function.update x i) ?_ _ _ ?_ ?_
  · intro a b h;simpa using congrFun h i
  · intro y hy
    have h : ∃ j, j ≠ i ∧ x j ≠ y j := by
      by_contra! h
      exact hy ⟨y i, funext fun j => by
        by_cases e : j = i
        · subst j;rw [Function.update_self]
        rw [Function.update_of_ne e,h j e]⟩
    obtain ⟨j,hj,he⟩ := h
    change oneFactor i M x y * v y = 0
    rw [oneFactor,tensor_entry,prod_eq_zero (mem_univ j) (by rw [if_neg hj,one_apply_ne he]),zero_mul]
  · intro a;change _ = oneFactor i M x (Function.update x i a) * _
    rw [insert_entry]

theorem split_factor (i : I) (t : X) (f : (I → X) → ℝ) :
    ∑ x, f x = ∑ y : I → X with y i = t, ∑ a, f (Function.update y i a) := by
  rw [← sum_product']
  refine sum_bij' (fun x _ => (Function.update x i t,x i))
    (fun p _ => Function.update p.1 i p.2) ?_ (fun _ _ => mem_univ _) ?_ ?_ ?_
  · simp
  · simp
  · rintro ⟨y,a⟩ h
    have ht : y i = t := (mem_filter.mp (mem_product.mp h).1).2
    simp [← ht]
  · simp

theorem factor_form (M : Op X) (i : I) (t : X) (v : (I → X) → ℂ) :
    form (oneFactor i M) v =
    ∑ y : I → X with y i = t, form M (fun a => v (Function.update y i a)) := by
  rw [form_pair,split_factor i t]
  simp only [form_pair,oneFactor_apply,Function.update_self,Function.update_idem]

def paired (D : Energy I) (E : Energy X) : Energy (I × X) where
  U := D.U ⊗ₖ E.U
  unit := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [star_eq_conjTranspose,conjTranspose_kronecker,← mul_kronecker_mul,
      D.U_mul_star,E.U_mul_star,one_kronecker_one]
  E p := D.E p.1 + E.E p.2

theorem paired_Z (D : Energy I) (E : Energy X) : (paired D E).Z = D.Z * E.Z := by
  simp only [paired,Energy.Z,Fintype.sum_prod_type,neg_add,exp_add,sum_mul,mul_sum]
  rw [sum_comm]

theorem paired_mat (D : Energy I) (E : Energy X) :
    (paired D E).mat = (D.mat ⊗ₖ (1 : Op X)) + ((1 : Op I) ⊗ₖ E.mat) := by
  have hd : diagonal (fun p : I × X => ((D.E p.1 + E.E p.2:ℝ) : ℂ)) =
      diagonal (fun i => (D.E i : ℂ)) ⊗ₖ (1 : Op X) +
      (1 : Op I) ⊗ₖ diagonal (fun x => (E.E x : ℂ)) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases h : i = j <;> by_cases e : x = y <;> simp [h,e,kroneckerMap_apply]
  simp only [paired,Energy.mat,hd,conjTranspose_kronecker,Matrix.mul_add,Matrix.add_mul,
    ← mul_kronecker_mul,mul_one,D.U_mul_star,E.U_mul_star]

theorem paired_form (D : Energy I) (E : Energy X) (v : I × X → ℂ) :
    form (paired D E).mat v = (∑ x,form D.mat (fun i => v (i,x))) +
      (∑ i,form E.mat (fun x => v (i,x))) := by
  rw [paired_mat,form_add,form_pair,form_pair,Fintype.sum_prod_type,Fintype.sum_prod_type,
    sum_comm]
  simp [form_pair,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.one_apply,ite_mul,mul_ite]

end JointAreaLaws.Lower
