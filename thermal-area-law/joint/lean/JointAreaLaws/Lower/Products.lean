import JointAreaLaws.Lower.RegisterBound

/-! Tensor products indexed by an arbitrary finite type. -/
noncomputable section
namespace JointAreaLaws.Lower
open Finset Gibbs Matrix Real

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def tensor (A : I → Op X) : Op (I → X) :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

omit [Fintype X] [DecidableEq I] [DecidableEq X] in
theorem tensor_entry (A : I → Op X) (x y : I → X) :
    tensor A x y = ∏ i, A i (x i) (y i) := rfl

omit [Fintype X] [DecidableEq I] in
theorem tensor_diag (d : I → X → ℂ) :
    tensor (fun i => diagonal (d i)) = diagonal (fun x => ∏ i, d i (x i)) := by
  ext x y
  by_cases h : x = y
  · subst y; simp [tensor_entry]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [diagonal_apply_ne _ h,tensor_entry]
  exact prod_eq_zero (mem_univ i) (diagonal_apply_ne _ hi)

omit [Fintype X] [DecidableEq I] in
theorem tensor_one : tensor (fun _ : I => (1 : Op X)) = 1 := by
  simpa only [prod_const_one,diagonal_one] using tensor_diag (fun (_ : I) (_ : X) => 1)

omit [Fintype X] [DecidableEq I] [DecidableEq X] in
theorem tensor_star (A : I → Op X) : (tensor A)ᴴ = tensor (fun i => (A i)ᴴ) := by
  ext x y
  simp [tensor_entry,conjTranspose_apply,star_prod]

omit [DecidableEq X] in
theorem tensor_mul (A B : I → Op X) : tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext x y
  simp only [tensor_entry,Matrix.mul_apply,← prod_mul_distrib,Fintype.prod_sum]

def tensorHeat (I : Type) [Fintype I] [DecidableEq I] (E : Energy X) : Energy (I → X) where
  U := tensor (fun _ => E.U)
  unit := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [star_eq_conjTranspose,tensor_star,tensor_mul]
    simp only [E.U_mul_star,tensor_one]
  E x := ∑ i, E.E (x i)

theorem tensorHeat_Z (E : Energy X) :
    (tensorHeat I E).Z = E.Z ^ Fintype.card I := by
  simp only [Energy.Z,tensorHeat,← sum_neg_distrib,exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ => X) (fun (_ : I) x => exp (-E.E x)),prod_const,card_univ]

def oneFactor (i : I) (M : Op X) := tensor (fun j => if j = i then M else 1)

theorem oneFactor_conj (E : Energy X) (i : I) :
    tensor (fun _ : I => E.U) * diagonal (fun x => (E.E (x i) : ℂ)) *
      (tensor (fun _ : I => E.U))ᴴ = oneFactor i E.mat := by
  have he : diagonal (fun x : I → X => (E.E (x i) : ℂ)) =
      tensor (fun j => if j = i then diagonal (fun a => (E.E a : ℂ)) else 1) := by
    let d (j : I) (a : X) := if j = i then (E.E a : ℂ) else 1
    have hj (j : I) : (if j = i then diagonal (fun a => (E.E a : ℂ)) else (1 : Op X)) =
        diagonal (d j) := by
      by_cases e : j = i <;> simp [e,d]
    simp only [hj,tensor_diag,d,prod_ite_eq',mem_univ,if_true]
  rw [he,tensor_star,tensor_mul,tensor_mul,oneFactor]
  congr 1
  funext j
  split
  · rfl
  rw [Matrix.mul_one,E.U_mul_star]

theorem tensorHeat_mat (E : Energy X) :
    (tensorHeat I E).mat = ∑ i : I, oneFactor i E.mat := by
  have hd : diagonal (fun x : I → X => ((∑ i, E.E (x i):ℝ) : ℂ)) =
      ∑ i : I, diagonal (fun x : I → X => (E.E (x i) : ℂ)) := by
    ext x y
    by_cases e : x = y <;> simp [e,Matrix.sum_apply]
  simp only [Energy.mat,tensorHeat,hd,Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun i _ => oneFactor_conj E i

end JointAreaLaws.Lower
