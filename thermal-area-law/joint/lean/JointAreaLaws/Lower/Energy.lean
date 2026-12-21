import JointAreaLaws.Lower.Signed

/-! Quadratic forms of exchanges and control of missing labels. -/
noncomputable section
namespace JointAreaLaws.Lower
open Gibbs Matrix Finset Equiv

variable {X : Type} [Fintype X]

def form (M : Op X) (v : X → ℂ) : ℝ := (star v ⬝ᵥ (M *ᵥ v)).re
def mass (v : X → ℂ) : ℝ := ∑ x, ‖v x‖ ^ 2

theorem form_pair (M : Op X) (v : X → ℂ) :
    form M v = ∑ x, pairing (v x) ((M *ᵥ v) x) := by
  simp only [form,pairing,dotProduct,Pi.star_apply,Complex.re_sum]

@[simp] theorem form_one [DecidableEq X] (v : X → ℂ) : form 1 v = mass v := by
  simp [form_pair,mass]
@[simp] theorem form_zero (v : X → ℂ) : form 0 v = 0 := by simp [form]

theorem form_add (P Q : Op X) (v : X → ℂ) : form (P+Q) v = form P v + form Q v := by
  rw [form,add_mulVec,dotProduct_add,Complex.add_re]; rfl

theorem form_sub (P Q : Op X) (v : X → ℂ) : form (P-Q) v = form P v - form Q v := by
  rw [form,sub_mulVec,dotProduct_sub,Complex.sub_re]; rfl

theorem form_scale (r : ℝ) (P : Op X) (v : X → ℂ) : form ((r:ℂ) • P) v = r * form P v := by
  rw [form,smul_mulVec,dotProduct_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]; rfl

theorem form_sum {α : Type} (s : Finset α) (M : α → Op X) (v : X → ℂ) :
    form (∑ i ∈ s,M i) v = ∑ i ∈ s, form (M i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [sum_insert h,sum_insert h,form_add,ih]

theorem form_gram (M : Op X) (v : X → ℂ) : form (Mᴴ * M) v = mass (M *ᵥ v) := by
  rw [form,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec]
  simp only [mass,dotProduct,Pi.star_apply,Complex.re_sum,← pairing_self]
  rfl

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

theorem signed_sq (i j : I) : signed C i j * signed C i j = 1 := by
  by_cases e : i = j <;> simp [signed,e]
  exact neg_neg _

theorem bond_mass (i j : I) (v : (I → C) → ℂ) :
    2*form (bond C i j) v = mass (bond C i j *ᵥ v) := by
  have h : (bond C i j)ᴴ * bond C i j = bond C i j + bond C i j := by
    rw [bond_star,bond,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,signed_sq]
    abel
  rw [← form_gram,h,form_add,two_mul]

theorem bond_nonneg (i j : I) (v : (I → C) → ℂ) : 0 ≤ form (bond C i j) v := by
  have ht : 0 ≤ mass (bond C i j *ᵥ v) := sum_nonneg fun _ _ => sq_nonneg _
  linarith [bond_mass i j v]

theorem bond_energy {i j : I} (h : i ≠ j) (v : (I → C) → ℂ) :
    form (bond C i j) v = mass v + ∑ x, pairing (v x) (v (exchange i j x)) := by
  rw [bond,signed,if_neg h,sub_neg_eq_add,form_add,form_one,form_pair]
  simp only [onSlots_apply,exchange]

def defectEnergy (v : (I → C) → ℂ) :=
  ∑ x, ((Fintype.card I:ℝ) - (labels x).card) * ‖v x‖^2

theorem complete_defects (v : (I → C) → ℂ) :
    Fintype.card I * (defectEnergy v - mass v) ≤ form (complete C univ) v := by
  let N := (Fintype.card I:ℝ)
  let A := ∑ x, (labels x).card * ‖v x‖ ^ 2
  let F (i j : I) := ∑ x, if i = j then (labels x).card * ‖v x‖^2
    else pairing (v x) (v (exchange i j x))
  have he (i j : I) : form (bond C i j) v =
      F i j + mass v - (if j = i then A + mass v else 0) := by
    by_cases h : i = j
    · subst j; simp [F,A]
    rw [bond_energy h,if_neg (Ne.symm h),sub_zero,add_comm]
    simp only [F,if_neg h]
  have ht : 0 ≤ ∑ i, ∑ j, F i j := sum_exchange_bound v
  have hm : defectEnergy v = N*mass v - A := by
    simp only [defectEnergy,sub_mul,sum_sub_distrib,N,A,mass,← Finset.mul_sum]
  rw [hm,complete,form_sum]
  simp only [form_sum,he,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',mem_univ,if_true]
  unfold N
  linarith

end JointAreaLaws.Lower
