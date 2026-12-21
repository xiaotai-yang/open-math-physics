import JointAreaLaws.Distill.Kets
import Mathlib.Data.ZMod.Basic

/-! Binary characters and the unnormalized Bell basis. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

abbrev B2 := ZMod 2
abbrev Str (I : Type) := I → B2
abbrev Label (I : Type) := Str I × Str I
def sign (a : B2) : ℂ := if a=0 then 1 else -1

theorem binary (a : B2) : a=0 ∨ a=1 := by revert a;decide
theorem twice (a : B2) : a+a = 0 := by revert a;decide

@[simp] theorem sign_zero : sign 0 = 1 := if_pos rfl
@[simp] theorem sign_one : sign 1 = -1 := if_neg one_ne_zero
theorem sign_add (a b : B2) : sign (a+b) = sign a * sign b := by
  rcases binary a with h|h <;> rcases binary b with g|g <;> rw [h,g] <;> simp [twice]
@[simp] theorem sign_star (a : B2) : star (sign a) = sign a := by
  unfold sign;split <;> simp
@[simp] theorem norm_sign (a : B2) : ‖sign a‖ = 1 := by unfold sign;split <;> simp

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
@[simp] theorem plus_self (v : Str I) : v+v=0 := funext fun _ => twice _
omit [Fintype I] in
@[simp] theorem add_cancel_bit (x y : Str I) : x+y+y=x := by rw [add_assoc,plus_self,add_zero]
omit [Fintype I] in
theorem add_zero_bit (x y : Str I) : x+y=0 ↔ x=y := by
  constructor
  · intro h; rw [← add_cancel_bit x y,h,zero_add]
  rintro rfl; exact plus_self _

theorem size_str (I : Type) [Fintype I] [DecidableEq I] :
    Fintype.card (Str I) = 2 ^ Fintype.card I := by rw [Fintype.card_fun,ZMod.card]

def chi (x y : Str I) := sign (∑ i, x i*y i)
theorem chi_flip (x y : Str I) : chi x y = chi y x := by simp only [chi,mul_comm]
@[simp] theorem chi_zero (y : Str I) : chi 0 y = 1 := by simp [chi]
@[simp] theorem chi_zero' (y : Str I) : chi y 0 = 1 := by simp [chi]
@[simp] theorem chi_star (x y : Str I) : star (chi x y) = chi x y := sign_star _
@[simp] theorem chi_norm (x y : Str I) : ‖chi x y‖ = 1 := norm_sign _
theorem chi_add (x y z : Str I) : chi (x+y) z = chi x z * chi y z := by
  simp only [chi,Pi.add_apply,add_mul,sum_add_distrib,sign_add]
theorem chi_add' (x y z : Str I) : chi x (y+z) = chi x y * chi x z := by
  simp only [chi,Pi.add_apply,mul_add,sum_add_distrib,sign_add]
@[simp] theorem chi_twice (x y : Str I) : chi x y * chi x y = 1 := by rw [← chi_add,plus_self,chi_zero]

def delta [DecidableEq I] (i : I) : Str I := fun j => if j=i then 1 else 0

theorem chi_delta [DecidableEq I] (i : I) (x : Str I) : chi x (delta i) = sign (x i) := by
  simp [chi,delta,mul_ite]

variable [DecidableEq I]

theorem chi_sum (x : Str I) :
    ∑ y, chi x y = if x=0 then (Fintype.card (Str I):ℂ) else 0 := by
  classical
  split
  · rename_i h;subst x;simp
  rename_i h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have ht : x i=1 := (binary _).resolve_left hi
  let d := delta i
  have he := Equiv.sum_comp (Equiv.addRight d) (chi x)
  have hh : chi x d = -1 := by rw [chi_delta,ht,sign_one]
  simp only [Equiv.coe_addRight,chi_add',hh,mul_neg_one,sum_neg_distrib] at he
  exact neg_eq_self.mp he

abbrev size (I : Type) [Fintype I] [DecidableEq I] := Fintype.card (Str I)

open Classical in
def bell (e : Label I) : Vec (Str I) (Str I) :=
  fun z => if z.1+z.2=e.1 then chi e.2 z.1 else 0

omit [DecidableEq I] in
theorem bell_entry (e : Label I) (x y : Str I) :
    bell e (x,y) = if y=x+e.1 then chi e.2 x else 0 := by
  unfold bell
  apply if_congr _ rfl rfl
  change x+y=e.1 ↔ y=x+e.1
  rw [← add_right_inj x,← add_assoc,plus_self,zero_add]

omit [DecidableEq I] in
@[simp] theorem bell_star (e : Label I) (z) : star (bell e z) = bell e z := by
  unfold bell;split <;> simp

theorem bell_orth (e f : Label I) :
    br (bell e) (bell f) = if e=f then (size I:ℂ) else 0 := by
  classical
  rw [br,Fintype.sum_prod_type]
  simp only [bell_star]
  simp only [bell_entry,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,add_right_inj]
  by_cases h : e.1=f.1
  · simp only [h,if_true,← chi_add,chi_sum,add_zero_bit]
    exact if_congr (by simp [Prod.ext_iff,h]) rfl rfl
  simp [h,show e ≠ f from fun hh => h (congrArg Prod.fst hh)]

theorem bell_resolve (z w : Label I) :
    (∑ e,bell e z * bell e w) = if z=w then (size I:ℂ) else 0 := by
  classical
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [bell,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  by_cases h : w.1+w.2=z.1+z.2
  · simp only [h,if_true,← chi_add', ← chi_flip (z.1+w.1),chi_sum,add_zero_bit]
    exact if_congr ⟨fun e => Prod.ext e (add_left_cancel (a := z.1) (by rw [← e] at h;exact h.symm)),
      fun e => congrArg Prod.fst e⟩ rfl rfl
  simp [h,show z ≠ w from fun e => h (by rw [e])]

end JointAreaLaws.Distill
