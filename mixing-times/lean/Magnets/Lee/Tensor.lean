import Gibbs.Geometry.Pauli

/-! # Sitewise tensor products in the computational basis -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y : Λ} {A B C D : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}

def weave (F : Λ → Op Bool) : Op (Bits Λ) :=
  Matrix.of fun i j => ∏ x, F x (i x) (j x)

omit [DecidableEq ι] in
lemma weave_entry (F : Λ → Op Bool) (i j : Bits Λ) :
    weave F i j = ∏ x, F x (i x) (j x) := rfl

lemma weave_mul (F G : Λ → Op Bool) :
    weave F * weave G = weave (fun x => F x * G x) := by
  ext i j : 1
  simp only [Matrix.mul_apply,weave_entry,← prod_mul_distrib]
  exact (Fintype.prod_sum fun x : Λ => fun b : Bool => F x (i x) b * G x b (j x)).symm

omit [DecidableEq ι] in
lemma weave_one (Λ : Finset ι) : weave (fun _ : Λ => 1) = 1 := by
  ext i j : 1
  simp only [weave_entry,one_apply,Fintype.prod_ite_zero,prod_const_one,funext_iff]

lemma weave_trace (F : Λ → Op Bool) :
    trace (weave F) = ∏ x, trace (F x) :=
  (Fintype.prod_sum fun x : Λ => fun b : Bool => F x b b).symm

lemma weave_site (x : Λ) (Y : Op Bool) :
    weave (fun i => if i=x then Y else 1) = atSite x Y := by
  classical
  ext i j : 1
  rw [weave_entry,atSite_apply,← mul_prod_erase _ _ (mem_univ x),if_pos rfl]
  by_cases h : AgreeOff {x.val} i j
  · rw [if_pos h,prod_eq_one,mul_one]
    intro y hy
    have n := (mem_erase.mp hy).1
    rw [if_neg n,h y (by simpa using (show y.val ≠ x.val from fun e => n (Subtype.ext e))),
      one_apply_eq]
  rw [if_neg h]
  unfold AgreeOff at h
  push Not at h
  obtain ⟨y,p,k⟩ := h
  have n : y ≠ x := by intro e;rw [e] at p;exact p (mem_singleton_self _)
  rw [prod_eq_zero (mem_erase.mpr ⟨n,mem_univ _⟩) (by rw [if_neg n,one_apply_ne k]),mul_zero]

def prepareBits (x : Λ → Bool → ℂ) (i : Bits Λ) := ∏ a, x a (i a)

omit [DecidableEq ι] in
lemma weave_vec (x y : Λ → Bool → ℂ) :
    weave (fun i => vecMulVec (x i) (y i)) = vecMulVec (prepareBits x) (prepareBits y) := by
  ext i j : 1
  simp only [weave_entry,vecMulVec_apply,prepareBits,prod_mul_distrib]

lemma weave_change (F : Λ → Op Bool) (x : Λ) (B : Op Bool) (i j : Bits Λ) :
    weave (Function.update F x B) i j =
      B (i x) (j x) * ∏ y ∈ univ.erase x, F y (i y) (j y) := by
  rw [weave_entry,← mul_prod_erase _ _ (mem_univ x),Function.update_self]
  exact congrArg (_ * ·) (prod_congr rfl fun y m =>
    by rw [Function.update_of_ne (mem_erase.mp m).1])

def weaveAt (F : Λ → Op Bool) (x : Λ) : Op Bool →ₗ[ℂ] Op (Bits Λ) where
  toFun Y := weave (Function.update F x Y)
  map_add' Y Z := by
    ext i j : 1
    rw [Matrix.add_apply,weave_change,weave_change,weave_change,Matrix.add_apply,add_mul]
  map_smul' c Y := by
    ext i j : 1
    rw [weave_change,Matrix.smul_apply,Matrix.smul_apply,weave_change,smul_eq_mul,mul_assoc];rfl

omit [DecidableEq ι] in
lemma weave_cont : Continuous (weave (Λ:=Λ)) := by
  apply continuous_matrix
  intro i j
  simp only [weave_entry]
  fun_prop

end Magnets.Lee
