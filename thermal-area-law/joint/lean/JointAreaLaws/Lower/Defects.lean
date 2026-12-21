import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
A diagonal defect bound for signed exchanges. Instead of a decomposition
into representations, sum squares over all recolorings of one slot, keeping
only recolorings to a label already present. The off-diagonal terms are
exactly the exchange matrix elements. This loses one address, harmless in
an extensive lower bound.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Finset Equiv

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

def labels (x : I → C) := univ.image x

def exchange (i j : I) (x : I → C) := x ∘ Equiv.swap i j

def flipAt (i : I) (a b : C) : Equiv.Perm (I → C) :=
  Equiv.piCongrRight fun j => if j = i then Equiv.swap a b else Equiv.refl _

omit [Fintype I] [Fintype C] in
theorem flip_here (i : I) (a b : C) (x : I → C) :
    flipAt i a b x i = Equiv.swap a b (x i) := by
  change (if i = i then Equiv.swap a b else Equiv.refl _) (x i) = _
  simp

omit [Fintype I] [Fintype C] in
theorem flip_away {i j : I} (h : j ≠ i) (a b : C) (x : I → C) :
    flipAt i a b x j = x j := by
  change (if j = i then Equiv.swap a b else Equiv.refl _) (x j) = _
  simp [h]

omit [Fintype I] [Fintype C] in
theorem flip_twice (i : I) (a b : C) (x : I → C) :
    flipAt i a b (flipAt i a b x) = x := by
  funext j
  by_cases h : j = i
  · subst j; rw [flip_here,flip_here]; simp
  · rw [flip_away h,flip_away h]

omit [Fintype I] [Fintype C] in
theorem flip_swap (i j : I) (h : i ≠ j) (x : I → C) :
    flipAt j (x j) (x i) (flipAt i (x j) (x i) x) = exchange i j x := by
  funext k
  by_cases a : k = i
  · subst k; rw [flip_away h,flip_here]; simp [exchange]
  by_cases b : k = j
  · subst k; rw [flip_here,flip_away h.symm]; simp [exchange]
  rw [flip_away b,flip_away a]
  simp [exchange,Equiv.swap_apply_of_ne_of_ne a b]

def recolor (v : (I → C) → ℂ) (a b : C) (y : I → C) (i : I) :=
  if y i = a ∧ a ∈ labels (flipAt i a b y) then v (flipAt i a b y) else 0

def pairing (z w : ℂ) : ℝ := (star z * w).re

@[simp] theorem pairing_self (z : ℂ) : pairing z z = ‖z‖^2 := by
  rw [pairing, Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

omit [Fintype C] in
theorem recolor_pair (v : (I → C) → ℂ) (a b : C) (x : I → C) (i j : I) :
    pairing (recolor v a b (flipAt i a b x) i) (recolor v a b (flipAt i a b x) j) =
    if b = x i then
      (if i = j then (if a ∈ labels x then ‖v x‖^2 else 0)
       else (if a = x j then pairing (v x) (v (exchange i j x)) else 0)) else 0 := by
  have e : flipAt i a b x i = a ↔ b = x i := by
    rw [flip_here,← Equiv.eq_symm_apply]; simp [eq_comm]
  by_cases hb : b = x i
  · subst b
    by_cases hj : i = j
    · subst j
      simp [recolor,flip_twice,e]
      split <;> simp
    by_cases ha : a = x j
    · subst a
      have h₁ : x j ∈ labels x := mem_image_of_mem _ (mem_univ j)
      have h₂ : x j ∈ labels (exchange i j x) := mem_image.mpr
        ⟨i,mem_univ _,by simp [exchange]⟩
      simp [recolor,flip_twice,e,hj,flip_away (Ne.symm hj),h₁,flip_swap i j hj,h₂]
    · simp [recolor,flip_away (Ne.symm hj),ha,Ne.symm ha,hj,pairing]
  · simp [recolor,e,hb,pairing]

omit [Fintype C] [DecidableEq I] in
theorem label_count (x : I → C) : (labels x).card ≤ Fintype.card I :=
  (card_image_le.trans_eq card_univ)

omit [DecidableEq I] in
theorem pairing_sum (v : I → ℂ) : 0 ≤ ∑ i, ∑ j, pairing (v i) (v j) := by
  have h := sq_nonneg ‖∑ i,v i‖
  rw [← pairing_self] at h
  rw [pairing,Complex.star_def,map_sum,Finset.sum_mul,Complex.re_sum] at h
  simpa only [pairing,Complex.star_def, Finset.mul_sum, Complex.re_sum] using h

theorem diagonal_recolor (v : (I → C) → ℂ) (i j : I) :
    (∑ a, ∑ b, ∑ y, pairing (recolor v a b y i) (recolor v a b y j)) =
    ∑ x, if i = j then (labels x).card * ‖v x‖^2
      else pairing (v x) (v (exchange i j x)) := by
  calc
    _ = ∑ a : C, ∑ b : C, ∑ x : I → C, if b = x i then
        (if i = j then (if a ∈ labels x then ‖v x‖^2 else 0)
         else (if a = x j then pairing (v x) (v (exchange i j x)) else 0)) else 0 := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [← Equiv.sum_comp (flipAt i a b)]
      exact sum_congr rfl fun x _ => recolor_pair v a b x i j
    _ = _ := by
      conv_lhs => arg 2; ext a; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : i = j
      · simp [h]
      · simp [h]

theorem sum_exchange_bound (v : (I → C) → ℂ) :
    0 ≤ ∑ i : I, ∑ j : I, ∑ x : I → C, if i = j then (labels x).card * ‖v x‖^2
      else pairing (v x) (v (exchange i j x)) := by
  have h := sum_nonneg (s := (univ : Finset C)) fun a _ =>
    sum_nonneg (s := univ) fun b _ => sum_nonneg (s := univ) fun y _ =>
      pairing_sum (recolor v a b y)
  simp_rw [← diagonal_recolor]
  have he := Finset.sum_comm (s := (univ : Finset (I × I)))
    (t := (univ : Finset (C × C × (I → C))))
    (f := fun ij aby => pairing (recolor v aby.1 aby.2.1 aby.2.2 ij.1)
      (recolor v aby.1 aby.2.1 aby.2.2 ij.2))
  simp only [Fintype.sum_prod_type] at he
  rwa [he]

end JointAreaLaws.Lower
