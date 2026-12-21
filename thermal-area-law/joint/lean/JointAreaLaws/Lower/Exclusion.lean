import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Powerset

/-!
Binary exclusion on a complete graph. The action on containment tests is
triangular in the test size. This is used for the two children of each
dyadic interval in the thermal counting argument.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Finset Equiv

variable {I : Type} [DecidableEq I]

def sw (i j : I) (U : Finset I) := U.map (Equiv.swap i j).toEmbedding

@[simp] theorem mem_sw (i j x : I) (U : Finset I) :
    x ∈ sw i j U ↔ Equiv.swap i j x ∈ U := by simp [sw,mem_map_equiv]

def hit (S U : Finset I) : ℝ := if S ⊆ U then 1 else 0

def flux (S U : Finset I) (i j : I) : ℝ :=
  if i ∈ S ∧ j ∉ S then hit (S.erase i) U * (if j ∈ U then 1 else 0) - hit S U else 0

theorem swap_contain {i j : I} {S U : Finset I} (hi : i ∈ S) (hj : j ∉ S) :
    S ⊆ sw i j U ↔ S.erase i ⊆ U ∧ j ∈ U := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_,by simpa using h hi⟩
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    have hne' : x ≠ j := by rintro rfl; contradiction
    simpa [swap_apply_of_ne_of_ne hne hne'] using h hx
  · rintro ⟨h,h'⟩ x hx
    rw [mem_sw]
    by_cases e : x = i
    · simpa [e]
    rw [swap_apply_of_ne_of_ne e (show x ≠ j by rintro rfl; contradiction)]
    exact h (mem_erase.mpr ⟨e,hx⟩)

theorem swap_same {i j : I} {S U : Finset I} (h : i ∈ S ↔ j ∈ S) :
    S ⊆ sw i j U ↔ S ⊆ U := by
  have hh (x) (hx : x ∈ S) : Equiv.swap i j x ∈ S := by
    by_cases he : x = i
    · subst x; simpa using h.mp hx
    by_cases he' : x = j
    · subst x; simpa using h.mpr hx
    rwa [swap_apply_of_ne_of_ne he he']
  constructor
  · intro hs x hx
    simpa using hs (hh x hx)
  · exact fun x h' => by
      intro hx
      exact (mem_sw _ _ _ _).mpr (x (hh _ hx))

theorem swap_hit (i j : I) (S U : Finset I) :
    hit S (sw i j U) - hit S U = flux S U i j + flux S U j i := by
  by_cases e : i ∈ S ↔ j ∈ S
  · simp [flux,hit,swap_same e,e]
  by_cases hi : i ∈ S
  · have hj : j ∉ S := by tauto
    simp [flux,hit,swap_contain hi hj,hi,hj,ite_and]; split_ifs <;> norm_num
  · have hj : j ∈ S := by tauto
    rw [show sw i j U = sw j i U by simp [sw,Equiv.swap_comm]]
    simp [flux,hit,swap_contain hj hi,hi,hj,ite_and]; split_ifs <;> norm_num

theorem flux_sum {S U J : Finset I} (hs : S ⊆ J) (hu : U ⊆ J) (i : I) :
    ∑ j ∈ J, flux S U i j =
    if i ∈ S then ((U.card:ℝ)-S.card+1)*hit (S.erase i) U -
      ((J.card:ℝ)-S.card+1)*hit S U else 0 := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    let F (j : I) := hit (S.erase i) U * (if j ∈ U then 1 else 0) - hit S U
    have he : ∑ j ∈ J, flux S U i j = ∑ j ∈ J \ S.erase i,F j := by
      rw [sum_sdiff_eq_sub (erase_subset _ _ |>.trans hs)]
      have hsum : ∑ j ∈ J, flux S U i j = (∑ j ∈ J,F j) - ∑ j ∈ S.erase i,F j := by
        rw [eq_sub_iff_add_eq]
        conv_lhs => rhs; rw [← filter_mem_eq_inter (s := J) (t := S.erase i) |>.trans
          (inter_eq_right.mpr ((erase_subset _ _).trans hs)),sum_filter]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ S.erase i
        · simp [hj,flux,(mem_erase.mp hj).2]
        have he' : j ∉ S ∨ j = i := by simp at hj; tauto
        rcases he' with h|heqj
        · simp [hj,flux,h,hi,F]
        subst j
        have heq : S ⊆ U ↔ S.erase i ⊆ U ∧ i ∈ U := by
          simpa [insert_erase hi] using
            (insert_subset_iff (a := i) (s := S.erase i) (t := U)).trans and_comm
        simp [flux,F,hit,heq,hi,ite_and]; split_ifs <;> norm_num
      exact hsum
    rw [he]
    by_cases he' : S.erase i ⊆ U
    · have hu' : (J \ S.erase i) ∩ U = U \ S.erase i := by
        ext x; simp only [mem_inter,mem_sdiff]; exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hu h.1,h.2⟩,h.1⟩⟩
      have h₁ : ((U \ S.erase i).card : ℝ) = U.card - (S.card:ℝ) + 1 := by
        have h₁ := card_sdiff_add_card_eq_card he'
        have h₂ := card_erase_add_one hi
        exact_mod_cast (show ((U \ S.erase i).card:ℝ) = U.card - (S.card:ℝ) + 1 by
          have a := congrArg Nat.cast (α := ℕ) (β := ℝ) h₁
          have b := congrArg Nat.cast (α := ℕ) (β := ℝ) h₂
          push_cast at a b; linarith)
      have h₂ : ((J \ S.erase i).card : ℝ) = J.card - (S.card:ℝ) + 1 := by
        have a := congrArg (fun n : ℕ => (n:ℝ)) (card_sdiff_add_card_eq_card ((erase_subset i S).trans hs))
        have b := congrArg (fun n : ℕ => (n:ℝ)) (card_erase_add_one hi)
        push_cast at a b; linarith
      simp only [F, sum_sub_distrib, ← mul_sum,sum_boole,filter_mem_eq_inter,hu',h₁,
        sum_const,nsmul_eq_mul,h₂]
      ring
    · have h : ¬ S ⊆ U := fun h => he' ((erase_subset _ _).trans h)
      simp [F,hit,he',h]
  · simp [flux,hi]

end JointAreaLaws.Lower
