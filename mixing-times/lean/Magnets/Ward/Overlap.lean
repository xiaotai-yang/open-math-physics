import Magnets.Ward.Weight

/-! # The first-order variation of the normalized overlap vanishes -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S U : Region 2} {o x y z a b : Site 2}
  {m n r s t : ℕ} {u v K ε : ℝ}


lemma ball_mass (x : Site 2) (p : 0 < t) : ((ball x t).card:ℝ) ≤ 36*mass t := by
  rw [ball_card]
  push_cast
  have i : (1:ℝ) ≤ t := Nat.one_le_cast.mpr p
  nlinarith [mass_lower p]

lemma gram_near (p : 0 < t) (m : Near r x y) :
    |gram t x y - 1| ≤ 36*invs t*r := by
  have j := invs_pos p
  have h := mass_pos p
  rw [gram,← div_self h.ne',← sub_div,abs_div,abs_of_pos h,div_le_iff₀ h]
  nth_rw 1 [← mass_eq t x (Subset.refl _)]
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (g:=fun _ => invs t*r) ?_).trans ?_)
  · intro i _
    rw [sq,←mul_sub,abs_mul,abs_of_nonneg (tent_unit p i x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (tent_unit p i x).2).trans (tent_lip p i m)
  rw [sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (ball_mass x p)
    (show 0 ≤ invs t*r by positivity)]

lemma triple_mass (p : 0 < t) (x y z : Site 2) :
    ((ball x t ∪ ball y t ∪ ball z t).card:ℝ) ≤ 108*mass t := by
  have i : (ball x t ∪ ball y t ∪ ball z t).card ≤ (ball x t).card +
      (ball y t).card + (ball z t).card :=
    (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl)
  have h := Nat.cast_le (α:=ℝ) |>.mpr i
  push_cast at h
  linarith only [ball_mass x p,ball_mass y p,ball_mass z p,h]

lemma gram_flat (p : 0 < t) (hx : Near s z x) (hy : Near s z y) (m : Near r x y) :
    |gram t z y - gram t z x| ≤ 108*(s*invs t)*(invs t*r) := by
  let I := ball x t ∪ ball y t ∪ ball z t
  have i : ball x t ⊆ I := subset_union_left.trans subset_union_left
  have j : ball y t ⊆ I := subset_union_right.trans subset_union_left
  have k : ball z t ⊆ I := subset_union_right
  let F := fun a => (tent t a y - tent t a x) *
    ((tent t a z - tent t a x)+(tent t a z - tent t a y))
  have b : ∑ a ∈ I, F a =
      2*((∑ a ∈ I, tent t a z*tent t a y)-(∑ a ∈ I, tent t a z*tent t a x)) := by
    apply Eq.trans (b:=∑ a ∈ I, (2*(tent t a z*tent t a y-tent t a z*tent t a x)
      + tent t a x^2 - tent t a y^2))
    · exact sum_congr rfl fun a _ => by unfold F; ring
    simp only [sum_add_distrib,sum_sub_distrib,←Finset.mul_sum,mass_eq _ _ i,mass_eq _ _ j,
      add_sub_cancel_right]
  have u := invs_pos p
  have v := mass_pos p
  have h : |∑ a ∈ I, F a| ≤ I.card * (invs t*r*(invs t*s+invs t*s)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (g:=fun _ => invs t*r*(invs t*s+invs t*s)) ?_).trans_eq
        (by rw [sum_const,nsmul_eq_mul]))
    intro a _
    unfold F
    rw [abs_mul]
    exact mul_le_mul (tent_lip p a m) ((abs_add_le _ _).trans
      (add_le_add (tent_lip p a hx.symm) (tent_lip p a hy.symm))) (abs_nonneg _) (by positivity)
  rw [b,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [gram_eq _ _ _ k,gram_eq _ _ _ k,←sub_div,abs_div,abs_of_pos v,div_le_iff₀ v]
  have l : (I.card:ℝ) ≤ 108*mass t := triple_mass p x y z
  linarith only [h,mul_le_mul_of_nonneg_right l
    (show 0 ≤ invs t*r*(invs t*s+invs t*s) by positivity)]

end Magnets.Ward
