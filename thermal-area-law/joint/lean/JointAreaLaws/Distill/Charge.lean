import JointAreaLaws.Distill.Layout
import JointAreaLaws.Distill.Average

/-! The error of a shared column is charged to an exchange of two
different labels, or to a duplicate. No ordered pair of positions is
charged twice for different labels in the sum over all shifts. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

namespace Slots
open Matches
variable {H C J W A B : Type} [DecidableEq H] [Inhabited H] [Fintype C] [DecidableEq C]
  [Fintype J] [DecidableEq J] [AddCommGroup J]
  (S T : Finset H) (r : C ≃ J × B2) (d : H → C)

def fresh (e : C ≃ J × B2) (j : J) :=
  d (pick S e d j) ≠ d (pick T e d j)

instance fresh_dec (e : C ≃ J × B2) : DecidablePred (fresh S T d e) := by
  unfold fresh;infer_instance

def cost (v : (H → C) → ℂ) (d : H → C) (i l : H) :=
  ‖v d + v (exchange i l d)‖^2

omit [Fintype C] [DecidableEq H] [AddCommGroup J] [Fintype J] in
theorem duplicate_count (e : C ≃ J × B2) :
    ((hits S T e d).filter fun j => ¬fresh S T d e j).card ≤
      (S.image d ∩ T.image d).card := by
  let f (j) := d (pick S e d j)
  apply card_le_card_of_injOn f
  · intro j hj
    obtain ⟨h,he⟩ := mem_filter.mp hj
    have hx := pick_spec S e d (mem_inter.mp h).1
    have hy := pick_spec T e d (mem_inter.mp h).2
    exact mem_inter.mpr ⟨mem_image_of_mem d hx.1,mem_image.mpr
      ⟨_,hy.1,(not_ne_iff.mp he).symm⟩⟩
  · intro j hj k hk he
    have h₁ : (e (f j)).1=j := (pick_spec S e d (mem_inter.mp (mem_filter.mp hj).1).1).2
    have h₂ : (e (f k)).1=k := (pick_spec S e d (mem_inter.mp (mem_filter.mp hk).1).1).2
    rw [he] at h₁
    exact h₁.symm.trans h₂

omit [Fintype C] [AddCommGroup J] [Fintype J] in
theorem split_charge (e : C ≃ J × B2) (v : (H → C) → ℂ) :
    ∑ j ∈ hits S T e d, ‖v d + v (swapPair S T e j d)‖^2 ≤
    (∑ j ∈ (hits S T e d).filter (fresh S T d e),
       cost v d (pick S e d j) (pick T e d j)) +
      (S.image d ∩ T.image d).card * (4*‖v d‖^2) := by
  rw [← sum_filter_add_sum_filter_not _ (fresh S T d e)]
  apply add_le_add
  · refine sum_le_sum fun j hj => ?_
    rw [swapPair,if_pos (mem_filter.mp hj).1,cost]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (duplicate_count S T d e)) (by positivity : 0 ≤ 4*‖v d‖^2))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨h,he⟩ := mem_filter.mp hj
  have hh := not_ne_iff.mp he
  have hx : exchange (pick S e d j) (pick T e d j) d = d := by
    funext i;unfold exchange
    rw [Function.comp_apply,Equiv.swap_apply_def]
    split_ifs <;> simp_all only
  rw [swapPair,if_pos h,hx,← two_mul,norm_mul,mul_pow]
  norm_num

omit [Fintype C] in
theorem fresh_cost (v : (H → C) → ℂ) :
    (∑ t,∑ j ∈ (hits S T (slide r t) d).filter (fresh S T d (slide r t)),
       cost v d (pick S (slide r t) d j) (pick T (slide r t) d j)) ≤
       ∑ i ∈ S,∑ l ∈ T,cost v d i l := by
  let f (p : J × J) := (pick S (slide r p.1) d p.2,pick T (slide r p.1) d p.2)
  let K := univ.filter (fun p : J × J =>
    p.2 ∈ hits S T (slide r p.1) d ∧ fresh S T d (slide r p.1) p.2)
  have he (p) (h : p ∈ K) : f p ∈ S ×ˢ T ∧ d (f p).1 ≠ d (f p).2 ∧
      key (slide r p.1) d (f p).1 = p.2 ∧ key (slide r p.1) d (f p).2 = p.2 := by
    obtain ⟨hh,hn⟩ := (mem_filter.mp h).2
    have hx := pick_spec S _ d (mem_inter.mp hh).1
    have hy := pick_spec T _ d (mem_inter.mp hh).2
    exact ⟨mem_product.mpr ⟨hx.1,hy.1⟩,hn,hx.2,hy.2⟩
  have hi : Set.InjOn f K := by
    intro p hp q hq h
    obtain ⟨_,hn,h₁,h₂⟩ := he p hp
    obtain ⟨_,_,h₃,h₄⟩ := he q hq
    rw [h] at hn h₁ h₂
    have ht : p.1=q.1 := same_shift r _ _ hn (h₁.trans h₂.symm) (h₃.trans h₄.symm)
    rw [ht] at h₁
    exact Prod.ext ht (h₁.symm.trans h₃)
  let g (p : H × H) := cost v d p.1 p.2
  have ha : ∑ p ∈ K,g (f p) ≤ ∑ q ∈ S ×ˢ T,g q := Tape.sum_embed f
    (fun _ => sq_nonneg _) (fun p hp => (he p hp).1) hi (fun _ _ => le_rfl)
  rw [sum_product] at ha
  refine le_trans (le_of_eq ?_) ha
  unfold K
  rw [sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  change _ = ∑ j : J, if j ∈ hits S T (slide r t) d ∧ fresh S T d (slide r t) j then g (f (t,j)) else 0
  rw [← sum_filter,← filter_filter,filter_mem_eq_inter,univ_inter]

end Slots
end JointAreaLaws.Distill
