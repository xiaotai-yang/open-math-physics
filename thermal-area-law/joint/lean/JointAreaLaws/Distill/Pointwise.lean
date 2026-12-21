import JointAreaLaws.Distill.Charge

/-! Average gain in terms of complete exchange energy on a register
string. The estimate is independent of the clock state. -/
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

def defectCount (S T : Finset H) (d : H → C) := missing (S.image d) (T.image d)
def toll (S T : Finset H) (v : (H → C) → ℂ) (d : H → C) :=
  ∑ i ∈ S,∑ l ∈ T,cost v d i l

theorem all_costs (v : (H → C) → ℂ) (hl : S.card ≤ Fintype.card J)
    (hr : T.card ≤ Fintype.card J) :
    (∑ t,∑ j ∈ hits S T (slide r t) d, ‖v d + v (swapPair S T (slide r t) j d)‖^2) ≤
      toll S T v d + Fintype.card J * (defectCount S T d * (4*‖v d‖^2)) := by
  apply (sum_le_sum (s := univ) (fun t _ => split_charge S T d (slide r t) v)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  refine add_le_add (fresh_cost _ _ _ _ _) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (repeated r _ _
    (card_image_le.trans hl) (card_image_le.trans hr))) (by positivity)

theorem pointwise (v : (H → C) → ℂ) (hl : S.card ≤ Fintype.card J)
    (hr : T.card ≤ Fintype.card J) :
    (Fintype.card J:ℝ)^2/4 * ‖v d‖^2 -
      2097153 * Fintype.card J * (defectCount S T d * ‖v d‖^2) - 524288 * toll S T v d ≤
    ∑ t, payoff (hits S T (slide r t)) (swapPair S T (slide r t)) v d := by
  have h := mul_le_mul_of_nonneg_right (shared_count r (S.image d) (T.image d)
    (card_image_le.trans hl) (card_image_le.trans hr)) (sq_nonneg ‖v d‖)
  change (((Fintype.card J:ℝ)^2 / 4 - Fintype.card J * defectCount S T d) * ‖v d‖^2) ≤
    (∑ t,(↑(hits S T (slide r t) d).card:ℝ))* ‖v d‖^2 at h
  simp only [payoff,sum_sub_distrib,← sum_mul,← mul_sum]
  linarith [all_costs S T r d v hl hr]

variable [Fintype H]

omit [Inhabited H] in
theorem toll_sum (v : (H → C) → ℂ) (hd : Disjoint S T) :
    ∑ x,toll S T v x = 2 * ∑ i ∈ S,∑ l ∈ T, form (bond C i l) v := by
  unfold toll
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have he : i ≠ j := fun h => disjoint_left.mp hd hi (h.symm ▸ hj)
  rw [bond_mass,bond,signed,if_neg he,sub_neg_eq_add,Matrix.add_mulVec,Matrix.one_mulVec]
  simp only [mass,cost,Pi.add_apply,onSlots_apply,exchange]

variable [Fintype W] [Fintype A] [Fintype B]

def deficits (S T : Finset H) (v : W × (H → C) → ℂ) :=
  ∑ p,defectCount S T p.2 * ‖v p‖^2

def price (S T : Finset H) (v : W × (H → C) → ℂ) :=
  ∑ w,∑ i ∈ S,∑ l ∈ T,form (bond C i l) (fun d => v (w,d))

theorem legal_bound (v : W × (H → C) → ℂ) (hl : S.card ≤ Fintype.card J)
    (hr : T.card ≤ Fintype.card J) (hd : Disjoint S T) :
    (Fintype.card J:ℝ)^2/4 * mass v -
      2097153 * Fintype.card J * deficits S T v - 1048576 * price S T v ≤
    ∑ t,∑ p,payoff (fun p => hits S T (slide r t) p.2) (act S T (slide r t)) v p := by
  have h := sum_le_sum (s := univ) (fun p : W × (H → C) => fun _ =>
    pointwise S T r p.2 (fun x => v (p.1,x)) hl hr)
  simp only [sum_sub_distrib,← mul_sum] at h
  have he : (∑ p : W × (H → C),toll S T (fun x => v (p.1,x)) p.2) =
      2*price S T v := by
    rw [Fintype.sum_prod_type,price,mul_sum]
    exact sum_congr rfl fun w _ => toll_sum _ _ _ hd
  rw [he,← mul_assoc,show (524288:ℝ)*2=1048576 by norm_num] at h
  rw [sum_comm]
  exact h

theorem average_gain {a : W × (H → C) ↪ A × B} (h : Layout S T a)
    (v : Vec A B) (hl : S.card ≤ Fintype.card J) (hr : T.card ≤ Fintype.card J) :
    (Fintype.card J:ℝ)^2 / 4 * mass (v ∘ a) -
      2097153 * Fintype.card J * deficits S T (v ∘ a) - 1048576 * price S T (v ∘ a) ≤
    (∑ t,(decoder S T a (slide r t)).gain v) +
      2097152*(Fintype.card J:ℝ)^2*(mass v - mass (v ∘ a)) := by
  refine (legal_bound S T r (v ∘ a) hl hr h.dis).trans ?_
  have h₁ := sum_le_sum (s := univ) (fun t _ =>
    (decoder S T a (slide r t)).code_bound a _ (turn h _) v)
  have hs (e : C ≃ J × B2) : (decoder S T a e).selected a = fun p => hits S T e p.2 :=
    funext (selected h e)
  simp only [hs,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h₁
  refine h₁.trans_eq ?_
  ring

end Slots
end JointAreaLaws.Distill
