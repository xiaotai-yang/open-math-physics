import JointAreaLaws.Distill.SamplingTests

/-! Bounds on the remaining number of bad pairs. After m bad pairs,
the chance of escaping detection is at most (1-q)^m. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

namespace Screen
variable {I : Type} [Fintype I] [DecidableEq I] {q : ℝ}

theorem pass_lower (hq : 0 ≤ q) (hu : 2*q ≤ 1) (S : Finset I) (e : Label I) :
    1-2*q*mistakes S e ≤ pass q S e := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -(2*q) by linarith) (mistakes S e)
  rw [← sub_eq_add_neg] at h
  exact le_trans (by linarith) (pass_bounds hq hu S e).1

theorem pass_upper (hq : 0 ≤ q) (hu : 2*q ≤ 1) (S : Finset I) (e : Label I) :
    (mistakes S e:ℝ)*pass q S e * q ≤ 1 := by
  let n := mistakes S e
  have hb : (n:ℝ)*q ≤ (1+q)^n := by
    have h := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ q) n
    linarith
  have hl : 0 ≤ pass q S e :=
    le_trans (pow_nonneg (by linarith : 0 ≤ 1-2*q) _) (pass_bounds hq hu S e).1
  rw [mul_right_comm]
  refine (mul_le_mul hb (pass_bounds hq hu S e).2 hl (by positivity)).trans ?_
  change (1+q)^n*(1-q)^n ≤ 1
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith)

theorem subset (S : Finset I) (a : Pattern I) (e : Label I) : survive S a e ⊆ S := by
  unfold survive selected
  split
  · exact filter_subset _ _
  exact empty_subset _

theorem count_survive (S : Finset I) (a : Pattern I) (e : Label I) :
    (if accepts S a (results a e) then (S.card:ℝ) else 0) -
      (tested a).card - 8192*mistakes S e ≤ score S a e := by
  have hx : (mistakes (survive S a e) e:ℝ) ≤ mistakes S e :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset S a e)))
  have hy : (if accepts S a (results a e) then (S.card:ℝ) else 0) ≤
      ((survive S a e).card:ℝ) + (tested a).card := by
    unfold survive selected
    split
    · have h : S ⊆ (S.filter fun i => a i=none) ∪ tested a := by
        intro i hi;by_cases he : a i=none <;> simp [tested,hi,he]
      exact_mod_cast (card_le_card h).trans (card_union_le _ _)
    positivity
  unfold score;linarith

theorem residual (S : Finset I) (a : Pattern I) (e : Label I) :
    -(8192*(mistakes S e:ℝ))*(if accepts S a (results a e) then 1 else 0) ≤ score S a e ∧
      score S a e ≤ Fintype.card I := by
  have hx : (mistakes (survive S a e) e:ℝ) ≤ mistakes S e :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset S a e)))
  constructor
  · split
    · unfold score;linarith [show (0:ℝ) ≤ (survive S a e).card by positivity]
    rename_i h
    simp [score,survive,selected,h,mistakes]
  exact (sub_le_self _ (by positivity : (0:ℝ) ≤ 8192*mistakes (survive S a e) e)).trans
    (Nat.cast_le.mpr (card_le_univ _))

def average (q : ℝ) (S : Finset I) (e : Label I) :=
  ∑ a : Pattern I,iid (pickProb q) a * score S a e

theorem average_lower (hq : 0 ≤ q) (hu : 2*q ≤ 1) (S : Finset I) (e : Label I) :
    S.card * (1-2*q*mistakes S e) - Fintype.card I * (2*q) - 8192*mistakes S e ≤ average q S e := by
  have hh := sum_le_sum (s := univ) fun a =>
    fun _ => mul_le_mul_of_nonneg_left (count_survive S a e) (iid_nn (pick_nn hq hu) a)
  have he (a : Pattern I) :
      iid (pickProb q) a * (if accepts S a (results a e) then (S.card:ℝ) else 0) =
        (if accepts S a (results a e) then iid (pickProb q) a else 0)*S.card := by split <;> simp
  simp only [mul_sub,he,sum_sub_distrib,← sum_mul,average_cost,iid_sum (pick_total q),one_mul] at hh
  refine le_trans ?_ hh
  refine sub_le_sub ?_ le_rfl
  refine sub_le_sub ?_ le_rfl
  exact (mul_le_mul_of_nonneg_left (pass_lower hq hu S e) (Nat.cast_nonneg S.card)).trans_eq (mul_comm _ _)

theorem average_range (hq : 0 ≤ q) (hu : 2*q ≤ 1) (S : Finset I) (e : Label I) :
    -(8192*(mistakes S e:ℝ))*pass q S e ≤ average q S e ∧ average q S e ≤ Fintype.card I := by
  constructor
  · rw [pass,mul_sum]
    apply sum_le_sum
    intro a _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (residual S a e).1 (iid_nn (pick_nn hq hu) a))
    split <;> simp [mul_comm]
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (residual S a e).2
    (iid_nn (pick_nn hq hu) a)).trans_eq ?_
  rw [← sum_mul,iid_sum (pick_total q),one_mul]

end Screen
end JointAreaLaws.Distill
