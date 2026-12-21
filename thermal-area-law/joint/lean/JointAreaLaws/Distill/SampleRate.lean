import JointAreaLaws.Distill.SamplingBounds
import JointAreaLaws.Distill.Screened

/-! Parameters for robustness. The expected total number of measured
positions is two million, independent of the chain length. This large
constant keeps the worst possible negative contribution small. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

namespace Screen
variable {I : Type} [Fintype I] [DecidableEq I]
def fraction (I : Type) [Fintype I] := 1000000 / (Fintype.card I:ℝ)

omit [DecidableEq I] in
theorem parameters (h : 100000000000 ≤ Fintype.card I) :
    0 ≤ fraction I ∧ 2*fraction I ≤ 1 ∧ fraction I * (Fintype.card I:ℝ) = 1000000 := by
  have hc : 100000000000 ≤ (Fintype.card I:ℝ) := by exact_mod_cast h
  have hp : 0 < (Fintype.card I:ℝ) := by linarith
  unfold fraction
  exact ⟨by positivity,by rw [← mul_div_assoc,div_le_iff₀ hp];linarith,div_mul_cancel₀ _ hp.ne'⟩

theorem loss (h : 100000000000 ≤ Fintype.card I) (S : Finset I) (e : Label I) :
    yieldScore S e - 2000000 ≤ average (fraction I) S e := by
  obtain ⟨ha,hb,hc⟩ := parameters h
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (card_le_univ S)) ha
  have hd : (S.card:ℝ) * fraction I ≤ 1000000 := by linarith
  unfold yieldScore
  apply le_trans _ (average_lower ha hb S e)
  linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (mistakes S e)),
    Nat.cast_nonneg (α := ℝ) (mistakes S e)]

theorem limits (h : 100000000000 ≤ Fintype.card I) (S : Finset I) (e : Label I) :
    -(Fintype.card I:ℝ)/100 ≤ average (fraction I) S e ∧
      average (fraction I) S e ≤ Fintype.card I := by
  obtain ⟨ha,hb,hc⟩ := parameters h
  obtain ⟨hl,hu⟩ := average_range ha hb S e
  have ht := mul_le_mul_of_nonneg_right (pass_upper ha hb S e) (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  rw [mul_assoc _ (fraction I),hc,one_mul] at ht
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)],hu⟩
end Screen

namespace Decoder
open Screen
variable {A B U V I X L : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
  [Fintype I] [DecidableEq I] [Fintype X] [Fintype L] [DecidableEq L]

variable (W : Decoder A B U V I) (M : Mix A B X)

def reward (v : Vec A B) := ∑ t,∑ e,prob (branch W.fst W.snd v t) e *
    average (fraction I) (W.keep t) e

def expected := ∑ i,M.p i*W.reward (M.ket i)

theorem reward_range (h : 100000000000 ≤ Fintype.card I) (v : Vec A B) :
    -(Fintype.card I:ℝ)/100 * mass v ≤ W.reward v ∧
      W.reward v ≤ (Fintype.card I:ℝ) * mass v := by
  rw [← branch_mass W.fst W.snd v,reward,mul_sum,mul_sum]
  constructor
  · refine sum_le_sum fun t _ => ?_
    rw [← prob_sum,mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (limits h _ _).1 (prob_nn _ _)
  refine sum_le_sum fun t _ => ?_
  rw [← prob_sum,mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [mul_comm (Fintype.card I:ℝ)]
  exact mul_le_mul_of_nonneg_left (limits h _ _).2 (prob_nn _ _)

theorem expected_bound (h : 100000000000 ≤ Fintype.card I) :
    W.mean M - 2000000 ≤ W.expected M := by
  rw [mean_eq,expected]
  have he : (2000000:ℝ) = ∑ i,M.p i * 2000000 := by rw [← sum_mul,M.total,one_mul]
  rw [he,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (M.pos i)
  have hh : (2000000:ℝ) = ∑ t, ∑ e,prob (branch W.fst W.snd (M.ket i) t) e * 2000000 := by
    simp only [← sum_mul,prob_sum,branch_mass,M.norm,one_mul]
  rw [hh,gain,reward,← sum_sub_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (loss h _ _) (prob_nn _ _)

theorem expected_law :
    W.expected M = ∑ a : Pattern I,iid (pickProb (fraction I)) a * W.screened M a := by
  have he : W.expected M = ∑ z : Test X U V I,W.law M z *
      average (fraction I) (W.keep z.2.1) z.2.2 := by
    rw [expected,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [law,reward,mul_sum,mul_assoc]
  rw [he]
  simp only [average,screened,net,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun z _ => mul_left_comm _ _ _

theorem choose_pattern (h : 100000000000 ≤ Fintype.card I)
    (hx : (Fintype.card I:ℝ)/64 < W.expected M) :
    ∃ a,(Fintype.card I:ℝ)/64 < W.screened M a := by
  by_contra! hs
  obtain ⟨ha,hb,_⟩ := parameters h
  apply hx.not_ge
  rw [expected_law]
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hs a) (iid_nn (pick_nn ha hb) a)).trans_eq ?_
  rw [← sum_mul,iid_sum (pick_total _),one_mul]

end Decoder
end JointAreaLaws.Distill
