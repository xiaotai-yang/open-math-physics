import JointAreaLaws.Clock.Reset

/-! Free the two endpoint vertices before using the complete clock
path. At most six incident edges enter the comparison. -/
noncomputable section
namespace JointAreaLaws.Clock
open Matrix Gibbs Finset Equiv Real Lower Tree
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ} {q : ℝ}

structure Probe (R : Type) (m n : ℕ) where
  e : Joint R m n
  test : Book R m n → Prop
  a : ℂ
  small : ‖a‖ ≤ 1

namespace Probe
open Classical in
def apply (P : Probe R m n) (v : Raw R m n → ℂ) (z : Raw R m n) :=
  if P.test z.2.1 then v z - P.a * v (flip P.e z) else 0

variable (P : Probe R m n) (v : Raw R m n → ℂ)

omit [Fintype R] in
theorem sub (w : Raw R m n → ℂ) (z) :
    P.apply v z - P.apply w z = P.apply (v-w) z := by
  simp only [apply,Pi.sub_apply];split <;> ring

theorem norm :
    Lower.mass (P.apply v) ≤ 4 * Lower.mass v := by
  have he (z) : ‖P.apply v z‖^2 ≤ 2*‖v z‖^2 + 2*‖v (flip P.e z)‖^2 := by
    rw [apply];split
    · have ht := norm_sub_le (v z) (P.a * v (flip P.e z))
      rw [norm_mul] at ht
      have hh := ht.trans (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) P.small))
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2,sq_nonneg (‖v z‖-‖v (flip P.e z)‖)]
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  apply (sum_le_sum (s := univ) (fun z _ => he z)).trans_eq
  rw [sum_add_distrib,← mul_sum,← mul_sum,Equiv.sum_comp (flip P.e) (fun z => ‖v z‖^2)]
  unfold Lower.mass; ring

omit [Fintype R] in
theorem comm (q : ℝ) (f : Joint R m n) :
    P.apply (reset q f v) = reset q f (P.apply v) := by
  classical
  funext z
  have ht : flip P.e (splice f (idle m) z) = splice f (idle m) (flip P.e z) := rfl
  simp only [apply,reset,ht]
  change (if P.test z.2.1 then _ - _ * (if z.1 f = idle m then _ else if good z.1 f then _ else _)
    else _) = _
  simp only [show (splice f (idle m) z).2 = z.2 from rfl]
  split_ifs <;> ring

theorem unmask (hq : |q| ≤ 1) (hℓ : leakage m q ≤ 1)
    (f : Joint R m n) (S : Finset (Joint R m n)) :
    masked (P.apply v) S ≤ 8 * Clock.expense m * paid hq f v +
      4 * masked (P.apply v) (insert f S) := by
  let w := P.apply v
  have he : (∑ z, ‖w z - reset q f w z‖^2) ≤ 4*(Clock.expense m*paid hq f v) := by
    unfold w
    rw [← P.comm]
    simp only [P.sub]
    exact (P.norm _).trans (mul_le_mul_of_nonneg_left (reset_cost f v hq) (by norm_num))
  have hl := (reset_mask q f w S).trans
    (mul_le_mul_of_nonneg_right (show 1 + leakage m q ≤ 2 by linarith) (masked_nn _ _))
  have h : masked w S ≤ 2*(∑ z, ‖w z-reset q f w z‖^2) + 2*masked (reset q f w) S := by
    refine (sum_le_sum (fun z _ => two_norm (w z) (reset q f w z))).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by norm_num)) le_rfl
  change masked w S ≤ _ + 4 * masked w _
  linarith

theorem collect (hq : |q| ≤ 1) (hℓ : leakage m q ≤ 1) (T S : Finset (Joint R m n)) :
    masked (P.apply v) S ≤ (4:ℝ)^T.card *
      (8*Clock.expense m*(∑ f ∈ T,paid hq f v)+masked (P.apply v) (T ∪ S)) := by
  classical
  induction T using Finset.induction_on generalizing S with
  | empty => simp
  | insert i T hi ih =>
    have h := ih (insert i S)
    rw [card_insert_of_notMem hi,pow_succ,sum_insert hi,insert_union,← union_insert]
    apply (P.unmask v hq hℓ i S).trans
    have hu := paid_nn hq i v
    have ht := Clock.expense_one m
    have he := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := T.card))
      (show 0 ≤ Clock.expense m*paid hq i v from mul_nonneg (zero_le_one.trans ht) hu)
    linarith [mul_nonneg (zero_le_one.trans ht) hu]

theorem compare (hq : |q| ≤ 1) (hℓ : leakage m q ≤ 1)
    (h : q^2 * ∑ z ∈ bases P.e, ‖P.apply v z‖^2 ≤ 9*length m^2 * paid hq P.e v) :
    q^2*Lower.mass (P.apply v) ≤
      70000 * Clock.expense m * ∑ f ∈ near P.e,paid hq f v := by
  have hc := P.collect v hq hℓ (near P.e) ∅
  rw [masked_empty,union_empty] at hc
  let T := ∑ f ∈ near P.e,paid hq f v
  have ht : paid hq P.e v ≤ T :=
    single_le_sum (fun i _ => paid_nn hq i v) (mem_near.mpr (share_self _))
  have hb : masked (P.apply v) (near P.e) ≤ ∑ z ∈ bases P.e, ‖P.apply v z‖^2 := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro z hz
    have he := (mem_filter.mp hz).2
    exact mem_bases.mpr ⟨he _ (mem_near.mpr (share_self _)),free_of_rest he⟩
  have ho := (mul_le_mul_of_nonneg_left hb (sq_nonneg q)).trans h
  have he : 0 ≤ Clock.expense m := zero_le_one.trans (Clock.expense_one m)
  have hn : 0 ≤ T := (paid_nn hq _ v).trans ht
  have h₁ : (4:ℝ)^(near P.e).card ≤ 4096 :=
    (pow_le_pow_right₀ (by norm_num) (near_le _)).trans_eq (by norm_num)
  have h₂ := hc.trans (mul_le_mul_of_nonneg_right h₁ (add_nonneg
    (mul_nonneg (by positivity) hn) (masked_nn _ _)))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg q)
  have h₄ := mul_le_mul_of_nonneg_right (show q^2 ≤ 1 by nlinarith [sq_abs q,abs_nonneg q])
    (mul_nonneg he hn)
  have h₅ := mul_le_mul (Clock.expense_ge m) ht (paid_nn _ _ _) he
  change _ ≤ 70000 * Clock.expense m * T
  change q^2 * _ ≤  q^2 * (4096*(8*Clock.expense m*T+_)) at h₃
  linarith [mul_nonneg he hn]

end Probe
end JointAreaLaws.Clock
