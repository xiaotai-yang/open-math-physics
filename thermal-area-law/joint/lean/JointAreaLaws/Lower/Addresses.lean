import JointAreaLaws.Lower.Test

/-!
Addresses sampled without replacement. Under an exchangeable law on
subsets of at most half the labels, every prescribed set of k labels
occurs with probability at most 2^-k. This also holds for subprobabilities.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Finset Real

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

def containsMass (p : X → ℝ) (L : X → Finset I) (S : Finset I) : ℝ :=
  ∑ x, if S ⊆ L x then p x else 0

def Exchangeable (p : X → ℝ) (L : X → Finset I) : Prop :=
  ∀ (S : Finset I) (i j : I), i ∉ S → j ∉ S →
    containsMass p L (insert i S) = containsMass p L (insert j S)

theorem Exchangeable.halve {p : X → ℝ} {L : X → Finset I}
    (he : Exchangeable p L) (hp : ∀ x, 0 ≤ p x)
    (hl : ∀ x, 2*(L x).card ≤ Fintype.card I) (S : Finset I) (i : I) (hi : i ∉ S) :
    2 * containsMass p L (insert i S) ≤ containsMass p L S := by
  have hc : 0 < ((Sᶜ : Finset I).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (Sᶜ : Finset I).Nonempty from ⟨i,mem_compl.mpr hi⟩)
  apply le_of_mul_le_mul_left _ hc
  have h₁ : ((Sᶜ : Finset I).card:ℝ) * containsMass p L (insert i S) =
      ∑ j ∈ Sᶜ, containsMass p L (insert j S) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun j hj => he S i j hi (mem_compl.mp hj)
  rw [mul_left_comm,h₁]
  unfold containsMass
  rw [sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases h : S ⊆ L x
  · simp only [insert_subset_iff,h,and_true,if_true,← sum_filter,
      filter_mem_eq_inter,sum_const,nsmul_eq_mul]
    have hk : 2 * (Sᶜ ∩ L x).card ≤ (Sᶜ : Finset I).card := by
      have e : Sᶜ ∩ L x = L x \ S := by ext; simp [and_comm]
      rw [e,card_compl]
      have h' := hl x
      have := card_sdiff_add_card_eq_card h
      omega
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (hp x)
  · simp [insert_subset_iff,h]

theorem Exchangeable.contains {p : X → ℝ} {L : X → Finset I}
    (he : Exchangeable p L) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x ≤ 1)
    (hl : ∀ x, 2*(L x).card ≤ Fintype.card I) (S : Finset I) :
    (2:ℝ)^S.card * containsMass p L S ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simpa [containsMass] using ht
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (he.halve hp hl s i hi) (by positivity)).trans ih

omit [Fintype I] in
theorem address_expansion (S T : Finset I) :
    (3:ℝ)^(T ∩ S).card = ∑ U ∈ T.powerset, if U ⊆ S then (2:ℝ)^U.card else 0 := by
  let f (i : I) : ℝ := if i ∈ S then 2 else 0
  calc
    _ = ∏ i ∈ T, (1 + f i) := by
      have h (i : I) : 1 + f i = if i ∈ S then 3 else 1 := by unfold f; split <;> norm_num
      simp_rw [h]
      rw [prod_ite,prod_const_one,mul_one,prod_const,filter_mem_eq_inter]
    _ = _ := by
      rw [prod_one_add]
      refine sum_congr rfl fun U _ => ?_
      by_cases e : U ⊆ S
      · rw [if_pos e,← prod_const]
        exact prod_congr rfl fun i hi => if_pos (e hi)
      · obtain ⟨i,hi,hne⟩ := not_subset.mp e
        rw [if_neg e,prod_eq_zero hi (show f i = 0 from if_neg hne)]

theorem Exchangeable.moment {p : X → ℝ} {L : X → Finset I}
    (he : Exchangeable p L) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x ≤ 1)
    (hl : ∀ x, 2*(L x).card ≤ Fintype.card I) (T : Finset I) :
    ∑ x, p x * (3:ℝ)^(T ∩ L x).card ≤ (2:ℝ)^T.card := by
  simp only [address_expansion, Finset.mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _U ∈ T.powerset, (1:ℝ) := by
      refine sum_le_sum fun U _ => ?_
      simpa only [containsMass,Finset.mul_sum,mul_ite,ite_mul,mul_zero,zero_mul,mul_comm] using he.contains hp ht hl U
    _ = _ := by simp

def missing (L R : Finset I) : ℕ := (L ∪ R)ᶜ.card

def score (L R : Finset I) : ℝ :=
  (Rᶜ ∩ L).card * log 3 - (Rᶜ : Finset I).card * log 2

theorem score_exp (L R : Finset I) :
    exp (score L R) = (3:ℝ)^(Rᶜ ∩ L).card / 2^(Rᶜ : Finset I).card := by
  rw [score, exp_sub, exp_nat_mul, exp_nat_mul, exp_log (by norm_num : (0:ℝ)<3),
    exp_log (by norm_num : (0:ℝ)<2)]

theorem score_lower (L R : Finset I) (h : 2*R.card ≤ Fintype.card I) :
    (Fintype.card I:ℝ)/2 * log (3/2) - missing L R * log 3 ≤ score L R := by
  have he : missing L R + (Rᶜ ∩ L).card = (Rᶜ : Finset I).card := by
    rw [missing,show ((L ∪ R)ᶜ : Finset I) = Rᶜ \ L by ext; simp; tauto,
      card_sdiff,inter_comm L]
    exact Nat.sub_add_cancel (card_le_card inter_subset_left)
  have he' : (missing L R:ℝ) + (Rᶜ ∩ L).card = (Rᶜ : Finset I).card := by exact_mod_cast he
  have hc : (Fintype.card I:ℝ) ≤ 2*(Rᶜ : Finset I).card := by
    exact_mod_cast (show Fintype.card I ≤ 2*(Rᶜ : Finset I).card by rw [card_compl]; omega)
  have hlog : 0 ≤ log (3/2) := log_nonneg (by norm_num)
  have ht := mul_le_mul_of_nonneg_right hc hlog
  rw [log_div (by norm_num : (3:ℝ)≠0) (by norm_num)] at ht ⊢
  unfold score
  linarith [congrArg (fun t => t*log 3) he']

end JointAreaLaws.Lower
