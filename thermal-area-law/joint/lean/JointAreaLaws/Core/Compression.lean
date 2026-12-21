import JointAreaLaws.Core.Orbit

/-! One distinguished vacant word and a finite alphabet of legal
labels. Once the set of labels is read out, repetitions and invalid
words suffice to specify the whole multiplicity sector. -/
noncomputable section
namespace JointAreaLaws.Core
open Finset Matrix Real Gibbs Lower Decode
open scoped Matrix.Norms.L2Operator

structure Alphabet (L C : Type) where
  blank : C
  code : L ↪ C
  ne : ∀ i, code i ≠ blank

variable {L C I : Type} [Fintype L] [Fintype C] [Fintype I]
  [DecidableEq L] [DecidableEq C] [DecidableEq I]

namespace Alphabet
variable (D : Alphabet L C)

def occupied (x : I → C) (i : L) := decide (0 < count x (D.code i))
def valid (c : C) := ∃ i, D.code i = c
instance (c : C) : Decidable (D.valid c) := by unfold valid;infer_instance

def excess (x : I → C) (c : C) : ℕ :=
  if c = D.blank then 0 else if D.valid c then count x c - 1 else count x c

def junk (x : I → C) := ∑ c,D.excess x c

def profile (x : I → C) (c : C) : Fin (Fintype.card I + 1) :=
  ⟨D.excess x c,by have := count_le x c;unfold excess;split_ifs <;> omega⟩

omit [Fintype C] [Fintype L] [DecidableEq L] [DecidableEq I] in
theorem occupied_iff (x : I → C) (i : L) : D.occupied x i ↔ ∃ j,x j = D.code i := by
  simp [occupied,count,card_pos,Finset.Nonempty]

omit [Fintype C] [DecidableEq I] [DecidableEq L] in
theorem known {x y : I → C} (hq : D.occupied x = D.occupied y) (hp : D.profile x = D.profile y)
    {c : C} (hc : c ≠ D.blank) : count x c = count y c := by
  have hh : D.excess x c = D.excess y c := congrArg Fin.val (congrFun hp c)
  rw [excess,excess,if_neg hc,if_neg hc] at hh
  by_cases hv : D.valid c
  · rw [if_pos hv,if_pos hv] at hh
    obtain ⟨i,rfl⟩ := hv
    have ht := congrFun hq i
    simp only [occupied,decide_eq_decide] at ht
    omega
  simpa only [if_neg hv] using hh

omit [DecidableEq L] [DecidableEq I] in
theorem sector {x y : I → C} (hq : D.occupied x = D.occupied y) (hp : D.profile x = D.profile y)
    (c : C) : count x c = count y c := by
  by_cases hc : c = D.blank
  · subst c
    have he : ∑ j ∈ univ.erase D.blank,count x j = ∑ j ∈ univ.erase D.blank,count y j :=
      sum_congr rfl fun j hj => D.known hq hp (mem_erase.mp hj).1
    have h₁ := count_total x
    have h₂ := count_total y
    rw [← add_sum_erase _ _ (mem_univ D.blank),he] at h₁
    rw [← add_sum_erase _ _ (mem_univ D.blank)] at h₂
    omega
  exact D.known hq hp hc

omit [Fintype L] [Fintype C] [DecidableEq L] [DecidableEq I] in
theorem onto (e : L ↪ I) : Function.Surjective (D.occupied (I := I)) := by
  intro q
  let x := Function.extend e (fun l => if q l then D.code l else D.blank) (fun _ => D.blank)
  refine ⟨x,funext fun i => Bool.eq_iff_iff.mpr ?_⟩
  rw [occupied_iff]
  constructor
  · rintro ⟨j,hj⟩
    by_cases h : j ∈ Set.range e
    · obtain ⟨l,rfl⟩ := h
      unfold x at hj
      rw [e.injective.extend_apply] at hj
      split at hj
      · rwa [← D.code.injective hj]
      exact (D.ne _ hj.symm).elim
    unfold x at hj
    rw [Function.extend_apply' _ _ _ h] at hj
    exact (D.ne _ hj.symm).elim
  · intro hi
    exact ⟨e i,by unfold x; rw [e.injective.extend_apply,if_pos hi]⟩

end Alphabet

def fee (I C : Type) [Fintype I] [Fintype C] := log (((Fintype.card I:ℝ)+1)*(Fintype.card C+1:ℝ))

theorem fee_nn (I C : Type) [Fintype I] [Fintype C] : 0 ≤ fee I C :=
  log_nonneg (one_le_mul_of_one_le_of_one_le (by simp) (by simp))

def deficit (a : ℝ) (r : ℕ) (z : C → Fin (r+1)) := exp (-(a * (↑(∑ c,(z c).val):ℝ)))

theorem deficit_sum (I C : Type) [Fintype I] [Fintype C] [DecidableEq C] :
    ∑ z : C → Fin (Fintype.card I+1), deficit (fee I C) _ z ≤ exp 1 := by
  let r := Fintype.card I
  let f (j : Fin (r+1)) := exp (-(fee I C * j.val))
  have ht : ∑ j,f j ≤ 1 + r*exp (-fee I C) := by
    rw [Fin.sum_univ_succ,show f 0 = 1 by simp [f]]
    apply add_le_add le_rfl
    apply le_trans (b := ∑ _ : Fin r, exp (-fee I C))
    · refine sum_le_sum fun i _ => exp_le_exp.mpr (neg_le_neg ?_)
      exact le_mul_of_one_le_right (fee_nn _ _) (by simp)
    simp
  have he : (Fintype.card C:ℝ) * (r*exp (-fee I C)) ≤ 1 := by
    unfold r fee
    rw [exp_neg,exp_log (by positivity),← mul_assoc,← div_eq_mul_inv,div_le_one (by positivity)]
    nlinarith
  have hx : ∑ z : C → Fin (r+1), deficit (fee I C) _ z = ∏ _ : C, ∑ j,f j := by
    rw [Fintype.prod_sum (κ := fun _ => Fin (r+1)) (fun _ : C => f)]
    simp only [deficit,f,Nat.cast_sum,mul_sum,← sum_neg_distrib,exp_sum]
  rw [hx,prod_const,card_univ]
  have hp : ∑ j,f j ≤ exp (r * exp (-fee I C)) := ht.trans (by rw [add_comm];exact add_one_le_exp _)
  exact (pow_le_pow_left₀ (sum_nonneg fun j _ => (exp_pos _).le) hp _).trans
    (by rw [← exp_nat_mul];exact exp_le_exp.mpr he)

end JointAreaLaws.Core
