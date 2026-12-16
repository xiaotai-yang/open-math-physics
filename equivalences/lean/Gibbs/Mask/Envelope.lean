import Gibbs.Mask.Evolution

/-! # One uniform estimate for all the finite differences -/
noncomputable section
open Finset Gibbs.Dilute Real
namespace Gibbs.Mask
variable {α : Type} [DecidableEq α] {x : α} {S T U A B C : Finset α}
  {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] {f : Finset α → E} {G : Graph α} {r q : ℝ}
variable {ι : Type} {I : Finset ι} {D : ι → Finset α} {V : ℝ → ι → E}
  {Y : ℝ → Finset α → E} {t : ℝ} {b : ℕ}
variable {M : ℝ}

def SumLimit (S : Finset α) (I : Finset ι) (D : ι → Finset α)
    (V : ℝ → ι → E) (b : ℕ) (r : ℝ) :=
  ∀ U ⊆ S, ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i ∈ eligible I D U, ‖V t i‖) *
    ((2:ℝ)^b / r^b) ≤ (U.card : ℝ) / 2

def Envelope (S : Finset α) (Y : ℝ → Finset α → E) (r M : ℝ) :=
  0 ≤ M ∧ ∀ U ⊆ S, ∀ t ∈ Set.Icc (0:ℝ) 1,
    ‖part (Y t) U‖ ≤ M * r^U.card * exp (U.card * t)

lemma Envelope.step (h : Envelope S Y r M) (a : 0 < r) (k : r ≤ 1) (s : U ⊆ S)
    (j : t ∈ Set.Icc (0:ℝ) 1) (i : T ∈ trail A U) (d : A.card ≤ b) :
    ‖part (Y t) T‖ ≤ M * r^U.card * exp (U.card * t) / r^b := by
  have e := mem_powerset.mp (mem_filter.mp i).1
  apply le_trans (h.2 T (e.trans s) t j)
  rw [le_div_iff₀ (pow_pos a _),mul_right_comm,mul_assoc M,← pow_add]
  apply mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one a.le k (trail_size i d)) h.1)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card e)) j.1))
    (exp_pos _).le (mul_nonneg h.1 (pow_nonneg a.le _))

lemma Envelope.local_bound (h : Envelope S Y r M) (a : 0 < r) (k : r ≤ 1) (s : U ⊆ S)
    (j : t ∈ Set.Icc (0:ℝ) 1) (d : A.card ≤ b) :
    ‖∑ T ∈ trail A U, part (Y t) T‖ ≤
    ((2:ℝ)^b / r^b) * (M * r^U.card * exp (U.card*t)) := by
  have n := h.1
  have v : ((trail A U).card : ℝ) ≤ (2:ℝ)^b := by
    exact_mod_cast (trail_count A U).trans (Nat.pow_le_pow_right (by decide) d)
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun T i => h.step a k s j i d)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right v (by positivity))
  exact le_of_eq (by ring)

lemma Envelope.bound (h : Envelope S Y r M) (a : 0 < r) (k : r ≤ 1)
    (d : ∀ i ∈ I, (D i).card ≤ b) (f : SumLimit S I D V b r) (s : U ⊆ S)
    (j : t ∈ Set.Icc (0:ℝ) 1) :
    ‖force I D (V t) (Y t) U‖ ≤
      (M/2 * r^U.card) * (exp (U.card*t) * U.card) := by
  have n := h.1
  let X := M * r^U.card * exp (U.card*t)
  have e : 0 ≤ X := by unfold X; positivity
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := (∑ i ∈ eligible I D U, ‖V t i‖) * ((2:ℝ)^b / r^b * X))
  · rw [sum_mul]
    refine sum_le_sum fun i v => ?_
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (h.local_bound a k s j (d _ (mem_filter.mp v).1)) (norm_nonneg _))
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (f _ s t j) e).trans_eq (by unfold X; ring)


end Gibbs.Mask
