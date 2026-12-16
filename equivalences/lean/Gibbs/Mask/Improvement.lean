import Gibbs.Mask.Envelope

/-! # Volume-independent control by improving a finite bound -/
noncomputable section
open Finset Gibbs.Dilute Real
namespace Gibbs.Mask
variable {α : Type} [DecidableEq α] {x : α} {S T U A B C : Finset α}
  {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] {f : Finset α → E} {G : Graph α} {r q : ℝ}
variable {ι : Type} {I : Finset ι} {D : ι → Finset α} {V : ℝ → ι → E}
  {Y : ℝ → Finset α → E} {t : ℝ} {b : ℕ}
variable {M : ℝ}

lemma Dynamics.exists_envelope (h : Dynamics S I D V Y) (a : 0 < r) :
    ∃ M, Envelope S Y r M := by
  have e (U : Finset α) (i : U ∈ S.powerset) :
      ∃ x : ℝ, 0 ≤ x ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, ‖part (Y t) U‖ ≤ x * r^U.card := by
    have c : Continuous (fun u => ‖part (Y u) U‖) :=
      continuous_iff_continuousAt.mpr fun s => (h.deriv (mem_powerset.mp i) s).continuousAt.norm
    obtain ⟨t,_,j⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) c.continuousOn
    exact ⟨_,div_nonneg (norm_nonneg (part (Y t) U)) (pow_nonneg a.le U.card),
      fun _ l => (j l).trans_eq (div_mul_cancel₀ _ (pow_pos a _).ne').symm⟩
  choose! w p q using e
  have n := sum_nonneg p
  refine ⟨_,n,fun U i t v => ?_⟩
  have u := mem_powerset.mpr i
  exact (q U u t v).trans ((mul_le_mul_of_nonneg_right (single_le_sum p u)
    (pow_nonneg a.le _)).trans (le_mul_of_one_le_right (mul_nonneg n (pow_nonneg a.le _))
      (one_le_exp (mul_nonneg (Nat.cast_nonneg _) v.1))))

variable [NormOneClass E]

lemma Dynamics.improve (h : Dynamics S I D V Y) (a : 0 < r) (k : r ≤ 1)
    (d : ∀ i ∈ I, (D i).card ≤ b) (f : SumLimit S I D V b r) (z : Y 0 = fun _ => 1)
    (v : Envelope S Y r M) : Envelope S Y r (2*1 + M/2) := by
  have n := v.1
  refine ⟨by positivity,fun U i t j => ?_⟩
  have l := norm_change j.1 (h.deriv i) (exp_barrier (M/2 * r^U.card) (U.card : ℝ))
    (fun u w => v.bound a k d f i (t := u) ⟨w.1,w.2.trans j.2⟩)
  have g : ‖part (Y 0) U‖ ≤ r^U.card := by
    rw [z]
    rcases U.eq_empty_or_nonempty with e|s
    · rw [e,empty_part,card_empty,pow_zero,norm_one]
    · rw [constant _ s,norm_zero]; exact pow_nonneg a.le _
  apply (norm_le_norm_sub_add _ (part (Y 0) U)).trans
  rw [mul_zero,exp_zero] at l
  have y := le_mul_of_one_le_right (pow_nonneg a.le U.card)
    (one_le_exp (mul_nonneg (Nat.cast_nonneg U.card) j.1))
  linarith [mul_nonneg n (pow_nonneg a.le U.card), pow_nonneg a.le U.card]

theorem Dynamics.final_bound (h : Dynamics S I D V Y) (a : 0 < r) (k : r ≤ 1)
    (d : ∀ i ∈ I, (D i).card ≤ b) (f : SumLimit S I D V b r) (z : Y 0 = fun _ => 1)
    (i : U ⊆ S) :
    ‖part (Y 1) U‖ ≤ 4 * r^U.card * exp (U.card * 1) := by
  rw [mul_assoc (4:ℝ),← div_le_iff₀ (mul_pos (pow_pos a _) (exp_pos _))]
  apply le_trans _ (by rw [mul_one] : (4:ℝ) * 1 ≤ 4)
  refine improve_by_half (h.exists_envelope a) (fun _ v => v.1)
    (fun _ v => h.improve a k d f z v) ?_
  intro M v
  rw [div_le_iff₀ (mul_pos (pow_pos a _) (exp_pos _)),← mul_assoc]
  exact v.2 _ i _ (Set.right_mem_Icc.mpr zero_le_one)


end Gibbs.Mask
