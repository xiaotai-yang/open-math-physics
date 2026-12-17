import Gibbs.Mask.Radii

/-!
# Mask expansion with a different cost for each support

The uniform factor in SumLimit would charge every one-site transverse term
for a box large enough to hold the perturbation of range R. Instead each
insertion pays only for the size of its own box. The envelope and finite
difference equations are the existing ones from Gibbs.Mask.
-/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Mask Real
namespace Gibbs.Open3
variable {α : Type} [DecidableEq α] {S U : Finset α}
  {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] {r M : ℝ}
  {ι : Type} {I : Finset ι} {D : ι → Finset α} {V : ℝ → ι → E}
  {Y : ℝ → Finset α → E} {t : ℝ}

def boxCost (r : ℝ) (n : ℕ) := (2:ℝ)^n / r^n

def WeightedLimit (S : Finset α) (I : Finset ι) (D : ι → Finset α)
    (V : ℝ → ι → E) (r : ℝ) :=
  ∀ U ⊆ S, ∀ t ∈ Set.Icc (0:ℝ) 1,
    ∑ i ∈ eligible I D U, ‖V t i‖ * boxCost r (D i).card ≤ (U.card : ℝ) / 2

lemma WeightedLimit.bound (f : WeightedLimit S I D V r)
    (a : 0 < r) (k : r ≤ 1) (h : Envelope S Y r M) (s : U ⊆ S)
    (j : t ∈ Set.Icc (0:ℝ) 1) :
    ‖force I D (V t) (Y t) U‖ ≤
      (M/2 * r^U.card) * (exp (U.card*t) * U.card) := by
  have n := h.1
  let X := M * r^U.card * exp (U.card*t)
  have e : 0 ≤ X := by unfold X; positivity
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := (∑ i ∈ eligible I D U, ‖V t i‖ * boxCost r (D i).card) * X)
  · rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc,boxCost]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (h.local_bound a k s j le_rfl) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_right (f _ s t j) e).trans_eq (by unfold X; ring)

variable [NormOneClass E]

lemma WeightedLimit.improve (f : WeightedLimit S I D V r) (h : Dynamics S I D V Y)
    (a : 0 < r) (k : r ≤ 1) (z : Y 0 = fun _ => 1)
    (v : Envelope S Y r M) : Envelope S Y r (2*1 + M/2) := by
  have n := v.1
  refine ⟨by positivity,fun U i t j => ?_⟩
  have l := norm_change j.1 (h.deriv i) (exp_barrier (M/2 * r^U.card) (U.card : ℝ))
    (fun u w => f.bound a k v i (t := u) ⟨w.1,w.2.trans j.2⟩)
  have g : ‖part (Y 0) U‖ ≤ r^U.card := by
    rw [z]
    rcases U.eq_empty_or_nonempty with e|s
    · rw [e,empty_part,card_empty,pow_zero,norm_one]
    · rw [constant _ s,norm_zero]
      exact pow_nonneg a.le _
  apply (norm_le_norm_sub_add _ (part (Y 0) U)).trans
  rw [mul_zero,exp_zero] at l
  have y := le_mul_of_one_le_right (pow_nonneg a.le U.card)
    (one_le_exp (mul_nonneg (Nat.cast_nonneg U.card) j.1))
  linarith [mul_nonneg n (pow_nonneg a.le U.card), pow_nonneg a.le U.card]

theorem WeightedLimit.major (f : WeightedLimit S I D V r) (h : Dynamics S I D V Y)
    (a : 0 < r) (k : r ≤ 1) (z : Y 0 = fun _ => 1) (e : Y 1 ∅ = 1) :
    Major S (part (Y 1)) (fun _ => 4 * r * exp 1) := by
  intro U i
  rw [prod_const]
  rcases U.eq_empty_or_nonempty with l|n
  · rw [l,empty_part,e,norm_one,card_empty,pow_zero]
  have b : ‖part (Y 1) U‖ ≤ 4 * r^U.card * exp (U.card * 1) := by
    rw [mul_assoc (4:ℝ),← div_le_iff₀ (mul_pos (pow_pos a _) (exp_pos _))]
    apply le_trans _ (by rw [mul_one] : (4:ℝ) * 1 ≤ 4)
    refine improve_by_half (h.exists_envelope a) (fun _ v => v.1)
      (fun _ v => f.improve h a k z v) ?_
    intro M v
    rw [div_le_iff₀ (mul_pos (pow_pos a _) (exp_pos _)),← mul_assoc]
    exact v.2 _ i _ (Set.right_mem_Icc.mpr zero_le_one)
  apply le_trans b
  rw [exp_nat_mul,mul_pow,mul_pow]
  gcongr
  exact le_self_pow₀ (by norm_num) (card_pos.mpr n).ne'

end Gibbs.Open3
