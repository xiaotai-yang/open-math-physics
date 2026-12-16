import Gibbs.LocalAverage.Scalar
import Mathlib.Algebra.BigOperators.Field

/-! # Count a ball average from the perspective of a site -/
noncomputable section
open Finset Real Filter
namespace Gibbs.LocalAverage
variable {d r s t w n : ℕ} {Λ I S Q T : Region d} {x y z : Site d}
  {f g : Site d → ℝ} {a b c ε : ℝ}

def Covers (Q S : Region d) (r : ℕ) := ∀ x ∈ S, ball x r ⊆ Q

lemma widen (x : Site d) (h : s+r ≤ t) : Covers (ball x t) (ball x s) r := by
  intro y i z j
  exact mem_ball.mpr (((mem_ball.mp i).trans (mem_ball.mp j)).mono h)

lemma symm (x y : Site d) (r : ℕ) : y ∈ ball x r ↔ x ∈ ball y r :=
  mem_ball.trans ⟨fun h => mem_ball.mpr h.symm, fun h => (mem_ball.mp h).symm⟩

lemma expand (Q : Region d) (f : Site d → ℝ) (x : Site d) (r : ℕ) :
    (∑ y ∈ Q ∩ ball x r, f y) = ∑ y ∈ Q, if y ∈ ball x r then f y else 0 := by
  rw [←sum_filter,filter_mem_eq_inter]

lemma count (Q S : Region d) (f : Site d → ℝ) (r : ℕ) :
    ∑ x ∈ Q, ∑ y ∈ S ∩ ball x r, f y =
    ∑ y ∈ S, ((Q ∩ ball y r).card:ℝ)*f y := by
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [fun x => propext (symm x y r)]
  rw [←sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]

lemma upper (g : Covers S Q r) (p : ∀ y, 0 ≤ f y) :
    ∑ x ∈ Q, av r f x ≤ ∑ y ∈ S, f y := by
  unfold av
  rw [←Finset.sum_div,div_le_iff₀' (vol_pos _ _),Finset.mul_sum]
  have e (x) (i : x ∈ Q) : ∑ y ∈ ball x r, f y = ∑ y ∈ S ∩ ball x r, f y := by
    rw [inter_eq_right.mpr (g x i)]
  rw [sum_congr rfl e,count]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (p y)
  exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans_eq (volume _ _)

lemma retain (g : Covers Q S r) (p : ∀ y, 0 ≤ f y) :
    ∑ y ∈ S, f y ≤ ∑ x ∈ Q, av r f x := by
  unfold av
  rw [←Finset.sum_div,le_div_iff₀' (vol_pos _ _),Finset.mul_sum]
  have e : (∑ y ∈ S, vol d r * f y) = ∑ x ∈ Q, ∑ y ∈ S ∩ ball x r, f y := by
    rw [count]
    exact sum_congr rfl fun y i => by rw [inter_eq_right.mpr (g y i),volume]
  rw [e]
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg inter_subset_right
    fun y _ _ => p y

end Gibbs.LocalAverage
