import Gibbs.Ordered.Domination
import Gibbs.Small.Bracket

/-! # Repeated commutators counted by their growing supports -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator
namespace Gibbs
namespace Ordered
open Weak
variable {d R n : ℕ} {Λ S : Region d} {D : Interaction d} {J : ℝ} {A : Op (Bits Λ)}

def scale (d R : ℕ) (J : ℝ) : ℝ := 2 * J * ((2*R+1:ℕ)^d:ℕ)

lemma scale_nonneg (d R : ℕ) (j : 0 ≤ J) : 0 ≤ scale d R J := by
  unfold scale
  positivity

lemma on_terms (D : Interaction d) (p : Supported S A) :
    brack (total Λ D) A = -∑ Z ∈ touching Λ S, Weak.Bracket Λ D A Z := by
  rw [←resolve D p,brack_apply,neg_mul,mul_neg]
  abel

theorem iterated (r : RangeOn Λ D R) (inc : Incident Λ D J) (j : 0 ≤ J)
    (k : ℕ) (i : S ⊆ Λ) (p : Supported S A) (b : S.card ≤ n*((2*R+1)^d)) :
    ‖(brack (total Λ D)^k) A‖ ≤ (scale d R J)^k * (n.ascFactorial k:ℝ) * ‖A‖ := by
  induction k generalizing n S A with
  | zero => simp
  | succ k ih =>
    let a := (scale d R J)^k * (n.succ.ascFactorial k:ℝ)
    have ka := scale_nonneg d R j
    have ap : 0 ≤ a := by unfold a; positivity
    have u : touching Λ S ⊆ supports Λ := filter_subset _ _
    have v := inc.budget i _ u (fun _ h => (mem_filter.mp h).2)
    have c : ∑ Z ∈ touching Λ S, ‖D Z‖ ≤ J*(n:ℝ)*((2*R+1:ℕ)^d:ℕ) := by
      rw [mul_assoc]
      exact v.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast b) j)
    rw [pow_succ,ContinuousLinearMap.mul_apply,on_terms D p,map_neg,norm_neg,map_sum]
    calc
      _ ≤ ∑ Z ∈ touching Λ S, a*(2*‖A‖) * ‖D Z‖ := by
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro Z hz
        have z := (mem_supports.mp (u hz)).2
        rw [mul_assoc a]
        by_cases e : D Z = 0
        · rw [show Weak.Bracket Λ D A Z = 0 by simp [Weak.Bracket,term_eq z,e],
            map_zero,norm_zero,e,norm_zero,mul_zero,mul_zero]
        have m := small_card (r Z (u hz) e) (mem_supports.mp (u hz)).1
        have g : (S ∪ Z).card ≤ n.succ*((2*R+1)^d) := by
          rw [Nat.succ_mul]
          exact (card_union_le _ _).trans (Nat.add_le_add b m)
        exact (ih (union_subset i z) (bracket_support D p z) g).trans
          (mul_le_mul_of_nonneg_left (bracket_norm _ _ _) ap)
      _ ≤ a*(2*‖A‖)*(J*(n:ℝ)*((2*R+1:ℕ)^d:ℕ)) := by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left c (by positivity)
      _ = _ := by
        rw [Nat.ascFactorial_succ,←Nat.succ_ascFactorial,Nat.cast_mul,pow_succ]
        unfold a scale
        ring

end Ordered
end Gibbs
