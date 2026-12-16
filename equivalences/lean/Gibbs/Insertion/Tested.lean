import Gibbs.Insertion.Reach

/-! # A linear test of an iterated commutator only sees its reachable sets -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}

open Ordered

theorem tested (F : Op (Bits Λ) →L[ℂ] ℂ) (w : 0 ≤ M)
    (r : RangeOn Λ D R) (inc : Incident Λ D J) (j : 0 ≤ J)
    (k : ℕ) (i : S ⊆ Λ) (p : Supported S A) (b : S.card ≤ n*((2*R+1)^d))
    (o : ∀ (T : Region d), T ⊆ hood Λ S (k*R) → T.card ≤ (n+k)*((2*R+1)^d) →
      ∀ Y : Op (Bits Λ), Supported T Y → ‖F Y‖ ≤ M*‖Y‖) :
    ‖F ((brack (total Λ D)^k) A)‖ ≤ M*((scale d R J)^k * (n.ascFactorial k:ℝ)) * ‖A‖ := by
  induction k generalizing n S A with
  | zero =>
    simpa using o S (sub_hood i) (by simpa using b) A p
  | succ k ih =>
    let a := M*((scale d R J)^k * (n.succ.ascFactorial k:ℝ))
    have ka := scale_nonneg d R j
    have ap : 0 ≤ a := by unfold a; positivity
    have u : touching Λ S ⊆ supports Λ := filter_subset _ _
    have v := inc.budget i _ u (fun _ h => (mem_filter.mp h).2)
    have c : ∑ Z ∈ touching Λ S, ‖D Z‖ ≤ J*(n:ℝ)*((2*R+1:ℕ)^d:ℕ) := by
      rw [mul_assoc]
      exact v.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast b) j)
    rw [pow_succ,ContinuousLinearMap.mul_apply,on_terms D p,map_neg,map_neg,norm_neg,map_sum,map_sum]
    calc
      _ ≤ ∑ Z ∈ touching Λ S, a*(2*‖A‖) * ‖D Z‖ := by
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro Z hz
        have z := (mem_supports.mp (u hz)).2
        rw [mul_assoc a]
        by_cases e : D Z = 0
        · rw [show Weak.Bracket Λ D A Z = 0 by simp [Weak.Bracket,term_eq z,e],
            map_zero,map_zero,norm_zero,e,norm_zero,mul_zero,mul_zero]
        have m := small_card (r Z (u hz) e) (mem_supports.mp (u hz)).1
        have g : (S ∪ Z).card ≤ n.succ*((2*R+1)^d) := by
          rw [Nat.succ_mul]
          exact (card_union_le _ _).trans (Nat.add_le_add b m)
        apply (ih (union_subset i z) (bracket_support D p z) g ?_).trans
        · exact (mul_le_mul_of_nonneg_left (bracket_norm _ _ _) ap)
        intro T v' j'
        apply o T (v'.trans (cone i z (r Z (u hz) e) (mem_filter.mp hz).2 k))
        rwa [show n+k.succ=n.succ+k by omega]
      _ ≤ a*(2*‖A‖)*(J*(n:ℝ)*((2*R+1:ℕ)^d:ℕ)) := by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left c (by positivity)
      _ = _ := by
        rw [Nat.ascFactorial_succ,←Nat.succ_ascFactorial,Nat.cast_mul,pow_succ]
        unfold a scale
        ring

end Gibbs.Insertion

