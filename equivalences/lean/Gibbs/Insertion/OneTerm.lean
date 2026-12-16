import Gibbs.Insertion.Detect

/-! # Weighted estimate for one seed term -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}


lemma Detects.estimate (q : Detects S F M) (r : RangeOn Λ D R) (i : Incident Λ D J)
    (j : 0 ≤ J) (z : Z ⊆ Λ) (p : Small Z R) (l : Z.Nonempty)
    (t : Supported Z B) (k : ℕ) :
    ‖F ((brack (total Λ D)^k) B)‖ ≤ M * growth d R k J * ‖B‖ := by
  have y : Z.card ≤ 1*((2*R+1)^d) := by simpa using small_card p l
  rw [growth,←mul_assoc M]
  have m := q.pos
  rw [← Nat.one_ascFactorial]
  apply tested F (by positivity) r i j k z t y
  intro T u b A a
  apply (q.size T (u.trans hood_sub) A a).trans
  have v : (T.card:ℝ) ≤ ((1+k:ℕ):ℝ)*vol d R := by
    rw [←vol_cast]
    exact_mod_cast b
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith)) m) (norm_nonneg _)

lemma Detects.term_bound (q : Detects S F M) (r : RangeOn Λ D R)
    (i : Incident Λ D J) (j : 0 ≤ J) (v : RangeOn Λ V R)
    (z : Z ∈ supports Λ) (k : ℕ) :
    ‖F ((brack (total Λ D)^k) (term Λ V Z))‖ ≤
      M * growth d R k J * (if Disjoint Z (hood Λ S (k*R)) then 0 else ‖V Z‖) := by
  obtain ⟨a,t⟩ := mem_supports.mp z
  by_cases x : V Z = 0
  · simp [term_eq t,x]
  have g : Supported Z (term Λ V Z) := by rw [term_eq t]; exact Supported.of_local t _
  split
  next h => rw [q.zero r i j t (v Z z x) a h g,norm_zero,mul_zero]
  next =>
    exact (q.estimate r i j t (v Z z x) a g k).trans
      (mul_le_mul_of_nonneg_left (Gibbs.term_bound _ _ _) (mul_nonneg q.pos (growth_nonneg _ _ _ j)))

end Gibbs.Insertion

