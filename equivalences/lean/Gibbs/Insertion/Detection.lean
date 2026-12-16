import Gibbs.Insertion.Cost

/-! # Testing the dressed commutator against the evolving functional -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}


lemma comm_bound (A B : Op μ) : ‖brack A B‖ ≤ 2*‖A‖*‖B‖ := by
  apply (norm_sub_le _ _).trans
  exact (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans (le_of_eq (by ring))

lemma comm_on (h : Supported (X ∪ Y) A) (k : Supported Z B) :
    Supported (X ∪ (Y ∪ Z)) (brack A B) := by
  rw [brack_apply,←union_assoc]
  apply (h.product k).sub
  rw [union_comm]
  exact k.product h

lemma Guard.detect (o : Guard F X R J ε K u) (p : 0 ≤ K) (i : Y ⊆ Λ)
    (h : Supported (X ∪ Y) A) (j : 0 ≤ J) (l : 0 ≤ u) (t : 8*multiplier d R*J*u ≤ 1) :
    Detects (X ∪ Y) (F.comp (brack A)) (K * penalty R J ε X Y u * (2*‖A‖)) := by
  have e : 0 ≤ penalty R J ε X Y u := (exp_pos _).le
  refine ⟨by positivity,?_,?_⟩
  · intro Z z B k
    apply (o _ (union_subset i z) _ (comm_on h k)).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (penalty_add R j X Y Z l t ε) p)
      (comm_bound A B) (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  · intro Z z hZ B a
    rw [ContinuousLinearMap.comp_apply,brack_zero z a h hZ,map_zero]

lemma comm_norm (F : Op μ →L[ℂ] ℂ) (A B : Op μ) :
    ‖F (brack B A)‖ = ‖(F.comp (brack A)) B‖ := by
  rw [ContinuousLinearMap.comp_apply,brack_apply,brack_apply,← neg_sub (A*B),map_neg,norm_neg]

end Gibbs.Insertion

