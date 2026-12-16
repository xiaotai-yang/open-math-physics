import Gibbs.Patch.Naturality

/-! # The sum of the two identical interactions only changes at crossings -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Patch
variable {d R r s a k : ℕ} {Λ I S Q T U A B C W X Y : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

abbrev left (Λ : Region d) := leftOp (Bits Λ) (Bits Λ)
abbrev right (Λ : Region d) := rightOp (Bits Λ) (Bits Λ)

def duplicate (Z : Op (Bits Λ)) := left Λ Z + right Λ Z

lemma left_local (i : I ⊆ Λ) (X : Op (Bits I)) :
    sites i (left I X) = left Λ (localOp i X) := by
  rw [left,left,left_test,left_test,sites,both,tensor_test,map_one]

lemma right_local (i : I ⊆ Λ) (X : Op (Bits I)) :
    sites i (right I X) = right Λ (localOp i X) := by
  rw [right,right,right_test,right_test,sites,both,tensor_test,map_one]

lemma pair_local (i : I ⊆ Λ) (X : Op (Bits I)) :
    sites i (duplicate X) = duplicate (localOp i X) := by
  rw [duplicate,duplicate,map_add,left_local,right_local]

lemma left_right : Together (left Λ) (right Λ) := by
  intro A B
  rw [left,right,left_test,right_test,Commute,SemiconjBy,
    ← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul,one_mul,mul_one]

lemma left_on (h : I ⊆ W) (X : Op (Bits I)) :
    flip I W (left I X) = right I X := by
  rw [exchange_on h,left,right,left_test,right_test,swap_tensor]

lemma right_on (h : I ⊆ W) (X : Op (Bits I)) :
    flip I W (right I X) = left I X := by rw [← left_on h,twice]

lemma untouched (h : I ⊆ W ∨ Disjoint I W) (X : Op (Bits I)) :
    flip I W (duplicate X) = duplicate X := by
  rcases h with z|z
  · rw [duplicate,map_add,left_on z,right_on z,add_comm]
  exact exchange_off z _

lemma pair_herm {Z : Op (Bits Λ)} (h : Z.IsHermitian) : (duplicate Z).IsHermitian :=
  (embed_hermitian _ h).add (embed_hermitian _ h)

lemma pair_sum (D : Interaction d) :
    duplicate (total Λ D) = ∑ X ∈ supports Λ, duplicate (term Λ D X) := by
  simp only [duplicate,total,map_sum,Finset.sum_add_distrib]

end Patch
end Gibbs
