import Magnets.Tiny.Spin
import Magnets.Decode.Real
import Gibbs.Double.Tensor

/-! # Reading integer tables as complex matrices -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}


def mat (A : Table α β) : Matrix α β ℂ := Matrix.of fun i j => A i j

lemma entry (A : Table α β) (i : α) (j : β) : mat A i j = A i j := rfl

lemma mat_id (α : Type) [DecidableEq α] : mat (idm α) = 1 := by
  ext i j : 1
  simp [entry,idm,one_apply]

lemma mat_zero (α β : Type) : mat (zeros α β) = 0 := by ext i j : 1;simp [entry,zeros]

lemma mat_plus (A B : Table α β) : mat (plus A B) = mat A + mat B := by
  ext i j : 1;simp [entry,plus]

lemma mat_sub (A B : Table α β) : mat (sub A B) = mat A - mat B := by
  ext i j : 1;simp [entry,sub]

lemma mat_times (v : ℤ) (A : Table α β) : mat (times v A) = (v:ℂ) • mat A := by
  ext i j : 1;simp [entry,times]

lemma mat_adj (A : Table α β) : mat (adj A) = (mat A)ᴴ := by
  ext i j : 1;simp [entry,adj]

lemma mat_mul [Fintype β] [Scan β] (A : Table α β) (B : Table β γ) :
    mat (mul A B) = mat A * mat B := by
  ext i j : 1;simp [entry,mul,Scan.sum,mul_apply]

lemma mat_kron (A : Table α β) (B : Table ι κ) :
    mat (kron A B) = mat A ⊗ₖ mat B := by
  ext i j : 1;simp [entry,kron]

lemma mat_plain [Fintype α] [DecidableEq α] (A : Sq α) : Lee.Plain (mat A) := by
  intro i j
  simp [entry]

lemma certify [Fintype α] [Scan α] [Fintype β] [Scan β]
    {A B : Table α β} (p : check A B = true) : mat A = mat B :=
  congrArg mat (eq_of_check p)

lemma mat_left [DecidableEq β] (A : Sq α) [Fintype α] [Fintype β] [DecidableEq α] :
    mat (kron A (idm β)) = leftOp α β (mat A) := by rw [mat_kron,mat_id];rfl

lemma mat_right [DecidableEq α] (A : Sq β) [Fintype α] [Fintype β] [DecidableEq β] :
    mat (kron (idm α) A) = Double.rightOp α β (mat A) := by rw [mat_kron,mat_id,Double.right_test]

end Chiral.Tiny
end Magnets
