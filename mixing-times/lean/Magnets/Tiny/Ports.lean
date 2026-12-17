import Magnets.Tiny.Realize
import Magnets.Tiny.Link

/-! # Pauli operators in the ordered tensor factors -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Double

def finger (a : Bool) : Op Bool →⋆ₐ[ℂ] Op Two :=
  if a then rightOp Bool Bool else leftOp Bool Bool

def tap (a : Two) : Op Bool →⋆ₐ[ℂ] Op Four :=
  (if a.1 then rightOp Two Two else leftOp Two Two).comp (finger a.2)

lemma mat_leg (a : Bool) (A : Sq Bool) : mat (leg a A) = finger a (mat A) := by
  rw [leg,finger]
  split
  · exact mat_right _
  exact mat_left _

lemma mat_port (a : Two) (A : Sq Bool) : mat (port a A) = tap a (mat A) := by
  rw [port,tap,StarAlgHom.comp_apply]
  split
  · rw [mat_right,mat_leg]
  rw [mat_left,mat_leg]

lemma mat_x : mat x = pauli 0 := by
  ext i k : 1;cases i <;> cases k <;> simp [entry,x,pauli]

lemma mat_j : mat j = Complex.I • pauli 1 := by
  ext i k : 1;cases i <;> cases k <;> simp [entry,j,pauli,Complex.I_mul_I]

lemma mat_z : mat z = pauli 2 := by
  ext i k : 1
  cases i <;> cases k <;> simp [entry,z,pauli,show (2:Axis) ≠ 0 by decide,
    show (2:Axis) ≠ 1 by decide]

lemma mat_axis (a : Axis) : mat (atAxis a) = (if a=1 then Complex.I else 1) • pauli a := by
  fin_cases a <;> simp [atAxis,mat_x,mat_j,mat_z]

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma row_left (A : Op α) (x : α × β) (f : α × β → ℂ) :
    ∑ y, leftOp α β A x y * f y = ∑ i, A x.1 i * f (i,x.2) := by
  simp [left_test,one_apply,Fintype.sum_prod_type]

lemma row_right (A : Op β) (x : α × β) (f : α × β → ℂ) :
    ∑ y, rightOp α β A x y * f y = ∑ i, A x.2 i * f (x.1,i) := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp [right_test,one_apply]

lemma row_tap (i : Two) (A : Op Bool) (u : Four) (f : Four → ℂ) :
    ∑ y, tap i A u y * f y = ∑ j, A (read i u) j * f (put i u j) := by
  rcases i with ⟨_|_,_|_⟩ <;>
    simp only [tap,finger,StarAlgHom.comp_apply,Bool.false_eq_true,if_false,if_true,
      read,put] <;> (first | rw [row_left] | rw [row_right]) <;> (first | rw [row_left] | rw [row_right])

end Chiral.Tiny
end Magnets
