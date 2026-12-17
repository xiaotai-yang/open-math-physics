import Magnets.Tiny.Decode
import Magnets.Tiny.Splitting

/-! # Each exchange creates one excitation at each endpoint -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Purity Double


lemma link_left (i k : Two) : leftOp Four Four coreP * link i k * leftOp Four Four coreP = 0 := by
  rw [link_tensor,left_test,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_eq_zero fun a _ => ?_
  rw [←mul_kronecker_mul,←mul_kronecker_mul,port_zero,zero_kronecker]

lemma link_right (i k : Two) :
    rightOp Four Four coreP * link i k * rightOp Four Four coreP = 0 := by
  rw [link_tensor,right_test,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_eq_zero fun a _ => ?_
  rw [←mul_kronecker_mul,←mul_kronecker_mul,port_zero,kronecker_zero]

lemma link_trip (i k : Two) : leftOp Four Four coreD * link i k * blockP =
    link i k * blockP ∧ rightOp Four Four coreD * link i k * blockP = link i k * blockP := by
  rw [link_tensor,blockP,left_test,right_test,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_mul,
    Matrix.mul_sum,Matrix.sum_mul]
  constructor <;> apply sum_congr rfl <;> intro a _ <;>
    simp only [←mul_kronecker_mul,Matrix.one_mul,port_triplet]

lemma link_plain (i k : Two) : Lee.Plain (link i k) := by
  rw [link_tensor,Fin.sum_univ_three]
  have h : Lee.Plain ((tap i) (pauli 1) ⊗ₖ (tap k) (pauli 1)) := by
    have v := (mat_plain (port i j)).kron (mat_plain (port k j))
    rw [mat_port,mat_port,mat_j,map_smul,map_smul,smul_kronecker,kronecker_smul,
      smul_smul,Complex.I_mul_I,neg_one_smul] at v
    simpa only [show ∀ A : Op Eight, - -A = A from fun A => neg_neg A] using v.neg
  have b (i : Two) : Lee.Plain (tap i (pauli 0)) := by
    rw [←mat_x,←mat_port];exact mat_plain _
  have c (i : Two) : Lee.Plain (tap i (pauli 2)) := by
    rw [←mat_z,←mat_port];exact mat_plain _
  exact (((b i).kron (b k)).add h).add ((c i).kron (c k))

structure Moves (A : Op Eight) : Prop where
  real : Lee.Plain A
  herm : A.IsHermitian
  left : leftOp Four Four coreP * A * leftOp Four Four coreP = 0
  right : rightOp Four Four coreP * A * rightOp Four Four coreP = 0
  first : leftOp Four Four coreD * A * blockP = A * blockP
  second : rightOp Four Four coreD * A * blockP = A * blockP

lemma transfer_moves (f : Two → Two → ℤ) : Moves (transfer f) := by
  refine ⟨?_,transfer_self _,?_,?_,?_,?_⟩
  · refine Lee.Plain.sum _ fun i _ => Lee.Plain.sum _ fun k _ => ?_
    simpa only [Complex.ofReal_intCast] using (link_plain i k).scale (f i k)
  all_goals
    simp only [transfer,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      link_left,link_right,(link_trip _ _).1,(link_trip _ _).2,smul_zero,sum_const_zero]

lemma Moves.scale {A : Op Eight} (h : Moves A) (r : ℝ) : Moves ((r:ℂ) • A) := by
  refine ⟨h.real.scale r,h.herm.smul (Dress.self_real _),?_,?_,?_,?_⟩
  all_goals simp only [Matrix.mul_smul,Matrix.smul_mul,h.left,h.right,h.first,h.second,smul_zero]

lemma moves_first : Moves first := by
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    using (transfer_moves coeffV).scale (1/16)

lemma moves_second : Moves second := by
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    using (transfer_moves coeffW).scale (1/32)

end Chiral.Tiny
end Magnets
