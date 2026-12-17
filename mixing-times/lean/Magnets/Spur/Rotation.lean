import Magnets.Spur.Flag
import Magnets.Tiny.Orientation

/-! # The three-spin change of basis is a real unitary -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Purity Double

namespace Spur
variable {m : Bool} {l : Option Bool} {a : Axis}

def aux := rightOp Bool Two
def rot (m : Bool) : Op Three := aux normal * mat (raw m)

lemma herm : normalᴴ = normal := by
  ext i k : 1
  simp [normal,diagonal_apply,eq_comm]
  split <;> simp_all

lemma isometry : normal * mat (diag weight) * normal = 1 := by
  rw [normal,mat_diag,diagonal_mul_diagonal,diagonal_mul_diagonal,←diagonal_one]
  exact congrArg diagonal (funext scaling)

lemma rot_real (m : Bool) : Lee.Plain (rot m) := by
  have h : Lee.Plain normal := by
    intro i k
    simp [normal,diagonal_apply]
    split <;> simp
  rw [rot,aux,right_test]
  exact (Lee.Plain.one.kron h).mul (mat_plain _)

lemma rot_inverse (m : Bool) : rot m * (rot m)ᴴ = 1 := by
  have h := congrArg mat (ortho m)
  rw [mat_mul,mat_adj,big,mat_right] at h
  have t : (aux normal)ᴴ = aux normal := by rw [←embed_star,herm]
  rw [rot,conjTranspose_mul,t,←Matrix.mul_assoc,Matrix.mul_assoc _ (mat _),h]
  unfold aux
  rw [←map_mul,←map_mul,isometry,map_one]

lemma rot_unitary (m : Bool) : rot m ∈ unitary (Op Three) := by
  rw [Unitary.mem_iff,Matrix.star_eq_conjTranspose]
  exact ⟨mul_eq_one_comm.mp (rot_inverse m),rot_inverse m⟩

lemma intertwine (m : Bool) : rot m * mat (chain m) * (rot m)ᴴ = aux delta := by
  have e := congrArg mat (energy m)
  rw [mat_mul,mat_mul,big,mat_right] at e
  have h : normal * delta = delta * normal := by
    rw [normal,delta,mat_diag,diagonal_mul_diagonal,diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun _ => mul_comm _ _)
  have g : rot m * mat (chain m) = aux delta * rot m := by
    rw [rot,Matrix.mul_assoc,e,←Matrix.mul_assoc,←Matrix.mul_assoc]
    unfold aux delta at *
    rw [←map_mul,←map_mul,h]
  rw [g,Matrix.mul_assoc,rot_inverse,Matrix.mul_one]

end Spur
end Chiral.Tiny
end Magnets
