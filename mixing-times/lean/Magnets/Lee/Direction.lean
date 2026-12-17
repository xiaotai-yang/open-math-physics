import Magnets.Lee.Plane

/-! # Real directions and oriented nilpotent insertions -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {u v a b c d r s t : ℝ} {z w : ℂ}
variable {x y h k : Bool → ℂ} {A B C D : Op Bool}

structure Direction where
  f : ℝ
  g : ℝ
  pos : 0 < f^2 + g^2

namespace Direction
variable (p : Direction)

def length := p.f^2+p.g^2
def vec := pair (p.f:ℂ) p.g
def perp := rot p.vec
def mark (s : ℝ) : Op Bool := (s:ℂ) • vecMulVec p.perp p.vec
def pulse (s : ℝ) (z : ℂ) := (1:Op Bool) + z • p.mark s

lemma complete : vecMulVec p.perp p.perp + vecMulVec p.vec p.vec =
    (p.length:ℂ) • (1:Op Bool) := by
  ext i j : 1
  cases i <;> cases j <;>
    simp [perp,vec,rot,vecMulVec_apply,length] <;> ring

lemma nil (s : ℝ) : p.mark s * p.mark s = 0 := by
  have e : p.vec ⬝ᵥ p.perp = 0 := by simp [inner,perp,rot];ring
  simp only [mark,Matrix.smul_mul,Matrix.mul_smul,vecMulVec_mul_vecMulVec,e,zero_smul]
  ext i j : 1
  simp

lemma forward (s : ℝ) (z : ℂ) :
    area (p.perp + ((s:ℂ)*z) • p.vec) = s*z.im*p.length := by
  simp [length,area_eq,perp,rot,vec,Complex.mul_im,Complex.mul_re];ring
lemma backward (s : ℝ) (z : ℂ) :
    area (p.vec + ((s:ℂ)*z) • p.perp) = -(s*z.im*p.length) := by
  simp [length,area_eq,perp,rot,vec,Complex.mul_im,Complex.mul_re];ring

lemma motion (s : ℝ) (z : ℂ) (x : V) : p.pulse s z *ᵥ x =
    x + ((s:ℂ)*z*(p.vec ⬝ᵥ x)) • p.perp := by
  rw [pulse,mark,add_mulVec,one_mulVec,smul_mulVec,smul_mulVec]
  congr 1
  ext i : 1
  simp only [Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,vecMulVec_apply,
    ← mul_assoc,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma pulse_area (s : ℝ) (z : ℂ) (x : V) : area (p.pulse s z *ᵥ x) =
    area x - s*z.im*‖p.vec ⬝ᵥ x‖^2 := by
  rw [motion,Complex.sq_norm,Complex.normSq_apply]
  simp [area_eq,perp,rot,vec,inner,Complex.mul_im,Complex.mul_re];ring

lemma preserves (s : ℝ) (u : 0 ≤ z.im) (w : Lee.pos (-s) x) :
    Lee.pos (-s) (p.pulse s z *ᵥ x) := by
  rw [Lee.pos,pulse_area]
  unfold Lee.pos at w
  linarith only [w,mul_nonneg (mul_nonneg (sq_nonneg s) u) (sq_nonneg ‖p.vec ⬝ᵥ x‖)]

end Direction
end Magnets.Lee
