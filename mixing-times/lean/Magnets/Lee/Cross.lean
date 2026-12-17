import Magnets.Lee.Plane

/-!
# A two-dimensional area proof for the exchange gate

Two perpendicularity tests would force the same concave quadratic to
have the wrong sign. Opposite sublattice labels exchange the roles of
the second input and output followed by a ninety degree rotation.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {u v a b c d r s t : ℝ} {z w : ℂ}
variable {x y h k : Bool → ℂ} {A B C D : Op Bool}

lemma area_mix (x y : V) (t : ℝ) :
    area (x + (t:ℂ) • y) + t*area (x-y) = (1+t) * (area x + t*area y) := by
  simp only [area_eq,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im];ring

lemma cross_ne (a : pos (-s) x) (b : pos s y) (c : pos (-s) h) (d : pos s k)
    (t0 : 0 ≤ t) :
    (y ⬝ᵥ x)*(k ⬝ᵥ h) + (t:ℂ)*((y ⬝ᵥ h)*(k ⬝ᵥ x)) ≠ 0 := by
  intro e
  have n := opposite d c
  let w := (k ⬝ᵥ x)/(k ⬝ᵥ h)
  have j : k ⬝ᵥ (x-w • h) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ n,sub_self]
  have i : y ⬝ᵥ (x + (t:ℂ) • w • h) = 0 := by
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    unfold w
    field_simp
    linear_combination e
  have u := add_nonneg (perpendicular b i) (mul_nonneg t0 (perpendicular d j))
  rw [mul_left_comm t s,← mul_add,area_mix,area_scale,mul_left_comm s, mul_add,
    mul_left_comm s t,mul_left_comm s] at u
  unfold pos at a c
  have l : s * area x < 0 := by linarith only [a]
  have m : s * area h < 0 := by linarith only [c]
  exact (not_lt_of_ge u) (mul_neg_of_pos_of_neg (by positivity)
    (add_neg_of_neg_of_nonpos l (mul_nonpos_of_nonneg_of_nonpos t0
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) m.le))))

lemma cross_flip (a : pos (-s) x) (b : pos s y) (c : pos s h) (d : pos (-s) k)
    (t0 : 0 ≤ t) :
    (y ⬝ᵥ x)*(k ⬝ᵥ h) + (t:ℂ)*((y ⬝ᵥ x)*(k ⬝ᵥ h) - (y ⬝ᵥ h)*(k ⬝ᵥ x)) ≠ 0 := by
  convert cross_ne a b d.rotate c.rotate t0 using 1
  simp only [inner,rot,first,last];ring

lemma outer_trace (x y h k : V) :
    trace (vecMulVec x y * vecMulVec h k) = (y ⬝ᵥ h)*(k ⬝ᵥ x) := by
  rw [vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,smul_eq_mul,
    dotProduct_comm x]

end Magnets.Lee
