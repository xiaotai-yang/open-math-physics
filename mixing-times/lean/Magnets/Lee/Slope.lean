import Magnets.Lee.Tangent

/-! # Summing the two boundary directions gives a signed trace inequality -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {u v a b c d r s t : ℝ} {z w : ℂ}
variable {x y h k : Bool → ℂ} {A B C D : Op Bool}

namespace Direction
variable (p : Direction)

lemma right_edge (q : UnitSign s) (L : Op Bool →ₗ[ℂ] ℂ)
    (h : ∀ Z, Pure s Z → L Z ≠ 0) :
    0 ≤ (L (vecMulVec p.vec p.vec) * conj (L (p.mark s))).im := by
  let u := fun t : ℝ => p.minus (-s) (t*Complex.I)
  let f := fun t => (L (vecMulVec p.vec (u t)) *
    conj ((s:ℂ)*L (vecMulVec p.perp (u t)))).im
  have d : Continuous f := by
    have := L.continuous_of_finiteDimensional
    unfold f u minus
    fun_prop
  have m (t : ℝ) (g : 0 < t) : 0 ≤ f t := by
    apply halfplane_linear
    intro z b
    have a := p.right_pos q.flip (by simpa : 0 < ((t:ℂ)*Complex.I).im)
    rw [neg_neg] at a
    have v := h _ ⟨_,_,p.right_pos q b,a,rfl⟩
    change L (vecMulVec (p.minus s z) (u t)) ≠ 0 at v
    rw [minus,add_vecMulVec,smul_vecMulVec,map_add,map_smul,smul_eq_mul,
      mul_comm (s:ℂ),mul_assoc] at v
    exact v
  rw [mark,map_smul,smul_eq_mul]
  simpa only [f,u,minus,Complex.ofReal_zero,zero_mul,mul_zero,zero_smul,add_zero] using from_right d m

theorem trace_slope (q : UnitSign s) (L : Op Bool →ₗ[ℂ] ℂ)
    (h : ∀ Z, Pure s Z → L Z ≠ 0) :
    0 ≤ (L 1 * conj (L (p.mark s))).im := by
  have e := add_nonneg (p.left_edge q L h) (p.right_edge q L h)
  rw [← Complex.add_im,← add_mul,← map_add,p.complete,map_smul,smul_eq_mul,mul_assoc,
    Complex.im_ofReal_mul] at e
  exact nonneg_of_mul_nonneg_right e p.pos

end Direction
end Magnets.Lee
