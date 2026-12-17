import Magnets.Lee.Direction
import Magnets.Lee.Wire

/-! # Boundary insertions without a strict nonvanishing assumption on the trace -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {u v a b c d r s t : ℝ} {z w : ℂ}
variable {x y h k : Bool → ℂ} {A B C D : Op Bool}

open Filter Topology

lemma halfplane_linear {a b : ℂ} (h : ∀ z : ℂ, 0 < z.im → a+z*b ≠ 0) :
    0 ≤ (a*conj b).im := by
  by_cases e : b = 0
  · simp [e]
  by_contra! m
  have k : 0 < (-a/b).im := by
    rw [Complex.div_im,Complex.neg_im,Complex.neg_re,← sub_div]
    apply div_pos _ (Complex.normSq_pos.mpr e)
    rw [Complex.mul_im,Complex.conj_im,Complex.conj_re] at m
    linarith only [m]
  exact h _ k (by rw [div_mul_cancel₀ _ e,add_neg_cancel])

lemma from_right {f : ℝ → ℝ} (h : Continuous f) (p : ∀ t : ℝ, 0 < t → 0 ≤ f t) :
    0 ≤ f 0 :=
  ge_of_tendsto (h.continuousWithinAt (s:=Set.Ioi 0))
    (eventually_of_mem self_mem_nhdsWithin p)

namespace Direction
variable (p : Direction)

def plus (s : ℝ) (z : ℂ) := p.perp + ((s:ℂ)*z) • p.vec
def minus (s : ℝ) (z : ℂ) := p.vec + ((s:ℂ)*z) • p.perp

lemma left_pos (q : UnitSign s) (h : 0 < z.im) : Lee.pos s (p.plus s z) := by
  rw [Lee.pos,plus,forward,← mul_assoc,← mul_assoc,show s*s = 1 from q,one_mul]
  exact mul_pos h p.pos

lemma right_pos (q : UnitSign s) (h : 0 < z.im) : Lee.pos (-s) (p.minus s z) := by
  rw [Lee.pos,minus,backward,neg_mul_neg,← mul_assoc,← mul_assoc,
    show s*s = 1 from q,one_mul]
  exact mul_pos h p.pos

lemma left_edge (q : UnitSign s) (L : Op Bool →ₗ[ℂ] ℂ)
    (h : ∀ Z, Pure s Z → L Z ≠ 0) :
    0 ≤ (L (vecMulVec p.perp p.perp) * conj (L (p.mark s))).im := by
  let u := fun t : ℝ => p.plus (-s) (t*Complex.I)
  let f := fun t => (L (vecMulVec (u t) p.perp) *
    conj ((s:ℂ)*L (vecMulVec (u t) p.vec))).im
  have d : Continuous f := by
    have := L.continuous_of_finiteDimensional
    unfold f u plus
    fun_prop
  have m (t : ℝ) (g : 0 < t) : 0 ≤ f t := by
    apply halfplane_linear
    intro z b
    have a := p.left_pos q.flip (by simpa : 0 < ((t:ℂ)*Complex.I).im)
    have v := h _ ⟨_,_,a,p.left_pos q b,rfl⟩
    change L (vecMulVec (u t) (p.plus s z)) ≠ 0 at v
    rw [plus,vecMulVec_add,vecMulVec_smul,map_add,map_smul,smul_eq_mul,
      mul_comm (s:ℂ),mul_assoc] at v
    exact v
  rw [mark,map_smul,smul_eq_mul]
  simpa only [f,u,plus,Complex.ofReal_zero,zero_mul,mul_zero,zero_smul,add_zero] using from_right d m

end Direction
end Magnets.Lee
