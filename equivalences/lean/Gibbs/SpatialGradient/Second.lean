import Gibbs.SpatialGradient.First

/-! # Two commutators give decay in both positions -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.SpatialGradient
open CkgGap Response Weight
variable {μ : Type} [Fintype μ] [DecidableEq μ] {D : Energy μ} {X Y P A B : Op μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u a M L : ℝ} {x y z : Site d} {U V : Op H.Space}

lemma exchange (p : Commute A B) (X : Op μ) :
    brack A (brack B X) = brack B (brack A X) := by
  simp only [brack_apply,Matrix.mul_sub,Matrix.sub_mul]
  rw [←Matrix.mul_assoc A B,←Matrix.mul_assoc B A,Matrix.mul_assoc X B,
    Matrix.mul_assoc X A,p.eq]
  simp only [Matrix.mul_assoc]
  abel

def decayAt (a : ℝ) (x y : Site d) := exp (-(a/2)*sep x y)

lemma decay_compare (p : 0 < a) (u : sep x y ≤ sep x z + (s+s)) :
    exp (-a*sep x z) ≤ exp (a*s)*decayAt a x y*decayAt a x z := by
  have r : (sep x y:ℝ) ≤ sep x z + ((s:ℝ)+s) := by exact_mod_cast u
  rw [decayAt,decayAt,←exp_add,←exp_add]
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left r p.le])

lemma First.both (h : First F s C a) (p : 0 < a) (v : 0 < C) (m : H ∈ F)
    (i : H.sites) (j : Axis) (t : ℝ)
    (k : Supported (patch H.sites s y) U) (e : ‖U‖ ≤ 1)
    (l : Supported (patch H.sites s z) V) (u : ‖V‖ ≤ 1) :
    ‖brack U (brack V (spin H i j t))‖ ≤
      2*C*exp (a*s) * (decayAt a i.val y * decayAt a i.val z) * exp |t| := by
  by_cases d : sep i.val y ≤ sep i.val z + (s+s)
  · apply (simple e _).trans
    apply (mul_le_mul_of_nonneg_left (h H m i j t z V l u) zero_le_two).trans
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (decay_compare p d) v.le) (exp_nonneg |t|))
      zero_le_two).trans_eq (by ring)
  have q : s+s < sep y z := by
    rw [Weight.symm y]
    have := Weight.triangle i.val z y
    omega
  rw [exchange (commute hood_sub hood_sub k l (far q))]
  apply (simple u _).trans
  apply (mul_le_mul_of_nonneg_left (h H m i j t y U k e) zero_le_two).trans
  have f : sep i.val z ≤ sep i.val y + (s+s) := by omega
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (decay_compare p f) v.le) (exp_nonneg |t|))
    zero_le_two).trans_eq (by ring)

end Gibbs.SpatialGradient
