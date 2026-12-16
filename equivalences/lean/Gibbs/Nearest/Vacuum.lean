import Gibbs.Nearest.First

/-! # Local vacuum annihilation gives quantitative decay for the first failure -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Nearest
open Direct Register Purity Alignment Double Remote Rotation Sandwich Weight
variable {d n m p q k s r : ℕ} {Λ I J : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L : Op (D.V Λ)} {a b c C δ ε : ℝ}


lemma projected (A : Op (D.V Λ)) (v : Vacuum D) (I : Region d) :
    ‖A * pass v Λ I‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (pass_proj _ _ _).bound)

lemma early (h : Tiny D x p a A) (z : A * (v.state Λ).mat = 0)
    (l : Earlier x y Λ I) (k : 1 ≤ n) (g : 2*n < Weight.sep x y) :
    ‖A * pass v Λ I‖ * (n:ℝ)^p ≤ 2*a := by
  obtain ⟨B,b,t⟩ := h.2 n k
  have u := near_vanish z (pass_proj _ _ _) (local_pure v (b.adjoint.mul b)) le_rfl
  have w : ‖A * pass v Λ I‖ ≤ 2*‖B-A‖ := by
    have e := projected (A*pass v Λ (each Λ (2*n) x)) v I
    rw [Matrix.mul_assoc,absorbed v Λ (covers l g)] at e
    exact e.trans u
  apply (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ (n:ℝ)^p)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left t zero_le_two

def factor (p : ℕ) : ℝ := 2*8^p

lemma factor_pos (p : ℕ) : 0 < factor p := by unfold factor; positivity

lemma coarse (h : Tiny D x p a A) (z : A * (v.state Λ).mat = 0)
    (l : Earlier x y Λ I) :
    ‖A * pass v Λ I‖ * width x y ^ p ≤ factor p * a := by
  have h₀ := Moment.nonneg h
  rcases le_or_gt 3 (Weight.sep x y) with k|k
  · let n := Weight.sep x y / 3
    have o : width x y ≤ (n:ℝ)*8 := by
      unfold width
      exact_mod_cast (show Weight.sep x y+3 ≤ n*8 by unfold n;omega)
    have t := early h z l (n:=n) (by unfold n;omega) (by unfold n;omega)
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos x y).le o p) (norm_nonneg _)).trans
    rw [mul_pow,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right t (by positivity)).trans_eq (by unfold factor;ring)
  have o : width x y ≤ 8 := by unfold width;exact_mod_cast (show Weight.sep x y+3 ≤ 8 by omega)
  apply (mul_le_mul ((projected _ _ _).trans h.1)
    (pow_le_pow_left₀ (pos x y).le o p) (pow_pos (pos _ _) _).le h₀).trans
  unfold factor
  nlinarith [mul_nonneg h₀ (by positivity : 0 ≤ (8:ℝ)^p)]

end Gibbs.Nearest
