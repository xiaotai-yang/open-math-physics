import Gibbs.Recovery.Words

/-! # Peeling one qubit from a matrix by two pinches -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Recovery
variable {γ : Type*} [DecidableEq γ] {Λ X Y : Finset γ} {U V A B : Op (Bits Λ)}

lemma split_pinch (h : U * V = -(V * U)) (k : V * V = 1) (A : Op (Bits Λ)) :
    pinch U A + V * pinch U (V*A) = A := by
  have e : V * (U * (V * A) * U) = -(U * A * U) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc U V A,h,neg_mul,mul_neg,neg_mul,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,k,one_mul]
  rw [pinch_apply, pinch_apply, Matrix.mul_smul, Matrix.mul_add, e,← Matrix.mul_assoc V V,
    k, one_mul,← smul_add,add_add_add_comm,add_neg_cancel,add_zero,← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

lemma pinch_left (U A : Op (Bits Λ)) : pinch U (U*A) = U * pinch U A := by
  rw [pinch_apply,pinch_apply,Matrix.mul_smul,Matrix.mul_add]
  simp only [Matrix.mul_assoc]

lemma peel_one (x : Λ) (A : Op (Bits Λ)) :
    pinch (onsite Λ (x,0)) A =
      twirl x A + onsite Λ (x,0) * twirl x (onsite Λ (x,0) * A) := by
  rw [twirl,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,pinch_left]
  exact (split_pinch (onsite_anti x) (onsite_square _ (x,0)) _).symm

lemma site_zx (x : Λ) :
    onsite Λ (x,2) * onsite Λ (x,0) = Complex.I • onsite Λ (x,1) := by
  have a : pauli 2 * pauli 0 = Complex.I • pauli 1 := by
    ext i j : 1
    cases i <;> cases j <;> simp [pauli,Matrix.mul_apply,Complex.I_mul_I]
  unfold onsite
  rw [← map_mul,a,map_smul]

lemma peel_y (x : Λ) (A : Op (Bits Λ)) :
    onsite Λ (x,2) * (onsite Λ (x,0) *
      twirl x (onsite Λ (x,0) * (onsite Λ (x,2) * A))) =
    onsite Λ (x,1) * twirl x (onsite Λ (x,1) * A) := by
  have t : onsite Λ (x,0)*onsite Λ (x,2) = -(onsite Λ (x,2)*onsite Λ (x,0)) := by
    rw [onsite_anti x];exact (_root_.neg_neg _).symm
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc _ _ A,t,site_zx,neg_mul, Matrix.smul_mul,
    map_neg,Matrix.smul_mul,map_smul,mul_neg,Matrix.mul_smul,smul_neg,smul_smul,
    Complex.I_mul_I,neg_one_smul]
  exact _root_.neg_neg _

def slot (x : Λ) (a : Fin 4) := if h : a.val < 3 then onsite Λ (x,⟨a.val,h⟩) else 1

lemma slots (x : Λ) (A : Op (Bits Λ)) :
    (∑ a, slot x a * twirl x (slot x a * A)) = A := by
  have h := split_pinch (U := onsite Λ (x,0)) (V := onsite Λ (x,2))
    (by rw [onsite_anti x];exact (_root_.neg_neg _).symm) (onsite_square _ _) A
  rw [peel_one x,peel_one x,Matrix.mul_add,peel_y] at h
  rw [Fin.sum_univ_four]
  change onsite Λ (x,0)*twirl x (onsite Λ (x,0)*A) +
    onsite Λ (x,1)*twirl x (onsite Λ (x,1)*A) +
    onsite Λ (x,2)*twirl x (onsite Λ (x,2)*A) + 1*twirl x (1*A) = A
  rw [one_mul,one_mul]
  apply Eq.trans _ h
  abel

end Gibbs.Recovery
