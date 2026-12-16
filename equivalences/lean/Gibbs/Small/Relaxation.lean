import Gibbs.Small.Uncoupled
import Gibbs.Locality.Action

/-!
# Exact one-site relaxation
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {α : Type*} [DecidableEq α] {Λ : Finset α}

lemma onsite_y (x : Λ) :
    onsite Λ (x,2) * onsite Λ (x,0) = Complex.I • onsite Λ (x,1) := by
  have e : pauli 2 * pauli 0 = Complex.I • pauli 1 := by
    ext i j : 1
    cases i <;> cases j <;> simp [pauli, Matrix.mul_apply]
  unfold onsite
  rw [← map_mul, e, map_smul]

lemma twirl_expand (x : Λ) (A : Op (Bits Λ)) :
    twirl x A = (4 : ℂ)⁻¹ • (A + ∑ j : Axis, onsite Λ (x,j) * A * onsite Λ (x,j)) := by
  have e : onsite Λ (x,0) * onsite Λ (x,2) = (-Complex.I) • onsite Λ (x,1) := by
    rw [neg_smul, ← onsite_y, onsite_anti]
    abel
  rw [twirl, ContinuousLinearMap.comp_apply, pinch_apply, pinch_apply, mul_smul_comm,
    smul_mul_assoc, Matrix.mul_add, Matrix.add_mul, ← mul_assoc, ← mul_assoc,
    onsite_y, mul_assoc (_ * A), e, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, Fin.sum_univ_three]
  module

lemma osc_twirl (x : Λ) (A : Op (Bits Λ)) : osc Λ x.val (twirl x A) = 0 := by
  rw [osc_apply, (twirl_central _ _).fixed, sub_self]

lemma osc_idem (x : Λ) (A : Op (Bits Λ)) :
    osc Λ x.val (osc Λ x.val A) = osc Λ x.val A := by
  exact (congrArg (osc Λ x.val) (osc_apply x A)).trans (by rw [map_sub, osc_twirl, sub_zero])

lemma flat_sum (x : Λ) (A : Op (Bits Λ)) :
    ∑ j : Axis, CKG.single (CKG.flat (Bits Λ)) (onsite Λ (x,j)) A =
      -(CKG.rate:ℂ) • osc Λ x.val A := by
  simp only [CKG.flat_action (onsite_hermitian _ _) (onsite_square _ _), osc_apply,
    twirl_expand, Fin.sum_univ_three, CKG.rate, Complex.ofReal_mul, Complex.ofReal_ofNat]
  module

end Gibbs
