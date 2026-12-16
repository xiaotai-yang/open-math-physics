import Gibbs.Geometry.Pauli
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Averaging over a reflection
-/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pinch (U : Op ι) : Op ι →L[ℂ] Op ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => (2 : ℂ)⁻¹ • (A + U * A * U)
    map_add' := by
      intro A B
      rw [mul_add, add_mul, add_add_add_comm, smul_add]
    map_smul' := by
      intro c A
      simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, ← smul_add]
      exact smul_comm _ _ _ }

lemma pinch_apply (U A : Op ι) :
    pinch U A = (2 : ℂ)⁻¹ • (A + U * A * U) := rfl

lemma pinch_norm {U : Op ι} (h : ‖U‖ = 1) (A : Op ι) :
    ‖pinch U A‖ ≤ ‖A‖ := by
  have b := norm_mul_le U A
  have c := norm_mul_le (U*A) U
  rw [h, one_mul] at b
  rw [h, mul_one] at c
  rw [pinch_apply, norm_smul, norm_inv, Complex.norm_ofNat]
  linarith [norm_add_le A (U * A * U)]

lemma pinch_self {U A : Op ι} (h : U * U = 1) (k : Commute A U) : pinch U A = A := by
  rw [pinch_apply, k.symm.eq, mul_assoc, h, mul_one, ← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

lemma commute_pinch {U V A : Op ι} (h : Commute A V) (k : Commute U V) :
    Commute (pinch U A) V := by
  rw [pinch_apply]
  exact (h.add_left ((k.mul_left h).mul_left k)).smul_left _

lemma commute_pinched {U : Op ι} (h : U * U = 1) (A : Op ι) : Commute (pinch U A) U := by
  rw [pinch_apply]
  apply Commute.smul_left
  show (A + U * A * U) * U = U * (A + U * A * U)
  rw [add_mul, mul_add, mul_assoc (U * A), h, mul_one, ← mul_assoc U (U * A),
    ← mul_assoc U U, h, one_mul, add_comm]

lemma commute_pinch_anti {U V A : Op ι} (h : Commute A V) (k : U * V = -(V * U)) :
    Commute (pinch U A) V := by
  rw [pinch_apply]
  apply Commute.smul_left
  apply h.add_left
  show U * A * U * V = V * (U * A * U)
  rw [mul_assoc, k, mul_neg, ← mul_assoc, h.right_comm, ← mul_assoc,
    k, neg_mul, neg_mul]
  simp only [mul_assoc]
  exact _root_.neg_neg _

end Gibbs
