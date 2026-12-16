import Gibbs.Quantum.Embedding
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Operator Cauchy--Schwarz by stacking a finite list

The inequality retains the norm of the sum of squares. Taking the norms
of the individual Kraus operators before summing would lose uniformity.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
namespace Gibbs

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

def column (F : α → Op ι) : Matrix (ι × α) ι ℂ :=
  Matrix.of fun p j => F p.2 p.1 j

omit [DecidableEq ι] in
lemma column_product (F G : α → Op ι) : (column F)ᴴ * column G = ∑ k, (F k)ᴴ * G k := by
  ext i j : 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Matrix.sum_apply]
  exact sum_congr rfl fun k _ => by
    simp only [Matrix.mul_apply, column, of_apply, conjTranspose_apply]

lemma column_norm (F : α → Op ι) :
    ‖column F‖ ^ 2 = ‖∑ k, (F k)ᴴ * F k‖ := by
  rw [← column_product, l2_opNorm_conjTranspose_mul_self, sq]

lemma column_action [DecidableEq α] (A : Op ι) (F : α → Op ι) :
    leftOp ι α A * column F = column (fun k => A * F k) := by
  ext p j : 1
  change ((A ⊗ₖ (1 : Op α)) * column F) p j = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [column, Matrix.mul_apply, one_apply]

theorem column_cauchy (F G : α → Op ι) (A : Op ι) :
    ‖∑ k, (F k)ᴴ * A * G k‖ ≤ ‖column F‖ * ‖A‖ * ‖column G‖ := by
  classical
  have e : ∑ k, (F k)ᴴ * A * G k = (column F)ᴴ * (leftOp ι α A * column G) := by
    rw [column_action, column_product]
    exact sum_congr rfl fun k _ => Matrix.mul_assoc _ _ _
  rw [e, mul_assoc ‖column F‖]
  apply (l2_opNorm_mul _ _).trans
  rw [l2_opNorm_conjTranspose]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (embed_norm _ _) (norm_nonneg _))

local instance : CStarAlgebra (Op ι) where

lemma psd_norm_mono {A B : Op ι} (h : A.PosSemidef) (p : (B-A).PosSemidef) : ‖A‖ ≤ ‖B‖ :=
  CStarAlgebra.norm_le_norm_of_nonneg_of_le h.nonneg (sub_nonneg.mp p.nonneg)

end Gibbs
