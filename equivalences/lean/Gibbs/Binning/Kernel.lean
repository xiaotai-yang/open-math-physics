import Gibbs.Binning.Letter
import Gibbs.Direct.Reference

/-! # The physical row annihilates the canonical purification exactly -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}
variable (B : Bins r ε)


open scoped Kronecker
open Direct

lemma row_root [Nonempty μ] (D : Energy μ) (A : Op μ) :
    A * D.gibbs.eval sqrt = D.gibbs.eval sqrt * D.slide (1/2) A := by
  rw [canon_root,Energy.slide,←Energy.power_root,Matrix.mul_smul,Matrix.smul_mul,
    ←Matrix.mul_assoc,←Matrix.mul_assoc,Energy.power_mul,neg_add_cancel,Energy.power_zero,one_mul]

lemma on_root [Nonempty μ] (D : Energy μ) (A : Op μ) :
    residualMap D A * Alignment.vec (D.gibbs.eval sqrt) = 0 := by
  change difference A (D.slide (1/2) A) * Alignment.vec (D.gibbs.eval sqrt) = 0
  rw [difference,left_test,right_test,Matrix.sub_mul,vec_action,vec_action,transpose_one,
    transpose_transpose,mul_one,one_mul,row_root,sub_self]

lemma kills [Nonempty μ] (D : Energy μ) (A : Op μ) :
    residualMap D A * (purification D.gibbs).mat = 0 := by
  have v := vec_density D.gibbs
  rw [←show _ = (purification D.gibbs).mat from v,←Matrix.mul_assoc,on_root,Matrix.zero_mul]

lemma packet_kills [Nonempty μ] (D : Energy μ) (P : Op μ) (u : ℝ) :
    packet B D P u * (purification D.gibbs).mat = 0 := by
  rw [packet_eq,kills]

lemma gram_kills [Nonempty μ] (D : Energy μ) (P : Op μ) :
    gram B D P * (purification D.gibbs).mat = 0 := by
  rw [gram,Finset.sum_mul]
  exact sum_eq_zero fun u _ => by rw [Matrix.mul_assoc,packet_kills,mul_zero]

end Gibbs.Binning
