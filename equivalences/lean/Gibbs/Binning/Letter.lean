import Gibbs.Binning.Integral

/-! # Every right factor is one row for a real-frequency filtered letter -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}
variable (B : Bins r ε)


def residualMap (D : Energy μ) : Op μ →ₗ[ℂ] Op (μ × μ) where
  toFun A := difference A (D.slide (1/2) A)
  map_add' A C := by
    rw [difference,difference,difference]
    simp only [Energy.slide,Matrix.mul_add,Matrix.add_mul,transpose_add,map_add]
    abel
  map_smul' c A := by
    simp only [difference,Energy.slide,Matrix.mul_smul,Matrix.smul_mul,transpose_smul,
      map_smul,smul_sub,RingHom.id_apply]

lemma row_map (D : Energy μ) (P : Op μ) (u : ℝ) :
    row D P u = residualMap D (jump D P u) := by
  rw [row,assembled,evolved,partner]
  simp only [Energy.rotate,flow_zero,ContinuousLinearMap.one_apply]
  rfl

lemma jump_int (D : Energy μ) (P : Op μ) : Integrable (jump D P) := by
  rw [funext (jump_sum D P)]
  exact integrable_finset_sum _ fun i _ => (amplitude_int (D.freq i)).ofReal.smul_const _

def letter (D : Energy μ) (P : Op μ) (u : ℝ) := ∫ v in B.cell u, jump D P v

lemma packet_eq (D : Energy μ) (P : Op μ) (u : ℝ) :
    packet B D P u = residualMap D (letter B D P u) := by
  unfold packet letter
  simp_rw [row_map]
  exact (residualMap D).toContinuousLinearMap.integral_comp_comm
    (jump_int D P).integrableOn

lemma acts (D : Energy μ) (A Y : Op μ) :
    Recovery.act (idOp μ) (idOp μ) (residualMap D A) Y = Regularization.row D A Y := by
  change Recovery.act _ _ (difference A _) Y = _
  rw [difference,left_test,right_test,Recovery.act_sub,Recovery.act_tensor,
    Recovery.act_tensor,transpose_one,transpose_transpose]
  simp only [show ∀ C : Op μ, idOp μ C = C from fun _ => rfl,one_mul,mul_one]
  rfl

end Gibbs.Binning
