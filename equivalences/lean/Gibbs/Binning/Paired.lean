import Gibbs.Binning.Gaussian

/-! # The unshifted row and its reflected factor have a common modulus -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}


def row (D : Energy μ) (P : Op μ) (u : ℝ) := vector D.freq (channel D P) 0 u

def gap (u v : ℝ) := modulus u v + modulus (-1-u) (-1-v)

lemma gap_self (u : ℝ) : gap u u = 0 := by rw [gap,modulus_self,modulus_self,add_zero]

lemma gap_cont (u : ℝ) : Continuous (gap u) :=
  (modulus_cont u).add ((modulus_cont (-1-u)).comp (continuous_const.sub continuous_id))

lemma row_eq (D : Energy μ) (h : P.IsHermitian) (u : ℝ) :
    row D P u = difference (jump D P u) (jump D P (-1-u))ᴴ := by
  simp only [row,assembled,partner_eq D h,evolved,Energy.rotate,flow_zero,
    ContinuousLinearMap.one_apply]

lemma row_close (D : Energy μ) (h : P.IsHermitian) (p : ‖P‖ ≤ 1) (u v : ℝ) :
    ‖row D P u - row D P v‖ ≤ gap u v := by
  rw [row_eq _ h,row_eq _ h,difference_sub]
  apply (difference_norm _ _).trans
  rw [←conjTranspose_sub,l2_opNorm_conjTranspose]
  exact add_le_add (jump_close D p u v) (jump_close D p _ _)

end Gibbs.Binning
