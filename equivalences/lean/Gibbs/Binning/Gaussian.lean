import Gibbs.Binning.Modulus

/-! # Changing the real frequency in operator norm -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}


def applied (D : Energy μ) (P : Op μ) (u t : ℝ) := wave u t • D.rotate (sqrt 2*t) P

lemma applied_int (D : Energy μ) (P : Op μ) (u : ℝ) :
    Integrable (applied D P u) := by
  unfold applied
  simp only [wave,←smul_smul (accept u:ℂ)]
  exact (band_int D P u).smul (accept u:ℂ)

lemma formula (D : Energy μ) (P : Op μ) (u : ℝ) :
    jump D P u = (Rows.base:ℂ) • ∫ t, applied D P u t := by
  simp only [jump,band_formula,applied,wave,←smul_smul (accept u:ℂ)]
  rw [integral_smul,smul_comm]
  rfl

lemma jump_close (D : Energy μ) (h : ‖P‖ ≤ 1) (u v : ℝ) :
    ‖jump D P u - jump D P v‖ ≤ modulus u v := by
  rw [formula,formula,←smul_sub,←integral_sub (applied_int _ _ _) (applied_int _ _ _),
    norm_smul,Complex.norm_real,Real.norm_of_nonneg base_pos.le]
  apply mul_le_mul_of_nonneg_left _ base_pos.le
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono ((applied_int _ _ _).sub (applied_int _ _ _)).norm
    ((wave_int u).sub (wave_int v)).norm fun t => ?_
  simp only [applied,←sub_smul,norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((D.rotate_norm _ _).trans h)

end Gibbs.Binning
