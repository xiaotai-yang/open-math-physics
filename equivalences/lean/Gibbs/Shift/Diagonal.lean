import Gibbs.Shift.Solve

/-! # A scalar inequality in each eigenspace of a positive matrix -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shift
open Alignment Double Loewner CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

lemma diag_re (p : S.PosSemidef) (L : Energy μ) (i : μ) : 0 ≤ (L.toBasis S i i).re := by
  have h : (L.toBasis S).PosSemidef := p.conjTranspose_mul_mul_same _
  exact (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1

lemma diag_mono (h : X ≤ U) (L : Energy μ) (i : μ) :
    (L.toBasis X i i).re ≤ (L.toBasis U i i).re := by
  have e := diag_re (Matrix.le_iff.mp h) L i
  rw [Energy.toBasis_sub,Matrix.sub_apply,Complex.sub_re] at e
  exact sub_nonneg.mp e

lemma diag_bound (p : S.PosSemidef) (q : L.mat.PosSemidef) (v : 0 ≤ b)
    (e : (a:ℂ) • L.mat + (b:ℂ) • (S*L.mat+L.mat*S) ≤ X) (i : μ) :
    a * ‖(L.E i:ℂ)‖ ≤ ‖X‖ := by
  have z := diag_re q L i
  rw [Energy.toBasis_mat,diagonal_apply_eq,Complex.ofReal_re] at z
  have h := diag_mono e L i
  rw [Energy.toBasis_add,Energy.toBasis_smul,Energy.toBasis_smul,Energy.toBasis_add,
    Energy.toBasis_mul,Energy.toBasis_mul,Energy.toBasis_mat,Matrix.add_apply,
    Matrix.smul_apply,Matrix.smul_apply,Matrix.add_apply,mul_diagonal,diagonal_mul,
    diagonal_apply_eq,smul_eq_mul,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,
    Complex.ofReal_re,Complex.re_ofReal_mul] at h
  have k : 0 ≤ ((L.toBasis S i i * (L.E i:ℂ)) + (L.E i:ℂ) * L.toBasis S i i).re := by
    rw [Complex.add_re,Complex.re_mul_ofReal,Complex.re_ofReal_mul]
    exact add_nonneg (mul_nonneg (diag_re p L i) z) (mul_nonneg z (diag_re p L i))
  rw [Complex.norm_of_nonneg z]
  exact (le_add_of_nonneg_right (mul_nonneg v k)).trans
    (h.trans ((Complex.re_le_norm _).trans ((entry_le_norm _ _ _).trans_eq (L.toBasis_norm X))))

end Gibbs.Shift
