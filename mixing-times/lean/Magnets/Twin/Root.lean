import Magnets.Twin.Tensor
import Gibbs.Conditioning.Logarithm
import Gibbs.Spectral.Form

/-! # The second factor starts in the normalized square root of its Gibbs state -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Twin
open Magnets.Wave Gibbs.Double
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable [DecidableEq ι] {K : Energy ι} {P Q : Op ι}

omit [DecidableEq μ] in
lemma hs_pos (e : A ≠ 0) : 0 < matHsNorm A := by
  rw [←flat_norm,norm_pos_iff]
  intro h
  apply e
  ext i j : 1
  exact congrArg (fun z => z (i,j)) h

def normal (A : Op μ) := ((matHsNorm A:ℂ)⁻¹) • A

omit [DecidableEq μ] in
lemma normal_unit (e : 0 < matHsNorm A) : matHsNorm (normal A) = 1 := by
  rw [normal,hs_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg e.le,inv_mul_cancel₀ e.ne']

def psi (D : Energy μ) := normal D.root

variable [Nonempty μ] [Nonempty ι]

lemma psi_unit (D : Energy μ) : matHsNorm (psi D) = 1 := by
  apply normal_unit
  have h : 0 < matHsNorm D.root ^ 2 := D.root_sqHS.symm ▸ D.Z_pos
  nlinarith [matHsNorm_nonneg D.root]

omit [Nonempty μ] in
lemma psi_slide (D : Energy μ) (A : Op μ) :
    psi D * D.slide (1/2) A = A * psi D := by
  rw [psi,normal,Matrix.smul_mul,Matrix.mul_smul,←D.power_root,Energy.slide,
    ←mul_assoc,←mul_assoc,Energy.power_mul,neg_add_cancel,Energy.power_zero,one_mul]

lemma zeros (D : Energy μ) (e : D.gibbs.mean A = 0) :
    Rows.pairing (psi D) (normal (D.quarter A)) = 0 := by
  have q : D.quarter 1 = D.root := by
    rw [Energy.quarter,mul_one,D.power_mul,←D.power_root]
    norm_num
  rw [Rows.pairing,psi,normal,normal,conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,trace_smul,trace_smul,← q,D.quarter_inner,D.kms_one,e]
  simp

omit [DecidableEq μ] [DecidableEq ι] [Fintype μ] [Fintype ι] [Nonempty μ] [Nonempty ι] in
lemma sub_tensor (A B : Op μ) (P : Op ι) :
    (A-B) ⊗ₖ P = A ⊗ₖ P - B ⊗ₖ P := by
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  exact sub_mul (A i j) (B i j) (P k l)

lemma pair_row (D : Energy μ) (K : Energy ι) (Y A : Op μ) (P : Op ι) :
    Regularization.row (D.pair K) (A ⊗ₖ P) (Y ⊗ₖ psi K) =
      Regularization.row D A Y ⊗ₖ (P*psi K) := by
  rw [Regularization.row,Regularization.row,pair_slide,←mul_kronecker_mul,
    ←mul_kronecker_mul,psi_slide,sub_tensor]

lemma pair_defect (D : Energy μ) (K : Energy ι) (Y A : Op μ) (p : ‖P‖ ≤ 1) (s : ℝ) :
    defect (D.pair K) s (Y ⊗ₖ psi K) (A ⊗ₖ P) ≤ defect D s Y A := by
  apply rms_mono (orbit_good _ _ _ _) (orbit_good _ _ _ _) (fun _ => matHsNorm_nonneg _)
  intro t
  let u := 4*s*t
  change matHsNorm (Regularization.row (D.pair K) ((D.pair K).rotate u (A ⊗ₖ P))
    (Y ⊗ₖ psi K)) ≤ matHsNorm (Regularization.row D (D.rotate u A) Y)
  rw [pair_rotate,pair_row,hs_tensor]
  exact mul_le_of_le_one_right (matHsNorm_nonneg _)
    ((hs_op (psi_unit K)).trans ((K.rotate_norm _ _).trans p))

end Magnets.Twin
