import Magnets.Wave.Series
import Gibbs.Quantum.ProductEnergy
import Gibbs.Double.Tensor

/-! # Elementary identities on two copies -/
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

lemma tensor_norm (A : Op μ) (P : Op ι) : ‖A ⊗ₖ P‖ ≤ ‖A‖ * ‖P‖ := by
  have h : A ⊗ₖ P = leftOp μ ι A * rightOp μ ι P := by
    rw [left_test,right_test,←mul_kronecker_mul,mul_one,one_mul]
  rw [h]
  exact (norm_mul_le _ _).trans (mul_le_mul (embed_norm _ _) (embed_norm _ _)
    (norm_nonneg _) (norm_nonneg _))

omit [DecidableEq μ] [DecidableEq ι] in
lemma hs_pair (A B : Op μ) (P Q : Op ι) :
    Rows.pairing (A ⊗ₖ P) (B ⊗ₖ Q) = Rows.pairing A B * Rows.pairing P Q := by
  rw [Rows.pairing,conjTranspose_kronecker,←mul_kronecker_mul,trace_kronecker]
  rfl

omit [DecidableEq μ] in
lemma hs_value (A : Op μ) : Rows.pairing A A = ((matHsNorm A ^ 2:ℝ):ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re,matHsNorm_sq];rfl
  exact (Rows.trace_real A).trans (Complex.ofReal_im _).symm

omit [DecidableEq μ] [DecidableEq ι] in
lemma hs_tensor (A : Op μ) (P : Op ι) :
    matHsNorm (A ⊗ₖ P) = matHsNorm A * matHsNorm P := by
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (mul_nonneg (matHsNorm_nonneg _) (matHsNorm_nonneg _))).mp
  apply Complex.ofReal_injective
  rw [←hs_value,hs_pair,hs_value,hs_value,mul_pow,Complex.ofReal_mul]

variable [Nonempty μ] [Nonempty ι]

lemma pair_basis (D : Energy μ) (K : Energy ι) (A : Op μ) (P : Op ι) :
    (D.pair K).fromBasis (A ⊗ₖ P) = D.fromBasis A ⊗ₖ K.fromBasis P := by
  simp only [Energy.pair,Energy.fromBasis,conjTranspose_kronecker,←mul_kronecker_mul]

lemma pair_power (D : Energy μ) (K : Energy ι) (s : ℝ) :
    (D.pair K).power s = D.power s ⊗ₖ K.power s := by
  rw [Energy.power,Energy.power,Energy.power,←pair_basis,diagonal_kronecker_diagonal]
  simp [Energy.pair,mul_add,Real.exp_add]

lemma pair_rotor (D : Energy μ) (K : Energy ι) (s : ℝ) :
    (D.pair K).rotor s = D.rotor s ⊗ₖ K.rotor s := by
  rw [Energy.rotor,Energy.rotor,Energy.rotor,←pair_basis,diagonal_kronecker_diagonal]
  simp [Energy.pair,phase,add_mul,Complex.exp_add]

lemma pair_slide (D : Energy μ) (K : Energy ι) (s : ℝ) (A : Op μ) (P : Op ι) :
    (D.pair K).slide s (A ⊗ₖ P) = D.slide s A ⊗ₖ K.slide s P := by
  simp only [Energy.slide,pair_power,←mul_kronecker_mul]

lemma pair_rotate (D : Energy μ) (K : Energy ι) (s : ℝ) (A : Op μ) (P : Op ι) :
    (D.pair K).rotate s (A ⊗ₖ P) = D.rotate s A ⊗ₖ K.rotate s P := by
  simp only [Energy.rotor_action,pair_rotor,conjTranspose_kronecker,←mul_kronecker_mul]

end Magnets.Twin
