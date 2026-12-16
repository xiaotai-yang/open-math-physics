import Gibbs.Regularization.Row

/-! # The compression residual is the sum of the two original residuals -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Ordered Equilibrium
namespace Regularization

variable {μ α : Type} [Fintype μ] [DecidableEq μ] [Fintype α]
  {A B U Y : Op μ} {ρ τ : State μ} {δ ε C M s t l : ℝ}
variable {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}

lemma Mix.residual (m : Mix Y τ ρ ε) (D : Energy μ) (A : Op μ) :
    defectL ρ.spectrumLog D (compress Y τ ρ ε) A =
      row D A (major ε Y) * (arm ρ (major ε Y))ᴴ +
      row D A (minor ε τ) * (arm ρ (minor ε τ))ᴴ := by
  change A * ρ.spectrumLog.power (1/2) -
    ρ.spectrumLog.power (1/2) * (compress Y τ ρ ε (D.slide (1/2) A)) = _
  rw [State.log_half m.full,compress_apply,Matrix.mul_add,←Matrix.mul_assoc (ρ.eval sqrt),
    ←Matrix.mul_assoc (ρ.eval sqrt),unpack m.full,
    ←Matrix.mul_assoc (ρ.eval sqrt),←Matrix.mul_assoc (ρ.eval sqrt),unpack m.full,←m.reverse]
  unfold row
  noncomm_ring

lemma scale_row (D : Energy μ) (A Y : Op μ) :
    matHsNorm (row D A ((sqrt s:ℂ) • Y)) = sqrt s * matHsNorm (row D A Y) := by
  rw [row,Matrix.mul_smul,Matrix.smul_mul,←smul_sub,hs_smul,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _)]
  rfl

lemma noise_bound (D : Energy μ) (A : Op μ) (τ : State μ) :
    matHsNorm (row D A (τ.eval sqrt)) ≤ ‖A‖ + ‖D.slide (1/2) A‖ := by
  apply (hs_sub _ _).trans
  refine add_le_add (hs_op (lhs_root _)) ?_
  exact (matHsNorm_mul_le_hsNorm_mul_opNorm _ _).trans_eq (by rw [lhs_root,one_mul];rfl)

lemma contract_hs (Y : Op μ) (v : ‖A‖ ≤ 1) : matHsNorm (Y*Aᴴ) ≤ matHsNorm Y := by
  apply (matHsNorm_mul_le_hsNorm_mul_opNorm _ _).trans
  apply mul_le_of_le_one_right (matHsNorm_nonneg _)
  exact (l2_opNorm_conjTranspose _).le.trans v

end Regularization
end Gibbs
