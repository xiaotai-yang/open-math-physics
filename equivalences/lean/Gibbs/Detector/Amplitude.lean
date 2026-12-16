import Gibbs.Interior.Theorem

/-! # The norm of an observable acting on a state -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Detector
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {f : Op ι →⋆ₐ[ℂ] Op μ}
  {a b c x y δ ε : ℝ} {A B H P Q U X Y : Op μ} {ρ σ τ : State μ}

def amp (ρ : State μ) (A : Op μ) := matHsNorm (A * ρ.eval sqrt)

lemma nn (ρ : State μ) (A : Op μ) : 0 ≤ amp ρ A := matHsNorm_nonneg _

lemma amp_sq (ρ : State μ) (A : Op μ) : amp ρ A ^ 2 = wt ρ (Aᴴ*A) := by
  rw [amp,matHsNorm_sq,matHsNormSq,matInner,conjTranspose_mul,ρ.sqrt_hermitian.eq,
    ←Matrix.mul_assoc,trace_mul_comm _ (ρ.eval _),←Matrix.mul_assoc,←Matrix.mul_assoc,
    ρ.sqrt_square,Matrix.mul_assoc]
  rfl

lemma amp_pass (ρ : State μ) (p : Projection P) : amp ρ P ^ 2 = wt ρ P := by
  rw [amp_sq,p.herm.eq,p.sq]

lemma amp_mul (ρ : State μ) (A B : Op μ) : amp ρ (A*B) ≤ ‖A‖ * amp ρ B := by
  rw [amp,Matrix.mul_assoc]
  exact matHsNorm_mul_le_opNorm_mul_hsNorm _ _

lemma amp_one (ρ : State μ) : amp ρ 1 = 1 := by
  have a := amp_sq ρ 1
  rw [conjTranspose_one,mul_one,wt,State.mean_one,Complex.one_re] at a
  nlinarith [nn ρ 1]

lemma bound (ρ : State μ) (A : Op μ) : amp ρ A ≤ ‖A‖ := by
  have h := amp_mul ρ A 1
  rwa [Matrix.mul_one,amp_one,mul_one] at h

lemma triangle (ρ : State μ) (A B : Op μ) : amp ρ A ≤ amp ρ B + ‖A-B‖ := by
  have h : amp ρ A ≤ amp ρ B + amp ρ (A-B) := by
    conv_lhs => rw [show A = B + (A-B) by abel,amp,Matrix.add_mul]
    exact Ordered.hs_add _ _
  exact h.trans (add_le_add le_rfl (bound _ _))

end Gibbs.Detector
