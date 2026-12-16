import Gibbs.Detector.Amplitude

/-! # Selecting a state with an arbitrary local test -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Detector
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {f : Op ι →⋆ₐ[ℂ] Op μ}
  {a b c x y δ ε : ℝ} {A B H P Q U X Y : Op μ} {ρ σ τ : State μ}

lemma pairing (ρ : State μ) (A B : Op μ) :
    ρ.mean (Aᴴ*B) = trace ((A * ρ.eval sqrt)ᴴ * (B * ρ.eval sqrt)) := by
  rw [State.mean,conjTranspose_mul,ρ.sqrt_hermitian.eq,←Matrix.mul_assoc _ B,
    trace_mul_comm _ (ρ.eval _)]
  simp only [← Matrix.mul_assoc,ρ.sqrt_square]

lemma cauchy (ρ : State μ) (A B : Op μ) : ‖ρ.mean (Aᴴ*B)‖ ≤ amp ρ A * amp ρ B := by
  rw [pairing]
  apply (norm_trace_mul_le_hsNorm _ _).trans
  rw [matHsNorm_conjTranspose]
  exact le_rfl

lemma value (ρ : State μ) (A : Op μ) : ‖ρ.mean A‖ ≤ amp ρ A := by
  simpa only [conjTranspose_one,one_mul,amp_one] using cauchy ρ 1 A

def Select (ρ : State μ) (A : Op μ) (τ : State μ) : Prop :=
  ∀ H, wt ρ (Aᴴ * (H * A)) = amp ρ A ^ 2 * wt τ H

lemma select (p : 0 < amp ρ A) : ∃ τ, Select ρ A τ := by
  let b := amp ρ A ^ 2
  have y : 0 < b := pow_pos p 2
  let U := A * ρ.mat * Aᴴ
  have e : U.PosSemidef := ρ.psd.mul_mul_conjTranspose_same A
  have h : U.trace = (b:ℂ) := by
    rw [show U.trace = ρ.mean (Aᴴ*A) by
      rw [State.mean,←Matrix.mul_assoc,trace_mul_comm _ A]
      unfold U
      rw [Matrix.mul_assoc]]
    rw [pairing,inner_exact]
    rfl
  have t : trace (((b⁻¹:ℝ):ℂ) • U) = 1 := by
    rw [trace_smul,h,smul_eq_mul,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast y.ne')]
  refine ⟨State.ofMatrix _ (psd_real_smul (inv_pos.mpr y).le e) t,?_⟩
  intro H
  change _ = b * _
  rw [wt,wt,State.mean,State.mean,State.ofMatrix_mat,Matrix.smul_mul,trace_smul,
    smul_eq_mul,Rows.real_part,←mul_assoc b,mul_inv_cancel₀ y.ne',one_mul]
  unfold U
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm _ A]
  simp only [Matrix.mul_assoc]

end Gibbs.Detector
