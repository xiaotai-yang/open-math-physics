import Gibbs.Ordered.Moments

/-! # Local domination controls the modular curvature -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}
open Matrix CkgGap
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B : Op μ}
  {D X : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
open scoped ComplexOrder MatrixOrder
variable [Nonempty μ] {ρ τ : State μ} {U Y : Op μ} {l : ℝ}

lemma norm_sq {B : Op μ} (hc : 0 ≤ C) (h : ((C:ℂ) • (1:Op μ)-B*Bᴴ).PosSemidef) :
    ‖B‖^2 ≤ C := by
  have p := psd_norm_mono (posSemidef_self_mul_conjTranspose _) h
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc,norm_one,mul_one] at p
  have k := Matrix.l2_opNorm_conjTranspose_mul_self Bᴴ
  rw [conjTranspose_conjTranspose,l2_opNorm_conjTranspose] at k
  rwa [sq,←k]

omit [Nonempty μ] in
lemma inv_root (p : ρ.Faithful) :
    ρ.spectrumLog.power (-(1/2)) * ρ.eval sqrt = 1 := by
  rw [←State.log_half p, Energy.power_mul, neg_add_cancel, Energy.power_zero]

omit [Nonempty μ] in
lemma root_inv (p : ρ.Faithful) :
    ρ.eval sqrt * ρ.spectrumLog.power (-(1/2)) = 1 := by
  rw [←State.log_half p,Energy.power_mul,add_neg_cancel,Energy.power_zero]

omit [Nonempty μ] in
lemma whiten (p : ρ.Faithful) :
    ρ.spectrumLog.power (-(1/2)) * ρ.mat * (ρ.spectrumLog.power (-(1/2)))ᴴ = 1 := by
  rw [←ρ.sqrt_square,Energy.power_star,←Matrix.mul_assoc,inv_root p,one_mul,root_inv p]

lemma dominate (p : ρ.Faithful) (hc : 0 ≤ C)
    (h : ((C:ℂ) • ρ.mat-U*ρ.mat*Uᴴ).PosSemidef) :
    ‖ρ.spectrumLog.power (-(1/2))*U*ρ.eval sqrt‖^2 ≤ C := by
  apply norm_sq hc
  have m := h.mul_mul_conjTranspose_same (ρ.spectrumLog.power (-(1/2)))
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,whiten p] at m
  rw [conjTranspose_mul,conjTranspose_mul,ρ.sqrt_hermitian.eq]
  simp only [Matrix.mul_assoc] at m ⊢
  rw [←Matrix.mul_assoc (ρ.eval sqrt),ρ.sqrt_square]
  exact m

theorem modular_curvature (p : ρ.Faithful) (u : U ∈ unitary _) (hc : 0 ≤ C)
    (h : ((C:ℂ) • ρ.mat-U*ρ.mat*Uᴴ).PosSemidef) (q : 1+C ≤ exp l) :
    matHsNorm (brack ρ.spectrumLog.mat (brack ρ.spectrumLog.mat (U*ρ.eval sqrt)))
      ≤ 4*l^2+20 := by
  apply curvature
  · rw [matHsNorm_mul_unitary_left u,lhs_root]
  apply le_trans _ q
  apply add_le_add
  · rw [Energy.slide,State.log_half p,Matrix.mul_assoc,Matrix.mul_assoc,root_inv p,
      mul_one,matHsNorm_mul_unitary_right u,lhs_root,one_pow]
  · rw [Energy.slide,neg_neg,State.log_half p,←Matrix.mul_assoc]
    exact (pow_le_pow_left₀ (matHsNorm_nonneg _) (hs_op (lhs_root ρ)) 2).trans
      (dominate p hc h)

end Ordered
end Gibbs
