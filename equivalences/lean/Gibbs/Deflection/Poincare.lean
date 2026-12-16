import Gibbs.Deflection.Filter
import Gibbs.Spectral.Center

/-! # A gap controls the distance of any amplitude to the reference line -/
noncomputable section
open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Deflection
open CkgGap CKG Rows
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] 
  {D K : Energy μ} {X Y P A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u : ℝ}

lemma invert (D : Energy μ) (Y : Op μ) : ∃ X, D.quarter X = Y := by
  refine ⟨D.power (1/4)*Y*D.power (1/4),?_⟩
  rw [Energy.quarter,←Matrix.mul_assoc,←Matrix.mul_assoc,Energy.power_mul,neg_add_cancel,
    Energy.power_zero,one_mul,Matrix.mul_assoc,Energy.power_mul,add_neg_cancel,
    Energy.power_zero,mul_one]

lemma shift [Nonempty μ] (D : Energy μ) (X : Op μ) :
    ∃ z : ℂ, D.quarter (D.center X) = D.quarter X - z • D.gibbs.eval sqrt := by
  have p := D.Z_pos
  refine ⟨D.gibbs.mean X * (↑(√D.Z):ℂ),?_⟩
  rw [Energy.center,Energy.quarter,Energy.quarter,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,mul_one,Energy.power_mul,show -(1/4:ℝ) + -(1/4) = -(1/2) by norm_num,
    Energy.power_root,Direct.canon_root,smul_smul,Complex.ofReal_inv,mul_assoc (D.gibbs.mean X),
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr p).ne'),mul_one]

lemma centered (g : GapAt H.sampler H.target γ) (A : Op H.Space) :
    γ * matHsNorm (H.energy.quarter (H.energy.center A))^2 ≤
      Rows.patch H.energy H.sites (H.energy.quarter A) := by
  let D := H.energy
  have o : H.sampler (D.center A) = H.sampler A := by
    rw [Energy.center,map_sub,map_smul,H.unital,smul_zero,sub_zero]
  have n : D.gibbs.mean (-H.sampler A) = 0 := by
    rw [←State.meanMap_apply,map_neg,State.meanMap_apply,show D.gibbs.mean (H.sampler A) = 0 from H.stationary _,neg_zero]
  have p := GapAt.poincare (S:=H) g _ (D.center_mean A)
  rw [o,D.center_form n,Energy.form,Energy.form,Complex.div_ofReal_re,Complex.div_ofReal_re,
    ←mul_div_assoc,div_le_div_iff_of_pos_right D.Z_pos,←D.quarter_inner] at p
  rw [Rows.patch_full,Rows.total_energy _ _ (onsite_hermitian _),matHsNorm_sq,matHsNormSq,matInner]
  apply p.trans_eq
  rw [kms,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_neg,trace_neg,Complex.neg_re]
  rfl

theorem poincare (g : GapAt H.sampler H.target γ) (Y : Op H.Space) :
    ∃ z : ℂ, γ * matHsNorm (Y - z • H.target.eval sqrt)^2 ≤
      Rows.patch H.energy H.sites Y := by
  obtain ⟨X,rfl⟩ := invert H.energy Y
  obtain ⟨z,h⟩ := shift H.energy X
  exact ⟨z,by rw [Sample.target,←h];exact centered g X⟩

end Gibbs.Deflection
