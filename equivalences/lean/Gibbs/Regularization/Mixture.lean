import Gibbs.Regularization.Center

/-! # A regularized state and its two-sided bounds -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Ordered Equilibrium
namespace Regularization

variable {μ α : Type} [Fintype μ] [DecidableEq μ] [Fintype α]
  {A B U Y : Op μ} {ρ τ : State μ} {δ ε C M s t l : ℝ}

structure Mix (Y : Op μ) (τ ρ : State μ) (ε : ℝ) : Prop where
  norm : trace (Yᴴ*Y) = 1
  pos : 0 < ε
  small : ε ≤ 1
  full : ρ.Faithful
  eq : ρ.mat = ((1-ε:ℝ):ℂ) • (Y*Yᴴ) + (ε:ℂ) • τ.mat

theorem mix (h : trace (Yᴴ*Y) = 1) (a : τ.mat.PosDef) (e : 0 < ε) (k : ε ≤ 1) :
    ∃ ρ : State μ, Mix Y τ ρ ε := by
  let B := ((1-ε:ℝ):ℂ) • (Y*Yᴴ) + (ε:ℂ) • τ.mat
  have p : B.PosDef := by
    unfold B
    rw [add_comm]
    exact (a.smul (Complex.zero_lt_real.mpr e)).add_posSemidef
      (psd_real_smul (sub_nonneg.mpr k) (posSemidef_self_mul_conjTranspose Y))
  have b : trace B = 1 := by
    unfold B
    rw [trace_add,trace_smul,trace_smul,trace_mul_comm,h,τ.trace_mat,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,←Complex.ofReal_add,sub_add_cancel,
      Complex.ofReal_one]
  exact ⟨State.ofMatrix B p.posSemidef b,h,e,k,p.eigenvalues_pos,State.ofMatrix_mat _ _ _⟩

lemma Mix.lower (m : Mix Y τ ρ ε) : (ρ.mat - (ε:ℂ) • τ.mat).PosSemidef := by
  rw [m.eq,add_sub_cancel_right]
  exact psd_real_smul (sub_nonneg.mpr m.small) (posSemidef_self_mul_conjTranspose _)

lemma Mix.upper (m : Mix Y τ ρ ε) (c : 1 ≤ C)
    (v : ((C:ℂ) • τ.mat-Y*Yᴴ).PosSemidef) : ((C:ℂ) • τ.mat-ρ.mat).PosSemidef := by
  have u := (psd_real_smul (sub_nonneg.mpr m.small) v).add
    (psd_real_smul (mul_nonneg m.pos.le (sub_nonneg.mpr c)) τ.psd)
  rw [m.eq]
  convert u using 1
  simp only [smul_sub,smul_smul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul]
  module

lemma Mix.bound (m : Mix Y τ ρ ε) (c : 1 ≤ C)
    (v : ((C:ℂ) • τ.mat-Y*Yᴴ).PosSemidef) (e : Commute τ.mat U) (u : U ∈ unitary _) :
    (((C/ε:ℝ):ℂ) • ρ.mat-U*ρ.mat*Uᴴ).PosSemidef := by
  have w := (m.upper c v).mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,←e.eq,
    Matrix.mul_assoc,show U*Uᴴ=1 from u.2,mul_one] at w
  have a := psd_real_smul (div_nonneg (zero_le_one.trans c) m.pos.le) m.lower
  rw [smul_sub,smul_smul,←Complex.ofReal_mul,div_mul_cancel₀ _ m.pos.ne'] at a
  simpa only [sub_add_sub_cancel] using a.add w

end Regularization
end Gibbs
