import Gibbs.Deflection.Variation

/-! # A static perturbation estimate with no condition number -/
noncomputable section
open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Deflection
open CkgGap CKG Rows
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] 
  {D K : Energy μ} {X Y P A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u : ℝ}

def Gradient (D : Energy μ) (P B Y : Op μ) (C : ℝ) :=
  ∀ t : ℝ, matHsNorm (brack B (D.rotate t P)*Y) ≤ C*exp |t|

lemma Gradient.nonneg (h : Gradient D P B Y C) : 0 ≤ C := by
  simpa using (matHsNorm_nonneg _).trans (h 0)

lemma change (u : K.mat = D.mat - (c:ℂ) • B) (b : ℝ) (X : Op μ) :
    ham b D.mat X - ham b K.mat X = ((b:ℂ)*Complex.I) • ((c:ℂ) • brack B X) := by
  rw [ham_apply,ham_apply,←smul_sub,u,brack_apply,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul]
  module

variable [Nonempty μ]

lemma orbit (u : K.mat = D.mat - (c:ℂ) • B) (q : 0 ≤ c)
    (g : Gradient D P B (K.gibbs.eval sqrt) C) (t : ℝ) :
    matHsNorm ((D.rotate t P - K.rotate t P)*K.gibbs.eval sqrt) ≤ c*C*exp |t| := by
  obtain ⟨b,h,z⟩ := sign_choice t
  have a := g.nonneg
  have w := motion (ham b D.mat) (ham b K.mat) P (K.gibbs.eval sqrt)
    (mul_nonneg q a) (abs_nonneg t) (by
      intro s v
      rw [Energy.flow_eq_rotate,Energy.flow_eq_rotate,invariant,change u,Matrix.smul_mul,
        Matrix.smul_mul,Ordered.hs_smul,Ordered.hs_smul,norm_mul,Complex.norm_real,
        Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg q,Complex.norm_I,mul_one]
      apply (mul_le_of_le_one_left (mul_nonneg q (matHsNorm_nonneg _)) h).trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ q
      apply (g _).trans
      rw [abs_mul,abs_of_nonneg v]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_of_le_one_right v h)) a)
  rwa [Energy.flow_eq_rotate,Energy.flow_eq_rotate,z] at w

theorem gibbs (p : P.IsHermitian) (u : K.mat = D.mat - (c:ℂ) • B) (q : 0 ≤ c)
    (g : Gradient D P B (K.gibbs.eval sqrt) C) :
    energy D P (K.gibbs.eval sqrt) ≤ 4 * factor * c^2 * C^2 := by
  rw [mul_assoc (4*factor),←mul_pow]
  exact perturbed p (mul_nonneg q g.nonneg) (orbit u q g)

end Gibbs.Deflection
