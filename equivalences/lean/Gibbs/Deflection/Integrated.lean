import Gibbs.Deflection.Gaussian

/-! # The hyperbolic secant absorbs a squared exponential -/
noncomputable section
open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Deflection
open CkgGap CKG Rows
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] 
  {D K : Energy μ} {X Y P A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u : ℝ}

lemma density_sq (t : ℝ) : Rows.density t * exp |t|^2 ≤ Parent.envelopeT t := by
  have q : exp (2*π*|t|) ≤ exp (2*π*t)+exp (-(2*π*t)) := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (exp_nonneg _)
    rw [abs_of_nonpos h,mul_neg]
    exact le_add_of_nonneg_left (exp_nonneg _)
  rw [Rows.density,div_mul_eq_mul_div,Parent.envelopeT,Rows.tail,div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q (by positivity))
  rw [mul_assoc,←exp_add,sq (exp _),←exp_add]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  exact exp_le_exp.mpr (by nlinarith [Real.two_le_pi,abs_nonneg t])

def factor := (∫ t, Parent.envelopeT t) * G

lemma factor_nn : 0 ≤ factor := mul_nonneg (integral_nonneg Parent.envelopeT_nonneg) G_nn

theorem Slow.total {W : Modes μ} (h : Slow W C) (a : 0 ≤ C) :
    cost W.ν W.part ≤ factor * C^2 := by
  rw [cost,factor,mul_assoc,←integral_mul_const]
  refine integral_mono (cost_finite _ _) (Parent.envelopeT_int.mul_const _) ?_
  intro t
  apply (mul_le_mul_of_nonneg_left (h.inner a t) (Rows.density_pos t).le).trans
  rw [mul_pow,←mul_assoc G,mul_comm (G*C^2),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (density_sq t) (mul_nonneg G_nn (sq_nonneg _))

end Gibbs.Deflection
