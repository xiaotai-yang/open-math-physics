import Gibbs.Deflection.Trace

/-! # The time-shifted square has a dimension-free Gaussian bound -/
noncomputable section
open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Deflection
open CkgGap CKG Rows
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] 
  {D K : Energy μ} {X Y P A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u : ℝ}

lemma gaussian (s : ℝ) :
    CKG.density s * exp |s|^2 ≤ Parent.gauss s := by
  rw [CKG.density,Parent.gauss,mul_assoc,mul_assoc,sq (exp _),←exp_add,←exp_add,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (by nlinarith [sq_nonneg (|s|-1),sq_abs s])

def G := ∫ s, Parent.gauss s
lemma G_nn : 0 ≤ G := integral_nonneg Parent.gauss_nonneg

def Slow (W : Modes μ) (C : ℝ) :=
  ∀ v : ℝ, matHsNorm (W.signal v) ≤ C * exp |v|

omit [DecidableEq μ] in
lemma Slow.shift {W : Modes μ} (h : Slow W C) (a : 0 ≤ C) (t s : ℝ) :
    matHsNorm ((W.shifted 0 t).signal s) ≤ (C * exp |t|) * exp |s| := by
  rw [Modes.signal_shifted,Ordered.hs_smul,phase_norm,one_mul,mul_assoc,←exp_add,add_comm |t|]
  exact (h _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_add_le s t)) a)

lemma Slow.inner {W : Modes μ} (h : Slow W C) (a : 0 ≤ C) (t : ℝ) :
    innerCost W.ν W.part t ≤ G * (C * exp |t|)^2 := by
  apply (accepted W t).le.trans
  apply (reject _).trans
  obtain ⟨q,k⟩ := hs (W.shifted 0 t)
  rw [k,G,←integral_mul_const]
  refine integral_mono q (Parent.gauss_int.mul_const _) ?_
  intro s
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (matHsNorm_nonneg _)
    (h.shift a t s) 2) (CKG.density_pos s).le).trans
  rw [mul_pow,mul_comm ((C*exp |t|)^2),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (gaussian _) (sq_nonneg _)

end Gibbs.Deflection
