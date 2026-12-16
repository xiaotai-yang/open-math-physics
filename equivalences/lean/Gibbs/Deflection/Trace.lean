import Gibbs.Parent.Time
import Gibbs.Fourier.Bilinear

/-! # Trace form of the Gaussian identity for an arbitrary matrix-valued signal -/
noncomputable section
open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Deflection
open CkgGap CKG Rows
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] 
  {D K : Energy μ} {X Y P A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u : ℝ}

variable (W : Modes μ)

lemma accepted (t : ℝ) :
    innerCost W.ν W.part t =
      (trace (Modes.pair coeff (W.shifted 0 t) (W.shifted 0 t) 1)).re := by
  rw [Modes.shifted_form]
  apply mul_left_cancel₀ (Rows.density_pos t).ne'
  rw [inner_eval]
  simp only [Modes.form,add_zero,trace_sum,trace_smul,smul_eq_mul,Complex.re_sum,mul_one,
    Rows.term,pairing,Finset.mul_sum,mul_assoc,Rows.real_part]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma reject :
    (trace (Modes.pair coeff W W 1)).re ≤ (trace (Modes.pair overlap W W 1)).re := by
  have h := (W.pair_psd (rejected_gram.psd W.ν)).trace_nonneg
  unfold rejected at h
  rw [Modes.pair_sub,trace_sub] at h
  exact sub_nonneg.mp (by simpa only [Complex.sub_re] using (Complex.nonneg_iff.mp h).1)

def line (s : ℝ) := (CKG.density s : ℂ) • ((W.signal s)ᴴ * W.signal s)

lemma line_int : Integrable (line W) := by
  unfold line
  simp_rw [Modes.signal_square]
  exact integrable_finset_sum _ fun _ _ => integrable_finset_sum _ fun _ _ =>
    (phase_integrable _).smul_const _

def square (s : ℝ) := CKG.density s * matHsNorm (W.signal s)^2

lemma hs :
    Integrable (square W) ∧ (trace (Modes.pair overlap W W 1)).re = ∫ s, square W s := by
  let f := (traceLinearMap μ ℂ ℂ).toContinuousLinearMap
  have q := f.integrable_comp (line_int W)
  have e : (fun s => (f (line W s)).re) = square W := by
    funext s
    change (trace (line W s)).re = _
    rw [line,trace_smul,smul_eq_mul,real_part,square,matHsNorm_sq]
    rfl
  rw [←e]
  refine ⟨q.re,?_⟩
  change (f (Modes.pair overlap W W 1)).re = _
  rw [Modes.parseval]
  refine Eq.trans ?_ (integral_re q).symm
  exact congrArg Complex.re (f.integral_comp_comm (line_int W)).symm

end Gibbs.Deflection
