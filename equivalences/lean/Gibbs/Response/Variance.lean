import Gibbs.Response.Square

/-! # Subtracting one center leaves two variances and a squared discrepancy -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Response
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ W t : ℝ} {D K : Energy μ}

def shift (A : Op μ) (z : ℂ) := A - z • (1 : Op μ)

lemma mean_shift (ρ : State μ) (A : Op μ) (z : ℂ) :
    ρ.mean (shift A z) = ρ.mean A - z := by
  rw [shift,State.mean_diff,State.mean_smul,State.mean_one,mul_one]

lemma square_shift (ρ : State μ) (A : Op μ) (z : ℂ) :
    ρ.mean (shift A z * shift A z) = covariance ρ A A + (ρ.mean A - z)^2 := by
  simp only [shift,covariance,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.mul_smul,mul_one,one_mul,State.mean_diff,State.mean_smul,State.mean_one]
  ring

lemma variance (h : σ.Faithful) (x : A.IsHermitian)
    (a : ‖covariance ρ A A‖ ≤ W) (b : ‖covariance σ A A‖ ≤ W) :
    ‖ρ.mean A - σ.mean A‖^2 ≤ ρ.entropy σ *
      (2*(W+‖ρ.mean A - σ.mean A‖^2)) := by
  let Y := shift A (σ.mean A)
  have j : Y.IsHermitian := by
    unfold Y shift
    rw [IsHermitian,conjTranspose_sub,conjTranspose_smul,
      ← State.mean_star,x.eq,conjTranspose_one]
  have q := paired (ρ := ρ) h Y
  rw [j.eq,mean_shift,mean_shift,sub_self,sub_zero,square_shift,square_shift,
    sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at q
  have r := (Complex.re_le_norm _).trans a
  have s := (Complex.re_le_norm _).trans b
  have k := Complex.re_le_norm ((ρ.mean A - σ.mean A)^2)
  rw [norm_pow] at k
  apply q.trans
  apply mul_le_mul_of_nonneg_left _ (ρ.entropy_nonneg σ h)
  rw [Complex.add_re]
  linarith [sq_nonneg ‖ρ.mean A - σ.mean A‖]

end Gibbs.Response
