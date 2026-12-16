import Gibbs.Production.Quarter

/-! # Factoring the memory fourth roots -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

variable {T : State κ}

lemma quarter_prod (p : B.Faithful) (q : T.Faithful) :
    pw (B.prod T) (1/4) = pw B (1/4) ⊗ₖ pw T (1/4) := by
  simp only [show (1/4:ℂ) = ↑(1/4:ℝ) by norm_num,pw_real,State.prod,State.eval,
    conjTranspose_kronecker,mul_kronecker_mul,diagonal_kronecker_diagonal]
  congr 3
  funext i
  rw [log_mul (p i.1).ne' (q i.2).ne',mul_add,exp_add,Complex.ofReal_mul]

lemma wrap_prod (p : B.Faithful) (q : T.Faithful) (A : Op μ) (C : Op κ) :
    wrap (B.prod T) (A ⊗ₖ C) = wrap B A ⊗ₖ wrap T C := by
  simp only [wrap,quarter_prod p q,mul_kronecker_mul]

lemma wrap_add (B : State μ) (A C : Op μ) : wrap B (A+C) = wrap B A + wrap B C := by
  rw [wrap,wrap,wrap,Matrix.mul_add,Matrix.add_mul]

lemma wrap_smul (B : State μ) (z : ℂ) (A : Op μ) : wrap B (z • A) = z • wrap B A := by
  rw [wrap,wrap,Matrix.mul_smul,Matrix.smul_mul]

end Gibbs.Production
