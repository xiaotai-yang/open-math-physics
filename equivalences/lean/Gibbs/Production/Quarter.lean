import Gibbs.Production.Balance

/-! # Factoring the midpoint into two fourth-root sandwiches -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

def wrap (B : State μ) (A : Op μ) := pw B (1/4) * A * pw B (1/4)

lemma double_wrap (p : B.Faithful) (A : Op μ) :
    wrap B (wrap B A) = tilt B A := by
  rw [wrap,wrap,tilt,←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc _ (pw B _),
    ←pw_add,show (1/4:ℂ) + 1/4 = 1/2 by norm_num,pw_half p]

lemma wrap_mid (B : State μ) (q : S.Faithful) :
    wrap B (X B S (1/2)) = S.eval sqrt := by
  rw [wrap,X,←Matrix.mul_assoc,←Matrix.mul_assoc,←pw_add,
    show (1/4:ℂ) + -(1/2)/2 = 0 by norm_num,pw_zero,one_mul,
    Matrix.mul_assoc,←pw_add,show (-(1/2)/2:ℂ) + 1/4 = 0 by norm_num,pw_zero,mul_one,pw_half q]

theorem mid_trace (p : B.Faithful) (q : S.Faithful) (L : Generator μ) :
    mid L B S = -(trace ((S.eval sqrt)ᴴ * wrap B (L (X B S (1/2))))).re := by
  rw [mid,path,Complex.neg_re,show (1:ℂ) - 1/2 = 1/2 by norm_num,
    ←double_wrap p,wrap_mid B q,S.sqrt_hermitian.eq]
  exact congrArg (fun z : ℂ => -z.re) (cyclic _ _ _)

end Gibbs.Production
