import Gibbs.Production.Path

/-! # Cancellation of the two matrix paths -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

lemma strip_side (p : B.Faithful) (S : State μ) (z : ℂ) :
    tilt B (X B S (1-z)) = pw B (z/2) * pw S (1-z) * pw B (z/2) := by
  rw [tilt,X,←pw_half p,←Matrix.mul_assoc,←Matrix.mul_assoc,←pw_add,
    show (1:ℂ)/2 + -(1-z)/2 = z/2 by ring,Matrix.mul_assoc _ (pw B _),
    ←pw_add,show -(1-z)/2 + (1:ℂ)/2 = z/2 by ring]

lemma strip_cancel (p : B.Faithful) (q : S.Faithful) (z : ℂ) :
    tilt B (X B S (1-z)) * X B S z = pw B (z/2) * S.mat * pw B (-z/2) := by
  rw [strip_side p,X,←Matrix.mul_assoc,←Matrix.mul_assoc,
    Matrix.mul_assoc _ (pw B (z/2)),←pw_add,show z/2 + -z/2 = 0 by ring,pw_zero,
    mul_one,Matrix.mul_assoc _ (pw S (1-z)),←pw_add,sub_add_cancel,pw_one q]

lemma strip_one (p : B.Faithful) (q : S.Faithful) :
    tilt B (X B S 1) = S.mat := by
  simpa using strip_cancel p q 0

end Gibbs.Production
