import Gibbs.Production.Cancel

/-! # The first derivative is exactly the entropy dissipation -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

lemma derivative (p : B.Faithful) (q : S.Faithful) (u : L 1 = 0) :
    HasDerivAt (path L B S) (-(S.mean (L (S.eval log - B.eval log)))) 0 := by
  have g := L.hasFDerivAt.comp_hasDerivAt (0:ℂ) (X_tangent B S)
  have h := ((side_diff B S 0).hasDerivAt.mul g)
  simp only [Function.comp_apply,X_zero,u,mul_zero,zero_add,sub_zero,strip_one p q] at h
  exact ((tr μ).hasFDerivAt.comp_hasDerivAt (0:ℂ) h).neg

end Gibbs.Production
