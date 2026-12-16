import Gibbs.Production.Compact

/-! # The boundary tangent of the noncommutative interpolation path -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

lemma shDiff : Differentiable ℂ (fun z : ℂ => -z/2) :=
  differentiable_id.neg.div_const _

lemma X_diff (B S : State μ) : Differentiable ℂ (X B S) :=
  (((pw_diff B).comp shDiff).mul (pw_diff S)).mul ((pw_diff B).comp shDiff)

lemma tangent (B : State μ) :
    HasDerivAt (fun z : ℂ => pw B (-z/2)) ((-1/2:ℂ) • B.eval log) 0 := by
  have k := (pw_has B (-0/2)).scomp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).neg.div_const 2)
  simpa only [Function.comp_def,neg_zero,zero_div,pw_zero,one_mul] using k

lemma X_tangent (B S : State μ) :
    HasDerivAt (X B S) (S.eval log - B.eval log) 0 := by
  have h := ((tangent B).mul (pw_has S 0)).mul (tangent B)
  simp only [Pi.mul_apply,neg_zero,zero_div,pw_zero,one_mul,mul_one] at h
  rw [add_right_comm,←add_smul,show (-1/2:ℂ) + -1/2 = -1 by norm_num,neg_one_smul,
    add_comm,←sub_eq_add_neg] at h
  exact h

end Gibbs.Production
