import Gibbs.Production.Tangent
import Gibbs.Production.Frame

/-! # The symmetric Dirichlet interpolation function -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

def tilt (B : State μ) (A : Op μ) := B.eval sqrt * A * B.eval sqrt

def tr (μ : Type) [Fintype μ] [DecidableEq μ] : Op μ →L[ℂ] ℂ :=
  (traceLinearMap μ ℂ ℂ).toContinuousLinearMap

def path (L : Generator μ) (B S : State μ) (z : ℂ) :=
  -tr μ (tilt B (X B S (1-z)) * L (X B S z))

def rate (L : Generator μ) (B S : State μ) :=
  -(S.mean (L (S.eval log - B.eval log))).re

def mid (L : Generator μ) (B S : State μ) := (path L B S (1/2)).re

def Balanced (L : Generator μ) (B : State μ) : Prop :=
  ∀ A C, trace (tilt B A * L C) = trace (tilt B C * L A)

lemma path_symm (h : Balanced L B) (S : State μ) (z : ℂ) :
    path L B S (1-z) = path L B S z := by
  rw [path,path,sub_sub_cancel]
  exact congrArg Neg.neg (h _ _)

lemma path_zero (h : L 1 = 0) (B S : State μ) : path L B S 0 = 0 := by
  rw [path,X_zero,h,mul_zero,map_zero,neg_zero]

lemma side_diff (B S : State μ) :
    Differentiable ℂ (fun z => tilt B (X B S (1-z))) :=
  (((X_diff B S).comp ((differentiable_const 1).sub differentiable_id)).const_mul
    (B.eval sqrt)).mul_const (B.eval sqrt)

lemma path_diff (L : Generator μ) (B S : State μ) :
    Differentiable ℂ (path L B S) :=
  ((tr μ).differentiable.comp ((side_diff B S).mul
    (L.differentiable.comp (X_diff B S)))).neg

end Gibbs.Production
