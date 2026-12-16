import Gibbs.KernelFlow.Inverse

/-! # The logarithmic kernel is differentiable in all three inputs -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.KernelFlow
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}

def vary (D S A F G H : Op μ) : Op μ :=
  average ((tangent D F * place A + kernel D * place H) * kernel S +
    kernel D * place A * tangent S G)

lemma formula (i : IsUnit (pencil D)) (j : IsUnit (pencil S)) (A : Op μ) :
    K D S A = average (kernel D * place A * kernel S) := by
  symm
  apply avg_eq
  intro t
  rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,kernel_at i,kernel_at j,place_at]
  rfl

lemma hasDeriv (d : HasDerivAt f F s) (e : HasDerivAt g G s) (u : HasDerivAt h H s)
    (p : (f s).PosDef) (q : (g s).PosDef) :
    HasDerivAt (fun t => K (f t) (g t) (h t)) (vary (f s) (g s) (h s) F G H) s := by
  have l := (place (μ:=μ)).hasFDerivAt.comp_hasDerivAt s u
  have a := ((kernel_deriv d p).fun_mul l).fun_mul (kernel_deriv e q)
  refine (average.hasFDerivAt.comp_hasDerivAt s a).congr_of_eventuallyEq ?_
  filter_upwards [nearby d p,nearby e q] with t v w
  exact formula v w _

end Gibbs.KernelFlow
