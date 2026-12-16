import Gibbs.KernelFlow.Pencil

/-! # Differentiate the whole resolvent curve with one inverse -/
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

lemma inverse {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {y : ℝ → E} {z : E} (d : HasDerivAt y z s) (i : IsUnit (y s)) :
    HasDerivAt (fun r => Ring.inverse (y r))
      (-(Ring.inverse (y s) * z * Ring.inverse (y s))) s := by
  have p := hasFDerivAt_ringInverse (𝕜:=ℝ) i.unit
  have v := p.comp_hasDerivAt s d
  rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mulLeftRight_apply] at v
  rw [show Ring.inverse (y s) = ↑i.unit⁻¹ from Ring.inverse_unit i.unit]
  exact v

lemma pencil_deriv (d : HasDerivAt f F s) :
    HasDerivAt (fun r => pencil (f r)) (shift F) s :=
  ((shift (μ:=μ)).hasFDerivAt.comp_hasDerivAt s d).const_add _

lemma nearby (d : HasDerivAt f F s) (p : (f s).PosDef) :
    ∀ᶠ r in 𝓝 s, IsUnit (pencil (f r)) :=
  (pencil_deriv d).continuousAt.eventually (Units.isOpen.eventually_mem (invertible p))

def tangent (X F : Op μ) := -(kernel X * shift F * kernel X)

lemma kernel_deriv (d : HasDerivAt f F s) (p : (f s).PosDef) :
    HasDerivAt (fun r => kernel (f r)) (tangent (f s) F) s :=
  inverse (pencil_deriv d) (invertible p)

end Gibbs.KernelFlow
