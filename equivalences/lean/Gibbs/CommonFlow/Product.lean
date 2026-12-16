import Gibbs.KernelFlow.Change
import Gibbs.Analysis.Duhamel

/-! # Differentiate the outer semigroup on a time-dependent observable -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.CommonFlow
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}
open Production KernelFlow TraceDual
variable {L T₀ : Generator μ}

lemma apply_general {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {f : ℝ → E} {F : E} (L : E →L[ℂ] E) (d : HasDerivAt f F s) :
    HasDerivAt (fun r => evolution L r (f r)) (evolution L s (L (f s) + F)) s := by
  letI := IsScalarTower.restrictScalars ℝ ℂ (E →L[ℂ] E)
  let u := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have v := (hasDerivAt_exp_smul_const L (s:ℂ)).scomp s Complex.ofRealCLM.hasDerivAt
  simp only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one,one_smul] at v
  rw [map_add]
  exact (u.hasFDerivAt.comp_hasDerivAt s v).clm_apply d

lemma apply (L : Generator μ) (d : HasDerivAt f F s) :
    HasDerivAt (fun r => flow L r (f r)) (flow L s (L (f s) + F)) s := by
  letI := IsScalarTower.restrictScalars ℝ ℂ (Op μ)
  exact apply_general L d

lemma backward (L : Generator μ) (A : Op μ) (t s : ℝ) :
    HasDerivAt (fun r => flow L (t-r) A) (-(L (flow L (t-s) A))) s := by
  letI := IsScalarTower.restrictScalars ℝ ℂ (Op μ)
  have v := (orbit_deriv L A (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
  simpa only [Function.comp_def,neg_one_smul] using v

end Gibbs.CommonFlow


