import Gibbs.TraceDual.Products

/-! # A differentiable matrix extension of every state trajectory -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.TraceDual
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
variable {L : Op κ →L[ℂ] Op μ} {f : Op κ →⋆ₐ[ℂ] Op μ}

def push (S : Op μ) : (Op κ →L[ℂ] Op μ) →L[ℂ] Op κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => dual L S
      map_add' := by
        intro A B
        apply Recovery.trace_identifies
        intro T
        rw [read,ContinuousLinearMap.add_apply,Matrix.mul_add,trace_add,
          Matrix.add_mul,trace_add,read,read]
      map_smul' := by
        intro c A
        apply Recovery.trace_identifies
        intro T
        rw [read,ContinuousLinearMap.smul_apply,Matrix.mul_smul,trace_smul,
          RingHom.id_apply,Matrix.smul_mul,trace_smul,read] }

def motion (L : Generator μ) (S : Op μ) (t : ℝ) := dual (flow L t) S

lemma starts (L : Generator μ) (S : Op μ) : motion L S 0 = S := by
  apply Recovery.trace_identifies
  intro T
  rw [motion,read,flow_zero,ContinuousLinearMap.one_apply]

lemma curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : (E →L[ℂ] E) →L[ℂ] E) (L : E →L[ℂ] E) (t : ℂ) :
    HasDerivAt (fun z : ℂ => T (NormedSpace.exp (z • L)))
      (T (NormedSpace.exp (t • L) * L)) t :=
  T.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const L t)

lemma derivative (L : Generator μ) (S : Op μ) (t : ℝ) :
    HasDerivAt (motion L S) (dual L (motion L S t)) t := by
  letI := IsScalarTower.restrictScalars ℝ ℂ (Op μ)
  have u := (curve (push S) L (t:ℂ)).scomp t Complex.ofRealCLM.hasDerivAt
  simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at u
  rw [motion,←respect]
  exact u

lemma run {ρ : State μ} {R : ℝ → State μ} {L : Generator μ}
    (k : Decay.Run L ρ R) (v : 0 ≤ t) :
    motion L ρ.mat t = (R t).mat := by
  apply Recovery.trace_identifies
  intro T
  rw [motion,read]
  exact (k.map t v T).symm

end Gibbs.TraceDual
