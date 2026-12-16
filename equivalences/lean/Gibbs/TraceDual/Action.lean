import Gibbs.ApplyWeight.Jumps

/-! # Trace duality for arbitrary linear maps and unnormalized matrices -/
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

def pre (L : Op κ →L[ℂ] Op μ) (S : Op μ) :=
  represent ((Production.tr μ).comp ((ContinuousLinearMap.mul ℂ (Op μ) S).comp L))

lemma pre_trace (L : Op κ →L[ℂ] Op μ) (S : Op μ) (T : Op κ) :
    trace (pre L S * T) = trace (S * L T) := trace_represent _ T

def dual (L : Op κ →L[ℂ] Op μ) : Op μ →L[ℂ] Op κ :=
  LinearMap.toContinuousLinearMap
    { toFun := pre L
      map_add' := by
        intro A B
        apply Recovery.trace_identifies
        intro T
        rw [pre_trace,Matrix.add_mul,trace_add,Matrix.add_mul,trace_add,pre_trace,pre_trace]
      map_smul' := by
        intro c A
        apply Recovery.trace_identifies
        intro T
        rw [pre_trace,Matrix.smul_mul,trace_smul,RingHom.id_apply,Matrix.smul_mul,
          trace_smul,pre_trace] }

lemma read (L : Op κ →L[ℂ] Op μ) (S : Op μ) (T : Op κ) :
    trace (dual L S * T) = trace (S * L T) := pre_trace _ _ _

end Gibbs.TraceDual
