import Gibbs.TraceDual.Action

/-! # Composition, trace preservation and the predual of a two-sided product -/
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

lemma respect (L : Op κ →L[ℂ] Op μ) (M : Op ι →L[ℂ] Op κ) (S : Op μ) :
    dual (L.comp M) S = dual M (dual L S) := by
  apply Recovery.trace_identifies
  intro T
  rw [read,read,read,ContinuousLinearMap.comp_apply]

lemma mass (f : Op κ →⋆ₐ[ℂ] Op μ) (S : Op μ) :
    Envelope.mass (dual (embedding f) S) = Envelope.mass S := by
  have h := read (embedding f) S 1
  rw [Matrix.mul_one,embedding_apply,map_one,Matrix.mul_one] at h
  rw [Envelope.mass,h];rfl

def both (B C : Op μ) : Op μ →L[ℂ] Op μ :=
  ((LinearMap.mulRight ℂ C).comp (LinearMap.mulLeft ℂ B)).toContinuousLinearMap

lemma both_apply (B C X : Op μ) : both B C X = B*X*C := rfl

lemma dual_both (B C S : Op μ) : dual (both B C) S = C*S*B := by
  apply Recovery.trace_identifies
  intro T
  rw [read,both_apply,←Matrix.mul_assoc S,trace_mul_comm _ C]
  simp only [Matrix.mul_assoc]

lemma subsystem (f : Op κ →⋆ₐ[ℂ] Op μ) (ρ : State μ) :
    dual (embedding f) ρ.mat = (ρ.onAlgebra f).mat := by
  apply Recovery.trace_identifies
  intro T
  rw [read,embedding_apply]
  exact (ρ.onAlgebra_mean f T).symm

end Gibbs.TraceDual
