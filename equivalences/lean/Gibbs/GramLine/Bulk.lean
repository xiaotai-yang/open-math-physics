import Gibbs.GramLine.Midpoint
import Gibbs.Parent.Norm

/-! # The real-time Gram form is the mean of a positive matrix -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.GramLine
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}
variable (f : ι → ℝ) (Y : ι → Op μ)


open Parent
variable [DecidableEq μ] {D : Energy μ} {P X : Op μ}
  {ρ : State (μ × μ)}

lemma bulk_mean (D : Energy μ) (P : Op μ)
    (v : Recovery.VectorState (idOp μ) (idOp μ) X ρ) (t : ℝ) :
    (ρ.mean (bulk D.freq (channel D P) t)).re = innerCost D.freq (modes D P X) t := by
  rw [←real]
  congr 1
  rw [bulk_eq,gram,State.mean]
  simp only [Finset.mul_sum,trace_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [←State.mean,State.mean_smul,State.mean_smul,←v.product,action,action,
    pairing,wave_real,mul_assoc]

local instance : CStarAlgebra (Op (μ × μ)) where

lemma bulk_psd (D : Energy μ) (P : Op μ) (t : ℝ) :
    (bulk D.freq (channel D P) t).PosSemidef := by
  rw [←Matrix.nonneg_iff_posSemidef,bulk]
  exact integral_nonneg fun _ =>
    (posSemidef_conjTranspose_mul_self _).nonneg

end Gibbs.GramLine
