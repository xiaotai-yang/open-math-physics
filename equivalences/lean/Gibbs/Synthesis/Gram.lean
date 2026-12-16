import Gibbs.Lift.Exact
import Gibbs.Rows.Parent

/-! # A common finite representation for all bilinear jump expressions -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Synthesis
open Alignment CkgGap Double Production Binning CKG
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {a : ι → ℝ} {R : Op ι} {D : Energy μ} {P : Op μ} {V : ι → Op μ}

def combine (V : ι → Op μ) (z : ι → ℂ) := ∑ i, z i • V i

def form (a : ι → ℝ) (U W : ι → Op κ) (X : Op κ) :=
  ∑ i, ∑ j, (coeff (a i) (a j):ℂ) • ((U i)ᴴ * X * W j)

omit [DecidableEq κ] in
lemma expand (z : ι → ℂ) (U W : ι → Op κ) (X : Op κ) :
    (combine U z)ᴴ * X * combine W z =
      ∑ i, ∑ j, (star (z i)*z j) • ((U i)ᴴ * X * W j) := by
  rw [combine,combine,conjTranspose_sum,Matrix.sum_mul,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

omit [DecidableEq κ] in
lemma discrete (h : kernel a = Rᴴ*R) (U W : ι → Op κ) (X : Op κ) :
    (∑ k, (combine U (R k))ᴴ * X * combine W (R k)) = form a U W X := by
  simp_rw [expand]
  rw [Finset.sum_comm,form]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have g := congrArg (fun A => A i j) h
  simp only [kernel,CKG.gram,of_apply,Matrix.mul_apply,conjTranspose_apply] at g
  rw [←Finset.sum_smul,g]

end Gibbs.Synthesis
