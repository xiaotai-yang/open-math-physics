import Gibbs.Flux.Reference
import Gibbs.Ensemble.Orbit

/-! # The physical logarithmic test with its scalar part removed -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Flux
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
open FirstOrder
variable {d : ℕ} {H₀ : Sample d} {ρ : State (H₀.Space × κ)} {τ : State κ} {ν : Type}
  [Fintype ν] [DecidableEq ν] {P : Matrix (H₀.Space × κ) (H₀.Space × ν) ℂ}

lemma faithful {σ : State μ} (k : σ.Faithful) : σ.mat.PosDef := by
  exact Ensemble.unitary_pos (posDef_diagonal_iff.mpr (fun i =>
    Complex.zero_lt_real.mpr (k i))) σ.unit

def testRow (m : Op μ) (Y : Matrix μ κ ℂ) :=
  LogBound.half (Y*Yᴴ) - m

def testOp (m : Op μ) (Y : Matrix μ κ ℂ) :=
  leftOp μ κ (testRow m Y)

lemma herm (h : A.IsHermitian) (l : (Y*Yᴴ).PosDef) :
    (testOp A Y).IsHermitian :=
  Skew.herm ((Skew.real_scale (Levels.herm l) (1/2)).sub h) _

lemma applied (m : Op μ) (Y : Matrix μ κ ℂ) :
    testOp m Y * vec Y = vec (Gradient.grad m Y) := by
  rw [testOp,left_test,vec_action,transpose_one,Matrix.mul_one,testRow,Matrix.sub_mul]
  rfl

def spinField (H : Sample d) (κ : Type) [Fintype κ] [DecidableEq κ] :=
  FirstOrder.field H (leftOp H.Space κ)

lemma spinField_eq (H : Sample d) (κ : Type) [Fintype κ] [DecidableEq κ] :
    spinField H κ = ((-1/2:ℝ):ℂ) • leftOp H.Space κ H.energy.mat := by
  rw [spinField,field,Trim.field,map_smul]

lemma spinField_hermitian (H : Sample d) (κ : Type) [Fintype κ] [DecidableEq κ] :
    (spinField H κ).IsHermitian := by
  rw [spinField_eq]
  exact Skew.real_scale (Skew.herm H.energy.hermitian _) _


end Gibbs.Flux
