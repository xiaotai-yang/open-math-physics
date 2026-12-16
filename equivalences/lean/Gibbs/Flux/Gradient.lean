import Gibbs.Flux.Sum

/-! # Extracting the first-order gradient error with its exact sign -/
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

omit [DecidableEq μ] [DecidableEq κ] in
lemma transport (R : Op (μ × κ)) (Y : Matrix μ κ ℂ) :
    matHsNorm (R*vec Y) = matHsNorm (act R Y) := by
  rw [←vec_act]
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  rw [←diag_pair,←diag_pair,Information.vec_pair]

def error (m D : Op μ) (N : Op κ) (Y : Matrix μ κ ℂ) (R : Op (μ × κ)) :=
  dev (Gradient.level m D N) (vec Y) (vec (Gradient.grad m Y)) R

lemma first (m D : Op μ) (N : Op κ) (Y : Matrix μ κ ℂ) (R : Op (μ × κ)) :
    current (vec Y) (testOp m Y) R =
    pair (R*vec Y) (error m D N Y R) +
      pair (act R Y) (act (LogBound.half (LogBound.sum D N) -
        leftOp μ κ (LogBound.half (Y*Yᴴ))) (act R Y)) := by
  have e : Gradient.level m D N - testOp m Y =
      LogBound.half (LogBound.sum D N) - leftOp μ κ (LogBound.half (Y*Yᴴ)) := by
    rw [Gradient.level,testOp,testRow,map_sub]
    abel
  rw [current,error,dev,Skew.sub,←applied,←e,←Information.vec_pair (act R Y),vec_act,
    vec_act,vec_act,Matrix.sub_mul,Skew.sub]
  ring


end Gibbs.Flux
