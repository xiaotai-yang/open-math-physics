import Gibbs.Flux.Field

/-! # The physical rate from an arbitrary purification, with no inverse column state -/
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

lemma test_mean {σ : State μ} (v : σ.mat = Y*Yᴴ) (X : Op μ) :
    (σ.mean X).re = sample (vec Y) (vec Y) (leftOp μ κ X) := by
  rw [test,left_test,vec_action,transpose_one,Matrix.mul_one,Information.vec_pair,
    pair,State.mean,v,trace_mul_cycle',Matrix.mul_assoc]

omit [DecidableEq ν] in
lemma logarithm (v : ρ.mat = P*Pᴴ) (p : ρ.Faithful) (q : τ.Faithful)
    {L : Generator H₀.Space} (z : L 1 = 0) :
    amplify L κ (ρ.eval log - (H₀.target.prod τ).eval log) =
      (2:ℂ) • amplify L κ (testRow (spinField H₀ κ) P) := by
  have u : amplify L κ ((H₀.target.prod τ).eval log) =
      -(leftOp H₀.Space κ (L H₀.energy.mat)) := reference _ q z
  rw [map_sub,u,testRow,LogBound.half,←v,Ensemble.log_eq (faithful p),
    spinField_eq,map_sub,map_smul,map_smul,left_test H₀.energy.mat,amplify_tensor,
    smul_sub,smul_smul,smul_smul]
  norm_num [left_test]

lemma evaluated (v : ρ.mat = P*Pᴴ) (p : ρ.Faithful) (q : τ.Faithful)
    {L : Generator H₀.Space} (z : L 1 = 0) :
    Production.rate (amplify L κ) (H₀.target.prod τ) ρ =
      -2 * sample (vec P) (vec P) (leftOp _ _ (amplify L κ (testRow (spinField H₀ κ) P))) := by
  rw [Production.rate,logarithm v p q z,State.mean_smul,←test_mean v]
  simp [Complex.mul_re]


end Gibbs.Flux
