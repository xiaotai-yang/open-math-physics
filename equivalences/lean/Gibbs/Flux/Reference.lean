import Gibbs.Flux.Physical
import Gibbs.Ensemble.State
import Gibbs.Entropy.MemoryCost

/-! # Both memory and normalization disappear from the tested logarithm -/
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
open Synthesis
variable {F : Energy ι} {P : Op ι} {ν : Type} [Fintype ν] [DecidableEq ν]

lemma product {ρ : State ι} {τ : State κ} (p : ρ.Faithful) (q : τ.Faithful) :
    (ρ.prod τ).eval log = leftOp ι κ (ρ.eval log) + rightOp ι κ (τ.eval log) := by
  change (ρ.prod τ).diagOp (fun i => log (ρ.p i.1*τ.p i.2)) =
    leftOp ι κ (ρ.diagOp (fun i => log (ρ.p i))) +
    rightOp ι κ (τ.diagOp (fun i => log (τ.p i)))
  rw [left_test,right_test,←State.diagOp_left,←State.diagOp_right]
  simp only [State.diagOp,log_mul (p _).ne' (q _).ne',Complex.ofReal_add]
  rw [←Matrix.add_mul,←Matrix.mul_add,←diagonal_add]

lemma ignore {ρ : State ι} {τ : State κ} (p : ρ.Faithful) (q : τ.Faithful)
    {L : Generator ι} (z : L 1 = 0) :
    amplify L κ ((ρ.prod τ).eval log) = leftOp ι κ (L (ρ.eval log)) := by
  rw [product p q,map_add,left_test,right_test,amplify_tensor,amplify_tensor,z,
    zero_kronecker,add_zero,left_test]

lemma reference [Nonempty ι] (F : Energy ι) {τ : State κ} (q : τ.Faithful)
    {L : Generator ι} (z : L 1 = 0) :
    amplify L κ ((F.gibbs.prod τ).eval log) = -(leftOp ι κ (L F.mat)) := by
  rw [ignore F.faithful q z,F.log_matrix,map_sub,map_smul,z,smul_zero,sub_zero,
    map_neg,map_neg]


end Gibbs.Flux
