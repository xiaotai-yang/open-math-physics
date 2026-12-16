import Gibbs.DriftMetric.Upper

/-! # Compare two ways of evolving the input block -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.BlockFlow
open Alignment CkgGap Double TraceDual Shift
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {X Y S U V : Op μ} {N M T : Op κ}
  {s t a b c x y r : ℝ} {L : Generator μ} {Q : Generator κ}
  {A B C D J Z : Op (μ × μ)} {P : Op μ} {F : Energy μ}
  {ρ : State ((μ × μ) × κ)} {R : Op ((μ × μ) × κ)}
  {K : Generator (μ × μ)} {W : ι → Op (μ × μ)}
  {Y₀ : Matrix (μ × κ) (μ × ν) ℂ}

abbrev Transfer (μ κ : Type) [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] :=
  Op ((μ × μ) × κ) →L[ℂ] Op (μ × κ)

def delta (K : Generator (μ × μ)) (L : Generator μ) (R : Op ((μ × μ) × κ)) (f : Transfer μ κ) :=
  f (dual (amplify K κ) R) - dual (amplify L κ) (f R)

def remove (κ : Type) [Fintype κ] [DecidableEq κ] (B C : Op (μ × μ)) (R : Op ((μ × μ) × κ)) :=
  leftOp _ κ B * R * (leftOp _ κ C)ᴴ

lemma strip (B C : Op (μ × μ)) (R : Op ((μ × μ) × κ)) :
    block κ B C R = dual (embedding (channel μ κ)) (remove κ B C R) := input_eq _ _ _ _

lemma transport [Nonempty μ] (v : ∀ X, K (Lift.row X) = Lift.row (L X))
    (R : Op ((μ × μ) × κ)) :
    dual (amplify L κ) (dual (embedding (channel μ κ)) R) =
      dual (embedding (channel μ κ)) (dual (amplify K κ) R) := by
  apply Recovery.trace_identifies
  intro X
  simp only [TraceDual.read,embedding_apply,channel,Lift.extend v]

end Gibbs.BlockFlow
