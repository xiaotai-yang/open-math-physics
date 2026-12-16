import Gibbs.Ensemble.All
import Gibbs.Small.Relaxation
import Gibbs.Entropy.Erasure

/-! # The four actual Pauli unitaries with an idle register -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pulse
open Alignment CkgGap Double Loewner Shift
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {α : Type} [DecidableEq α] {Λ : Finset α}
  {ρ σ : State (Bits Λ × μ)} {η : State μ} {π₀ : State (Bits Λ)} {x : Λ}

def site (x : Λ) : Option Axis → Op (Bits Λ)
  | none => 1
  | some j => onsite Λ (x,j)

def row (μ : Type) [Fintype μ] [DecidableEq μ] (x : Λ) (j : Option Axis) :=
  site x j ⊗ₖ (1 : Op μ)

lemma unit (μ : Type) [Fintype μ] [DecidableEq μ] (x : Λ) (j : Option Axis) :
    row μ x j ∈ unitary _ := by
  have k : site x j ∈ unitary _ := by
    cases j with
    | none => exact one_mem _
    | some i => exact onsite_unitary _ _
  rw [row,←left_test]
  exact Register.tensor_unit (leftOp (Bits Λ) μ) k

lemma herm (μ : Type) [Fintype μ] [DecidableEq μ] (x : Λ) (j : Option Axis) :
    (row μ x j)ᴴ = row μ x j := by
  have k : (site x j).IsHermitian := by
    cases j with
    | none => exact PosSemidef.one.isHermitian
    | some i => exact onsite_hermitian _ _
  rw [row,conjTranspose_kronecker,k.eq,conjTranspose_one]

def uniform (_ : Option Axis) : ℝ := 1/4

lemma normalized : ∑ i, uniform i = 1 := by
  rw [Fintype.sum_option,Fin.sum_univ_three]
  norm_num [uniform]

end Gibbs.Pulse
