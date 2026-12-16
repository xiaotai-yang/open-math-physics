import Gibbs.Interchange.Transpose

/-! # Conjugating the exchange by the preparation -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Interchange
open Register Purity Alignment Double Remote Refinement
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]
  {A B : Op μ} {W V : Op (μ × κ)} {X : Op (μ × μ × κ)} {a b c C ε δ : ℝ}


abbrev mounted (W : Op (μ × κ)) := rightOp μ (μ × κ) W
def change (W : Op (μ × κ)) := back (mounted W) (transposer μ κ)

lemma unit (w : W ∈ unitary _) : change W ∈ unitary _ := by
  have s : mounted W ∈ unitary _ := Recovery.map_unitary (rightOp μ (μ × κ)) w
  exact mul_mem (mul_mem (Unitary.star_mem s) trans_unit) s

lemma herm (W : Op (μ × κ)) : (change W)ᴴ = change W := by
  rw [change,back,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    trans_herm,Matrix.mul_assoc]

lemma involution (w : W ∈ unitary _) : change W * change W = 1 := by
  have k : (change W)ᴴ * change W = 1 := (unit w).1
  rwa [herm] at k

lemma apply_twice (w : W ∈ unitary _) (X : Op (μ × μ × κ)) :
    act (change W) (act (change W) X) = X := by
  rw [←act_mul,involution w,Rotation.act_one]

lemma formula (W : Op (μ × κ)) (X : Op (μ × μ × κ)) :
    act (change W) X =
      back (mounted W) (act (transposer μ κ) (act (mounted W) X)) := by
  rw [change,back,act_mul,act_mul]
  unfold Rotation.act back
  rw [conjTranspose_conjTranspose]

end Gibbs.Interchange
