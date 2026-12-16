import Gibbs.Lift.Sampler

/-! # Physical memory and the extra purifying labels are different factors -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Lift
open Alignment CkgGap Double Production Binning
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {L : Generator μ} {A B C P X Y G : Op μ} {V : ι → Op μ}
  {M N Z : Op (μ × μ)}
variable {ρ σ : State ((μ × μ) × κ)} {S : State (μ × κ)}
  {Y : Matrix (μ × κ) (μ × ν) ℂ}
open FirstOrder

def order (μ κ ν : Type) : ((μ × κ) × (μ × ν)) ≃ (((μ × μ) × κ) × ν) :=
  (Equiv.prodProdProdComm μ κ μ ν).trans (Equiv.prodAssoc _ _ _).symm

def view (μ κ ν : Type) [Fintype μ] [Fintype κ] [Fintype ν]
    [DecidableEq μ] [DecidableEq κ] [DecidableEq ν] :=
  (renameOp (order μ κ ν)).comp (leftOp ((μ × μ) × κ) ν)

lemma test (A B : Op μ) (C : Op κ) :
    view μ κ ν ((A ⊗ₖ B) ⊗ₖ C) = (A ⊗ₖ C) ⊗ₖ (B ⊗ₖ (1:Op ν)) := by
  ext x y : 1
  exact (mul_assoc (A x.1.1 y.1.1 * B x.2.1 y.2.1)
    (C x.1.2 y.1.2) ((1:Op ν) x.2.2 y.2.2)).trans
    (mul_mul_mul_comm _ _ _ _)

lemma row_test (A : Op (μ × κ)) :
    view μ κ ν (FirstOrder.extend (leftOp μ μ) κ A) =
      leftOp (μ × κ) (μ × ν) A := by
  induction A using Remote.tensor_induction with
  | zero => simp
  | add A B a b => rw [map_add,map_add,map_add,a,b]
  | tensor A B =>
    rw [extend_tensor,left_test,Lift.test,one_kronecker_one,left_test]

lemma double_test (A : Op (μ × μ)) :
    view μ κ ν (leftOp (μ × μ) κ A) =
      tensorOp (leftOp μ κ) (leftOp μ ν) A := by
  induction A using Remote.tensor_induction with
  | zero => simp
  | add A B a b => rw [map_add,map_add,map_add,a,b]
  | tensor A B => rw [left_test,Lift.test,tensor_test,left_test,left_test]

end Gibbs.Lift
