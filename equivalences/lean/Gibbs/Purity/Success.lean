import Gibbs.Purity.Projection
import Gibbs.Alignment.Pair

/-! # The success projection is the chosen purification of the first marginal -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace Purity
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable [Nonempty ι]

abbrev Space (ι κ : Type*) := (ι × κ) × (ι × κ)

abbrev first (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :=
  (leftOp (ι × κ) (ι × κ)).comp (leftOp ι κ)

abbrev second (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :=
  (leftOp (ι × κ) (ι × κ)).comp (rightOp ι κ)

variable (σ : State ι)

def success (σ : State ι) (κ : Type*) [Fintype κ] [DecidableEq κ] :=
  shuffle ι κ (leftOp (ι × ι) (κ × κ) (purification σ).mat)

lemma is_projection : Projection (success σ κ) := by
  have p : Projection (purification σ).mat :=
    ⟨(purification σ).psd.isHermitian,(pure_purification σ).idempotent⟩
  exact (p.embed _).embed _

omit [Nonempty ι] in
lemma first_unshuffle (X : Op ι) :
    shuffle ι κ (leftOp (ι × ι) (κ × κ) (leftOp ι ι X)) = first ι κ X := by
  rw [StarAlgHom.comp_apply,left_test,left_test,left_test,left_test,
    ← one_kronecker_one,shuffle_test,one_kronecker_one]

omit [Nonempty ι] in
lemma second_unshuffle (X : Op κ) :
    shuffle ι κ (rightOp (ι × ι) (κ × κ) (leftOp κ κ X)) = second ι κ X := by
  rw [StarAlgHom.comp_apply,right_test,left_test,right_test,left_test,
    ← one_kronecker_one,shuffle_test,one_kronecker_one]

lemma success_inside (X : Op ι) :
    success σ κ * first ι κ X * success σ κ = σ.mean X • success σ κ := by
  rw [success,← first_unshuffle,← map_mul,← map_mul,← map_mul,← map_mul,
    (pure_purification σ).collapse,purification_left,map_smul,map_smul]

lemma success_outside (X : Op κ) : Commute (success σ κ) (second ι κ X) := by
  rw [← second_unshuffle]
  apply Commute.map
  rw [Commute,SemiconjBy,left_test,right_test,← mul_kronecker_mul,← mul_kronecker_mul,
    mul_one,mul_one,one_mul,one_mul]

end Purity
end Gibbs
