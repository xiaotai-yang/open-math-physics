import Gibbs.Purity.Success

/-! # The ideal product passes the projection with certainty -/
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
variable {ρ σ : State μ} {P : Op μ} {x : Ket μ}

lemma mean_difference (ρ : State μ) (A B : Op μ) :
    ρ.mean (A-B) = ρ.mean A - ρ.mean B := map_sub ρ.meanMap A B

lemma same_tests (h : Within ρ σ 0) (A : Op μ) : ρ.mean A = σ.mean A :=
  sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using h.tests A))

lemma Projection.certain (p : Projection P) (q : Renders x ρ) (h : ρ.mean P = 1) :
    (1-P) * x = 0 := by
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [conjTranspose_mul,p.other.herm.eq,← Matrix.mul_assoc,Matrix.mul_assoc xᴴ,
    p.other.sq,Matrix.mul_assoc,← q.mean,mean_difference,State.mean_one,h,sub_self]

lemma tensor_id : tensorOp (StarAlgHom.id ℂ (Op ι)) (StarAlgHom.id ℂ (Op κ)) =
    StarAlgHom.id ℂ (Op (ι × κ)) := by
  ext A : 1
  induction A using tensor_induction with
  | zero => simp
  | add A B i j => rw [map_add,map_add,i,j]
  | tensor A B => rw [tensor_test]; rfl

variable [Nonempty ι] [Nonempty κ]

lemma certainty (σ : State ι) (τ : State κ) :
    (purification (σ.prod τ)).mean (success σ κ) = 1 := by
  have a := independent σ τ (StarAlgHom.id ℂ (Op ι)) (StarAlgHom.id ℂ (Op κ))
  rw [tensor_id] at a
  have h := same_tests a (leftOp (ι × ι) (κ × κ) (purification σ).mat)
  rw [State.onAlgebra_mean] at h
  change _ = ((purification σ).prod (purification τ)).mean _ at h
  rw [success,purification,h,left_test,State.prod_mean,State.mean_one,mul_one,State.mean,
    (pure_purification σ).idempotent,State.trace_mat]

lemma exact_pass (σ : State ι) (τ : State κ) :
    (1 - success σ κ) * Alignment.vec ((σ.prod τ).eval Real.sqrt) = 0 :=
  (is_projection σ).certain (vec_density _) (certainty σ τ)

end Purity
end Gibbs
