import Gibbs.Patch.Support

/-! # Discarding a replica preserves the relevant commutants -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Patch
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ σ : State μ} {δ : ℝ} {U V : Op μ}

def Slice (τ : State κ) (X : Op (μ × κ)) (A : Op μ) :=
  ∀ Y : Op μ, trace (Y*A) = trace ((Y ⊗ₖ τ.mat)*X)

lemma take_slice (τ : State κ) (X : Op (μ × κ)) : ∃ A, Slice τ X A := by
  induction X using tensor_induction with
  | zero => exact ⟨0,by intro Y; simp⟩
  | add A B i j =>
    obtain ⟨T,t⟩ := i
    obtain ⟨S,u⟩ := j
    exact ⟨T+S,fun Y => by rw [Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,t,u]⟩
  | tensor A B =>
    refine ⟨τ.mean B • A,fun Y => ?_⟩
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul,← mul_kronecker_mul,trace_kronecker,mul_comm]
    rfl

variable {τ : State κ} {X : Op (μ × κ)} {A B : Op μ}

lemma Slice.mean (k : Slice τ X A) (ρ : State μ) : ρ.mean A = (ρ.prod τ).mean X := by
  rw [State.mean,State.mean,State.prod_mat,k]

lemma Slice.herm (k : Slice τ X A) (x : X.IsHermitian) : A.IsHermitian := by
  apply State.separates
  intro ρ
  rw [State.mean_star,k.mean,← State.mean_star,x.eq]

lemma Slice.bound (k : Slice τ X A) (x : X.IsHermitian) : ‖A‖ ≤ ‖X‖ := by
  apply norm_of_hermitian_tests (k.herm x) (norm_nonneg _)
  intro ρ
  rw [k.mean]
  exact State.mean_bound _ _

lemma Slice.commutes (k : Slice τ X A) (c : Commute X (leftOp μ κ B)) : Commute A B := by
  apply State.separates
  intro ρ
  rw [State.mean,State.mean,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,k,k]
  rw [show (B*ρ.mat) ⊗ₖ τ.mat = leftOp μ κ B * (ρ.mat ⊗ₖ τ.mat) by
      rw [left_test,← mul_kronecker_mul,one_mul],
    show (ρ.mat*B) ⊗ₖ τ.mat = (ρ.mat ⊗ₖ τ.mat) * leftOp μ κ B by
      rw [left_test,← mul_kronecker_mul,mul_one],
    Matrix.mul_assoc,trace_mul_comm (leftOp μ κ B),Matrix.mul_assoc,c.eq,Matrix.mul_assoc]

end Patch
end Gibbs
