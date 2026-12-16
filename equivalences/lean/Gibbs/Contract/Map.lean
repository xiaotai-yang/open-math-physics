import Gibbs.Contract.Corner

/-! # Compression is contractive, linear and compatible with the retained register -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Contract
open Register Purity Alignment Double Remote Direct Sandwich

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {ρ : State μ} {σ : State κ} {A B : Op κ} {X Y : Op (μ × κ)}
variable {d n m p s r k : ℕ} {Λ I S : Region d} {x y : Site d} {D G : Layout d}
  {a b c C ε δ : ℝ} {i : I ⊆ Λ}


def take (h : Alignment.Pure ρ) : Op (μ × κ) →ₗ[ℂ] Op κ where
  toFun := cut h
  map_add' X Y := unique h (join (spec h X) (spec h Y))
  map_smul' z X := by
    apply unique h
    rw [Gives,Matrix.mul_smul,Matrix.smul_mul,spec h X,kronecker_smul]
    rfl

lemma bound (h : Alignment.Pure ρ) (X : Op (μ × κ)) : ‖take h X‖ ≤ ‖X‖ := by
  apply (detect h _).trans
  have k : Gives ρ X (take h X) := spec h X
  rw [←k]
  exact squeeze ((proj h).embed _).bound _

lemma tensor (h : Alignment.Pure ρ) (U : Op μ) (A : Op κ) :
    take h (U ⊗ₖ A) = ρ.mean U • A :=
  unique h (atom h U A)

lemma pull (h : Alignment.Pure ρ) (X : Op (μ × κ)) (A : Op κ) :
    take h (X * rightOp μ κ A) = take h X * A := by
  apply unique h
  rw [Gives,←Matrix.mul_assoc _ X,Matrix.mul_assoc (_*X),←(lr _ _ _ _).eq,←Matrix.mul_assoc,
    spec h X,right_test,←mul_kronecker_mul,mul_one]
  rfl

lemma reads (h : Alignment.Pure ρ) (A : Op κ) : take h (rightOp μ κ A) = A := by
  rw [right_test,tensor,State.mean_one,one_smul]

lemma input (h : Alignment.Pure ρ) (X : Op (μ × κ)) (A : Op κ) :
    take h (X * (ρ.mat ⊗ₖ A)) = take h X * A := by
  rw [←left_right,←Matrix.mul_assoc,pull]
  congr 1
  apply unique h
  rw [Gives,Matrix.mul_assoc,Matrix.mul_assoc X,←map_mul,h.idempotent,←Matrix.mul_assoc]
  exact spec h X

end Gibbs.Contract
