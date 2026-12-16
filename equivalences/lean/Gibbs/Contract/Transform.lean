import Gibbs.Contract.Involution
import Gibbs.Triple.Conjugation

/-! # Transform the row and compress the reference factor -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Contract
open Register Purity Alignment Double Remote Direct Sandwich

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {ρ : State μ} {σ : State κ} {A B : Op κ} {X Y : Op (μ × κ)}
variable {d n m p s r k : ℕ} {Λ I S : Region d} {x y : Site d} {D G : Layout d}
  {a b c C ε δ : ℝ} {i : I ⊆ Λ}
variable {U V L M : Op (D.V Λ)} {f : Op (D.V Λ) → Op (D.V Λ)}
open Rotation Refinement Interchange
variable {W : Op (D.V Λ × G.V Λ)}


variable {Z : Op (μ × κ)} {X₀ Y₀ : Op (μ × μ × κ)} {R S : Op μ}
open Triple

def read (h : Alignment.Pure ρ) (g : Z ∈ unitary _) :
    Op (μ × μ × κ) →ₗ[ℂ] Op (μ × κ) :=
  (take h).comp (turn (unit g)).toLinearMap

lemma read_eq (h : Alignment.Pure ρ) (g : Z ∈ unitary _) (L : Op (μ × μ × κ)) :
    read h g L = take h (act (change Z) L) := rfl

lemma primitive (g : Z ∈ unitary _) (R : Op μ) :
    act (change Z) (leftOp μ (μ × κ) R) = mounted (back Z (leftOp μ κ R)) := by
  have q : act Z 1 = (1:Op μ) ⊗ₖ (1:Op κ) := by
    rw [←turn_apply g,map_one,one_kronecker_one]
  rw [left_test,formula_on_input q,mounted,right_test,left_test]

lemma letter (h : Alignment.Pure ρ) (g : Z ∈ unitary _) (L : Op (μ × μ × κ))
    (R : Op μ) : read h g (L * leftOp μ (μ × κ) R) =
      read h g L * back Z (leftOp μ κ R) := by
  rw [read_eq,read_eq,←turn_apply (unit g),map_mul,turn_apply,turn_apply,primitive g]
  exact pull h _ _

lemma probe (h : Alignment.Pure ρ) (g : Z ∈ unitary _) (L : Op (μ × κ)) :
    read h g (act (change Z) (mounted L)) = L := by
  rw [read_eq,apply_twice g]
  exact reads _ _

end Gibbs.Contract
