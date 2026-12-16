import Gibbs.Geometry.Local
import Mathlib.Tactic.FinCases

/-!
# The three single-qubit seeds at unit rate per site

Computational basis vectors are Boolean functions on the sites.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs
abbrev Axis := Fin 3

/-- X, Y, Z in that order. The bit false labels the +1 eigenvector of Z. -/
def pauli (a : Axis) : Op Bool := Matrix.of fun i j =>
  if a = 0 then (if i = j then 0 else 1)
  else if a = 1 then (if i = j then 0 else if i then Complex.I else -Complex.I)
  else (if i = j then if i then -1 else 1 else 0)

lemma pauli_hermitian (a : Axis) : (pauli a).IsHermitian := by
  rw [IsHermitian]
  ext i j : 1
  fin_cases a <;> cases i <;> cases j <;> simp [pauli]

lemma pauli_square (a : Axis) : pauli a * pauli a = 1 := by
  ext i j : 1
  fin_cases a <;> cases i <;> cases j <;>
    simp [pauli, Matrix.mul_apply, Complex.I_mul_I]

variable {α : Type*} [DecidableEq α] {Λ : Finset α}

def readBit (x : α) : Bits ({x} : Finset α) ≃ Bool where
  toFun s := s ⟨x,mem_singleton_self x⟩
  invFun b := fun _ => b
  left_inv := by
    intro s
    funext i
    exact congrArg s (Subtype.ext (mem_singleton.mp i.property).symm)
  right_inv _ := rfl

def atSite (x : Λ) : Op Bool →⋆ₐ[ℂ] Op (Bits Λ) :=
  (localOp (singleton_subset_iff.mpr x.property)).comp (renameOp (readBit x.val))

def onsite (Λ : Finset α) (k : Λ × Axis) : Op (Bits Λ) := atSite k.1 (pauli k.2)

lemma onsite_hermitian (Λ : Finset α) (k : Λ × Axis) : (onsite Λ k).IsHermitian :=
  embed_hermitian _ (pauli_hermitian _)

lemma onsite_square (Λ : Finset α) (k : Λ × Axis) : onsite Λ k * onsite Λ k = 1 := by
  unfold onsite
  rw [← map_mul, pauli_square, map_one]

lemma onsite_unitary (Λ : Finset α) (k : Λ × Axis) : onsite Λ k ∈ unitary (Op (Bits Λ)) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, (onsite_hermitian Λ k).eq]
  exact ⟨onsite_square _ _, onsite_square _ _⟩

lemma onsite_norm (Λ : Finset α) (k : Λ × Axis) : ‖onsite Λ k‖ = 1 :=
  CStarRing.norm_of_mem_unitary (onsite_unitary _ _)

lemma atSite_apply (x : Λ) (A : Op Bool) (s t : Bits Λ)
    [Decidable (AgreeOff {x.val} s t)] :
    atSite x A s t = if AgreeOff {x.val} s t then A (s x) (t x) else 0 := by
  unfold atSite
  rw [StarAlgHom.comp_apply, localOp_entry]
  rfl

end Gibbs
