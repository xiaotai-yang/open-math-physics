import Gibbs.Contract.Pure

/-! # The compression on the first factor -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Contract
open Register Purity Alignment Double Remote Direct Sandwich

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {ρ : State μ} {σ : State κ} {A B : Op κ} {X Y : Op (μ × κ)}
variable {d n m p s r k : ℕ} {Λ I S : Region d} {x y : Site d} {D G : Layout d}
  {a b c C ε δ : ℝ} {i : I ⊆ Λ}


def Gives (ρ : State μ) (X : Op (μ × κ)) (A : Op κ) :=
  leftOp μ κ ρ.mat * X * leftOp μ κ ρ.mat = ρ.mat ⊗ₖ A

lemma atom (h : Alignment.Pure ρ) (U : Op μ) (A : Op κ) :
    Gives ρ (U ⊗ₖ A) (ρ.mean U • A) := by
  rw [Gives,left_test,←mul_kronecker_mul,←mul_kronecker_mul,one_mul,mul_one,h.collapse,
    smul_kronecker,kronecker_smul]

lemma join (h : Gives ρ X A) (k : Gives ρ Y B) : Gives ρ (X+Y) (A+B) := by
  rw [Gives,Matrix.mul_add,Matrix.add_mul,h,k,kronecker_add]

lemma exists_corner (h : Alignment.Pure ρ) (X : Op (μ × κ)) :
    ∃ A, Gives ρ X A := by
  induction X using tensor_induction with
  | zero => exact ⟨0,by simp [Gives]⟩
  | add X Y a b =>
    obtain ⟨A,p⟩ := a
    obtain ⟨B,q⟩ := b
    exact ⟨_,join p q⟩
  | tensor U A => exact ⟨_,atom h _ _⟩

def cut (h : Alignment.Pure ρ) (X : Op (μ × κ)) := Classical.choose (exists_corner h X)

lemma spec (h : Alignment.Pure ρ) (X : Op (μ × κ)) : Gives ρ X (cut h X) :=
  Classical.choose_spec (exists_corner h X)

lemma unique (h : Alignment.Pure ρ) (v : Gives ρ X A) : cut h X = A :=
  cancel h (Eq.trans (spec h X).symm v)

end Gibbs.Contract
