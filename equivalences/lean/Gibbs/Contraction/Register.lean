import Gibbs.Contraction.Balance

/-! # Putting a direct sum of the two baths into one register -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
namespace Flag
variable {α : Type*} [Fintype α] [DecidableEq α]
  (r : α ≃ μ ⊕ κ)

def splitBath (m n : ℕ) : Bath (m+(n+1)) ≃ Bath m ⊕ Bath n :=
  (finCongr (by omega : m+(n+1)+1 = (m+1)+(n+1))).trans finSumFinEquiv.symm

def distribute (ι : Type*) (r : α ≃ μ ⊕ κ) : ι × α ≃ (ι × μ) ⊕ (ι × κ) :=
  (Equiv.prodCongr (Equiv.refl ι) r).trans (Equiv.prodSumDistrib ι μ κ)

lemma tensor (A : Op ι) (B : Op μ) (C : Op κ) :
    A ⊗ₖ renameOp r (both B C) =
      renameOp (distribute ι r) (both (A ⊗ₖ B) (A ⊗ₖ C)) := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [kronecker_apply]
  change A i j * both B C (r a) (r b) =
    both _ _ (Equiv.prodSumDistrib _ _ _ (i,r a)) (Equiv.prodSumDistrib _ _ _ (j,r b))
  cases r a <;> cases r b <;> simp [both]

lemma same (A : Op ι) :
    leftOp ι α A =
      renameOp (distribute ι r) (both (leftOp ι μ A) (leftOp ι κ A)) := by
  have q := tensor r A 1 1
  rw [both_one,map_one] at q
  exact q

def marker (r : α ≃ μ ⊕ κ) := renameOp r (mark μ κ)

lemma register :
    (1 : Op ι) ⊗ₖ marker r = renameOp (distribute ι r) (mark (ι × μ) (ι × κ)) := by
  have h : (1 : Op ι) ⊗ₖ (-1 : Op κ) = -((1 : Op ι) ⊗ₖ (1 : Op κ)) := by
    ext ⟨i,a⟩ ⟨j,b⟩ : 1
    simp only [Matrix.neg_apply,kronecker_apply,mul_neg]
  rw [marker,mark,tensor,h,one_kronecker_one,one_kronecker_one]
  rfl

lemma register_hermitian : ((1 : Op ι) ⊗ₖ marker r).IsHermitian := by
  rw [register]
  exact embed_hermitian _ mark_herm

lemma register_bound [Nonempty ι] [Nonempty μ] : ‖(1 : Op ι) ⊗ₖ marker r‖ ≤ 1 := by
  rw [register]
  exact (embed_norm _ _).trans mark_bound

end Flag
end Contraction
end Gibbs
