import Magnets.Tiny.Exchange

/-! # The sparse calculation agrees with the quantum Hamiltonian -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Double

def transfer (f : Two → Two → ℤ) : Op Eight :=
  ∑ i, ∑ k, (f i k:ℂ) • link i k

lemma sum_two {α : Type} [AddCommMonoid α] (f : Two → α) :
    ∑ i, f i = (f a₀ + f a₁) + (f a₂ + f a₃) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,a₀,a₁,a₂,a₃]
  rw [add_comm,add_comm (f (false,true)),add_comm (f (true,true))]

lemma mat_subtotal (f : Two → Table α β) :
    mat (subtotal f) = ∑ i, mat (f i) := by
  rw [sum_two,subtotal,mat_plus,mat_plus,mat_plus]

lemma mat_sparse (f : Two → Two → ℤ) (A : Table Eight β) :
    mat (sparse f A) = transfer f * mat A := by
  simp only [sparse,mat_subtotal,transfer,Matrix.sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ext u b : 1
  rw [Matrix.smul_mul,Matrix.smul_apply,link_action,entry,entry,entry]
  push_cast
  rfl

lemma link_tensor (i k : Two) :
    link i k = ∑ a : Axis, tap i (pauli a) ⊗ₖ tap k (pauli a) := by
  simp only [link,couple,leftTap,rightTap,StarAlgHom.comp_apply,left_test,right_test,
    ←mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

lemma transfer_self (f : Two → Two → ℤ) : (transfer f).IsHermitian := by
  have t (i : Two) (a : Axis) : (tap i (pauli a))ᴴ = tap i (pauli a) :=
    (embed_hermitian _ (pauli_hermitian _)).eq
  rw [IsHermitian]
  simp only [transfer,link_tensor,conjTranspose_sum,conjTranspose_smul,
    conjTranspose_kronecker,t,Complex.star_def,map_intCast]

lemma mat_wedge (A B : Table Eight Two) :
    mat (wedge A B) = (mat A)ᴴ * mat B := by rw [wedge,mat_mul,mat_adj]

end Chiral.Tiny
end Magnets
