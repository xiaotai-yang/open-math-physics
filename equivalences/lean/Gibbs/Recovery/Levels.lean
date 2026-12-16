import Gibbs.Recovery.Edge

/-! # Including an algebra while leaving the label register untouched -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery

variable [DecidableEq α]

omit [DecidableEq κ] [DecidableEq α] in
lemma block_product (i j : α) (V W : Op (κ × α)) :
    blockMap i j (V*W) = ∑ k, blockMap i k V * blockMap k j W := by
  ext a b : 1
  rw [blockMap_apply,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm,Matrix.sum_apply]
  exact sum_congr rfl fun k _ => by rw [Matrix.mul_apply];rfl

lemma block_one (i j : α) :
    blockMap i j (1 : Op (κ × α)) = if i = j then 1 else 0 := by
  rw [← one_kronecker_one,blockMap_tensor,one_apply]
  split <;> simp

def levels (α : Type*) [Fintype α] [DecidableEq α] (f : Op κ →⋆ₐ[ℂ] Op μ) :
    Op (κ × α) →⋆ₐ[ℂ] Op (μ × α) :=
  { AlgHom.mk'
      { toFun := fun V => Matrix.of fun x y => f (blockMap x.2 y.2 V) x.1 y.1
        map_zero' := by ext x y : 1; simp
        map_one' := by
          ext ⟨x,i⟩ ⟨y,j⟩ : 1
          simp only [of_apply,block_one]
          split <;> simp_all [one_apply]
        map_add' := by intro A B; ext x y : 1; simp
        map_mul' := by
          intro A B
          ext ⟨x,i⟩ ⟨y,j⟩ : 1
          simp only [of_apply,block_product,map_sum,map_mul,Matrix.sum_apply,Matrix.mul_apply,
            Fintype.sum_prod_type]
          exact Finset.sum_comm }
      (fun z A => by ext x y : 1; simp) with
    map_star' := by
      intro V
      ext ⟨x,i⟩ ⟨y,j⟩ : 1
      rw [star_eq_conjTranspose,star_eq_conjTranspose]
      change f (blockMap i j Vᴴ) x y = star (f (blockMap j i V) y x)
      rw [← block_star,embed_star]
      rfl }

lemma block_levels (f : Op κ →⋆ₐ[ℂ] Op μ) (V : Op (κ × α)) (i j : α) :
    blockMap i j (levels α f V) = f (blockMap i j V) := rfl

lemma levels_tensor (f : Op κ →⋆ₐ[ℂ] Op μ) (A : Op κ) (B : Op α) :
    levels α f (A ⊗ₖ B) = f A ⊗ₖ B := by
  ext ⟨x,i⟩ ⟨y,j⟩ : 1
  change f (blockMap i j (A ⊗ₖ B)) x y = f A x y * B i j
  rw [blockMap_tensor,map_smul,Matrix.smul_apply,smul_eq_mul, mul_comm]

end Recovery
end Gibbs
