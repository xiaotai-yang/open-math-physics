import Gibbs.Recovery.Canonical

/-!
# The two commuting actions on amplitudes

The first algebra acts on the left and the copy acts by right
multiplication with the transpose. No basis for the complementary
factor or purification space is needed.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Recovery
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable (f : Op κ →⋆ₐ[ℂ] Op μ) (e : Op ι →⋆ₐ[ℂ] Op μ)
  (L M : Op (κ × ι)) (X Y : Op μ)

def act (L : Op (κ × ι)) (X : Op μ) : Op μ :=
  ∑ i, ∑ j, f (blockMap i j L) * X * e (Matrix.single j i 1)

lemma act_sub : act f e (L-M) X = act f e L X - act f e M X := by
  simp only [act,map_sub,Matrix.sub_mul,Finset.sum_sub_distrib]

lemma act_tensor (A : Op κ) (B : Op ι) :
    act f e (A ⊗ₖ B) X = f A * X * e Bᵀ := by
  rw [matrix_eq_sum_single Bᵀ,Finset.sum_comm (f := fun i j => Matrix.single i j (Bᵀ i j))]
  simp only [act,blockMap_tensor,map_smul,Matrix.smul_mul,map_sum,Matrix.mul_sum,transpose_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_smul,← map_smul,smul_single,smul_eq_mul,mul_one]

lemma act_mul : act f e (L*M) X = act f e L (act f e M X) := by
  have units (k l i j : ι) : e (Matrix.single l k 1) * e (Matrix.single j i 1) =
      if k = j then e (Matrix.single l i 1) else 0 := by
    rw [← map_mul]
    split
    · subst j
      rw [single_mul_single_same,one_mul]
    · rename_i h
      rw [single_mul_single_of_ne _ _ _ _ h,map_zero]
  simp only [act,block_product,map_sum,map_mul,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_assoc,units,mul_ite,mul_zero,Finset.sum_ite_irrel,sum_const_zero,
    Finset.sum_ite_eq',mem_univ,if_true]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

lemma act_adjoint :
    trace ((act f e L X)ᴴ * Y) = trace (Xᴴ * act f e Lᴴ Y) := by
  simp only [act,conjTranspose_sum,conjTranspose_mul,← embed_star,block_star,
    conjTranspose_single,star_one,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

end Gibbs.Recovery
