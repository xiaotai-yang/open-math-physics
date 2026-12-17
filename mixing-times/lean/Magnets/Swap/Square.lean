import Magnets.Swap.Algebra

/-! # Each patch swap is an involution -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {X Y Z : Doubled Λ}

lemma cross_reverse (l : S ⊆ Λ) (x y : Bits S) :
    crossOp l x y * swapOp l = unitOp l x x ⊗ₖ unitOp l y y := by
  rw [swapOp,Matrix.mul_sum,Finset.sum_eq_single_of_mem y (mem_univ y)]
  · rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem x (mem_univ x)]
    · simp only [crossOp,unitOp,← mul_kronecker_mul,← map_mul,single_mul_single_same,one_mul]
    · intro j _ h
      rw [crossOp,crossOp,← mul_kronecker_mul]
      unfold unitOp
      rw [← map_mul,← map_mul,single_mul_single_of_ne _ _ _ _ h.symm,map_zero,kronecker_zero]
  · intro j _ h
    rw [Matrix.mul_sum]
    refine sum_eq_zero fun k _ => ?_
    rw [crossOp,crossOp,← mul_kronecker_mul]
    unfold unitOp
    rw [← map_mul,single_mul_single_of_ne _ _ _ _ h.symm,map_zero,zero_kronecker]

lemma unit_sum (l : S ⊆ Λ) : ∑ x, unitOp l x x = 1 := by
  unfold unitOp
  rw [← map_sum,Matrix.sum_single_one,map_one]

lemma swap_square (l : S ⊆ Λ) : swapOp l * swapOp l = 1 := by
  conv_lhs => lhs;unfold swapOp
  simp only [Matrix.sum_mul,cross_reverse]
  have z : (1:Doubled Λ) = (∑ x, unitOp l x x) ⊗ₖ (∑ y, unitOp l y y) := by
    rw [unit_sum,one_kronecker_one]
  rw [z]
  ext i j : 1
  simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

lemma swap_norm (l : S ⊆ Λ) : ‖swapOp l‖ = 1 := by
  apply CStarRing.norm_of_mem_unitary
  rw [Unitary.mem_iff,Matrix.star_eq_conjTranspose,(swap_herm l).eq,swap_square]
  exact ⟨rfl,rfl⟩

end Magnets.Lee.Flow
