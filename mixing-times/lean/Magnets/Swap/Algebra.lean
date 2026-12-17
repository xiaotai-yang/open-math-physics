import Magnets.Swap.Window

/-! # Symmetry and commutation of local swaps -/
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

lemma unit_star (l : S ⊆ Λ) (x y : Bits S) : (unitOp l x y)ᴴ = unitOp l y x := by
  rw [unitOp,unitOp,← embed_star,conjTranspose_single,star_one]

lemma cross_star (l : S ⊆ Λ) (x y : Bits S) : (crossOp l x y)ᴴ = crossOp l y x := by
  rw [crossOp,conjTranspose_kronecker,unit_star,unit_star];rfl

lemma swap_herm (l : S ⊆ Λ) : (swapOp l).IsHermitian := by
  simp only [IsHermitian,swapOp,conjTranspose_sum,cross_star]
  exact Finset.sum_comm

lemma trace_swap (l : S ⊆ Λ) (ρ σ : State (Bits Λ)) :
    (ρ.prod σ).mean (swapOp l) = trace ((reduce l ρ).mat*(reduce l σ).mat) := by
  unfold swapOp
  rw [← State.meanMap_apply]
  simp only [map_sum,State.meanMap_apply,crossOp,State.prod_mean,unitOp,← reduce_mean]
  simp only [State.mean,Matrix.trace_mul_single,show MulOpposite.op (1:ℂ) = 1 from rfl,one_smul]
  rw [sum_comm]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]

lemma cross_comm (l : S ⊆ Λ) (m : T ⊆ Λ) (d : Disjoint S T)
    (x y : Bits S) (p q : Bits T) : Commute (crossOp l x y) (crossOp m p q) := by
  rw [Commute,SemiconjBy,crossOp,crossOp,← mul_kronecker_mul,← mul_kronecker_mul]
  unfold unitOp
  rw [(localOp_disjoint l m d _ _).eq,(localOp_disjoint l m d _ _).eq]

lemma swap_comm (l : S ⊆ Λ) (m : T ⊆ Λ) (d : Disjoint S T) :
    Commute (swapOp l) (swapOp m) := by
  unfold swapOp
  exact Commute.sum_left _ _ _ fun _ _ => Commute.sum_left _ _ _ fun _ _ =>
    Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
      cross_comm l m d _ _ _ _

end Magnets.Lee.Flow
