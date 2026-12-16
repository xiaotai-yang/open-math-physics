import Gibbs.Rotation.Sandwich

/-! # The error from two separated failures enters through a square root -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

lemma two_failed (v : Vacuum D) (ρ : State (D.V Λ)) (I W T X : Region d)
    (A : Op (D.V Λ)) (e : wt ρ (miss v Λ X * miss v Λ (I \ W)) ≤ η) :
    ‖ρ.mean (pass v Λ (W \ I) * A * pick v Λ (I ∪ W) T X) -
      ρ.mean (pass v Λ (W \ I) * A * pick v Λ (I ∪ W) T X * pass v Λ (I \ W))‖ ≤
      sqrt η * ‖A‖ := by
  let J := pick v Λ (I ∪ W) T X
  let Q := miss v Λ (I \ W)
  let F := pass v Λ (W \ I)
  have h : Commute J Q := (Commute.one_right _).sub_right (pick_pass _ _ _ _ _ _)
  have j : Projection (J*Q) := joint_proj (pick_proj _ _ _ _ _) (miss_proj _ _ _) h
  have t : J * miss v Λ X = J := pick_hit _ _ _ _ inter_subset_right
  have b : J * Q * (miss v Λ X * Q) = J * Q := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc J,(miss_commute _ _ _ _).eq,
      ← Matrix.mul_assoc,t,Matrix.mul_assoc,(miss_proj _ _ _).sq]
  have u : wt ρ (J*Q) ≤ η := (wt_under ρ j
    (joint_proj (miss_proj _ _ _) (miss_proj _ _ _) (miss_commute _ _ _ _)) b).trans e
  have l : ‖F*A‖ ≤ ‖A‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (pass_proj _ _ _).bound)
  have m := (right ρ j (F*A)).trans (mul_le_mul l (sqrt_le_sqrt u)
    (sqrt_nonneg _) (norm_nonneg _))
  rw [← Matrix.mul_assoc,show Q = 1-pass v Λ (I \ W) from rfl,Matrix.mul_sub,mul_one,
    State.mean_diff,mul_comm ‖A‖] at m
  exact m

lemma adjacent_error (v : Vacuum D) (ρ : State (D.V Λ)) (j : Local D i A) (w : W ⊆ Λ)
    (T X : Region d) (b : wt ρ (miss v Λ (W \ I)) ≤ δ) :
    ‖ρ.mean (A * pick v Λ I T X) - ρ.mean (pass v Λ (W \ I) * A * pick v Λ (I ∪ W) T X)‖ ≤
      δ * ‖A‖ := by
  have l := trim_local v ρ (j.mul (pick_local v i T X))
    (sdiff_subset.trans w : W \ I ⊆ Λ) sdiff_disjoint
  rw [left_trim v j w] at l
  exact l.trans (mul_le_mul b ((norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pick_proj _ _ _ _ _).bound))
      (norm_nonneg _) ((wt_nonneg _ (miss_proj _ _ _)).trans b))

end Rotation
end Gibbs
