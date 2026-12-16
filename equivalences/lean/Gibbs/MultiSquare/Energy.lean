import Gibbs.Watch.Guard
import Gibbs.LocalAverage.Variance

/-! # Row counting in clipped squares with arbitrary lattice centers -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Polynomial
namespace Gibbs.MultiSquare
open CkgGap Rotation Deflection LocalAverage SpatialGradient Response
open Threshold Detector Watch LevelExclusion
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B Y Z P : Op μ} {ρ : State μ}
  {R r s n ℓ w m j k l K : ℕ} {H : Sample 2} {F : Family 2} {Λ I S Q T : Region 2}
  {J c C b θ ε δ γ v t u a M L η W D N ζ β : ℝ} {x y z : Site 2} {U V : Op H.Space}
  {f : Site 2 → Op H.Space} {σ : State H.Space} {p g : ℝ[X]}

def localE (H : Sample 2) (σ : State H.Space) (s : ℕ) (x : Site 2) :=
  Rows.patch H.energy (patch H.sites s x) (σ.eval sqrt)

lemma local_nn (H : Sample 2) (σ : State H.Space) (s : ℕ) (x : Site 2) :
    0 ≤ localE H σ s x := Rows.patch_nonneg _ _ _

lemma overlap (H : Sample 2) (σ : State H.Space) (s : ℕ) (Q : Region 2) :
    ∑ x ∈ Q, localE H σ s x ≤ vol 2 s * Deflection.total H σ := by
  rw [Deflection.total,Rows.patch_full,Finset.mul_sum]
  unfold localE Rows.patch
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Rows.energy_nonneg _ _ _)
  refine le_trans ?_ (volume i.1.val s).le
  apply Nat.cast_le.mpr
  apply card_le_card
  exact fun _ j => mem_ball.mpr (near_patch.mp (mem_filter.mp j).2).2.symm

lemma count (Λ : Region 2) (x : Site 2) (s : ℕ) (t : 0 ≤ b) :
    ∑ i : Λ × Axis, (if i.1.val ∈ patch Λ s x then b else 0) ≤ 3 * vol 2 s * b := by
  rw [Fintype.sum_prod_type]
  change (∑ i : Λ, ∑ _j : Axis, if i.val ∈ patch Λ s x then b else 0) ≤ _
  simp only [sum_const,card_univ,show Fintype.card Axis = 3 by rfl,nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [←Finset.mul_sum,sum_coe_sort Λ (fun i => if i ∈ patch Λ s x then b else 0),
    ←sum_filter,sum_const,nsmul_eq_mul,←mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) t
  refine le_trans ?_ (volume x s).le
  exact Nat.cast_le.mpr (card_le_card fun _ j =>
    mem_ball.mpr (near_patch.mp (mem_filter.mp j).2).2)

end Gibbs.MultiSquare
