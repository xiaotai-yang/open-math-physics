import Magnets.Pressure.Colors

/-! # Summing over all centers and returning to trace norm -/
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
open Gibbs.Response
variable {I : Region 2} {o z₀ : Site 2} {D : Energy (Bits Λ)} {α β J : ℝ} {R : ℕ}

def size (ℓ : ℕ) : ℝ := 2^area ℓ

lemma size_pos (ℓ : ℕ) : 0 < size ℓ := by unfold size;positivity

lemma all_diff (b : Source δ a s D.gibbs) (w : Scale δ a t ℓ n)
    (σ : State (Bits Λ)) (I : Region 2) :
    t * ∑ x ∈ I, diff σ D.gibbs (inside Λ ℓ x) ≤
      colors ℓ n * (4*σ.entropy D.gibbs) + I.card*(9*t^2) := by
  let f := fun x => t*diff σ D.gibbs (inside Λ ℓ x) - 9*t^2
  have k (U : Region 2) (d : Spread U ℓ n) : ∑ x ∈ U, f x ≤ 4*σ.entropy D.gibbs := by
    unfold f
    rw [sum_sub_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
    exact sub_le_iff_le_add.mpr (sparse_diff b w d σ)
  have v := assemble I f k
  unfold f at v
  rw [sum_sub_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul] at v
  exact sub_le_iff_le_add.mp v

lemma linearize (ρ σ : State (Bits Λ)) (I : Region 2) (ℓ : ℕ) (u : ℝ) :
    2*u * ∑ x ∈ I, discrepancy ℓ σ ρ x ≤
      size ℓ * ∑ x ∈ I, diff σ ρ (inside Λ ℓ x) + I.card*u^2 := by
  apply le_trans (b:=∑ x ∈ I, (size ℓ*diff σ ρ (inside Λ ℓ x) + u^2))
  · rw [Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    have h : discrepancy ℓ σ ρ x ^2 ≤ size ℓ * diff σ ρ (inside Λ ℓ x) :=
      distance σ ρ _ (size_patch _ _ _)
    linarith only [h,sq_nonneg (discrepancy ℓ σ ρ x - u)]
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]

end Magnets.Lee.Flow
