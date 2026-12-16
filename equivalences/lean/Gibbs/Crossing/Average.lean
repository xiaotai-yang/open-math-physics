import Gibbs.Crossing.Collar

/-! # One of n concentric cuts costs at most the average volume increment -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Crossing
open Contraction Recovery Separation
variable {d R r s m n α ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C b u v ε δ W t : ℝ}

lemma increment {n : ℕ} (p : 0 < n) (f : ℕ → ℝ) (u : 0 ≤ f 0) :
    ∃ j < n, f (j+1)-f j ≤ f n/n := by
  have q : (0:ℝ) < n := Nat.cast_pos.mpr p
  by_contra! g
  have h := sum_lt_sum_of_nonempty (show (range n).Nonempty from ⟨0,mem_range.mpr p⟩)
    (fun j h => g j (mem_range.mp h))
  rw [sum_range_sub,sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ q.ne'] at h
  linarith

lemma select {D : Interaction d} (p : RangeOn Λ D R) (q : Incident Λ D J) (w : 0 ≤ J)
    (z : 0 < n) (I : Region d) (s : ℕ) :
    ∃ k, s ≤ k ∧ k ≤ s+n*R ∧ cutMass Λ (hood Λ I k) D ≤
      J * (((hood Λ I (s+n*R)).card:ℝ) / n) := by
  let f (j : ℕ) := ((hood Λ I (s+j*R)).card:ℝ)
  obtain ⟨j,h,g⟩ := increment z f (Nat.cast_nonneg _)
  refine ⟨s+j*R,Nat.le_add_right _ _,Nat.add_le_add_left
    (Nat.mul_le_mul_right _ h.le) _,(pay p q I _).trans ?_⟩
  have e : s+j*R+R = s+(j+1)*R := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left g w

end Gibbs.Crossing
