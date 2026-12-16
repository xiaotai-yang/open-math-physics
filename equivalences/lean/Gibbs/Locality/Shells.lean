import Gibbs.Locality.Weighted

/-!
# Telescoping concentric open restrictions

There are only finitely many nonzero shells in any volume. All estimates
below are uniform in the number of shells.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {d : ℕ} {Λ : Region d} {x : Λ} {C c M : ℝ} {L : Generator (Bits Λ)}

def Shells (C c : ℝ) (x : Λ) (L : Generator (Bits Λ)) :=
  ∃ (N : ℕ) (U : ℕ → Generator (Bits Λ)), L = ∑ n ∈ range N, U n ∧
    ∀ n, ActsOn (hood Λ {x.val} n) (U n) ∧ ‖U n‖ ≤ C * exp (-c*n)

def shellCost (M C c : ℝ) := M + C * (1 + exp c)

lemma shellCost_pos (hM : 0 < M) (hC : 0 ≤ C) (c : ℝ) : 0 < shellCost M C c := by
  unfold shellCost
  positivity

theorem shells_of_approximants (P : ℕ → Generator (Bits Λ)) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (h : ∀ n, ActsOn (hood Λ {x.val} n) (P n))
    (b : ‖P 0‖ ≤ M) (p : ∀ n : ℕ, ‖L - P n‖ ≤ C * exp (-c*n)) (z : ∃ n, P n = L) :
    Shells (shellCost M C c) c x L := by
  let U : ℕ → Generator (Bits Λ)
    | 0 => P 0
    | n+1 => P (n+1) - P n
  obtain ⟨N,e⟩ := z
  refine ⟨N+1,U,?_,?_⟩
  · rw [sum_range_succ']
    change L = ∑ n ∈ range N, (P (n+1) - P n) + P 0
    rw [sum_range_sub, sub_add_cancel, e]
  · rintro (_|n)
    · refine ⟨h 0,b.trans ?_⟩
      rw [Nat.cast_zero, mul_zero, exp_zero, mul_one, shellCost]
      exact le_add_of_nonneg_right (by positivity)
    · refine ⟨(h _).sub ((h n).weaken (hood_mono (Nat.le_succ n))),?_⟩
      change ‖P (n+1) - P n‖ ≤ _
      apply (norm_sub_le_norm_sub_add_norm_sub _ L _).trans
      rw [norm_sub_rev _ L]
      apply (add_le_add (p (n+1)) (p n)).trans
      have k : exp (-c * n) = exp c * exp (-c * ((n+1:ℕ):ℝ)) := by
        rw [← exp_add]
        congr 1
        push_cast
        ring
      rw [k, shellCost]
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hM : C * (1 + exp c) ≤ M + C * (1 + exp c)) (exp_nonneg _))
      exact le_of_eq (by ring)

lemma hood_ball (Λ : Region d) (x : Site d) (n : ℕ) :
    hood Λ {x} n ⊆ ball x n := by
  intro y hy
  obtain ⟨_,a,k,h⟩ := mem_hood.mp hy
  rw [mem_singleton.mp k] at h
  exact mem_ball.mpr h

end Gibbs
