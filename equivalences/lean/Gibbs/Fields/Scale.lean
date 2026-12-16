import Gibbs.Fields.Estimate

/-! # Doubly exponential decay absorbs every fixed exponential growth rate -/
noncomputable section
open Finset Filter Gibbs.Continuation
open scoped Topology Classical
namespace Gibbs.Fields
variable {α ι : Type} [Fintype α] {wt : α → ℝ} {b c : α → ι → Bool}
  {A S : Finset ι} {i : ι} {K δ C B p q : ℝ} {z : ℂ} {m n : ℕ}
lemma dominates (l : 0 ≤ q) (t : q < 1) (i : 0 < C) (y : 0 < p) (n : ℕ) :
    ∃ k : ℕ, C * (n^k:ℕ) * q^(2^k:ℕ) ≤ p := by
  let u := (1+q)/2
  have v : q ≤ u := by unfold u;linarith
  have b : 0 < u := by unfold u;linarith
  have d : u < 1 := by unfold u;linarith
  let c := -Real.log u
  have o : 0 < c := neg_pos.mpr (Real.log_neg b d)
  obtain ⟨A,h,a⟩ := bound_from_card (d := n) i o 1
  obtain ⟨k,f⟩ := exp_eventually_small h (half_pos o) y
  have j : n^k ≤ (2*(1*(2^k))+1)^n := by
    apply (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans
    rw [pow_right_comm]
    exact Nat.pow_le_pow_left (by omega) _
  refine ⟨k,le_trans ?_ ((a _ _ j).trans (f _ Nat.lt_two_pow_self.le))⟩
  have e : Real.exp (-c*((2^k:ℕ):ℝ)) = u^(2^k:ℕ) := by
    rw [mul_comm,Real.exp_nat_mul,show -c = Real.log u by simp [c],Real.exp_log b]
  rw [e]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) i.le)
    (pow_le_pow_left₀ l v _) (by positivity) (by positivity)

theorem scales (l : 0 ≤ q) (t : q < 1) (i : 0 < C) (y : 0 < p)
    (n D : ℕ) (a : 0 < D) (g : ℕ → ℕ) (b : ∀ k, g k ≤ D*n^k) :
    ∃ k : ℕ, 2*(g k:ℝ)*(C*q^(2^k:ℕ)/p) ≤ 1 := by
  obtain ⟨k,h⟩ := dominates l t (show 0 < 2*(D:ℝ)*C by positivity) y n
  refine ⟨k,?_⟩
  rw [← mul_div_assoc,div_le_one y]
  have z := Nat.cast_le (α := ℝ) |>.mpr (b k)
  rw [Nat.cast_mul] at z
  have r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 2))
    (show 0 ≤ C*q^(2^k:ℕ) by positivity)
  exact r.trans (le_trans (le_of_eq (by ring)) h)

end Gibbs.Fields
