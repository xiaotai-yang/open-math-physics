import Gibbs.Analysis.Absorb
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Two block lengths and the number of contractions -/
noncomputable section
open Real
namespace Gibbs.Planar

open Filter
variable {d R r s n j α k : ℕ} {J K C c γ ε : ℝ}

/-- Use the fine block length as parameter. The window need only run
through a cofinal sequence, by the one-radius criterion. -/
def wide (k : ℕ) := k^3
def slack (k : ℕ) := 100 * wide k
def turns (k : ℕ) := ⌈exp ((k:ℝ)^2)⌉₊
def spacing (k : ℕ) := 100*(slack k*turns k)
def window (k : ℕ) := 4*spacing k

lemma turns_pos (k : ℕ) : 0 < turns k := Nat.ceil_pos.mpr (exp_pos _)
lemma le_wide (k : ℕ) : k ≤ wide k := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _
lemma le_slack (k : ℕ) : k ≤ slack k := by unfold slack; have := le_wide k; omega
lemma le_spacing (k : ℕ) : slack k ≤ spacing k := by
  have := Nat.le_mul_of_pos_right (slack k) (turns_pos k)
  unfold spacing
  omega

lemma le_window (k : ℕ) : k ≤ window k := by
  unfold window
  have := le_slack k
  have := le_spacing k
  omega

lemma turns_le (h : 1 ≤ k) : turns k ≤ window k := by
  have := Nat.le_mul_of_pos_left (turns k) (h.trans (le_slack k))
  unfold window spacing
  omega

lemma turns_upper (k : ℕ) : (turns k:ℝ) ≤ 2*exp ((k:ℝ)^2) := by
  unfold turns
  linarith [Nat.ceil_lt_add_one (exp_pos ((k:ℝ)^2)).le,one_le_exp (sq_nonneg (k:ℝ))]

lemma window_upper (k : ℕ) : (window k:ℝ) ≤ 80000*exp (4*(k:ℝ)^2) := by
  have q : (k:ℝ) ≤ exp ((k:ℝ)^2) := by
    nlinarith [sq_nonneg ((k:ℝ)-1),add_one_le_exp ((k:ℝ)^2)]
  unfold window spacing slack wide
  push_cast
  apply le_trans (b := 4*(100*(100*exp ((k:ℝ)^2)^3*(2*exp ((k:ℝ)^2)))))
  · gcongr
    exact turns_upper k
  · apply le_of_eq
    rw [←exp_nat_mul]
    rw [show (4:ℝ)*(k:ℝ)^2 = 3*(k:ℝ)^2+(k:ℝ)^2 by ring, exp_add]
    norm_num
    ring


end Gibbs.Planar
