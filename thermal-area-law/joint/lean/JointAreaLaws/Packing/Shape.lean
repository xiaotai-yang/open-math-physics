import JointAreaLaws.Input.Compute

/-! Balancing the number of groups without introducing an empty final group. Some slots carry two consecutive input sites, and all other slots carry at most one. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Kernel
def span (R k : ℕ) := 3*(k+2)*R
def depth (R k n : ℕ) := (n / span R k).log2
def groups (R k n : ℕ) := ticks (depth R k n)
def capacity (R k n : ℕ) := groups R k n * span R k

structure Shape (R k n m : ℕ) : Prop where
  range : 0 < R
  size : 0 < n
  rows : 0 < m
  upper : n ≤ 2*(m*span R k)
  lower : m = 1 ∨ m*span R k ≤ n

variable {R k n m : ℕ}

theorem span_pos (k : ℕ) (h : 0 < R) : 0 < span R k := by unfold span;positivity
theorem groups_pos (R k n : ℕ) : 0 < groups R k n := ticks_pos _

theorem arrange (k : ℕ) (hr : 0 < R) (hn : 0 < n) : Shape R k n (groups R k n) := by
  have hp := span_pos k hr
  constructor
  · exact hr
  · exact hn
  · exact groups_pos _ _ _
  · have hu := Nat.lt_log2_self (n := n/span R k)
    rw [pow_succ',Nat.div_lt_iff_lt_mul hp] at hu
    rw [groups,ticks_eq,depth,← mul_assoc]
    exact hu.le
  by_cases hz : n / span R k = 0
  · left;rw [groups,ticks_eq,depth,hz];rfl
  right
  rw [groups,ticks_eq,depth]
  exact (Nat.le_div_iff_mul_le hp).mp (Nat.log2_self_le hz)

namespace Shape
variable (h : Shape R k n m)
include h

theorem room : 0 < span R k := span_pos _ h.range

theorem bound : m ≤ n := by
  rcases h.lower with e|e
  · rw [e];exact h.size
  exact (Nat.le_mul_of_pos_right _ h.room).trans e

theorem slack : n-m*span R k ≤ m*span R k := by have := h.upper;omega

theorem row_lt {i : ℕ} (hi : i < m) : i * span R k < n := by
  rcases h.lower with he|he
  · rw [show i = 0 by omega,Nat.zero_mul];exact h.size
  exact (Nat.mul_lt_mul_of_pos_right hi h.room).trans_le he

end Shape

def rank (h s : ℕ) := if s < 2*h then s/2 else s-h
def sub (h s : ℕ) : Fin 2 := if s < 2*h then ⟨s%2,by omega⟩ else 0
def label (h u : ℕ) (b : Fin 2) := if u < h then 2*u + b.val else u+h
def live (h n u : ℕ) (b : Fin 2) := (u < h ∨ b = 0) ∧ label h u b < n
instance (h n u : ℕ) (b : Fin 2) : Decidable (live h n u b) := by unfold live;infer_instance

variable {h s t u : ℕ} {b : Fin 2}

theorem label_rank (h s : ℕ) : label h (rank h s) (sub h s) = s := by
  unfold label rank sub
  split_ifs <;> first | omega | (dsimp;omega)

theorem live_rank (h : ℕ) (hs : s < n) : live h n (rank h s) (sub h s) := by
  rw [live,label_rank]
  refine ⟨?_,hs⟩
  unfold rank sub
  split <;> simp
  omega

theorem rank_label (hl : live h n u b) : rank h (label h u b) = u ∧ sub h (label h u b) = b := by
  have ht := hl.1
  unfold rank sub label
  split_ifs <;> constructor <;> first | omega | (apply Fin.ext;dsimp;omega)

theorem rank_lt (hs : s < n) {c : ℕ} (hc : n ≤ 2*c) : rank (n-c) s < c := by
  unfold rank;split <;> omega

theorem rank_distance (h : ℕ) (hst : s ≤ t+R) : rank h s ≤ rank h t+R := by
  unfold rank;split_ifs <;> omega

theorem rank_mono (h : ℕ) (hst : s ≤ t) : rank h s ≤ rank h t := rank_distance h (R := 0) hst

theorem rank_le (h s : ℕ) : rank h s ≤ s := by unfold rank;split <;> omega

theorem rank_gap (h s : ℕ) : s ≤ 2*rank h s+1 := by unfold rank;split <;> omega


end JointAreaLaws.Packing
