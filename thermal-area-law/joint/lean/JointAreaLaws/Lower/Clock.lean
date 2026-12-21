import JointAreaLaws.Lower.TapeReturn
import Mathlib.Data.Fintype.Sum

/-!
A tape for two m-bit registers. Preparations activate a left prefix. The
second part is a winding counter, carried by an actual marker in the
second register. Every stage retains the entire binary string. Idle has
weight 2m; each active stage has weight one.
-/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Finset Equiv Real

abbrev Phase (m : ℕ) := Fin (2*m+1) ⊕ Fin m
abbrev Clock (m : ℕ) := Phase m × Bits (2*m)
def arm {m : ℕ} (r : ℕ) : Phase m := Sum.inl (index (2*m+1) r)
def wind {m : ℕ} (q : Fin m) : Phase m := Sum.inr q
def idle {m : ℕ} : Clock m := (arm 0,fun _ => false)
def reach {m : ℕ} : Phase m → ℕ
  | .inl r => r.val
  | .inr _ => 2*m
def weight {m : ℕ} (c : Clock m) : ℝ := if reach c.1 = 0 then 2*m else 1

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem reach_arm {r : ℕ} (h : r ≤ 2*m) : reach (arm (m := m) r) = r := index_val (Nat.lt_succ_of_le h)

omit [NeZero m] in
@[simp] theorem reach_wind (q : Fin m) : reach (wind q) = 2*m := rfl

omit [NeZero m] in
@[simp] theorem reach_idle : reach (idle (m := m)).1 = 0 := reach_arm (Nat.zero_le _)

theorem weight_ge (c : Clock m) : 1 ≤ weight c := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  unfold weight; split <;> linarith

theorem weight_pos (c : Clock m) : 0 < weight c := zero_lt_one.trans_le (weight_ge c)

omit [NeZero m] in
theorem weight_zero (x : Bits (2*m)) : weight (arm 0,x) = 2*m := by
  simp only [weight,reach_arm (Nat.zero_le _),if_true]

omit [NeZero m] in
theorem weight_arm {r : ℕ} (hr : r ≤ 2*m) (x : Bits (2*m)) :
    weight (arm r,x) = if r = 0 then (2*m:ℝ) else 1 := by simp only [weight,reach_arm hr]

theorem weight_wind (q : Fin m) (x : Bits (2*m)) : weight (wind q,x) = 1 := by
  simp [weight,reach_wind,NeZero.ne m]

inductive Access where
  | closed
  | half
  | full
  deriving DecidableEq, Fintype

def Access.cap (m : ℕ) : Access → ℕ
  | .closed => 0
  | .half => m
  | .full => 2*m

omit [NeZero m] in
theorem Access.bound (a : Access) : a.cap m ≤ 2*m := by cases a <;> simp [cap]; omega

def Access.permits (a : Access) (c : Clock m) := reach c.1 ≤ a.cap m
instance (a : Access) (c : Clock m) : Decidable (a.permits c) := by unfold Access.permits; infer_instance

abbrev sector (a : Access) (m : ℕ) := (univ : Finset (Clock m)).filter a.permits

theorem Access.wind_iff (a : Access) (q : Fin m) (x : Bits (2*m)) :
    a.permits (wind q,x) ↔ a = .full := by
  have := NeZero.pos m
  cases a <;> simp [permits,reach_wind,cap] <;> omega

omit [NeZero m] in
theorem Access.arm_iff (a : Access) {r : ℕ} (h : r ≤ 2*m) (x : Bits (2*m)) :
    a.permits (arm r,x) ↔ r ≤ a.cap m := by rw [permits,reach_arm h]

omit [NeZero m] in
theorem reach_le (p : Phase m) : reach p ≤ 2*m := by
  cases p with
  | inl r => exact Nat.le_of_lt_succ r.isLt
  | inr q => exact le_rfl

def total (m : ℕ) : ℝ := ∑ c : Clock m,weight c

theorem total_le (m : ℕ) [NeZero m] : total m ≤ 5*m*Fintype.card (Bits (2*m)) := by
  unfold total
  have hm : 2*m ≠ 0 := by have := NeZero.pos m; omega
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type,Fin.sum_univ_succ]
  simp [weight,reach,hm]
  linarith

end JointAreaLaws.Lower.Tape
