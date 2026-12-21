import JointAreaLaws.Lower.Deviation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Basic

/-! Binary exclusion tapes. Permutations act on the physical positions,
and configurations are pulled back by the inverse permutation. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Finset Equiv

abbrev Bits (l : ℕ) := Fin l → Bool

variable {l : ℕ}

def hop (l i : ℕ) : Perm (Fin l) :=
  if h : i+1 < l then Equiv.swap ⟨i,by omega⟩ ⟨i+1,h⟩ else 1

def roll (l : ℕ) : ℕ → Perm (Fin l)
  | 0 => 1
  | i+1 => hop l i * roll l i

def push (p : Perm (Fin l)) : Perm (Bits l) where
  toFun x := x ∘ p.symm
  invFun x := x ∘ p
  left_inv x := by ext; simp
  right_inv x := by ext; simp

@[simp] theorem push_one (x : Bits l) : push 1 x = x := rfl
theorem push_mul (p q : Perm (Fin l)) (x : Bits l) :
    push (p*q) x = push p (push q x) := rfl

theorem hop_inv (l i : ℕ) : (hop l i).symm = hop l i := by
  unfold hop; split <;> simp

theorem roll_first [NeZero l] (i : Fin l) : roll l i.val 0 = i := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    change roll l (i+1) 0 = _
    rw [roll,Perm.mul_apply,ih (by omega),hop,dif_pos hi,swap_apply_left]

theorem roll_out (r : ℕ) {i : Fin l} (h : r < i.val) : roll l r i = i := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [roll,Perm.mul_apply,ih (by omega),hop]
    split
    · apply swap_apply_of_ne_of_ne <;> intro e <;> have := congrArg Fin.val e <;>
        simp only at this <;> omega
    · rfl

theorem roll_inside (r : ℕ) (hr : r < l) {i : Fin l} (hi : 0 < i.val) (h : i.val ≤ r) :
    (roll l r i).val = i.val-1 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [roll,Perm.mul_apply,hop,dif_pos hr]
    by_cases e : i.val = r+1
    · rw [roll_out _ (by omega),show i = (⟨r+1,hr⟩:Fin l) by exact Fin.ext e,swap_apply_right]
      rfl
    have ht := ih (by omega) (by omega)
    rw [swap_apply_of_ne_of_ne] <;> first | exact ht | intro he; have := congrArg Fin.val he; simp only at this; omega

theorem roll_full [NeZero l] : roll l (l-1) = (finRotate l).symm := by
  apply Equiv.ext; intro i
  by_cases h : i = 0
  · subst i
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne l)
    rw [show n+1-1=n by omega]
    exact (roll_first (Fin.last n)).trans ((finRotate _).eq_symm_apply.mpr finRotate_last).symm
  · apply Fin.ext
    rw [coe_finRotate_symm_of_ne_zero h]
    have h0 : 0 < i.val := Nat.pos_of_ne_zero (fun e => h (Fin.ext e))
    exact roll_inside _ (by omega) h0 (by omega)

def toggle (i : Fin l) : Perm (Bits l) where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by simp
  right_inv x := by simp

def reset (i : Fin l) (b : Bool) (x : Bits l) := Function.update x i b

theorem reset_eq (i : Fin l) (b : Bool) (x : Bits l) :
    reset i b x = if x i = b then x else toggle i x := by
  by_cases h : x i = b
  · rw [if_pos h,← h,reset,Function.update_eq_self]
  · rw [if_neg h]
    have e : b = !x i := by cases hx : x i <;> cases b <;> simp_all
    rw [e];rfl

theorem push_reset (p : Perm (Fin l)) (i : Fin l) (b : Bool) (x : Bits l) :
    push p (reset i b x) = reset (p i) b (push p x) := by
  funext j
  simp [push,reset,Function.update_apply,Equiv.symm_apply_eq]

theorem changed {i : ℕ} (h : i+1 < l) (x : Bits l) :
    push (hop l i) x = x ∘ Equiv.swap (⟨i,by omega⟩:Fin l) ⟨i+1,h⟩ := by
  change x ∘ (hop l i).symm = _
  rw [hop_inv,hop,dif_pos h]

theorem same_hop {i : ℕ} (h : i+1 < l) (x : Bits l)
    (e : x ⟨i,by omega⟩ = x ⟨i+1,h⟩) : push (hop l i) x = x := by
  rw [changed h]
  funext j
  by_cases hj : j = (⟨i,by omega⟩:Fin l)
  · subst j; simp [← e]
  by_cases hj' : j = (⟨i+1,h⟩:Fin l)
  · subst j; simp [e]
  simp [swap_apply_of_ne_of_ne hj hj']

end JointAreaLaws.Lower.Tape
