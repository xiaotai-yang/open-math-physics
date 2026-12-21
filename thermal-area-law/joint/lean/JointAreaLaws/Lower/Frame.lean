import JointAreaLaws.Lower.Rotations

/-!
Decoded tape coordinates. A winding parameter q is stored as a single
marker on the last m sites. An exit at q = 0 is exactly the move
implementing a register swap. The data frame is trivial off the active
prefix, including on a partly blocked neighboring tape.
-/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Equiv Finset
variable {m : ℕ} [NeZero m]

abbrev Track (m : ℕ) := Bits (2*m)

def marker (x : Track m) : Perm (Fin m) := turns m m x (2*m)

def rotation (m : ℕ) := roll (2*m) (2*m-1)

def halfTurn (m : ℕ) := rotation m ^ m

def frame (p : Phase m) (x : Track m) : Perm (Fin (2*m)) :=
  turns (2*m) 0 x (reach p) *
    match p with
    | .inl _ => 1
    | .inr q => (rotation m)⁻¹ ^ q.val

omit [NeZero m] in
theorem frame_arm {r : ℕ} (hr : r ≤ 2*m) (x : Track m) :
    frame (arm r) x = turns (2*m) 0 x r := by
  unfold frame
  rw [reach_arm hr]; exact mul_one _

omit [NeZero m] in
theorem frame_wind (q : Fin m) (x : Track m) :
    frame (wind q) x = turns (2*m) 0 x (2*m) * (rotation m)⁻¹ ^ q.val := rfl

omit [NeZero m] in
theorem frame_out (p : Phase m) (x : Track m) (i : Fin (2*m)) (h : reach p ≤ i.val) :
    frame p x i = i := by
  cases p with
  | inl r =>
    simp only [frame,reach,mul_one]
    exact turns_out _ (by exact h)
  | inr q => simp only [reach] at h; omega

omit [NeZero m] in
theorem frame_passive (p : Phase m) (x : Track m) (i : Fin (2*m)) (h : reach p ≤ i.val) :
    frame p (toggle i x) = frame p x := by
  unfold frame
  congr 1
  apply turns_congr
  intro j hj
  unfold readBit
  split
  · rename_i he
    exact Function.update_of_ne (show (⟨j,he⟩:Fin (2*m)) ≠ i by simp [Fin.ext_iff,ne_of_lt (hj.trans_le h)]) _ _
  · rfl

omit [NeZero m] in
theorem frame_first (p : Phase m) (x : Track m) (i : Fin (2*m)) (hi : i.val = 0) :
    frame p (toggle i x) = frame p x := by unfold frame; rw [turns_first x i hi]

omit [NeZero m] in
theorem marker_first (x : Track m) (i : Fin (2*m)) (hi : i.val = 0) :
    marker (toggle i x) = marker x := turns_first x i hi _

omit [NeZero m] in
theorem frame_activate (x : Track m) (i : Fin (2*m)) (h : x i = false) :
    frame (arm (i.val+1)) x = frame (arm i.val) x := by
  rw [frame_arm (by omega),frame_arm (by omega),turns,read_val,h,if_neg (by decide),mul_one]

omit [NeZero m] in
theorem frame_hop (p : Phase m) (x : Track m) {i : ℕ} (hi : i+1 < reach p)
    (hne : readBit x i ≠ readBit x (i+1)) :
    frame p (push (hop (2*m) i) x) = hop (2*m) i * frame p x := by
  unfold frame
  rw [turns_hop x (hi.trans_le (reach_le p)) hi hne]
  simp [localHop,mul_assoc]

omit [NeZero m] in
theorem marker_hop (x : Track m) {i : ℕ} (hi : i+1 < 2*m)
    (hne : readBit x i ≠ readBit x (i+1)) :
    marker (push (hop (2*m) i) x) = localHop m m i * marker x := turns_hop x hi hi hne

theorem prev_zero (m : ℕ) [NeZero m] : (finRotate m).symm 0 = endBit m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rw [← finRotate_last,Equiv.symm_apply_apply]
  exact Fin.ext (by rw [Fin.val_last,endBit_val];omega)

theorem marker_exit (x : Track m) (h : x (endBit (2*m)) = true) :
    marker x = marker (toggle (endBit (2*m)) x) * (finRotate m).symm := by
  rw [marker,marker,turns_exit x h,show 2*m-1-m=m-1 by omega,roll_full]

theorem marker_last (x : Track m) (h : x (endBit (2*m)) = true) :
    marker x 0 = endBit m := by
  rw [marker_exit x h,Perm.mul_apply,prev_zero,marker]
  let j := endBit (2*m)
  let y := toggle j x
  have he : readBit y j.val = false := by rw [read_val];simp [y,toggle,j,h]
  have ht : j.val+1 = 2*m := by unfold j; rw [endBit_val]; have := NeZero.pos m;omega
  have e : turns m m y (2*m) = turns m m y j.val := by
    apply (congrArg (turns m m y) ht.symm).trans
    rw [turns,he,if_neg (by decide),mul_one]
  rw [e]
  exact turns_out _ (by simp only [j,endBit_val];have := NeZero.pos m;omega)

theorem marker_last_iff (x : Track m) (h : x (endBit (2*m)) = true) (q : Fin m) :
    marker x q = endBit m ↔ q = 0 := by rw [← marker_last x h,Equiv.apply_eq_iff_eq]

theorem frame_link (x : Track m) : frame (arm (2*m)) x = frame (wind 0) x := by
  rw [frame_arm le_rfl,frame_wind,Fin.val_zero,pow_zero,mul_one]

theorem frame_exit (x : Track m) (h : x (endBit (2*m)) = true) (q : Fin m) :
    frame (wind q) x = frame (wind ((finRotate m).symm q)) (toggle (endBit (2*m)) x) *
      (if q = 0 then halfTurn m else 1) := by
  rw [frame_wind,frame_wind,turns_exit x h, Nat.sub_zero]
  change _ * rotation m * _ = _
  by_cases e : q = 0
  · subst q
    rw [prev_zero,Fin.val_zero,pow_zero,mul_one,if_pos rfl,halfTurn,endBit_val,mul_assoc]
    have hm : m-1+1=m := Nat.sub_add_cancel (NeZero.pos m)
    conv_rhs => rhs; rhs; arg 2; rw [← hm]
    rw [pow_succ,← mul_assoc ((rotation m)⁻¹ ^ _),inv_pow,inv_mul_cancel,one_mul]
  · rw [if_neg e,mul_one,coe_finRotate_symm_of_ne_zero e]
    have hq : q.val-1+1=q.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun k => e (Fin.ext k)))
    conv_lhs => rhs; arg 2; rw [← hq]
    rw [pow_succ',← mul_assoc, mul_assoc _ (rotation m),mul_inv_cancel,mul_one]

theorem spin_rotate {l : ℕ} [NeZero l] (p : Fin l) :
    (finRotate l)^p.val = finCycle p := by
  apply Equiv.ext; intro i
  rw [Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate]

theorem halfTurn_formula (i : Fin (2*m)) :
    (halfTurn m i).val = if i.val < m then i.val+m else i.val-m := by
  let p : Fin (2*m) := ⟨m,by have := NeZero.pos m;omega⟩
  have e : halfTurn m = (finCycle p).symm := by
    rw [halfTurn,rotation,roll_full,← spin_rotate]
    exact inv_pow _ _
  rw [e,finCycle_symm_apply]
  have hp : p.val = m := rfl
  have h := Fin.intCast_val_sub_eq_sub_add_ite i p
  split_ifs at * <;> omega

end JointAreaLaws.Lower.Tape
