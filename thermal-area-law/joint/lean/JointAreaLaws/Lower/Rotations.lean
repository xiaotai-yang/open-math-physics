import JointAreaLaws.Lower.Clock
import JointAreaLaws.Lower.Signed

/-! Rotation gauge. A particle at position i contributes a rotation of
the first i+1 data bits. In a hop all shorter rotations commute with the
moving transposition. The same calculation applies to the marker track
with an offset of one register. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Equiv
variable {l m d : ℕ}

def readBit (x : Bits l) (i : ℕ) := if h : i < l then x ⟨i,h⟩ else false

@[simp] theorem read_val (x : Bits l) (i : Fin l) : readBit x i.val = x i := dif_pos i.isLt

theorem read_hop (x : Bits l) {i : ℕ} (h : i+1 < l) :
    let y := push (hop l i) x
    readBit y i = readBit x (i+1) ∧ readBit y (i+1) = readBit x i ∧
      ∀ j, j ≠ i → j ≠ i+1 → readBit y j = readBit x j := by
  rw [changed h]
  dsimp only
  have h' : i < l := by omega
  refine ⟨?_,?_,?_⟩
  · simp [readBit,h',h]
  · simp [readBit,h',h]
  · intro j hj hk
    by_cases e : j < l
    · simp only [readBit,dif_pos e,Function.comp_apply]
      rw [swap_apply_of_ne_of_ne (by intro he; exact hj (congrArg Fin.val he))
        (by intro he; exact hk (congrArg Fin.val he))]
    · simp [readBit,e]

def localHop (m d i : ℕ) := if d ≤ i then hop m (i-d) else 1

theorem roll_step (m d i : ℕ) :
    roll m (i+1-d) = localHop m d i * roll m (i-d) := by
  by_cases h : d ≤ i
  · rw [show i+1-d = (i-d)+1 by omega,roll,localHop,if_pos h]
  · rw [show i+1-d = 0 by omega,show i-d = 0 by omega,localHop,if_neg h,one_mul]

theorem roll_comm {j i : ℕ} (hj : j < i) :
    Commute (roll m (j-d)) (localHop m d i) := by
  unfold localHop
  split
  · rename_i he
    by_cases h : d ≤ j
    · unfold hop
      split
      · rename_i h'
        unfold Commute SemiconjBy
        rw [swap_conjugate,roll_out _ (show j-d < (⟨i-d,by omega⟩ : Fin m).val by
            simp only; omega),roll_out _ (show j-d < (⟨i-d+1,h'⟩ : Fin m).val by simp only; omega)]
      · exact Commute.one_right _
    · rw [show j-d=0 by omega,roll];exact Commute.one_left _
  · exact Commute.one_right _

def turns (m d : ℕ) (x : Bits l) : ℕ → Perm (Fin m)
  | 0 => 1
  | r+1 => turns m d x r * (if readBit x r then roll m (r-d) else 1)

theorem turns_congr {x y : Bits l} {r : ℕ} (h : ∀ j < r, readBit x j = readBit y j) :
    turns m d x r = turns m d y r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [turns,turns,ih (fun j hj => h _ (by omega)),h r (by omega)]

theorem turns_comm (x : Bits l) (i : ℕ) :
    Commute (turns m d x i) (localHop m d i) := by
  suffices ∀ r ≤ i, Commute (turns m d x r) (localHop m d i) from this i le_rfl
  intro r
  induction r with
  | zero => exact fun _ => Commute.one_left _
  | succ r ih =>
    intro hr
    rw [turns]
    apply (ih (by omega)).mul_left
    split
    · exact roll_comm hr
    · exact Commute.one_left _

theorem turns_first (x : Bits l) (i : Fin l) (hi : i.val = 0) (r : ℕ) :
    turns m d (toggle i x) r = turns m d x r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [turns,turns,ih]
    by_cases e : r = 0
    · simp [e,turns,roll]
    have h : readBit (toggle i x) r = readBit x r := by
      unfold readBit
      split
      · rename_i h
        exact Function.update_of_ne (show (⟨r,h⟩:Fin l) ≠ i by simp [Fin.ext_iff,hi,e]) _ _
      · rfl
    rw [h]

theorem turns_hop (x : Bits l) {i r : ℕ} (h : i+1 < l) (hr : i+1 < r)
    (he : readBit x i ≠ readBit x (i+1)) :
    turns m d (push (hop l i) x) r = localHop m d i * turns m d x r := by
  obtain ⟨h₀,h₁,h₂⟩ := read_hop x h
  let y := push (hop l i) x
  have ht : turns m d y i = turns m d x i := turns_congr (fun j hj => h₂ j (by omega) (by omega))
  change turns m d y r = _
  induction r,hr using Nat.le_induction with
  | base =>
    have hc := (turns_comm (m := m) (d := d) x i).eq
    have hr' := roll_step m d i
    have hin : localHop m d i * localHop m d i = 1 := by
      unfold localHop hop
      split
      · split <;> simp
      · simp
    unfold y at *
    rw [turns,turns,turns,turns,ht,h₀,h₁,hr']
    cases h₃ : readBit x i <;> cases h₄ : readBit x (i+1) <;>
      simp only [h₃,h₄,Bool.false_eq_true,if_false,if_true,mul_one,← mul_assoc,hc,hin,one_mul] at *
    all_goals contradiction
  | succ j hj ih =>
    rw [turns, turns, ih, show readBit y j = readBit x j from h₂ _ (by omega) (by omega),
      mul_assoc]

theorem turns_out (x : Bits l) {r : ℕ} {i : Fin m} (h : r ≤ i.val+d) :
    turns m d x r i = i := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [turns,Perm.mul_apply]
    split
    · by_cases e : d ≤ r
      · rw [roll_out _ (by omega),ih (by omega)]
      · rw [show r-d = 0 by omega,roll,Perm.one_apply,ih (by omega)]
    · exact ih (by omega)

theorem turns_exit [NeZero l] (x : Bits l) (h : x (endBit l) = true) :
    turns m d x l = turns m d (toggle (endBit l) x) l * roll m (l-1-d) := by
  let y := toggle (endBit l) x
  have he : turns m d x (l-1) = turns m d y (l-1) := by
    apply turns_congr
    intro j hj
    unfold readBit
    split
    · rename_i hj'
      exact (Function.update_of_ne (show (⟨j,hj'⟩:Fin l) ≠ endBit l by simp [Fin.ext_iff,ne_of_lt hj]) _ _).symm
    · rfl
  have h₁ : readBit x (l-1) = true := by rw [← endBit_val (l := l),read_val,h]
  have h₂ : readBit y (l-1) = false := by
    rw [← endBit_val (l := l),read_val]; simp [y,toggle,h]
  have et (v : Bits l) : turns m d v l =
      turns m d v (l-1) * (if readBit v (l-1) then roll m (l-1-d) else 1) := by
    exact (congrArg (turns m d v) (show l = (l-1)+1 by have := NeZero.pos l; omega)).trans (turns.eq_2 _ _ _ _)
  rw [et x, he, h₁, if_pos rfl]
  change _ = turns m d y l * _
  rw [et y,h₂,if_neg (by decide),mul_one]

end JointAreaLaws.Lower.Tape
