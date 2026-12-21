import JointAreaLaws.Device.Contact

/-! The softer diagonal tests pay for malformed records, auxiliary
entropy and blocked transfers. They are allowed a small nonzero
expectation on the trial input. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Gibbs Real Finset Tree Clock
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000
variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ} {h : ℝ}

def faultsIn (x : Book R m n) :=
  ∑ r, ∑ i : Fin (n+1),if (alphabet m).faulty (bank x r i) then (1:ℝ) else 0

def number (z : Raw R m n) := extra (alphabet m) z.2.1 + waste z
def numberOut (z : Raw R m n) := extra (alphabet m) (coded z) + waste z

omit [DecidableEq R] in
theorem faultsIn_nn (x : Book R m n) : 0 ≤ faultsIn x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem overhead_nn (z : Raw R m n) : 0 ≤ overhead z :=
  (disturb_nn _).trans (disturb_le _)

theorem faultsIn_le (z : Raw R m n) : faultsIn z.2.1 ≤ faultTotal z := by
  rw [faultsIn,← Fintype.sum_prod_type']
  let p := fun x : R × Fin (n+1) => bankSlot (m := m) x.1 x.2
  have hi : Function.Injective p := by
    rintro ⟨r,i⟩ ⟨s,j⟩ he
    have ht : r = s := congrArg (fun v : Slot R m n => v.1) he
    subst s
    exact Prod.ext rfl (bank_inj _ he)
  apply Lower.Tape.sum_embed p (fun i => mul_nonneg (budget_pos _).le (fault_nn _ _))
    (fun _ _ => mem_univ _) hi.injOn
  intro x _
  change _ ≤ 1*faultAt (p x) z
  rw [one_mul]
  split
  · rename_i h
    rcases equality_or_paid z (p x) with he|he
    · exact ((accepts_storage _ _ _).mp he.2 h).elim
    exact he
  exact fault_nn _ _

theorem soft_lower (z : Raw R m n) (hn : 2^m ≤ n+1) (hh : 1 ≤ h) :
    (1+h)*faultsIn z.2.1 + h*(number z + numberOut z) + 2*blocked z.2.1 + faultTotal z ≤
      soft (24*h) (coded z) + 24*h*overhead z := by
  have h₁ := raw_count (x := coded z) hn
  have h₂ := (abs_le.mp (decoded_count z hn)).1
  have h₃ := (abs_le.mp (blocked_close z)).1
  have h₄ := waste_le hn z
  have h₅ := faultsIn_le z
  have h₆ := disturb_le z
  have h₇ := faults_nn (coded z)
  have h₈ := copies_nn (coded z)
  have h₉ := overhead_nn z
  have ht : 0 ≤ faultTotal z := by rw [fault_eq];exact add_nonneg h₇ (disturb_nn _)
  have hp : 0 ≤ h := by linarith
  have hj : h*faultTotal z ≤ h*faults (coded z) + h*overhead z := by
    rw [fault_eq,mul_add];exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₆ hp)
  unfold soft number numberOut
  linarith [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hp,
    mul_le_mul_of_nonneg_left h₄ hp,mul_le_mul_of_nonneg_left h₅ hp,
    mul_le_mul_of_nonneg_right hh ht,mul_nonneg hp h₇,mul_nonneg hp h₈,mul_nonneg hp h₉]

theorem soft_trial (z : Raw R m n) (hn : 2^m ≤ n+1) (hh : 1 ≤ h)
    (hx : proper (alphabet m) z.2.1) :
    soft (24*h) (coded z) + faultTotal z ≤
    24*h*extra (alphabet m) z.2.1 + 2*blocked z.2.1 + 200*h*(m+1:ℝ)*overhead z := by
  have he := (trial_fault z hx).trans (mul_le_mul_of_nonneg_left (disturb_le z) (by positivity))
  have hp : 0 ≤ h := by linarith
  have ha := (abs_le.mp (decoded_count z hn)).2
  have hb := (abs_le.mp (blocked_close z)).2
  have ho : 0 ≤ overhead z := overhead_nn z
  have hm : 0 ≤ (m:ℝ)*overhead z := mul_nonneg (by positivity) ho
  have hf : faultTotal z ≤ 3*(m+1:ℝ)*overhead z := by
    rw [fault_eq];linarith [disturb_le z]
  unfold soft
  linarith [mul_le_mul_of_nonneg_left he hp,mul_le_mul_of_nonneg_left ha hp,
    mul_le_mul_of_nonneg_left hf hp,mul_le_mul_of_nonneg_right hh (add_nonneg hm ho),
    mul_nonneg hp hm,mul_nonneg hp ho]

end JointAreaLaws.Device
