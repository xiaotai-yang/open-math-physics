import JointAreaLaws.Device.Weights

/-! Local occupancy and validity costs. A data word which is not being
moved is seen exactly. Otherwise we pay its slot budget. -/
noncomputable section
namespace JointAreaLaws.Device
open Finset Matrix Gibbs Real Tree Clock
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ}

def outer : Vertex m n → Prop
  | .inl _ => False
  | .inr _ => True

instance (i : Vertex m n) : Decidable (outer i) := by cases i <;> simp [outer] <;> infer_instance

def flag (x : Record m) : Bool := (x 0).1
def bit (b : Bool) : ℝ := if b then 1 else 0

theorem bit_nn (b) : 0 ≤ bit b := by unfold bit;split <;> norm_num
theorem bit_le (b) : bit b ≤ 1 := by unfold bit;split <;> norm_num

def full (x : Record m) : Bool := decide (x ≠ empty m)
def coded (z : Raw R m n) := (gauge z.1 z.2).1

def faults (x : Book R m n) := ∑ i,budget i.2*defects i.2 (x i)
def copies (x : Book R m n) := ∑ i : Slot R m n, if outer i.2 then bit (flag (x i)) else 0
def marked (x : Book R m n) (e : Joint R m n) :=
  flag (x (up e)) && flag (x (down e))
def congestion (x : Book R m n) := ∑ e : Joint R m n, jamWeight e.2 * bit (marked x e)
def blocked (x : Book R m n) := ∑ e : Joint R m n,
    jamWeight e.2 * bit (full (x (up e)) && full (x (down e)))

def soft (h : ℝ) (x : Book R m n) := h*(faults x + copies x) + 2*congestion x

def faultAt (i : Slot R m n) (z : Raw R m n) := defects i.2 (coded z i) + damaged i z

def faultTotal (z : Raw R m n) := ∑ i,budget i.2 * faultAt i z

theorem fault_eq (z : Raw R m n) : faultTotal z = faults (coded z) + disturbed z := by
  simp only [faultTotal,faultAt,mul_add,sum_add_distrib,faults,disturbed]

theorem fault_nn (i : Slot R m n) (z : Raw R m n) : 0 ≤ faultAt i z :=
  add_nonneg (defects_nn _ _) (damage_nn _ _)

omit [DecidableEq R] in
theorem faults_nn (x : Book R m n) : 0 ≤ faults x := sum_nonneg fun _ _ =>
  mul_nonneg (budget_pos _).le (defects_nn _ _)

omit [DecidableEq R] in
theorem copies_nn (x : Book R m n) : 0 ≤ copies x := sum_nonneg fun i _ =>
  by split;exact bit_nn _;exact le_rfl

omit [DecidableEq R] in
theorem extra_as_sum (x : Book R m n) :
    extra (alphabet m) x = ∑ i : Slot R m n, if outer i.2 then bit (full (x i)) else 0 := by
  rw [extra,Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_vertices,away]
  simp only [outer,storage,port,external,if_true,if_false,sum_const_zero,zero_add,
    bit,full,empty,decide_eq_true_eq,ne_eq,ite_not]
  congr 1

theorem unchanged_record {i : Slot R m n} {z : Raw R m n} (h : ¬noisy i z.1) :
    coded z i = z.2.1 i :=
  gauge_record (fun e he => of_not_not fun ht => h ⟨e,he,ht⟩) _

theorem flag_correct {x : Record m} {v : Vertex m n} (h : accepts (alphabet m) v x) :
    flag x = full x := by
  rcases h with h|⟨i,h,_⟩
  · rw [h];simp [flag,full,empty,alphabet]
  rw [← h,full,show decide ((alphabet m).code i ≠ empty m) = true from
    decide_eq_true ((alphabet m).ne i)]
  rfl

theorem equality_or_paid (z : Raw R m n) (i : Slot R m n) :
    (coded z i = z.2.1 i ∧ accepts (alphabet m) i.2 (z.2.1 i)) ∨ 1 ≤ faultAt i z := by
  by_cases h : noisy i z.1
  · right;rw [faultAt,damaged,if_pos h];linarith [defects_nn i.2 (coded z i)]
  have he := unchanged_record h
  by_cases ha : accepts (alphabet m) i.2 (z.2.1 i)
  · exact Or.inl ⟨he,ha⟩
  right;rw [faultAt,he];exact (defects_ge ha).trans (le_add_of_nonneg_right (damage_nn _ _))

theorem flag_paid (z : Raw R m n) (i : Slot R m n) :
    flag (coded z i) = full (z.2.1 i) ∨ 1 ≤ faultAt i z :=
  (equality_or_paid z i).imp_left fun h => by rw [h.1,flag_correct h.2]

theorem bit_cost {a b : Bool} {u : ℝ} (hu : 0 ≤ u) (h : a = b ∨ 1 ≤ u) :
    |bit a - bit b| ≤ u := by
  rcases h with rfl|h
  · simpa using hu
  exact abs_le.mpr (by constructor <;> linarith [bit_nn a,bit_nn b,bit_le a,bit_le b])

omit [DecidableEq R] in
theorem raw_count {x : Book R m n} (hn : 2^m ≤ n+1) :
    extra (alphabet m) x ≤ copies x + faults x := by
  rw [extra_as_sum,copies,faults,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he : |bit (flag (x i)) - bit (full (x i))| ≤ defects i.2 (x i) := by
    apply bit_cost (defects_nn _ _)
    by_cases h : accepts (alphabet m) i.2 (x i)
    · exact Or.inl (flag_correct h)
    exact Or.inr (defects_ge h)
  have h := le_mul_of_one_le_left (defects_nn i.2 (x i)) (budget_one hn i.2)
  split <;> linarith [(abs_le.mp he).1,defects_nn i.2 (x i)]

theorem decoded_count (z : Raw R m n) (hn : 2^m ≤ n+1) :
    |copies (coded z) - extra (alphabet m) z.2.1| ≤ faultTotal z := by
  rw [extra_as_sum,copies,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have ht := bit_cost (fault_nn i z) (flag_paid z i)
  have hs := le_mul_of_one_le_left (fault_nn i z) (budget_one hn i.2)
  split
  · exact ht.trans hs
  rw [sub_zero,abs_zero];exact (fault_nn _ _).trans hs

theorem trial_fault (z : Raw R m n) (ht : proper (alphabet m) z.2.1) :
    faults (coded z) ≤ 2*(m+1:ℝ)*disturbed z := by
  rw [faults,disturbed,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (2*(m+1:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (budget_pos _).le
  rw [damaged]
  split
  · rw [mul_one];exact defects_le _ _
  rename_i h
  rw [unchanged_record h,defects_zero (ht i),mul_zero]

end JointAreaLaws.Device
