import JointAreaLaws.Fold.Store

/-! From a bound on the encoded length to a bound on the common exponent and back. The dimensions are allowed to vary with the input. -/
noncomputable section
namespace JointAreaLaws.Fold
open Bits Code Finset Gibbs Matrix Real Numeric
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Numeric
variable {J : Type} [Fintype J] {p m q : ℕ} {x : Block J} {e : Code.Order J}

theorem signed_length (z : ℤ) : (bits z).length = 2*z.natAbs.size+2 := by
  rw [int_bits,bit_pair,List.length_append,bit_bool,digits_count,List.length_singleton];omega

theorem in_table {A X : Type} [Fintype X] (e : Code.Order X) (f : X → A) (x : X) :
    f x ∈ Code.table e f :=
  List.mem_ofFn.mpr ⟨e x,by simp⟩

theorem safe_of_length (h : (bits (Code.pack e x)).length ≤ m) : Safe m (2^m) x := by
  rw [Code.pack,pair_length] at h
  constructor
  · intro i j
    have ha := item_length (in_table e (fun i => Code.table e (x.digits i)) i)
    have hb := item_length (in_table e (x.digits i) j)
    change (bits (Code.table e (x.digits i))).length ≤ (bits (rows e e x.digits)).length at ha
    change (bits x.power).length+(bits (rows e e x.digits)).length ≤ m at h
    rw [pair_length,signed_length,signed_length] at hb
    have hr : (x.digits i j).1.natAbs < 2^m := Nat.size_le.mp (by omega)
    have hi : (x.digits i j).2.natAbs < 2^m := Nat.size_le.mp (by omega)
    have hh : (Digit.height (x.digits i j):ℝ) ≤ 2^m := by
      exact_mod_cast (max_le hr.le hi.le)
    exact (Digit.norm_le _).trans (by linarith [show (0:ℝ) ≤ 2^m by positivity])
  change x.power.natAbs ≤ 2^m
  change (bits x.power).length+(bits (rows e e x.digits)).length ≤ m at h
  rw [signed_length] at h
  exact (Nat.size_le.mp (by omega : x.power.natAbs.size ≤ m)).le

theorem data_length {A X : Type} [Fintype X] [Format A] (e : Code.Order X) (f : X → A)
    (h : ∀ x,(bits (f x)).length ≤ m) :
    (bits (Code.table e f)).length ≤ Fintype.card X*(m+1)+1 := by
  apply le_trans (length_le _ (a := m) ?_)
  · simp [Code.table]
  intro a ha;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha;exact h _

def space (c m q : ℕ) := 2*q.size+2 + (c*(c*(4*m+17)+2)+1)

theorem Safe.length (h : Safe m q x) (e : Code.Order J) :
    (bits (Code.pack e x)).length ≤ space (Fintype.card J) m q := by
  rw [Code.pack,pair_length]
  change (bits x.power).length + (bits (rows e e x.digits)).length ≤ _
  rw [signed_length]
  apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size h.power)) _)
  have hd (i j : J) : (bits (x.digits i j)).length ≤ 4*m+16 := by
    have ht := h.digits.digit i j
    rw [Digit.height] at ht
    have hu := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : m+2 < m+3)
    have ha := Nat.size_le.mpr ((max_le_iff.mp ht).1.trans_lt hu)
    have hb := Nat.size_le.mpr ((max_le_iff.mp ht).2.trans_lt hu)
    rw [pair_length,signed_length,signed_length];omega
  exact data_length e (fun i => Code.table e (x.digits i)) fun i =>
    data_length e _ (hd i)

omit [Fintype J] in
theorem Safe.raise (h : Safe m q x) (hu : m ≤ p) : Safe p q x :=
  ⟨fun i j => (h.digits i j).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) hu) (by norm_num)),h.power⟩


end JointAreaLaws.Fold
