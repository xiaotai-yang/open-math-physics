import JointAreaLaws.Packing.Slot

/-! Exact intervals of original sites assigned to a group. The two endpoints are computable using integer arithmetic. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {R k n m s t : ℕ}

def cut (R k n m i : ℕ) :=
  min n (i * span R k + min (i * span R k) (extra R k n m))

def row (R k n m s : ℕ) := rank (extra R k n m) s / span R k

@[simp] theorem cut_zero (R k n m : ℕ) : cut R k n m 0 = 0 := by simp [cut]
theorem cut_le (R k n m i : ℕ) : cut R k n m i ≤ n := min_le_left ..

theorem cut_mono (R k n m : ℕ) : Monotone (cut R k n m) := by
  intro i j hij
  have he := Nat.mul_le_mul_right (span R k) hij
  unfold cut;omega

theorem cut_iff {s : ℕ} (hs : s < n) (i : ℕ) :
    cut R k n m i ≤ s ↔ i * span R k ≤ rank (extra R k n m) s := by
  unfold cut rank;split <;> omega

theorem cut_end (R k n m : ℕ) (h : Shape R k n m) : cut R k n m m = n := by
  have hu := h.upper
  unfold cut extra;omega

theorem cut_diff (R k n m i : ℕ) :
    cut R k n m (i+1) - cut R k n m i ≤ 2 * span R k := by
  unfold cut;rw [Nat.succ_mul];omega

namespace Shape
variable (h : Shape R k n m)

theorem row_of (s : Fin n) : row R k n m s.val = (h.place s).1.val := by
  rw [row,← h.number, mul_comm _ (span R k),Nat.mul_add_div h.room,
    Nat.div_eq_of_lt (offset_lt _),Nat.add_zero]

include h in
theorem row_used {g : Fin m} {x : Local R k} (hs : used n g x) :
    row R k n m (source n g x) = g.val := by
  have he := h.row_of ⟨source n g x,hs.2⟩
  rw [h.back hs] at he; exact he

theorem interval (s : Fin n) (g : Fin m) :
    (h.place s).1 = g ↔ cut R k n m g ≤ s.val ∧ s.val < cut R k n m (g.val+1) := by
  rw [Fin.ext_iff,← h.row_of,← not_le (a := cut _ _ _ _ _),cut_iff s.isLt,cut_iff s.isLt,
    ← Nat.le_div_iff_mul_le h.room,← Nat.le_div_iff_mul_le h.room]
  unfold row;omega

include h
theorem strict (g : Fin m) : cut R k n m g.val < cut R k n m (g.val+1) := by
  rcases h.lower with he|he
  · rw [show g.val = 0 by omega,cut_zero,show 0+1=m by omega,cut_end _ _ _ _ h];exact h.size
  have hu := Nat.mul_le_mul_right (span R k) g.isLt
  have hp := h.room
  have hh : g.val*span R k+min (g.val*span R k) (extra R k n m) < n := by
    unfold extra;rw [Nat.succ_mul] at hu;omega
  unfold cut;rw [Nat.succ_mul];omega

theorem row_iff {s : ℕ} (hs : s < n) {g : ℕ} :
    row R k n m s = g ↔ cut R k n m g ≤ s ∧ s < cut R k n m (g+1) := by
  rw [← not_le (a := cut _ _ _ _ _),cut_iff hs,cut_iff hs,
    ← Nat.le_div_iff_mul_le h.room,← Nat.le_div_iff_mul_le h.room]
  unfold row;omega

end Shape


end JointAreaLaws.Packing
