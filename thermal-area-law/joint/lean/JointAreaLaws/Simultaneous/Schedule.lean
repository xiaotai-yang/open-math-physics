import JointAreaLaws.Interlace.Install

/-! Cover all distances below the crossover by a finite list of lead lengths. Choosing a channel rounds the requested distance upward by at most one temperature unit. -/
noncomputable section
namespace JointAreaLaws.Simultaneous
open Real Finset Gibbs Matrix CkgGap Equiv Scales
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {B : ℝ} {r a q : ℕ}

def horizon (B : ℝ) := Scales.cutoff * B * log B
def minimum := max limit (1/Scales.cutoff)

theorem minimum_pos : 0 < minimum := limit_pos.trans_le (le_max_left _ _)
theorem enough (h : minimum ≤ B) : limit ≤ B := (le_max_left _ _).trans h
theorem at_least (h : minimum ≤ B) : 1 ≤ B := by linarith [limit_two (enough h)]

theorem cut_small : Scales.cutoff ≤ 1 := by
  rw [Scales.cutoff,div_le_iff₀ (by have := slope_pos;positivity),one_mul]
  have hp : 2 ≤ π := by linarith [Real.one_le_pi_div_two]
  unfold Scales.slope
  have ht := mul_le_mul hp factor_one (by norm_num) pi_pos.le
  linarith

theorem floor_ge (h : minimum ≤ B) : 1 ≤ horizon B := by
  have ht := (div_le_iff₀' cutoff_pos).mp ((le_max_right _ _).trans h)
  exact one_le_mul_of_one_le_of_one_le ht (limit_raw (enough h))

abbrev Color (B : ℝ) := Fin (Interlace.count B)
def reach (B : ℝ) (i : Color B) := min ⌊horizon B⌋₊ ⌊(i.val+1:ℕ)*B⌋₊

theorem at_pos (h : minimum ≤ B) (i : Color B) : 1 ≤ reach B i := by
  apply le_min
  · exact Nat.le_floor (by simpa using floor_ge h)
  exact Nat.le_floor (by
    push_cast
    exact one_le_mul_of_one_le_of_one_le (by simp) (at_least h))

theorem at_le (h : minimum ≤ B) (i : Color B) : (reach B i:ℝ) ≤ horizon B :=
  (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (zero_le_one.trans (floor_ge h)))

theorem cover (h : minimum ≤ B) (hr : (r:ℝ) ≤ horizon B) :
    ∃ i : Color B,r ≤ reach B i ∧ (reach B i:ℝ) ≤ r+B := by
  have hb := minimum_pos.trans_le h
  have ht := limit_raw (enough h)
  have hv : (r:ℝ)/B ≤ log B :=
    (div_le_iff₀ hb).mpr <| hr.trans (by unfold horizon;linarith [mul_le_mul_of_nonneg_right cut_small (mul_nonneg hb.le (by linarith : 0 ≤ log B))])
  have hu : log B < (Interlace.count B:ℝ) := by
    linarith [Interlace.count_low B,log_le_log hb (by linarith : B ≤ 2+B)]
  let i : Color B := ⟨⌊(r:ℝ)/B⌋₊,by
    exact_mod_cast ((Nat.floor_le (by positivity : 0 ≤ (r:ℝ)/B)).trans hv).trans_lt hu⟩
  have hx : (r:ℝ) < (i.val+1:ℕ)*B :=
    (div_lt_iff₀ hb).mp (by push_cast;exact Nat.lt_floor_add_one _)
  have hy : (i.val:ℝ)*B ≤ r := (le_div_iff₀ hb).mp (Nat.floor_le (by positivity))
  refine ⟨i,le_min (Nat.le_floor hr) (Nat.le_floor hx.le),?_⟩
  apply (Nat.cast_le.mpr (min_le_right _ _)).trans
  apply (Nat.floor_le (by positivity : 0 ≤ ((i.val+1:ℕ):ℝ)*B)).trans
  push_cast;linarith


end JointAreaLaws.Simultaneous
