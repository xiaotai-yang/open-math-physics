import JointAreaLaws.Scales.Budget
import JointAreaLaws.Scales.Length

/-! Summing the perturbation budget of all the control wires. -/
noncomputable section
namespace JointAreaLaws.Scales
open Real Finset Tree Clock Router Plan
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m n : ℕ} {K t : ℝ}

namespace Parameters
variable (H : Parameters m n K t)
include H

theorem congestion :
    Floor.mulRate m (clock K) + 2*laneCount*activity K ≤ 3*K^6007 := by
  have hk := H.pos
  have hl : (laneCount:ℝ) ≤ K := by linarith [H.lanes]
  rw [activity]
  linarith [H.rate,H.pow 2002 6007 (by decide),
    mul_le_mul_of_nonneg_right hl (pow_pos hk 6006).le]

theorem path_fee :
    Cells.Paths.fee laneCount (reserve K) (Floor.mulRate m (clock K)) (activity K) (thermal K)
      ≤ 3/K^900 := by
  have hk := H.pos
  have ha : 24*reserve K*Floor.mulRate m (clock K) ≤ 1/K^900 := by
    rw [reserve]
    calc
      _ ≤ 24*(1/K^3500)*K^2002 := mul_le_mul_of_nonneg_left H.rate (by positivity)
      _ = 24/K^1498 := by field_simp
      _ ≤ 1/K^900 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        exact scaled H.one (by linarith [H.big]) (by decide)
  have hb : 48*reserve K^2*(Floor.mulRate m (clock K) + 2*laneCount*activity K)
      ≤ 1/K^900 := by
    rw [reserve]
    calc
      _ ≤ 48*(1/K^3500)^2*(3*K^6007) := mul_le_mul_of_nonneg_left H.congestion (by positivity)
      _ = 144/K^993 := by field_simp;ring
      _ ≤ 1/K^900 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        exact scaled H.one (by linarith [H.big]) (by decide)
  rw [Cells.Paths.fee,thermal]
  exact (add_le_add (add_le_add ha hb) le_rfl).trans_eq (by ring)

theorem wires :
    linkCost (Copies m) m n laneCount (reserve K) (clock K) (activity K) (thermal K)
      ≤ small m K := by
  have hk := H.pos
  have hp := count_pos m
  have hc : (Cells.width siteDim : ℝ) ≤ K := by linarith [H.channels]
  have ht : 2*(m:ℝ)+1 ≤ 3*K := by linarith [H.digits]
  have hu : 0 ≤ branchSum (Copies m) m n := by unfold branchSum amount;positivity
  rw [linkCost]
  apply (mul_le_mul_of_nonneg_right H.path_fee (by positivity)).trans
  calc
    _ ≤ (3/K^900)*(K*(3*K*(2*pairCount m*K^31))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hc (mul_le_mul ht H.branch_size hu (by positivity))
        (by positivity) hk.le
    _ = 18*pairCount m/K^867 := by field_simp;ring
    _ ≤ _ := pay H.one (by linarith [H.big]) (by decide) _

theorem deductions :
    4*(linkCost (Copies m) m n laneCount (reserve K) (clock K) (activity K) (thermal K) +
      Device.error (Copies m) m n (amplitude K) (accuracy K) (price K) (chance K) +
      Device.tax (Copies m) m n (price K))/(readError K)^4 ≤ pairCount m/K := by
  have hp := count_pos m
  have hk := H.pos
  refine le_trans (b := 44*small m K / (readError K)^4)
    (div_le_div_of_nonneg_right (by linarith [H.comparison,H.wires]) (by positivity)) ?_
  calc
    _ = 44*pairCount m/K^16 := by rw [small,readError];field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) hk,mul_right_comm,mul_comm (pairCount m)]
      apply mul_le_mul_of_nonneg_right _ hp.le
      simpa using scaled H.one (i := 1) (j := 16) (by linarith [H.big] : (44:ℝ) ≤ K) (by decide)

end Parameters

end JointAreaLaws.Scales
