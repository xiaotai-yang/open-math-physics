import JointAreaLaws.Scales.Fees
import JointAreaLaws.Scales.Admissible

/-! Once the reciprocal error scale is below one eighteenth of the output signal, all the losses fit in the remaining margin. -/
noncomputable section
namespace JointAreaLaws.Scales
open Real Finset Tree Clock Router Plan
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m n s r : ℕ} {K t B : ℝ}

namespace Parameters
variable (H : Parameters m n K t)
include H

theorem margin (r : ℕ) (hS : 18/K ≤ Decode.perLead (4*r) t) :
    pairCount m / K ≤ delivered (Copies m) m n (4*r) laneCount t (amplitude K)
      (accuracy K) (price K) (clock K) (chance K) (reserve K) (activity K) (thermal K)
      (readError K) := by
  have he : (Fintype.card (Address (Copies m) m):ℝ) = pairCount m := by
    rw [Fintype.card_prod,Nat.cast_mul,copies_card,pairCount,pow_two]
  rw [delivered,he]
  have hb := mul_le_mul_of_nonneg_left hS (count_pos m).le
  have hz := H.deductions
  unfold readError at hz ⊢
  simp only [div_eq_mul_inv] at hb hz ⊢
  linarith

theorem channel_count : t / (4*K^10001) ≤ pairCount m / K := by
  have hk := H.pos
  rw [div_le_div_iff₀ (by positivity) hk]
  exact (mul_le_mul_of_nonneg_right H.upper hk.le).trans_eq (by ring)

theorem witness (hn : n+1 ≤ s) (hr : 1 ≤ r) (hS : 18/K ≤ Decode.perLead (4*r) t)
    (hb : multiplier laneCount*t ≤ B) :
    Witness dimension B r s (t / (4*K^10001)) := by
  obtain ⟨Λ,E,A,Z,sq,bd,gap,h⟩ := construct hn (H.wide.trans hn) hr (H.ready hb) (H.admissible s)
  exact ⟨Λ,E,A,Z,sq,bd,gap,H.channel_count.trans ((H.margin r hS).trans h)⟩

end Parameters

def factor := multiplier laneCount
def slope := 30*π*factor
def cutoff := 1/(100000*slope)
def overhead :=
  1000000001 + (laneCount:ℝ) + (Cells.width siteDim:ℝ) + 18/Plane.constant

theorem factor_four : 4 ≤ factor := by unfold factor multiplier;linarith [Nat.cast_nonneg (α := ℝ) laneCount]
theorem factor_one : 1 ≤ factor := by linarith [factor_four]
theorem factor_pos : 0 < factor := by linarith [factor_four]
theorem slope_pos : 0 < slope := by unfold slope;have := factor_pos;positivity
theorem cutoff_pos : 0 < cutoff := by unfold cutoff;have := slope_pos;positivity

theorem overhead_lb :
    1000000000 ≤ overhead ∧ (laneCount:ℝ)+1 ≤ overhead ∧
      (Cells.width siteDim:ℝ)+1 ≤ overhead ∧ 18/Plane.constant ≤ overhead := by
  have h : 0 < 18/Plane.constant := div_pos (by norm_num) Plane.constant_pos
  unfold overhead
  have ha := Nat.cast_nonneg (α := ℝ) laneCount
  have hb := Nat.cast_nonneg (α := ℝ) (Cells.width siteDim)
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem overhead_pos : 0 < overhead := by linarith [overhead_lb.1]

def threshold (B : ℝ) (r : ℕ) := overhead*log (2+B)*exp (slope*r/B)

theorem threshold_ge (hB : 1 ≤ log (2+B)) (hb : 0 < B) (r : ℕ) :
    overhead*log (2+B) ≤ threshold B r :=
  le_mul_of_one_le_right (mul_nonneg overhead_pos.le (zero_le_one.trans hB))
    (one_le_exp_iff.mpr (div_nonneg (mul_nonneg slope_pos.le (by positivity)) hb.le))

theorem signal_ok (hB : 1 ≤ log (2+B)) (hb : 0 < B) (hr : 1 ≤ r) (hk : 0 < K)
    (h : threshold B r ≤ K) :
    18/K ≤ Decode.perLead (4*r) (B/factor) := by
  have hf := factor_pos
  apply le_trans _ (Plane.lead_rate (div_pos hb hf) hr)
  rw [show -(30*π)*r/(B/factor) = -(slope*r/B) by unfold slope;field_simp,
    exp_neg,← div_eq_mul_inv,div_le_div_iff₀ hk (exp_pos _)]
  have ht := (overhead_lb.2.2.2).trans (le_mul_of_one_le_right overhead_pos.le hB)
  have he := (mul_le_mul_of_nonneg_right ht (exp_pos (slope*r/B)).le).trans h
  rwa [div_mul_eq_mul_div,div_le_iff₀' Plane.constant_pos] at he


end JointAreaLaws.Scales
