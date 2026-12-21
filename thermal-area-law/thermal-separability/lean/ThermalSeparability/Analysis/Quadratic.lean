import ThermalSeparability.Analysis.Kernel
import Mathlib.Analysis.Complex.AbsMax

/-! Twice applying the maximum principle to divided differences gives
a uniform second order bound on the entire imaginary axis as well. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Metric

variable {f : ℂ → ℂ} {M : ℝ} {z : ℂ}

def DiskBound (f : ℂ → ℂ) (M : ℝ) := ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖f z‖ ≤ M

theorem DiskBound.zero (h : DiskBound f M) : ‖f 0‖ ≤ M := h 0 (by simp)

theorem DiskBound.slope (h : DiskBound f M) (hf : Differentiable ℂ f) :
    DiskBound (dslope f 0) (4*M) := by
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall (x:=(0:ℂ)) (r:=(1:ℝ)/2)) (dslope_diff hf).diffContOnCl _
    (subset_closure (by simpa using hz))
  rw [frontier_closedBall _ (by norm_num : (1:ℝ)/2 ≠ 0)]
  intro w hw
  have hw' : ‖w‖ = 1/2 := by simpa using hw
  have hn : w ≠ 0 := norm_pos_iff.mp (by rw [hw'];norm_num)
  rw [dslope_of_ne _ hn,slope_def_field,sub_zero,norm_div,hw',div_le_iff₀ (by norm_num)]
  linarith [norm_sub_le (f w) (f 0),h.zero,h w hw'.le]

theorem DiskBound.quadratic (h : DiskBound f M) (hf : Differentiable ℂ f) (hb : ‖f z‖ ≤ M) :
    ‖f z - f 0 - z * deriv f 0‖ ≤ 16*M*‖z‖^2 := by
  have hs := h.slope hf
  have hn := (norm_nonneg (f 0)).trans h.zero
  rcases eq_or_ne z 0 with rfl|he
  · simp
  rcases le_or_gt ‖z‖ (1/2) with hz|hz
  · have hm := hs.slope (dslope_diff hf) z hz
    have eq : f z - f 0 - z * deriv f 0 = dslope (dslope f 0) 0 z * z^2 := by
      rw [dslope_of_ne _ he,slope_def_field,dslope_same,dslope_of_ne _ he,slope_def_field,sub_zero]
      field_simp
    rw [eq,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hd := hs.zero
  rw [dslope_same] at hd
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have hm := mul_le_mul_of_nonneg_left hd (norm_nonneg z)
  have hq : 0 ≤ 16*M*(‖z‖-1/2)*(‖z‖+1/4) := by
    have := sub_nonneg.mpr hz.le
    positivity
  linarith only [hq,hm,hb,h.zero,hn,norm_sub_le (f z) (f 0)]

theorem DiskBound.real_part (h : DiskBound f M) (hf : Differentiable ℂ f)
    (hz : ‖z‖ ≤ 1/2) (he : (f (-z)).re = (f z).re) :
    |(f z).re - (f 0).re| ≤ 16*M*‖z‖^2 := by
  have hp := (Complex.abs_re_le_norm _).trans (h.quadratic hf (h z hz))
  have hn := (Complex.abs_re_le_norm _).trans (h.quadratic hf (h (-z) (by rwa [norm_neg])))
  rw [Complex.sub_re,Complex.sub_re] at hp
  rw [norm_neg,Complex.sub_re,Complex.sub_re,he,neg_mul,Complex.neg_re] at hn
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hn).1,(abs_le.mp hp).1],
    by linarith [(abs_le.mp hn).2,(abs_le.mp hp).2]⟩

end ThermalSeparability.Analysis
