import Gibbs.Endpoint.Harnack

/-! # The endpoint derivative dominates pi times the midpoint -/
noncomputable section
open Real Filter Metric Set
open scoped Topology ComplexConjugate
namespace Gibbs.Endpoint
variable {z w p : ℂ} {x y a b c r : ℝ} {f : ℂ → ℂ}
open Complex (I)

lemma sine_slope (a : ℝ) :
    HasDerivAt (fun x => sin (π*x)*a) (π*a) 0 := by
  simpa only [mul_zero,cos_zero,one_mul,mul_one] using
    (((hasDerivAt_id' (0:ℝ)).const_mul π).sin.mul_const a)

theorem slope (d : Differentiable ℂ f) (u : OnStrip f)
    (s : ∀ z, f (1-z) = f z) (o : ∀ z : ℂ, z.re = 0 → 0 ≤ (f z).re)
    (e : f 0 = 0) (h : HasDerivAt f w 0) :
    π * (f (1/2)).re ≤ w.re := by
  have k : HasDerivAt f w (↑(0:ℝ)) := by simpa using h
  apply le_of_tendsto_of_tendsto (sine_slope _).tendsto_slope_zero_right
    k.real_of_complex.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t g l
  change 0 < t at g
  change t < 1 at l
  simp only [zero_add,mul_zero,sin_zero,zero_mul,sub_zero,Complex.ofReal_zero,
    e,Complex.zero_re,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (harnack d s (fun _ => positive d u s o) g l) (inv_pos.mpr g).le

end Gibbs.Endpoint
