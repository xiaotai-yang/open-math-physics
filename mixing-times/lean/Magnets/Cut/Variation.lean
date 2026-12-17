import Magnets.Cut.Duhamel

/-! # The exact directional derivative and a scalar estimate -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
namespace Interpolate
variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]
  {X Y H W : M} {x y t u v r Z K : ℝ}

def variation (H W : M) (t : ℝ) := ∫ r in (0:ℝ)..t, flow H r * W * flow H (t-r)

omit [CompleteSpace M] in
lemma mix_zero (H W : M) (t r : ℝ) : mix H W t 0 r = flow H r * W * flow H (t-r) := by
  simp [mix]

lemma derivative_at_zero (H W : M) (t : ℝ) :
    HasDerivAt (fun x : ℝ => flow (H+x • W) t) (variation H W t) 0 := by
  have c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=MeasureTheory.volume) (mix_cont H W t) 0 t
  have p := c.continuousAt (x:=0) |>.continuousWithinAt (s:={0}ᶜ)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have a : Tendsto (fun x => ∫ r in (0:ℝ)..t, mix H W t x r)
      (𝓝[≠] (0:ℝ)) (𝓝 (variation H W t)) := by
    simpa only [ContinuousWithinAt,mix_zero,variation] using p
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin] with x e
  have n : x ≠ 0 := e
  rw [zero_add,zero_smul,add_zero,mix_diff,inv_smul_smul₀ n]

lemma derivative (H W : M) (t x : ℝ) :
    HasDerivAt (fun y : ℝ => flow (H+y • W) t) (variation (H+x • W) W t) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [hasDerivAt_iff_tendsto_slope_zero,zero_add,zero_smul,add_zero,add_smul,add_assoc]
    using derivative_at_zero (H+x • W) W t

lemma variation_bound (L : M →L[ℝ] ℝ) (p : 0 ≤ t)
    (b : ∀ r ∈ Set.Icc (0:ℝ) t, |L (flow H r * W * flow H (t-r))| ≤ K) :
    |L (variation H W t)| ≤ K*t := by
  have c : Continuous (fun r => flow H r * W * flow H (t-r)) := by
    have g : Continuous (mix H W t 0) :=
      (mix_cont H W t).comp (continuous_const.prodMk continuous_id')
    simpa only [show mix H W t 0 = _ from funext (mix_zero H W t)] using g
  rw [variation,← L.intervalIntegral_comp_comm (c.intervalIntegrable 0 t),← Real.norm_eq_abs]
  have e := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t)
    (f:=fun r => L (flow H r * W * flow H (t-r))) (C:=K) (by
      rw [Set.uIoc_of_le p]
      intro r k
      rw [Real.norm_eq_abs]
      exact b r ⟨k.1.le,k.2⟩)
  simpa only [sub_zero,abs_of_nonneg p] using e

end Interpolate
end Magnets.Lee
