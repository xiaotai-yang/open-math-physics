import ThermalSeparability.Powers.Tangent

/-! Differentiating both arguments of the Schatten objective by squeezing
its secants between the two trace bounds. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

variable {s t a : ℝ} {u : ℝ → ℝ} {M : ℝ → Op A}

theorem inv_deriv (h : HasDerivAt M Y s) (i : IsUnit (M s)) :
    HasDerivAt (fun r => (M r)⁻¹) (-((M s)⁻¹ * Y * (M s)⁻¹)) s := by
  have p := hasFDerivAt_ringInverse (𝕜:=ℝ) i.unit
  have v := p.comp_hasDerivAt s h
  rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mulLeftRight_apply] at v
  simp_rw [nonsing_inv_eq_ringInverse]
  rw [show Ring.inverse (M s) = ↑i.unit⁻¹ from Ring.inverse_unit i.unit]
  exact v

theorem secant_bounds {l r f : ℝ} (h : l ≤ f) (k : f ≤ r) (d : ℝ) :
    min (d*l) (d*r) ≤ d*f ∧ d*f ≤ max (d*l) (d*r) := by
  rcases le_total 0 d with e|e
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left h e),
      le_max_of_le_right (mul_le_mul_of_nonneg_left k e)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left k e),
      le_max_of_le_left (mul_le_mul_of_nonpos_left h e)⟩

theorem expand_slope (P Q : Op A) (H : ℝ) (x : ℝ) :
    (trace (P * slope M s x * Q)).re + slope u s x * H =
    (x-s)⁻¹ * ((trace (P * (M x - M s) * Q)).re + (u x-u s) * H) := by
  simp only [slope_def_module,Matrix.mul_smul,Matrix.smul_mul,trace_smul,
    smul_eq_mul,mul_add,mul_assoc]
  erw [Complex.real_smul,Complex.re_ofReal_mul]

variable [Nonempty A]

theorem fee_deriv (h : (M s).PosDef) (hk : ∀ᶠ x in 𝓝 s, (M x).PosDef)
    (hm : HasDerivAt M Y s) (hu : HasDerivAt u a s) (ht : 0 < u s) :
    HasDerivAt (fun x => fee (u x) (M x))
      ((trace (density (u s) (M s) * Y * (M s)⁻¹)).re + a * entropyRate (u s) (M s)) s := by
  have m := hm.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={s}ᶜ))
  have n := hu.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={s}ᶜ))
  have p := hk.filter_mono (nhdsWithin_le_nhds (s:={s}ᶜ))
  have d := limit_density h m p n ht
  have e := limit_entropyRate h m p n ht
  rw [hasDerivAt_iff_tendsto_slope] at hm hu ⊢
  have hi := (limit_trace ((d.mul hm).mul_const (M s)⁻¹)).add (hu.mul e)
  have lo := (limit_trace ((hm.const_mul (density (u s) (M s))).mul (limit_inv h m))).add
    (hu.mul_const (entropyRate (u s) (M s)))
  have both := lo.min hi
  have both' := lo.max hi
  rw [min_self] at both
  rw [max_self] at both'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' both both' ?_ ?_ <;>
    filter_upwards [p,n.eventually (lt_mem_nhds ht)] with x hx hu' <;>
    have hg := increment h hx ht hu' <;>
    have hg' := increment hx h hu' ht <;>
    rw [show M s - M x = -(M x - M s) by abel, Matrix.mul_neg,Matrix.neg_mul,
      trace_neg,Complex.neg_re] at hg' <;>
    have hl : (trace (density (u s) (M s) * (M x - M s) * (M x)⁻¹)).re +
        (u x-u s) * entropyRate (u s) (M s) ≤ fee (u x) (M x) - fee (u s) (M s) := (by linarith only [hg']) <;>
    rw [expand_slope,expand_slope,slope_def_module,smul_eq_mul]
  · exact (secant_bounds hl hg _).1
  · exact (secant_bounds hl hg _).2

end ThermalSeparability.Powers
