import ThermalSeparability.Analysis.Peak
import ThermalSeparability.Analysis.Amplitude

/-! A boundary variance inequality for analytic rectangular matrices.
All comparisons are in the Hilbert--Schmidt norm. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

open Matrix CkgGap JointAreaLaws
open scoped Matrix.Norms.L2Operator

variable {f : ℂ → ℂ} {δ γ T R B η : ℝ}

def varCost := 40*(7*exp π+40)
theorem varCost_pos : 0 < varCost := by unfold varCost;positivity

theorem Peak.integrate (h : Peak f γ T R B) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hr : R ≤ 5) (hg : γ ≤ η) (hm : R - (f (1/4)).re ≤ 2*η) :
    ∫ t in -(δ/2)..(δ/2), low f R t ≤ (7*exp π+40)*η := by
  have d := both_diff h.diff γ
  have he := center_projection d (both_uniform h.bound h.pos) (both_even γ f) h.edge hd.le
  have ca := (low_cont h.diff R).comp (show Continuous (fun t : ℝ => t/2) by fun_prop)
  have cb : Continuous (fun t => sech t * (2*R-(both γ f (Analysis.edge t)).re)) := by
    exact sech_cont.mul (continuous_const.sub (Complex.continuous_re.comp
      (d.continuous.comp (by unfold Analysis.edge line;fun_prop : Continuous Analysis.edge))))
  have cc : Continuous (fun t => exp π * (sech t*(2*R-(both γ f (Analysis.edge t)).re))+8*γ*R) :=
    (cb.const_mul _).add continuous_const
  have q := intervalIntegral.integral_mono_on (neg_le_self hd.le)
    (ca.intervalIntegrable _ _) (cc.intervalIntegrable _ _) (μ:=volume)
    (fun t ht => h.near ((abs_le.mpr ht).trans hd'))
  simp only [Function.comp_def] at q
  rw [intervalIntegral.integral_comp_div _ (by norm_num : (2:ℝ) ≠ 0),smul_eq_mul,neg_div,
    intervalIntegral.integral_add ((cb.const_mul _).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at q
  have hz : (both γ f 0).re = exp (-γ)*(2*(f (1/4)).re) := by
    rw [both,damping_zero,Complex.re_ofReal_mul,zero_div,sub_zero,add_zero,Complex.add_re,two_mul]
  rw [hz] at he
  have hq := exp_pos (-γ)
  have ht : exp (-γ) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr h.pos)
  have hm' : 2*R - exp (-γ)*(2*(f (1/4)).re) ≤ 14*η := by
    linarith only [mul_le_mul_of_nonneg_left hm hq.le,
      mul_le_mul_of_nonneg_right (add_one_le_exp (-γ)) h.level,
      mul_le_mul_of_nonneg_right hr h.pos,hg,mul_le_mul_of_nonneg_right ht (h.pos.trans hg)]
  have hl := mul_le_mul_of_nonneg_left (he.trans hm') (exp_pos π).le
  have a : (δ- -δ)*(8*γ*R) ≤ 80*η := by
    have g := mul_le_mul_of_nonneg_left hr h.pos
    have z := mul_le_mul_of_nonneg_right (by linarith : δ- -δ ≤ 2)
      (show 0 ≤ 8*γ*R from mul_nonneg (mul_nonneg (by norm_num) h.pos) h.level)
    linarith only [hg,g,z]
  linarith only [q,a,hl]

variable {A C : Type} [Fintype A] [Fintype C] {H : ℂ → Matrix A C ℂ}

theorem dual_vector (X : Matrix A C ℂ) :
    ∃ Z : Matrix A C ℂ, matHsNorm Z ≤ 1 ∧ (matInner Z X).re = matHsNorm X := by
  rcases (matHsNorm_nonneg X).eq_or_lt with e|e
  · exact ⟨0,by simp,by simp [matInner,e.symm]⟩
  refine ⟨(((matHsNorm X)⁻¹:ℝ):ℂ) • X,?_,?_⟩
  · rw [Analysis.hs_scale,Complex.norm_real,norm_of_nonneg (by positivity),inv_mul_cancel₀ e.ne']
  rw [matInner,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,trace_smul,
    smul_eq_mul,Complex.re_ofReal_mul]
  change (matHsNorm X)⁻¹ * matHsNormSq X = _
  rw [←matHsNorm_sq,sq,inv_mul_cancel_left₀ e.ne']

theorem hs_inner_symm (X Y : Matrix A C ℂ) :
    (matInner X Y).re = (matInner Y X).re := by
  rw [matInner,matInner,←Complex.conj_re (trace (Xᴴ*Y)),←Complex.star_def,←trace_conjTranspose,
    conjTranspose_mul,conjTranspose_conjTranspose]

theorem hs_split (X Y Z : Matrix A C ℂ) :
    matHsNorm (X-Y)^2 ≤ 2*matHsNorm (Z-X)^2 + 2*matHsNorm (Z-Y)^2 := by
  rw [←show (Z-Y)-(Z-X)=X-Y by abel]
  have q := hs_sub (Z-Y) (Z-X)
  nlinarith only [pow_le_pow_left₀ (matHsNorm_nonneg _) q 2,
    sq_nonneg (matHsNorm (Z-Y)-matHsNorm (Z-X))]

theorem pair_variance {X Y Z : Matrix A C ℂ} (hz : matHsNorm Z ≤ 1)
    (hx : matHsNorm X ≤ R) (hy : matHsNorm Y ≤ R) (hr : R ≤ 5) :
    matHsNorm (X-Y)^2 ≤ 20*((R - (matInner Z X).re)+(R - (matInner Z Y).re)) := by
  have h0 := (matHsNorm_nonneg _).trans hx
  have k (V : Matrix A C ℂ) (hv : matHsNorm V ≤ R) :
      matHsNorm ((R:ℂ) • Z - V)^2 ≤ 10*(R-(matInner Z V).re) := by
    rw [hs_diff,Analysis.hs_scale,Complex.norm_real,norm_of_nonneg h0,conjTranspose_smul,
      Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    have e : (matInner Z V).re ≤ R := (Complex.re_le_norm _).trans ((inner_bound _ _).trans
      ((mul_le_of_le_one_left (matHsNorm_nonneg _) hz).trans hv))
    unfold matInner at *
    nlinarith only [pow_le_pow_left₀ (matHsNorm_nonneg _) hv 2,
      pow_le_pow_left₀ (mul_nonneg h0 (matHsNorm_nonneg Z)) (mul_le_of_le_one_right h0 hz) 2,
      mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr e)]
  linarith only [hs_split X Y ((R:ℂ) • Z),k X hx,k Y hy]

end ThermalSeparability.Analysis
