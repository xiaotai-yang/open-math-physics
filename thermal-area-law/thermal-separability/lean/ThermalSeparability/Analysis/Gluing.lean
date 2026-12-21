import ThermalSeparability.Analysis.Wedge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! A weighted bound on a boundary deficit, using only the size of
the mismatch on the common imaginary segment. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

variable {f g : ℂ → ℂ} {δ t E u m M : ℝ}

def cauchy (δ t : ℝ) := δ/(δ^2+t^2)

theorem cauchy_nonneg (h : 0 < δ) (t : ℝ) : 0 ≤ cauchy δ t := by unfold cauchy;positivity

theorem cauchy_cont (h : 0 < δ) : Continuous (cauchy δ) :=
  continuous_const.div (by fun_prop) (fun t => by positivity)

theorem cauchy_mass (h : 0 < δ) (u : ℝ) : ∫ t in -u..u, cauchy δ t ≤ 4 := by
  have d (x : ℝ) : HasDerivAt (fun y => arctan (y/δ)) (cauchy δ x) x := by
    have k := ((hasDerivAt_id' x).div_const δ).arctan
    convert k using 1
    unfold cauchy
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    ((cauchy_cont h).intervalIntegrable _ _),neg_div,arctan_neg]
  linarith [arctan_lt_pi_div_two (u/δ),Real.pi_le_four]

theorem axis_norm (t : ℝ) : ‖axis t‖ = |t| := by simp [axis]

theorem wedge_pair (h : 0 < δ) (ht : t ≠ 0) (f : ℂ → ℂ) :
    wedge f δ (axis t) - wedge f (-δ) (axis t) =
      (↑(2*cauchy δ t):ℂ) * (f (axis t)-f 0) := by
  have he : axis t ≠ 0 := by rw [←norm_pos_iff,axis_norm];exact abs_pos.mpr ht
  have a := pole_ne h.ne' (z:=axis t) (by simp)
  have b := pole_ne (neg_ne_zero.mpr h.ne') (z:=axis t) (by simp)
  have c : ((δ:ℂ)^2 + (t:ℂ)^2) ≠ 0 := by exact_mod_cast (by positivity : δ^2+t^2 ≠ 0)
  have e : (axis t)^2 = -(t:ℂ)^2 := by rw [axis,mul_pow,Complex.I_sq,mul_neg_one]
  rw [wedge,wedge,dslope_of_ne _ he,slope_def_field,sub_zero,cauchy,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  field_simp
  rw [Complex.ofReal_neg,show (t:ℂ)^2 = -(axis t)^2 by rw [e,neg_neg] ]
  ring

theorem wedge_cost (h : 0 < δ) (ht : t ≠ 0) (he : f 0 = g 0)
    (hk : ‖f (axis t)-g (axis t)‖ ≤ E*|t|) :
    ‖wedge f (-δ) (axis t) - wedge g (-δ) (axis t)‖ ≤ E := by
  have hn := abs_pos.mpr ht
  have ha : axis t ≠ 0 := by rw [←norm_pos_iff,axis_norm];exact hn
  have hb : δ ≤ ‖(↑(-δ):ℂ) - axis t‖ := by
    simpa [abs_of_pos h] using Complex.abs_re_le_norm ((↑(-δ):ℂ) - axis t)
  rw [wedge,wedge,dslope_of_ne _ ha,dslope_of_ne _ ha,slope_def_field,slope_def_field,
    sub_zero,he,←sub_mul,←sub_div,sub_sub_sub_cancel_right,norm_mul,norm_div,axis_norm,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos h]
  have hv := (div_le_iff₀ hn).mpr hk
  exact (mul_le_of_le_one_right (by positivity) ((div_le_one (h.trans_le hb)).mpr hb)).trans hv

theorem ae_not_zero : ∀ᵐ t : ℝ, t ≠ 0 := by
  rw [ae_iff]
  simp

theorem glue (d : Differentiable ℂ f) (d' : Differentiable ℂ g)
    (h : 0 < δ) (hu : 0 < u) (hm : 0 ≤ M) (he : f 0 = g 0) (h₀ : (f 0).re ≤ m)
    (hf : ∀ w : ℂ, w.re ∈ Icc (-u) 0 → |w.im| ≤ u → ‖f w‖ ≤ M)
    (hg : ∀ w : ℂ, w.re ∈ Icc 0 u → |w.im| ≤ u → ‖g w‖ ≤ M)
    (hj : ∀ t, |t| ≤ u → ‖f (axis t)-g (axis t)‖ ≤ E*|t|) :
    ∫ t in -u..u, cauchy δ t * (m-(f (axis t)).re) ≤
      4*(m-(f 0).re) + 8*M*δ/u + E*u := by
  have left := wedge_edge d h.ne' hu hm (x:=-u) (by simp [hu.le])
    (by nlinarith) (by rw [uIcc_of_ge (by linarith : -u ≤ 0)];exact hf)
  have right := wedge_edge d' (neg_ne_zero.mpr h.ne') hu hm (abs_of_pos hu)
    (by nlinarith) (by rw [uIcc_of_le hu.le];exact hg)
  rw [abs_of_pos h] at left
  rw [abs_neg,abs_of_pos h] at right
  let a := fun t => (wedge f δ (axis t)).re
  let b := fun t => (wedge g (-δ) (axis t)).re
  let k := fun t => cauchy δ t * (m-(f (axis t)).re)
  have ca : Continuous a := Complex.continuous_re.comp (wedge_axis d h.ne')
  have cb : Continuous b := Complex.continuous_re.comp (wedge_axis d' (neg_ne_zero.mpr h.ne'))
  have cf : Continuous (fun t => (f (axis t)).re) :=
    Complex.continuous_re.comp (d.continuous.comp (by unfold axis;fun_prop))
  have ck : Continuous k := (cauchy_cont h).mul (continuous_const.sub cf)
  have ht : 0 ≤ u := hu.le
  have ck' : Continuous (fun t => 2*(cauchy δ t*(m-(f 0).re))) :=
    ((cauchy_cont h).mul continuous_const).const_mul _
  have cc : Continuous (fun t => b t-a t) := cb.sub ca
  have cs : Continuous (fun t => 2*(cauchy δ t*(m-(f 0).re)) + (b t-a t)) := ck'.add cc
  have ce : Continuous (fun _ : ℝ => E) := continuous_const
  have eq : (∫ t in -u..u, 2*k t) ≤ ∫ t in -u..u,
      2*(cauchy δ t*(m-(f 0).re)) + (b t-a t) + E := by
    refine intervalIntegral.integral_mono_ae_restrict (neg_le_self ht)
      ((ck.const_mul _).intervalIntegrable _ _)
      ((cs.add ce).intervalIntegrable _ _) ?_
    rw [EventuallyLE,ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_not_zero] with t nt
    intro ht'
    have j := wedge_cost h nt he (hj t (abs_le.mpr ht'))
    have u' := congrArg Complex.re (wedge_pair h nt f)
    rw [Complex.sub_re,Complex.re_ofReal_mul,Complex.sub_re] at u'
    have v := (Complex.re_le_norm _).trans j
    rw [Complex.sub_re] at v
    unfold a b k
    linarith only [u',v]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (cs.intervalIntegrable _ _)
      (ce.intervalIntegrable _ _),
    intervalIntegral.integral_add (ck'.intervalIntegrable _ _)
      (cc.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_sub (cb.intervalIntegrable _ _)
      (ca.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul] at eq
  change (∫ t in -u..u, k t) ≤ _
  change |∫ t in -u..u, a t| ≤ _ at left
  change |∫ t in -u..u, b t| ≤ _ at right
  linarith only [eq,(abs_le.mp left).1,(abs_le.mp right).2,
    mul_le_mul_of_nonneg_right (cauchy_mass h u) (sub_nonneg.mpr h₀)]

end ThermalSeparability.Analysis
