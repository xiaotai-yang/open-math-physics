import ThermalSeparability.Analysis.Contour

/-!
# Two rectangles glued along their common edge

Put the pole *outside* each rectangle and subtract a divided
difference. The singularity at zero is removable. On the central
line the resulting difference gives a positive Cauchy kernel.
-/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

variable {f : ℂ → ℂ} {a u M : ℝ} {z : ℂ}

def wedge (f : ℂ → ℂ) (a : ℝ) (z : ℂ) := dslope f 0 z * ((a:ℂ)/(a-z))

theorem far_pole (h : a*z.re ≤ 0) :
    ‖z‖^2 + a^2 ≤ ‖(a:ℂ)-z‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im]
  linarith

theorem pole_ne (ha : a ≠ 0) (h : a*z.re ≤ 0) : (a:ℂ)-z ≠ 0 := by
  intro k
  have e := far_pole h
  rw [k,norm_zero] at e
  nlinarith [sq_pos_of_ne_zero ha,sq_nonneg ‖z‖]

theorem wedge_diff (d : Differentiable ℂ f) (ha : a ≠ 0) (h : a*z.re ≤ 0) :
    DifferentiableAt ℂ (wedge f a) z :=
  (dslope_diff d z).mul ((differentiableAt_const _).div
    (differentiableAt_id.const_sub _) (pole_ne ha h))

theorem wedge_line (d : Differentiable ℂ f) (ha : a ≠ 0) {x : ℝ} (h : a*x ≤ 0) :
    Continuous fun t => wedge f a (line x t) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (wedge_diff d ha (z:=line x t) (by simpa using h)).continuousAt.comp
    (f:=fun t => line x t) (by unfold line;fun_prop)

theorem wedge_axis (d : Differentiable ℂ f) (ha : a ≠ 0) :
    Continuous fun t => wedge f a (axis t) := by
  simpa only [line_left] using wedge_line d ha (x:=0) (by simp)

theorem wedge_bound (hu : 0 < u) (hm : 0 ≤ M) (h : a*z.re ≤ 0)
    (hz : u ≤ ‖z‖) (hf : ‖f z‖ ≤ M) (h0 : ‖f 0‖ ≤ M) :
    ‖wedge f a z‖ ≤ (2*M/u) * (|a|/u) := by
  have he : u ≤ ‖(a:ℂ)-z‖ :=
    hz.trans (le_of_sq_le_sq (by linarith [far_pole h,sq_nonneg a]) (norm_nonneg _))
  rw [wedge,dslope_of_ne _ (norm_pos_iff.mp (hu.trans_le hz)),slope_def_field,sub_zero,
    norm_mul,norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact (div_le_div_of_nonneg_right (by linarith [norm_sub_le (f z) (f 0)] :
      ‖f z - f 0‖ ≤ 2*M) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hu hz)
  exact div_le_div_of_nonneg_left (abs_nonneg _) hu he

def cap (f : ℂ → ℂ) (x t : ℝ) := ∫ y in (0:ℝ)..x, f (line y t)

theorem edge_rectangle {x : ℝ} (d : ∀ w : ℂ, w.re ∈ uIcc 0 x → DifferentiableAt ℂ f w)
    (u : ℝ) :
    (∫ t in -u..u, (f (axis t)).re) =
      (∫ t in -u..u, (f (line x t)).re) + (cap f x (-u) - cap f x u).im := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (line 0 (-u)) (line x u)
    (fun w hw => (d w (by simpa only [line_re] using hw.1)).differentiableWithinAt)
  have hv := congrArg Complex.im h
  simp only [line_re,line_im,Complex.ofReal_zero,zero_add,smul_eq_mul,
    Complex.sub_im,Complex.add_im,Complex.I_mul_im,Complex.zero_im] at hv
  have c (y : ℝ) (hy : y ∈ uIcc 0 x) : Continuous fun t => f (line y t) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (d _ (show (line y t).re ∈ uIcc 0 x by simpa)).continuousAt.comp
      (f:=fun t => line y t) (by unfold line;fun_prop)
  have c0 := c 0 left_mem_uIcc
  simp only [line_left] at c0
  rw [interval_re c0,interval_re (c x right_mem_uIcc),Complex.sub_im]
  unfold cap line axis
  linarith

theorem wedge_edge (d : Differentiable ℂ f) (ha : a ≠ 0) (hu : 0 < u) (hm : 0 ≤ M)
    {x : ℝ} (hx : |x| = u) (hp : a*x ≤ 0)
    (hf : ∀ w : ℂ, w.re ∈ uIcc 0 x → |w.im| ≤ u → ‖f w‖ ≤ M) :
    |∫ t in -u..u, (wedge f a (axis t)).re| ≤ 8*M*|a|/u := by
  let B := (2*M/u) * (|a|/u)
  have h0 := hf 0 (by simp) (by simp [hu.le])
  have hj {y : ℝ} (hy : y ∈ uIcc 0 x) : a*y ≤ 0 := by
    rcases le_total 0 x with he|he
    · rw [uIcc_of_le he] at hy
      rcases hy with ⟨l,r⟩
      nlinarith [mul_nonneg (show 0 ≤ -a by
        by_contra!;have : 0 < x := lt_of_le_of_ne he (by intro g;rw [←g,abs_zero] at hx;linarith)
        nlinarith) l]
    · rw [uIcc_of_ge he] at hy
      have hx' : x < 0 := lt_of_le_of_ne he (by intro g;rw [g,abs_zero] at hx;linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith) hy.2
  have ed (w : ℂ) (hw : w.re ∈ uIcc 0 x) : DifferentiableAt ℂ (wedge f a) w :=
    wedge_diff d ha (hj hw)
  have hcap (t : ℝ) (ht : |t| = u) : ‖cap (wedge f a) x t‖ ≤ B*u := by
    rw [←show |x-0|=u by simpa using hx]
    unfold cap
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    have l : y ∈ uIcc 0 x := uIoc_subset_uIcc (by simpa using hy)
    apply wedge_bound hu hm (by rw [line_re];exact hj l)
      (by simpa only [line_im,ht] using Complex.abs_im_le_norm (line y t))
      (hf _ (by simpa using l) (by simpa using ht.le)) h0
  have hor : ‖∫ t in -u..u, (wedge f a (line x t)).re‖ ≤ B*|u- -u| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le (by linarith : -u ≤ u)] at ht
    apply (Complex.abs_re_le_norm _).trans
    exact wedge_bound hu hm (by rw [line_re];exact hp)
      (by simpa only [line_re,hx] using Complex.abs_re_le_norm (line x t))
      (hf _ (by rw [line_re];exact right_mem_uIcc) (by rw [line_im];exact abs_le.mpr ⟨ht.1.le,ht.2⟩)) h0
  rw [edge_rectangle ed,← Real.norm_eq_abs]
  apply (norm_add_le _ _).trans
  rw [Real.norm_eq_abs (Complex.im _)]
  apply (add_le_add hor ((Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans
    (add_le_add (hcap (-u) (by simp [hu.le])) (hcap u (abs_of_pos hu)))))).trans_eq
  rw [abs_of_nonneg (by linarith : 0 ≤ u- -u)]
  unfold B
  field_simp
  ring

end ThermalSeparability.Analysis
