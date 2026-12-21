import JointAreaLaws.Sampling.Remainder

/-! Real interpolation nodes for complex times. The conformal map makes the dependence on the imaginary duration explicit. -/
noncomputable section
namespace JointAreaLaws.Sampling
open Real Finset Filter
open scoped Topology
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {D v M : ℝ} {z w : ℂ} {k n i : ℕ}

def chart (D : ℝ) (w : ℂ) := D*((1+w)/(1-w))
def image (D : ℝ) (z : ℂ) := (z-D)/(z+D)
def gap (D : ℝ) (z : ℂ) := (‖z‖^2+D^2)/(z.re*D)
def node (D : ℝ) (n i : ℕ) := D * ((1+(i:ℝ)/(radius*n))/(1-(i:ℝ)/(radius*n)))

theorem chart_good (hD : 0 < D) (hw : ‖w‖ < 1) : 0 < (chart D w).re := by
  have hn : 1-w ≠ 0 := sub_ne_zero.mpr (by rintro he;rw [← he,norm_one] at hw;linarith)
  rw [chart,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.div_re,Complex.add_re,Complex.sub_re,Complex.one_re,Complex.add_im,
    Complex.sub_im,Complex.one_im]
  rw [← add_div]
  apply mul_pos hD (div_pos _ (Complex.normSq_pos.mpr hn))
  have he : w.re^2+w.im^2 < 1 := by
    rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  linarith

theorem denom (hD : 0 < D) (hz : 0 < z.re) : 0 < ‖z+D‖ := by
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  rw [Complex.add_re,Complex.ofReal_re];positivity

theorem chart_image (hD : 0 < D) (hz : 0 < z.re) : chart D (image D z) = z := by
  have hn := norm_pos_iff.mp (denom hD hz)
  have hh : (D:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have he : 1 - (z-D)/(z+D) = (2*D:ℂ)/(z+D) := by field_simp;ring
  rw [chart,image,he];field_simp;ring

theorem square_diff (D : ℝ) (z : ℂ) :
    ‖z+D‖^2 - ‖z-D‖^2 = 4*z.re*D := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im]
  ring

theorem image_small (hD : 0 < D) (hz : 0 < z.re) : ‖image D z‖ < 1 := by
  rw [image,norm_div,div_lt_one (denom hD hz)]
  nlinarith [square_diff D z,mul_pos hD hz,norm_nonneg (z+(D:ℂ)),norm_nonneg (z-(D:ℂ))]

theorem gap_bound (hD : 0 < D) (hz : 0 < z.re) : (1-‖image D z‖)⁻¹ ≤ gap D z := by
  have hn := denom hD hz
  have hh := image_small hD hz
  have he : (1-‖image D z‖)*(1+‖image D z‖)*‖z+D‖^2 = 4*z.re*D := by
    rw [image,norm_div,← square_diff]
    field_simp;ring
  have ha : (1+‖image D z‖)*‖z+D‖^2 ≤ 4*(‖z‖^2+D^2) := by
    have hg := norm_add_le z (D:ℂ)
    rw [Complex.norm_real,Real.norm_of_nonneg hD.le] at hg
    have hu := mul_le_mul_of_nonneg_right (show 1+‖image D z‖ ≤ 2 by linarith)
      (sq_nonneg ‖z+D‖)
    nlinarith [sq_nonneg (‖z‖-D),norm_nonneg (z+(D:ℂ))]
  rw [gap,inv_le_iff_one_le_mul₀ (by linarith),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1-‖image D z‖)]

theorem gap_one (hD : 0 < D) (hz : 0 < z.re) : 1 ≤ gap D z :=
  le_trans (one_le_inv₀ (by linarith [image_small hD hz] : 0 < 1-‖image D z‖) |>.mpr
    (sub_le_self _ (norm_nonneg _))) (gap_bound hD hz)

theorem node_chart (D : ℝ) (n i : ℕ) : chart D (loc n i) = (node D n i:ℂ) := by
  rw [chart,loc_re,node];push_cast;rfl

theorem node_size (hD : 0 < D) (hn : 0 < n) (hi : i ≤ n) :
    0 ≤ node D n i ∧ node D n i ≤ 3*D := by
  have hr := radius_pos
  have hs := loc_size hn hi
  rw [loc_re,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at hs
  have ht := hs.trans (one_div_le_one_div_of_le (by norm_num) radius_ge)
  have hh : 0 < 1 - (i:ℝ)/(radius*n) := by linarith
  rw [node];constructor
  · positivity
  rw [mul_comm 3]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hh).mpr (by linarith)) hD.le

def approx (D : ℝ) (z : ℂ) (k : ℕ) (f : ℂ → ℂ) :=
  ∑ i ∈ range (2*k+1),f (node D (2*k) i)*factor k (2*k) i (image D z)

theorem approximate (hD : 0 < D) (hz : 0 < z.re)
    (hk : gap D z * (v+gap D z) ≤ k) (hv : 2*v ≤ k) (hp : 0 < k)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hb : ∀ z : ℂ,0 < z.re → ‖f z‖ ≤ M) :
    ‖approx D z k f - f z‖ ≤ 2*exp (-v)*M := by
  have hd : Disk (f ∘ chart D) M := by
    constructor
    · apply hf.comp_differentiableOn
      unfold chart
      refine DifferentiableOn.mul (by fun_prop) (DifferentiableOn.div (by fun_prop) (by fun_prop) ?_)
      intro t ht;apply sub_ne_zero.mpr;intro he;subst t;simp at ht
    intro t ht;exact hb _ (chart_good hD ht)
  have he := interpolation hd (gap_one hD hz) (image_small hD hz) (gap_bound hD hz) hk hv hp
  simpa only [operator,Function.comp_apply,chart_image hD hz,node_chart] using he


end JointAreaLaws.Sampling
