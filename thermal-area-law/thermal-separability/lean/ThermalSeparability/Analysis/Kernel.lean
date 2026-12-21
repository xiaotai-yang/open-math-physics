import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A contour kernel with the singularity removed

The same identity is used at a function f and at z ↦ z f(z). The first
choice controls the two boundary errors. The second predicts a receiver
without a separate recovery inequality.
-/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter
open Complex (I)
open scoped Topology

def line (x y : ℝ) := (x : ℂ) + (y : ℂ)*I
def edge (t : ℝ) := line (1/2) t
def axis (t : ℝ) := (t : ℂ)*I

@[simp] theorem line_re (x y : ℝ) : (line x y).re = x := by simp [line]
@[simp] theorem line_im (x y : ℝ) : (line x y).im = y := by simp [line]
@[simp] theorem edge_re (y : ℝ) : (edge y).re = 1/2 := line_re _ _
@[simp] theorem edge_im (y : ℝ) : (edge y).im = y := line_im _ _
@[simp] theorem axis_re (y : ℝ) : (axis y).re = 0 := by simp [axis]
@[simp] theorem axis_im (y : ℝ) : (axis y).im = y := by simp [axis]
@[simp] theorem line_left (y : ℝ) : line 0 y = axis y := by simp [line, axis]

def sine (z : ℂ) := Complex.sin (π*z)

theorem sine_diff : Differentiable ℂ sine := by unfold sine; fun_prop

theorem sine_deriv : HasDerivAt sine (π:ℂ) 0 := by
  simpa [sine] using ((hasDerivAt_id' (0:ℂ)).const_mul (π:ℂ)).csin

theorem sine_nonzero {z : ℂ} (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2)
    (hz : z ≠ 0) : sine z ≠ 0 := by
  intro he
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp he
  have h : z = k := mul_right_cancel₀ (show (π:ℂ) ≠ 0 by exact_mod_cast pi_ne_zero)
    ((mul_comm _ _).trans hk)
  rw [h, Complex.intCast_re] at hl hr
  have h0 : 0 ≤ k := by exact_mod_cast hl
  have h1 : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
  exact hz (by rw [h,show k = 0 by omega,Int.cast_zero])

theorem sine_axis (t : ℝ) : sine (axis t) = (sinh (π*t) : ℂ) * I := by
  rw [sine,axis,← mul_assoc,← Complex.ofReal_mul,Complex.sin_mul_I,Complex.ofReal_sinh]

theorem sine_edge (t : ℝ) : sine (edge t) = (cosh (π*t) : ℂ) := by
  have e : (π:ℂ) * edge t = π/2 + ((π*t:ℝ) : ℂ) * I := by
    simp only [edge,line, Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
      Complex.ofReal_mul]
    ring
  rw [sine,e,Complex.sin_add_mul_I,Complex.sin_pi_div_two,Complex.cos_pi_div_two]
  simp

theorem sinh_lower_pos {t : ℝ} (ht : 0 ≤ t) : t ≤ sinh (π*t) := by
  rw [sinh_eq]
  have h1 := exp_le_one_iff.mpr (show -(π*t) ≤ 0 by nlinarith [pi_pos])
  nlinarith [Real.add_one_le_exp (π*t), Real.two_le_pi]

theorem sinh_lower (t : ℝ) : |t| ≤ |sinh (π*t)| := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    exact (sinh_lower_pos h).trans (le_abs_self _)
  · simpa [abs_of_nonpos h] using
      (sinh_lower_pos (neg_nonneg.mpr h)).trans (le_abs_self _)

theorem sine_lower (z : ℂ) : z.im ^ 2 ≤ ‖sine z‖ ^ 2 := by
  have h : z.im^2 ≤ sinh (π*z.im)^2 := sq_le_sq.mpr (sinh_lower _)
  have e : ‖sine z‖^2 = sin (π*z.re)^2 + sinh (π*z.im)^2 := by
    rw [sine,Complex.sin_eq,Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im,Complex.mul_re, Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.sin_ofReal_re,Complex.sin_ofReal_im,Complex.cos_ofReal_re,Complex.cos_ofReal_im,
      Complex.cosh_ofReal_re,Complex.cosh_ofReal_im,Complex.sinh_ofReal_re,Complex.sinh_ofReal_im,
      zero_mul,sub_zero,add_zero]
    linear_combination (sin (π*z.re))^2 * Real.cosh_sq_sub_sinh_sq (π*z.im) +
      (sinh (π*z.im))^2 * Real.sin_sq_add_cos_sq (π*z.re)
  rw [e]
  exact h.trans (le_add_of_nonneg_left (sq_nonneg _))

/-- Second divided difference divided by the square of the sine slope. -/
def regular (f : ℂ → ℂ) (z : ℂ) :=
  dslope (dslope f 0) 0 z / (dslope sine 0 z)^2

theorem sine_slope_ne {z : ℂ} (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) :
    dslope sine 0 z ≠ 0 := by
  by_cases he : z = 0
  · rw [he,dslope_same,sine_deriv.deriv]
    exact_mod_cast pi_ne_zero
  rw [dslope_of_ne _ he,slope_def_field,show sine 0 = 0 by simp [sine],sub_zero,sub_zero]
  exact div_ne_zero (sine_nonzero hl hr he) he

theorem dslope_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ (dslope f 0) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope (univ_mem : univ ∈ 𝓝 (0:ℂ))).mpr
    hf.differentiableOn)

theorem regular_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z : ℂ} (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) : DifferentiableAt ℂ (regular f) z :=
  (dslope_diff (dslope_diff hf) z).div ((dslope_diff sine_diff z).pow 2)
    (pow_ne_zero _ (sine_slope_ne hl hr))

theorem regular_eq (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    regular f z = (f z - f 0 - z * deriv f 0) / (sine z)^2 := by
  rw [regular,dslope_of_ne _ hz,dslope_of_ne _ hz,slope_def_field,slope_def_field,
    dslope_of_ne _ hz,dslope_same,slope_def_field,show sine 0 = 0 by simp [sine],
    sub_zero,sub_zero,div_pow,div_div_eq_mul_div]
  congr 1
  field_simp

end ThermalSeparability.Analysis
