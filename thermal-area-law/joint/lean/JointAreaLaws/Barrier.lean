import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-!
A finite rectangle estimate for the derivative argument. Instead of the
Poisson integral, majorize the boundary logarithm by the real part of
  B (cos z + sin z - 1).
It vanishes to second order along the imaginary axis, is nonnegative at
the right edge, and is of order exp T on the two horizontal edges.
-/
noncomputable section
namespace JointAreaLaws
open Filter Set Real
open scoped Topology

def rect (T : ℝ) : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ T}

theorem rect_closed (T : ℝ) : IsClosed (rect T) :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const))

theorem rect_bounded (T : ℝ) : Bornology.IsBounded (rect T) := by
  refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := 1+T)).subset ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add (by rw [abs_of_nonneg hz.1]; exact hz.2.1) hz.2.2)

theorem rect_frontier {T : ℝ} {z : ℂ} (h : z ∈ frontier (rect T)) :
    z ∈ rect T ∧ (z.re = 0 ∨ z.re = 1 ∨ |z.im| = T) := by
  have hz : z ∈ rect T := (rect_closed T).frontier_subset h
  refine ⟨hz,?_⟩
  by_contra! he
  have h₁ := lt_of_le_of_ne hz.1 (Ne.symm he.1)
  have h₂ := lt_of_le_of_ne hz.2.1 he.2.1
  have h₃ := lt_of_le_of_ne hz.2.2 he.2.2
  apply h.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h₁),
    Complex.continuous_re.continuousAt.eventually (gt_mem_nhds h₂),
    Complex.continuous_im.abs.continuousAt.eventually (gt_mem_nhds h₃)] with w hw hw' hw''
  exact ⟨le_of_lt hw,le_of_lt hw',le_of_lt hw''⟩

def barrier (B : ℝ) (z : ℂ) := (B : ℂ) * (Complex.cos z + Complex.sin z - 1)

theorem barrier_real (B : ℝ) (z : ℂ) :
    (barrier B z).re = B * ((cos z.re + sin z.re) * cosh z.im - 1) := by
  rw [barrier, Complex.cos_eq z, Complex.sin_eq z]
  simp [Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, add_mul]

theorem barrier_bound {B : ℝ} (hB : 0 ≤ B) {z : ℂ} (hx : 0 ≤ z.re) (hy : z.re ≤ 1) :
    B * (cosh z.im - 1) ≤ (barrier B z).re := by
  have hp := Real.two_le_pi
  have hc := Real.cos_nonneg_of_mem_Icc (x := z.re) ⟨by linarith,by linarith⟩
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
  have ht : 1 ≤ cos z.re + sin z.re := by
    nlinarith [Real.sin_sq_add_cos_sq z.re, mul_nonneg hc hs]
  rw [barrier_real]
  apply mul_le_mul_of_nonneg_left _ hB
  linarith [le_mul_of_one_le_left (cosh_pos z.im).le ht]

theorem rectangle_derivative {T B : ℝ} (ht : 0 < T) (hb : 0 ≤ B)
    {f : ℂ → ℂ} {d : ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (hd : HasDerivAt f d 0)
    (edge : ∀ z ∈ frontier (rect T), ‖f z‖ ≤ exp (B * (cosh z.im - 1))) :
    d.re ≤ B := by
  let g (z : ℂ) := f z * Complex.exp (-barrier B z)
  have hg : Differentiable ℂ g := by unfold g barrier; fun_prop
  have he (z : ℂ) (hz : z ∈ frontier (rect T)) : ‖g z‖ ≤ 1 := by
    have h := (rect_frontier hz).1
    have hc := (edge z hz).trans (exp_le_exp.mpr (barrier_bound hb h.1 h.2.1))
    unfold g
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, exp_neg]
    rw [← div_eq_mul_inv]
    exact (div_le_one (exp_pos _)).mpr hc
  have hmax : ∀ z ∈ rect T, ‖g z‖ ≤ 1 := fun z hz =>
    Complex.norm_le_of_forall_mem_frontier_norm_le (rect_bounded T) hg.diffContOnCl he
      (subset_closure hz)
  have hzero : g 0 = 1 := by simp [g, barrier, h0]
  have hder : HasDerivAt g (d-B) (↑(0:ℝ) : ℂ) := by
    have hbar := (((Complex.hasDerivAt_cos 0).add (Complex.hasDerivAt_sin 0)).sub_const
      (1 : ℂ)).const_mul (B:ℂ)
    simpa [g, barrier, h0, sub_eq_add_neg] using hd.mul hbar.neg.cexp
  have hlim := hder.real_of_complex.tendsto_slope_zero_right
  have hle : (d-(B:ℂ)).re ≤ 0 := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with x hx hx'
    have hx0 : 0 < x := hx
    have hx1 : x < 1 := hx'
    have h := (Complex.re_le_norm _).trans (hmax (x:ℂ)
      ⟨hx0.le,hx1.le,by simp [ht.le]⟩)
    simp only [zero_add, Complex.ofReal_zero, hzero, Complex.one_re, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)
  simpa using hle

end JointAreaLaws
