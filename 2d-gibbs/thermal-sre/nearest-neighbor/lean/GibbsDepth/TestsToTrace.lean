import GibbsDepth.CorrelationTests
import GibbsDepth.StripBounds
import ThermalSeparability.Signals.Comparison
import ThermalSeparability.Signed.Dual
import ThermalSeparability.Information.Transfer

/-!
# Lemma 11: from partial transpose tests to trace distance

A state `ω` on `RABC` with `R = R₀R₁` and `I(R : BC | A) + I(A : C | B) ≤ v` is given, and `R₁` is
measured. `tests_to_trace` bounds the mean trace defect of `R₀C` by the mean defect of `R₀A` seen by the
bounded tests, plus `K v^{1/4} √(1 + log (g / v))` with `g = 1 + log dim B`. This is Eq. (178). It holds for
every state and every finite measurement, with `K = 17000` (`TestsToTrace.all_bound`, where `v ≤ 1` is
enough). `tests_to_trace_power` has the weaker error `K (g v)^{1/8}`, which is easier to use.

In Lean `ω : State ((R₀ × R₁) × A × B × C)`. The two conditional informations are
`ThermalSeparability.conditional` of the regroupings `((R, A), BC)` and `((A, B), C)`. The unnormalized
state after the effect `E` is `recorded ω.mat E`, and `partRA`, `partRC` are its two reductions.

The proof follows the paper, with these changes.

* The matrix `F(z)` of Eq. (184) is `ThermalSeparability.Columns.crossed` for the two families `famC`,
  `famA`, whose bounds on the two lines are in that library. Instead of the matrix identity (191), the
  strip formula is applied to the scalar functions `probe Ω M z = Tr M F(z)`, one Hermitian contraction `M`
  at a time (`contour_bound`). The principal value is a convergent integral after folding it to positive
  times. The error does not depend on `M`, so the minimax theorem behind `SignedTests.to_comparison` gives
  the matrix `D` of Eq. (197).
* The integral is split at `v / g` and `1 + log (g / v)`.
* The good time `t` minimizes the sum of the four errors over `[-1, 1]` (`good_channel`).
* Eqs. (198) to (200) are `ThermalSeparability.signed_approx` and `ThermalSeparability.Signed.transfer`.
  They are applied to the direct sums over the outcomes of the recorded states and of their products.
* Singular states are limits of faithful ones for a fixed measurement (`all_bound`).
-/

noncomputable section
open Matrix Gibbs JointAreaLaws ThermalSeparability ThermalSeparability.Analysis CkgGap Real Finset
open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Topology

namespace GibbsDepth

/-! ### Reductions and recorded states -/

section Definitions
variable {R R₀ R₁ Y A B C : Type}

/-- The reduction of an operator on `RABC` to `RA`. -/
def partRA [Fintype B] [Fintype C] (X : Op (R × A × B × C)) : Op (R × A) :=
  Matrix.of fun i j => ∑ y, X (i.1, i.2, y) (j.1, j.2, y)

/-- The reduction of an operator on `RABC` to `RC`. -/
def partRC [Fintype A] [Fintype B] (X : Op (R × A × B × C)) : Op (R × C) :=
  Matrix.of fun i j => ∑ a, ∑ b, X (i.1, a, b, i.2) (j.1, a, b, j.2)

/-- Moves the measured factor `R₁` to the last place. -/
def recordEquiv (R₀ R₁ Y : Type) : (R₀ × Y) × R₁ ≃ (R₀ × R₁) × Y where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The unnormalized state of `R₀Y` after the effect `E` was found on `R₁`. -/
def recorded [Fintype R₀] [Fintype R₁] [Fintype Y] [DecidableEq R₀] [DecidableEq Y]
    (X : Op ((R₀ × R₁) × Y)) (E : Op R₁) : Op (R₀ × Y) :=
  after (X.submatrix (recordEquiv R₀ R₁ Y) (recordEquiv R₀ R₁ Y)) E

end Definitions

namespace TestsToTrace
open StripBounds

/-! ### The strip formula for one test: Eqs. (190) and (191) -/

section Contour
variable {f : ℂ → ℂ} {B G a T s : ℝ} {h : ℝ → ℝ}

theorem axis_add (t s : ℝ) : axis t + axis s = axis (t + s) := by simp [axis, add_mul]
theorem edge_add (t s : ℝ) : edge t + axis s = edge (t + s) := by
  simp [edge, line, axis, add_mul, add_assoc]

/-- An integral over a symmetric interval, folded to the positive half. -/
theorem fold_integral {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    ∫ v in -t..t, g v = ∫ v in (0 : ℝ)..t, (g v + g (-v)) := by
  have hn : Continuous fun v => g (-v) := hg.comp continuous_neg
  rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hn.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg, neg_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]

theorem sinh_pi_pos {x : ℝ} (hx : 0 < x) : 0 < sinh (π * x) := Real.sinh_pos_iff.mpr (by positivity)

/-- The kernel is exponentially small away from the origin. -/
theorem inv_sinh_le {x : ℝ} (hx : 1 ≤ x) : 1 / sinh (π * x) ≤ exp (-x) := by
  have h1 : exp x ≤ sinh (π * x) := by
    have h2 : exp (π * x) = exp x * exp ((π - 1) * x) := by rw [← exp_add]; ring_nf
    have h3 : 3 ≤ exp ((π - 1) * x) := by
      have h4 : 2 ≤ (π - 1) * x := by nlinarith [Real.pi_gt_three]
      linarith [Real.add_one_le_exp ((π - 1) * x)]
    have h5 : exp (-(π * x)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    have h6 : 1 ≤ exp x := Real.one_le_exp (by linarith)
    rw [sinh_eq, h2]
    nlinarith [exp_pos x]
  rw [exp_neg, one_div]
  exact inv_anti₀ (exp_pos _) h1

/-- **Eqs. (190) and (191) for a scalar function.** Let `f` be entire and bounded on the strip
`0 ≤ Re z ≤ 1/2`, with `Re f ≤ B` on the line `Re z = 1/2`. On the imaginary axis let `Im f` be bounded by `1`
and by `h`, with Lipschitz constant `G`. Then `Re f` exceeds `B` on the axis by at most the three errors of
the table below Eq. (191): the part near the pole, the middle part and the tail. -/
theorem contour_bound (d : Differentiable ℂ f) (b : Uniform f)
    (hc : Continuous h) (ha : 0 < a) (haT : a ≤ T) (hT : 1 ≤ T)
    (r : ∀ t, (f (edge t)).re ≤ B)
    (l : ∀ t, |(f (axis t)).im| ≤ 1)
    (i : ∀ t, |(f (axis t)).im| ≤ h t)
    (g : ∀ t u, |(f (axis t)).im - (f (axis u)).im| ≤ G * |t - u|) (s : ℝ) :
    (f (axis s)).re ≤ B + 2 * G * a +
      (∫ x in a..T, (h (s + x) + h (s - x)) / sinh (π * x)) + 2 * exp (-T) := by
  let F : ℂ → ℂ := fun z => f (z + axis s)
  have dF : Differentiable ℂ F := d.comp (differentiable_id.add_const _)
  have bF : Uniform F := by
    obtain ⟨C, hC, k⟩ := b
    exact ⟨C, hC, fun z h1 h2 => k _ (by simpa using h1) (by simpa using h2)⟩
  have F0 : F 0 = f (axis s) := by simp [F]
  have Fa : ∀ t, F (axis t) = f (axis (s + t)) := fun t => by
    simp only [F]; rw [axis_add, add_comm]
  have Fe : ∀ t, F (edge t) = f (edge (s + t)) := fun t => by
    simp only [F]; rw [edge_add, add_comm]
  have hG : 0 ≤ G := by
    have := (abs_nonneg _).trans (g 1 0)
    simpa using this
  set E : ℝ := 2 * G * a + (∫ x in a..T, (h (s + x) + h (s - x)) / sinh (π * x)) + 2 * exp (-T)
    with hE
  -- the folded middle integrand
  let q : ℝ → ℝ := fun v => -(mid F v + mid F (-v))
  have cm := mid_cont dF
  have cq : Continuous q := (cm.add (cm.comp continuous_neg)).neg
  have hq : ∀ v : ℝ, 0 < v → q v = ((f (axis (s - v))).im - (f (axis (s + v))).im) / sinh (π * v) := by
    intro v hv
    simp only [q]
    rw [mid_eq _ hv.ne', mid_eq _ (neg_ne_zero.mpr hv.ne'), Fa, Fa, mul_neg, sinh_neg, ← sub_eq_add_neg]
    field_simp
    ring
  have ck : ContinuousOn (fun x => (h (s + x) + h (s - x)) / sinh (π * x)) (Set.Icc a T) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    exact (sinh_pi_pos (ha.trans_le hx.1)).ne'
  have near : ∫ v in (0 : ℝ)..a, q v ≤ 2 * G * a := by
    have h1 : ∫ v in (0 : ℝ)..a, q v ≤ ∫ _ in (0 : ℝ)..a, 2 * G := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo ha.le (cq.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun v hv => ?_
      have hv0 := hv.1
      have hs := sinh_pi_pos hv0
      rw [hq v hv0, div_le_iff₀ hs]
      refine (le_abs_self _).trans ((g _ _).trans ?_)
      rw [show s - v - (s + v) = -(2 * v) by ring, abs_neg, abs_of_pos (by positivity)]
      nlinarith [sinh_lower_pos hv0.le]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    linarith
  have middle : ∫ v in a..T, q v ≤ ∫ x in a..T, (h (s + x) + h (s - x)) / sinh (π * x) := by
    refine intervalIntegral.integral_mono_on haT (cq.intervalIntegrable _ _)
      (ck.intervalIntegrable_of_Icc haT) fun v hv => ?_
    have hv0 : 0 < v := ha.trans_le hv.1
    rw [hq v hv0]
    refine div_le_div_of_nonneg_right ?_ (sinh_pi_pos hv0).le
    have h1 := (abs_le.mp (i (s + v))).1
    have h2 := (abs_le.mp (i (s - v))).2
    linarith
  have far : ∀ t, T ≤ t → ∫ v in T..t, q v ≤ 2 * exp (-T) := by
    intro t ht
    have h1 : ∫ v in T..t, q v ≤ ∫ v in T..t, 2 * exp (-v) := by
      refine intervalIntegral.integral_mono_on ht (cq.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun v : ℝ => 2 * exp (-v)).intervalIntegrable _ _) fun v hv => ?_
      have hv1 : 1 ≤ v := hT.trans hv.1
      have hv0 : 0 < v := by linarith
      rw [hq v hv0, div_eq_mul_one_div]
      refine mul_le_mul ?_ (inv_sinh_le hv1) (by have := sinh_pi_pos hv0; positivity) zero_le_two
      have h1 := (abs_le.mp (l (s + v))).1
      have h2 := (abs_le.mp (l (s - v))).2
      linarith
    have h2 : ∫ v in T..t, 2 * exp (-v) = 2 * (exp (-T) - exp (-t)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg fun v => exp v,
        integral_exp]
    rw [h2] at h1
    linarith [exp_pos (-t)]
  have low : ∀ t, T ≤ t → -E ≤ ∫ v in -t..t, mid F v := by
    intro t ht
    have h1 : -∫ v in -t..t, mid F v = ∫ v in (0 : ℝ)..t, q v := by
      rw [fold_integral cm, ← intervalIntegral.integral_neg]
    have h2 : ∫ v in (0 : ℝ)..t, q v =
        (∫ v in (0 : ℝ)..a, q v) + (∫ v in a..T, q v) + ∫ v in T..t, q v := by
      rw [intervalIntegral.integral_add_adjacent_intervals (cq.intervalIntegrable _ _)
        (cq.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
        (cq.intervalIntegrable _ _) (cq.intervalIntegrable _ _)]
    have h3 := far t ht
    rw [hE]
    linarith
  have lim := (sech_limit.mul_const (B - (F 0).re)).add (edge_limit dF bF)
  rw [one_mul, add_zero] at lim
  have k : -E ≤ B - (F 0).re := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop T] with t ht
    have ht0 : 0 ≤ t := by linarith
    have v := intervalIntegral.integral_mono_on (neg_le_self ht0) (μ := volume)
      ((other_cont dF).intervalIntegrable _ _)
      ((sech_cont.mul_const (B - (F 0).re)).intervalIntegrable _ _)
      (fun x _ => mul_le_mul_of_nonneg_left (sub_le_sub ((Fe x).symm ▸ r (s + x)) le_rfl)
        (sech_pos x).le)
    rw [intervalIntegral.integral_mul_const] at v
    linarith [low t ht]
  rw [F0] at k
  linarith

end Contour

/-! ### The mean of the kernel integral: Eq. (192) -/

section Average
variable {d : ℝ → ℝ} {v a T : ℝ}

theorem stripWeight_pos (t : ℝ) : 0 < stripWeight t := by
  have := cosh_pos (π * t)
  unfold stripWeight; positivity

theorem stripWeight_cont : Continuous stripWeight := by
  unfold stripWeight
  exact continuous_const.div (by fun_prop) fun t => by have := cosh_pos (π * t); positivity

/-- Arithmetic and geometric means, against the weight. -/
theorem weight_split (y D : ℝ) {k : ℝ} (hk : 0 < k) :
    D ≤ k / 2 * (stripWeight y * D ^ 2) + 1 / (2 * k * stripWeight y) := by
  have hw := stripWeight_pos y
  have hm : 0 < k * stripWeight y := mul_pos hk hw
  have h : k / 2 * (stripWeight y * D ^ 2) + 1 / (2 * k * stripWeight y) - D =
      (k * stripWeight y * D - 1) ^ 2 / (2 * (k * stripWeight y)) := by
    field_simp
    ring
  have h2 : 0 ≤ (k * stripWeight y * D - 1) ^ 2 / (2 * (k * stripWeight y)) := by positivity
  linarith

/-- The inverse weight at distance at most one from `x`. -/
theorem inv_weight_le {y x : ℝ} (h : |y| ≤ 1 + |x|) :
    1 / stripWeight y ≤ 367 * exp (π * |x|) ^ 2 := by
  have h1 : cosh (π * y) ≤ exp π * exp (π * |x|) := by
    rw [← exp_add]
    refine cosh_upper ?_
    rw [abs_mul, abs_of_pos pi_pos]
    nlinarith [pi_pos]
  have h2 := pow_le_pow_left₀ (cosh_pos _).le h1 2
  have h3 : exp π ^ 2 ≤ 24 ^ 2 := pow_le_pow_left₀ (exp_pos _).le StripBounds.exp_pi_lt.le 2
  rw [stripWeight, one_div, inv_div, div_le_iff₀ pi_pos]
  have h4 : exp π ^ 2 * exp (π * |x|) ^ 2 ≤ 24 ^ 2 * exp (π * |x|) ^ 2 :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 : 0 < exp (π * |x|) ^ 2 := by positivity
  rw [mul_pow] at h2
  nlinarith [Real.pi_gt_d2]

/-- The mean over a window of length two, at distance `x` from the origin. -/
theorem window_bound (hc : Continuous d) (hv : 0 < v)
    (hi : Integrable fun t => stripWeight t * d t ^ 2)
    (hb : ∫ t, stripWeight t * d t ^ 2 ≤ 2 * v) (x : ℝ) :
    ∫ s in (-1 : ℝ)..1, d (s + x) ≤ 400 * (exp (π * |x|) * √v) := by
  have hr : 0 < √v := Real.sqrt_pos.mpr hv
  have he := exp_pos (π * |x|)
  set k : ℝ := exp (π * |x|) / √v with hk
  have hk0 : 0 < k := by positivity
  have c1 : Continuous fun s => stripWeight (s + x) * d (s + x) ^ 2 :=
    (stripWeight_cont.comp (continuous_add_const x)).mul ((hc.comp (continuous_add_const x)).pow 2)
  have h1 : ∫ s in (-1 : ℝ)..1, d (s + x) ≤ ∫ s in (-1 : ℝ)..1,
      (k / 2 * (stripWeight (s + x) * d (s + x) ^ 2) + 367 * exp (π * |x|) ^ 2 / (2 * k)) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((hc.comp (continuous_add_const x)).intervalIntegrable _ _)
      (((c1.const_mul _).add continuous_const).intervalIntegrable _ _) fun s hs => ?_
    refine (weight_split (s + x) (d (s + x)) hk0).trans (add_le_add_right ?_ _)
    have h2 := inv_weight_le (y := s + x) (x := x)
      ((abs_add_le _ _).trans (add_le_add_left (abs_le.mpr hs) _))
    calc 1 / (2 * k * stripWeight (s + x)) = 1 / stripWeight (s + x) / (2 * k) := by
          rw [div_div, mul_comm]
      _ ≤ _ := div_le_div_of_nonneg_right h2 (by positivity)
  rw [intervalIntegral.integral_add ((c1.const_mul _).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_comp_add_right fun t => stripWeight t * d t ^ 2] at h1
  have h2 : ∫ t in (-1 + x)..(1 + x), stripWeight t * d t ^ 2 ≤ 2 * v := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_le_integral hi (.of_forall fun t =>
      mul_nonneg (stripWeight_nonneg t) (sq_nonneg _))).trans hb
  have h3 : k / 2 * (∫ t in (-1 + x)..(1 + x), stripWeight t * d t ^ 2) ≤ exp (π * |x|) * √v := by
    calc _ ≤ k / 2 * (2 * v) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = exp (π * |x|) * (v / √v) := by rw [hk]; ring
      _ = _ := by rw [Real.div_sqrt]
  have h4 : (1 - (-1 : ℝ)) * (367 * exp (π * |x|) ^ 2 / (2 * k)) = 367 * (exp (π * |x|) * √v) := by
    rw [hk]
    field_simp
    ring
  rw [h4] at h1
  nlinarith [mul_pos he hr]

theorem exp_le_sinh {y : ℝ} (hy : 0 < y) : exp y ≤ (2 + 1 / y) * sinh y := by
  have h1 := Real.add_one_le_exp (2 * y)
  have h2 : exp (2 * y) = exp y * exp y := by rw [← exp_add]; ring_nf
  have h3 : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
  have h4 := exp_pos y
  have h5 := exp_pos (-y)
  have h6 : (2 * y + 1) * exp (-y) ≤ exp y := by
    have := mul_le_mul_of_nonneg_right h1 h5.le
    rw [h2, mul_assoc, h3, mul_one] at this
    exact this
  rw [sinh_eq, show (2 + 1 / y) * ((exp y - exp (-y)) / 2) =
    ((2 * y + 1) * exp y - (2 * y + 1) * exp (-y)) / (2 * y) by field_simp, le_div_iff₀ (by positivity)]
  linarith

theorem exp_div_sinh {x : ℝ} (hx : 0 < x) : exp (π * x) / sinh (π * x) ≤ 2 + 1 / x := by
  have hs := sinh_pi_pos hx
  rw [div_le_iff₀ hs]
  refine (exp_le_sinh (by positivity : 0 < π * x)).trans (mul_le_mul_of_nonneg_right ?_ hs.le)
  have h1 : 1 / (π * x) ≤ 1 / x := one_div_le_one_div_of_le hx (by nlinarith [Real.pi_gt_three])
  linarith

/-- The kernel integral of Eq. (192), as a function of the time. -/
def tail (d : ℝ → ℝ) (a T s : ℝ) : ℝ :=
  ∫ x in a..T, (2 * d (s + x) + 2 * d (s - x)) / sinh (π * x)

theorem tail_eq (haT : a ≤ T) (s : ℝ) : tail d a T s =
    ∫ x in a..T, (2 * d (s + x) + 2 * d (s - x)) * (sinh (π * max a x))⁻¹ := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le haT] at hx
  dsimp only
  rw [max_eq_right hx.1, div_eq_mul_inv]

theorem kernel_cont (hc : Continuous d) (ha : 0 < a) : Continuous (Function.uncurry fun s x : ℝ =>
    (2 * d (s + x) + 2 * d (s - x)) * (sinh (π * max a x))⁻¹) := by
  have h1 : Continuous fun x : ℝ => (sinh (π * max a x))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x => (sinh_pi_pos (lt_max_of_lt_left ha)).ne'
  have h2 := h1.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
  exact ((by fun_prop : Continuous fun p : ℝ × ℝ => 2 * d (p.1 + p.2) + 2 * d (p.1 - p.2))).mul h2

theorem tail_cont (hc : Continuous d) (ha : 0 < a) (haT : a ≤ T) : Continuous (tail d a T) := by
  simp only [funext (tail_eq (d := d) haT)]
  exact interval_cont (kernel_cont hc ha) a T

/-- **The average in Eq. (192).** The kernel is at most `C e^{-π|x|} (1 + 1/|x|)`, which compensates the
growth of the inverse weight. -/
theorem tail_average (hc : Continuous d) (hv : 0 < v)
    (hi : Integrable fun t => stripWeight t * d t ^ 2)
    (hb : ∫ t, stripWeight t * d t ^ 2 ≤ 2 * v) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫ s in (-1 : ℝ)..1, tail d a (1 + log (1 / a)) s ≤ 6400 * (√v * (1 + log (1 / a))) := by
  have hl : 0 ≤ log (1 / a) := log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  set T := 1 + log (1 / a) with hT
  have haT : a ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hr : 0 ≤ √v := Real.sqrt_nonneg v
  simp only [tail_eq (d := d) haT]
  rw [interval_swap (kernel_cont hc ha) (by norm_num) haT]
  have h1 : ∀ x ∈ Set.Icc a T, ∫ s in (-1 : ℝ)..1,
      (2 * d (s + x) + 2 * d (s - x)) * (sinh (π * max a x))⁻¹ ≤ 1600 * √v * (2 + 1 / x) := by
    intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have hs := sinh_pi_pos hx0
    have c1 : Continuous fun s => 2 * d (s + x) := by fun_prop
    have c2 : Continuous fun s => 2 * d (s - x) := by fun_prop
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add (c1.intervalIntegrable _ _)
      (c2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, max_eq_right hx.1]
    have h2 := window_bound hc hv hi hb x
    have h3 := window_bound hc hv hi hb (-x)
    rw [abs_neg] at h3
    rw [abs_of_pos hx0] at h2 h3
    simp only [← sub_eq_add_neg] at h3
    calc _ ≤ 1600 * (exp (π * x) * √v) * (sinh (π * x))⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hs.le)
      _ = 1600 * √v * (exp (π * x) / sinh (π * x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_div_sinh hx0) (by positivity)
  have c0 : ContinuousOn (fun x : ℝ => 1 / x) (Set.uIcc a T) := by
    rw [Set.uIcc_of_le haT]
    exact continuousOn_const.div continuousOn_id fun x hx => (ha.trans_le hx.1).ne'
  have h2 := intervalIntegral.integral_mono_on haT (μ := volume)
    ((interval_cont (f := fun x s => (2 * d (s + x) + 2 * d (s - x)) * (sinh (π * max a x))⁻¹)
      ((kernel_cont hc ha).comp continuous_swap) (-1) 1).intervalIntegrable _ _)
    (((continuousOn_const.add c0).const_smul (1600 * √v)).intervalIntegrable) h1
  refine h2.trans ?_
  have h3 : ∫ x in a..T, (1600 * √v) • ((2 : ℝ) + 1 / x) = 1600 * √v * ((T - a) * 2 + log (T / a)) := by
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_add
      (continuous_const.intervalIntegrable _ _) c0.intervalIntegrable,
      intervalIntegral.integral_const, integral_one_div_of_pos ha hT0, smul_eq_mul, smul_eq_mul]
  refine h3.trans_le ?_
  have h4 : log (T / a) ≤ (T - 1) + (T - 1) := by
    rw [div_eq_mul_one_div, log_mul hT0.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos hT0
    linarith
  have h5 : (T - a) * 2 + log (T / a) ≤ 4 * T := by linarith
  calc _ ≤ 1600 * √v * (4 * T) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

end Average

/-! ### Blocks of operators -/

section Blocks
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The blocks of an operator on `AB` in two indices of `A`, as operators on `B`. -/
def blockA (V : Op (A × B)) (i : A × A) : Op B := Matrix.of fun b b' => V (i.1, b) (i.2, b')

/-- The blocks of an operator on `BC` in two indices of `C`, as operators on `B`. -/
def blockC (W : Op (B × C)) (j : C × C) : Op B := Matrix.of fun b b' => W (b, j.1) (b', j.2)

theorem blockA_left (M : Op B) (V : Op (A × B)) (i : A × A) :
    blockA (sndOp A B M * V) i = M * blockA V i := by
  ext b b'
  simp [blockA, snd_eq, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply,
    ite_mul]

theorem blockA_right (V : Op (A × B)) (M : Op B) (i : A × A) :
    blockA (V * sndOp A B M) i = blockA V i * M := by
  ext b b'
  simp [blockA, snd_eq, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply,
    mul_ite]

theorem blockC_right (W : Op (B × C)) (M : Op B) (j : C × C) :
    blockC (W * fstOp B C M) j = blockC W j * M := by
  ext b b'
  simp [blockC, fst_eq, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply,
    mul_ite]

omit [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem blockA_gram (V : Op (A × B)) :
    ∑ i, (blockA V i)ᴴ * blockA V i = matPtrace1 (Vᴴ * V) := by
  ext b b'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, blockA, of_apply, matPtrace1,
    Fintype.sum_prod_type]
  exact sum_comm

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem blockC_gram (W : Op (B × C)) :
    ∑ j, (blockC W j)ᴴ * blockC W j = matPtrace2 (Wᴴ * W) := by
  ext b b'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, blockC, of_apply, matPtrace2,
    Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem blockA_outer (V : Op (A × B)) :
    ∑ i, blockA V i * (blockA V i)ᴴ = matPtrace1 (V * Vᴴ) := by
  ext b b'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, blockA, of_apply, matPtrace1,
    Fintype.sum_prod_type]

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem blockC_outer (W : Op (B × C)) :
    ∑ j, blockC W j * (blockC W j)ᴴ = matPtrace2 (W * Wᴴ) := by
  ext b b'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, blockC, of_apply, matPtrace2,
    Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The vectorization of an operator on `ABC`: rows hold the four indices of `C` and `A`, columns the
two indices of `B`. -/
def vect (W : Op ((A × B) × C)) : Matrix ((C × C) × (A × A)) (B × B) ℂ :=
  Matrix.of fun p e => W ((p.2.1, e.1), p.1.1) ((p.2.2, e.2), p.1.2)

/-- The rows are the indices of `A'` and `C`, which are kept. -/
def keep (W : Op ((A × B) × C)) : Matrix (A × C) ((A × B) × (B × C)) ℂ :=
  Matrix.of fun p e => W (e.1, p.2) ((p.1, e.2.1), e.2.2)

omit [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem vect_sub (V W : Op ((A × B) × C)) : vect (V - W) = vect V - vect W := rfl

def vectEquiv (A B C : Type) :
    ((C × C) × (A × A)) × (B × B) ≃ ((A × B) × C) × ((A × B) × C) where
  toFun p := (((p.1.2.1, p.2.1), p.1.1.1), ((p.1.2.2, p.2.2), p.1.1.2))
  invFun p := (((p.1.2, p.2.2), (p.1.1.1, p.2.1.1)), (p.1.1.2, p.2.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def keepEquiv (A B C : Type) :
    (A × C) × ((A × B) × (B × C)) ≃ ((A × B) × C) × ((A × B) × C) where
  toFun p := ((p.2.1, p.1.2), ((p.1.1, p.2.2.1), p.2.2.2))
  invFun p := ((p.2.1.1, p.1.2), (p.1.1, (p.2.1.2, p.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem vect_hs (W : Op ((A × B) × C)) : matHsNorm (vect W) = matHsNorm W := by
  unfold matHsNorm
  rw [matHsNormSq_eq_sum, matHsNormSq_eq_sum]
  exact congrArg Real.sqrt (by
    simpa only [Fintype.sum_prod_type] using
      (vectEquiv A B C).sum_comp (fun ij => ‖W ij.1 ij.2‖ ^ 2))

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem keep_hs (W : Op ((A × B) × C)) : matHsNorm (keep W) = matHsNorm W := by
  unfold matHsNorm
  rw [matHsNormSq_eq_sum, matHsNormSq_eq_sum]
  exact congrArg Real.sqrt (by
    simpa only [Fintype.sum_prod_type] using
      (keepEquiv A B C).sum_comp (fun ij => ‖W ij.1 ij.2‖ ^ 2))

/-- Entries of a product of an operator on `AB` and one on `BC`. -/
theorem entry_first (V : Op (A × B)) (W : Op (B × C)) (x y : (A × B) × C) :
    (onAB V * onBC W : Op ((A × B) × C)) x y =
      (blockA V (x.1.1, y.1.1) * blockC W (x.2, y.2)) x.1.2 y.1.2 := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  obtain ⟨⟨a', b'⟩, c'⟩ := y
  rw [onAB_eq, onBC_eq]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, ite_mul, mul_ite,
    blockA, blockC]

theorem entry_second (V : Op (A × B)) (W : Op (B × C)) (x y : (A × B) × C) :
    (onBC W * onAB V : Op ((A × B) × C)) x y =
      (blockC W (x.2, y.2) * blockA V (x.1.1, y.1.1)) x.1.2 y.1.2 := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  obtain ⟨⟨a', b'⟩, c'⟩ := y
  rw [onAB_eq, onBC_eq]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, ite_mul, mul_ite,
    blockA, blockC]

end Blocks

/-! ### The two channels and the crossed matrix -/

section Families
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] (Ω : State ((A × B) × C))
open Columns

/-- `K_i` of the paper: the blocks of `√X s^{-1/2}`. -/
def famA (i : A × A) : Op B := blockA ((left Ω).eval sqrt * sndOp A B (invRoot (right (left Ω)))) i

/-- `L_j` of the paper: the blocks of `√Y s^{-1/2}`. -/
def famC (j : C × C) : Op B :=
  blockC ((right (ungroup Ω)).eval sqrt * fstOp B C (invRoot (right (left Ω)))) j

variable {Ω}

/-- Eq. (181), first identity. -/
theorem famA_iso (hp : Ω.Faithful) : Iso (famA Ω) := by
  apply Iso.of_sum
  have h := Transfer.joint_isometry (faithful_left hp) (z := 1 / 2) (by norm_num)
  rw [Transfer.jointColumn, cp_half] at h
  exact (blockA_gram _).trans h

/-- Eq. (181), first identity, for `L`. -/
theorem famC_iso (hp : Ω.Faithful) : Iso (famC Ω) := by
  apply Iso.of_sum
  refine (blockC_gram _).trans ?_
  have hs := faithful_right (faithful_left hp)
  rw [conjTranspose_mul, ← embed_star, invRoot_star, root_star, Matrix.mul_assoc,
    ← Matrix.mul_assoc (State.eval _ _), root_sq, ← Matrix.mul_assoc, ptr2_right, ptr2_left, ← left_mat,
    same_middle, invRoot_cancel hs]

theorem invRoot_mul_root {ρ : State B} (h : ρ.Faithful) :
    invRoot ρ * ρ.eval sqrt = 1 := by
  rw [invRoot, ← cp_half, cp_mul, neg_add_cancel, cp_full _ h]

/-- Eq. (181), second identity. -/
theorem famA_stationary (hp : Ω.Faithful) : Columns.Stationary (right (left Ω)) (famA Ω) := by
  have hs := faithful_right (faithful_left hp)
  have e : ∀ i, famA Ω i * (right (left Ω)).mat * (famA Ω i)ᴴ =
      blockA ((left Ω).eval sqrt) i * (blockA ((left Ω).eval sqrt) i)ᴴ := fun i => by
    rw [famA, blockA_right, conjTranspose_mul, invRoot_star, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (State.mat _), ← Matrix.mul_assoc (invRoot _), ← Matrix.mul_assoc (invRoot _),
      invRoot_cancel hs, Matrix.one_mul]
  rw [Columns.Stationary, sum_congr rfl fun i _ => e i, blockA_outer, root_star, root_sq, right_mat]

/-- Eq. (181), second identity, for `L`. -/
theorem famC_stationary (hp : Ω.Faithful) : Columns.Stationary (right (left Ω)) (famC Ω) := by
  have hs := faithful_right (faithful_left hp)
  have e : ∀ i, famC Ω i * (right (left Ω)).mat * (famC Ω i)ᴴ =
      blockC ((right (ungroup Ω)).eval sqrt) i * (blockC ((right (ungroup Ω)).eval sqrt) i)ᴴ :=
    fun i => by
    rw [famC, blockC_right, conjTranspose_mul, invRoot_star, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (State.mat _), ← Matrix.mul_assoc (invRoot _), ← Matrix.mul_assoc (invRoot _),
      invRoot_cancel hs, Matrix.one_mul]
  rw [Columns.Stationary, sum_congr rfl fun i _ => e i, blockC_outer, root_star, root_sq, ← left_mat,
    same_middle]

theorem star_axis (t : ℝ) : star (axis t) = -axis t := by
  apply Complex.ext <;> simp

omit [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem vect_ext {M : Matrix ((C × C) × (A × A)) (B × B) ℂ} {W : Op ((A × B) × C)}
    (h : ∀ c c' a a' b b', M ((c, c'), (a, a')) (b, b') = W ((a, b), c) ((a', b'), c')) :
    M = vect W := by
  ext ⟨⟨c, c'⟩, ⟨a, a'⟩⟩ ⟨b, b'⟩
  exact h _ _ _ _ _ _

/-- **Eq. (183), first half.** -/
theorem packet_product (hp : Ω.Faithful) (t : ℝ) :
    packet (right (left Ω)) (rl (famC Ω) (forward (right (left Ω)) t (famA Ω))) =
      vect (turnedProduct Ω t) := by
  have hs := faithful_right (faithful_left hp)
  have e : turnedProduct Ω t = onAB (sndOp A B (cp (right (left Ω)) (axis t)) *
      (left Ω).eval sqrt * sndOp A B (cp (right (left Ω)) (-edge t))) *
        onBC ((right (ungroup Ω)).eval sqrt) := by
    simp only [turnedProduct, onAB, onB, map_mul]
  have e1 : ∀ i j, forward (right (left Ω)) t (famA Ω) i * famC Ω j * (right (left Ω)).eval sqrt =
      cp (right (left Ω)) (axis t) * blockA ((left Ω).eval sqrt) i *
        cp (right (left Ω)) (-edge t) * blockC ((right (ungroup Ω)).eval sqrt) j := by
    intro i j
    have e2 : invRoot (right (left Ω)) * cp (right (left Ω)) (-axis t) =
        cp (right (left Ω)) (-edge t) := by
      rw [invRoot, cp_mul]
      congr 1
      simp only [edge, line, axis]
      push_cast
      ring
    rw [forward, Locality.rotate, cp_axis_star, famA, famC, blockA_right, blockC_right, ← e2]
    simp only [Matrix.mul_assoc]
    rw [invRoot_mul_root hs, Matrix.mul_one]
  refine vect_ext fun c c' a a' b b' => ?_
  rw [e, entry_first, blockA_right, blockA_left, ← e1]
  rfl

/-- **Eq. (183), second half.** -/
theorem packet_adjoint (t : ℝ) :
    packet (right (left Ω)) (lr (famC Ω) (forward (right (left Ω)) t (famA Ω))) =
      vect (turnedProduct Ω t)ᴴ := by
  have e : (turnedProduct Ω t)ᴴ = onBC ((right (ungroup Ω)).eval sqrt) *
      onAB (sndOp A B (cp (right (left Ω)) (star (-edge t))) *
        (left Ω).eval sqrt * sndOp A B (cp (right (left Ω)) (-axis t))) := by
    simp only [turnedProduct, onAB, onB, onBC, conjTranspose_mul, ← embed_star, root_star, cp_star,
      star_axis, map_mul, Matrix.mul_assoc]
  have e1 : ∀ i j, famC Ω j * forward (right (left Ω)) t (famA Ω) i * (right (left Ω)).eval sqrt =
      blockC ((right (ungroup Ω)).eval sqrt) j * (cp (right (left Ω)) (star (-edge t)) *
        blockA ((left Ω).eval sqrt) i * cp (right (left Ω)) (-axis t)) := by
    intro i j
    have e2 : invRoot (right (left Ω)) * cp (right (left Ω)) (axis t) =
        cp (right (left Ω)) (star (-edge t)) := by
      rw [invRoot, cp_mul]
      congr 1
      apply Complex.ext <;> simp
    have e3 : invRoot (right (left Ω)) * (cp (right (left Ω)) (-axis t) *
        (right (left Ω)).eval sqrt) = cp (right (left Ω)) (-axis t) := by
      rw [invRoot, ← cp_half, cp_mul, cp_mul]
      congr 1
      ring
    rw [forward, Locality.rotate, cp_axis_star, famA, famC, blockA_right, blockC_right, ← e2]
    simp only [Matrix.mul_assoc]
    rw [e3]
  refine vect_ext fun c c' a a' b b' => ?_
  rw [e, entry_second, blockA_right, blockA_left, ← e1]
  rfl

end Families

/-! ### Restricting the tests to `A'` and `C` -/

section Restrict
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The indices of `A'` and `C` are kept, those of `A` and `C'` are traced out. -/
def liftEquiv (A C : Type) : (C × C) × (A × A) ≃ (A × C) × (A × C) where
  toFun p := ((p.2.2, p.1.1), (p.2.1, p.1.2))
  invFun q := ((q.1.2, q.2.2), (q.2.1, q.1.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- A test on `A'` and `C`, extended by the identity. -/
def lift (M : Op (A × C)) : Op ((C × C) × (A × A)) := onFactor (liftEquiv A C) M

theorem lift_herm {M : Op (A × C)} (h : HermTest M) : HermTest (lift M) :=
  ⟨embed_hermitian _ h.1, (embed_norm _ _).trans h.2⟩

/-- Extension by the identity commutes with the partial transpose. -/
theorem lift_pt (M : Op (A × C)) : ptRight (lift M) = lift (pt M) := by
  ext ⟨⟨c, c'⟩, ⟨a, a'⟩⟩ ⟨⟨d, d'⟩, ⟨b, b'⟩⟩
  simp only [ptRight, lift, onFactor_apply, of_apply, submatrix_apply, liftEquiv, Equiv.coe_fn_mk,
    kroneckerMap_apply, pt, one_apply, Prod.mk.injEq, eq_comm]

theorem lift_pt_norm (M : Op (A × C)) : ‖ptRight (lift M)‖ ≤ ‖ptRight M‖ := by
  rw [lift_pt, pt_eq, op_transpose]
  exact embed_norm _ _

omit [DecidableEq B] in
/-- Tracing out `A`, `C'` and both copies of `B`. -/
theorem lift_trace (M : Op (A × C)) (V W : Op ((A × B) × C)) :
    trace (lift M * (vect V * (vect W)ᴴ)) = trace (M * (keep V * (keep W)ᴴ)) := by
  have h : restrictTo (liftEquiv A C).symm (vect V * (vect W)ᴴ) = keep V * (keep W)ᴴ := by
    ext ⟨a', c⟩ ⟨b', d⟩
    simp only [restrictTo, matPtrace2, submatrix_apply, Matrix.mul_apply, conjTranspose_apply, vect, keep,
      of_apply, liftEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    exact sum_comm
  rw [← h, trace_mul_comm M, restrict_pair, trace_mul_comm]
  rfl

/-- The test of Eq. (184), restricted to `A'` and `C`. -/
def probe (Ω : State ((A × B) × C)) (M : Op (A × C)) (z : ℂ) : ℂ :=
  Columns.test (right (left Ω)) (famC Ω) (famA Ω) (lift M) z

/-- Two arrays with the traced indices contracted. -/
def pairing (M : Op (A × C)) (V W : Op ((A × B) × C)) : ℂ := trace (M * (keep V * (keep W)ᴴ))

omit [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem keep_sub (V W : Op ((A × B) × C)) : keep (V - W) = keep V - keep W := rfl

omit [DecidableEq B] in
/-- Cauchy–Schwarz for two pairs of arrays. -/
theorem pairing_sub_le {M : Op (A × C)} (hm : ‖M‖ ≤ 1) (V W V' W' : Op ((A × B) × C)) :
    ‖pairing M V W - pairing M V' W'‖ ≤
      matHsNorm (V - V') * matHsNorm W + matHsNorm V' * matHsNorm (W - W') := by
  have e : pairing M V W - pairing M V' W' =
      trace (M * (keep (V - V') * (keep W)ᴴ + keep V' * (keep (W - W'))ᴴ)) := by
    rw [pairing, pairing, ← trace_sub, ← Matrix.mul_sub, keep_sub, keep_sub, conjTranspose_sub,
      Matrix.sub_mul, Matrix.mul_sub (keep V'), sub_add_sub_cancel]
  rw [e]
  refine (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
    ((mul_le_of_le_one_left (trNorm_nonneg _) hm).trans ((trNorm_add_le _ _).trans ?_))
  have h1 := tr_cross (keep (V - V')) (keep W)
  have h2 := tr_cross (keep V') (keep (W - W'))
  rw [keep_hs, keep_hs] at h1 h2
  exact add_le_add h1 h2

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem pairing_real {M : Op (A × C)} (hm : M.IsHermitian) (V : Op ((A × B) × C)) :
    (pairing M V V).im = 0 := by
  have h : star (pairing M V V) = pairing M V V := by
    rw [pairing, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hm.eq, trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp h

variable {Ω : State ((A × B) × C)}

/-- The remark below Eq. (184): at real times `F(t)` is a partial trace of `vec Z(t)† ⊗ vec Z(t)`. -/
theorem probe_axis (hp : Ω.Faithful) (M : Op (A × C)) (t : ℝ) :
    probe Ω M (axis t) = pairing M (turnedProduct Ω t)ᴴ (turnedProduct Ω t) := by
  rw [probe, Columns.test, Columns.crossed_axis, packet_adjoint, packet_product hp, lift_trace,
    pairing]

theorem probe_diff (hp : Ω.Faithful) (M : Op (A × C)) : Differentiable ℂ (probe Ω M) :=
  Columns.test_diff (faithful_right (faithful_left hp)) _ _ _

theorem probe_uniform (Ω : State ((A × B) × C)) (M : Op (A × C)) : Uniform (probe Ω M) :=
  Columns.test_uniform _ _ _ _

/-- Eq. (189): the partial transpose on the displaced line has trace norm at most one. -/
theorem probe_edge (hp : Ω.Faithful) (M : Op (A × C)) (t : ℝ) :
    ‖probe Ω M (edge t)‖ ≤ ‖ptRight M‖ :=
  (Columns.test_right (faithful_right (faithful_left hp)) (famC_iso hp) (famA_stationary hp) _ t).trans
    (lift_pt_norm M)

/-- Eq. (185), first bound. -/
theorem probe_one (hp : Ω.Faithful) {M : Op (A × C)} (h : HermTest M) (t : ℝ) :
    ‖probe Ω M (axis t)‖ ≤ 1 :=
  Columns.test_left (faithful_right (faithful_left hp)) (famC_iso hp) (famA_iso hp) (lift_herm h).2 t

theorem turnedProduct_unit (hp : Ω.Faithful) (t : ℝ) : matHsNorm (turnedProduct Ω t) = 1 := by
  rw [← vect_hs, ← packet_product hp, Columns.packet_hs]
  exact ((famC_iso hp).rl ((famA_iso hp).forward (faithful_right (faithful_left hp)) t)).size_eq _

end Restrict

/-! ### The speed of the product: the derivative bound in Eq. (185) -/

section Speed
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- **Eq. (186).** The second moment of `log p` for the spectral weights of a state. -/
theorem second_moment {ρ : State B} (hp : ρ.Faithful) :
    ∑ i, ρ.p i * log (ρ.p i) ^ 2 ≤ (2 * (1 + log (Fintype.card B))) ^ 2 := by
  have hd1 : 1 ≤ (Fintype.card B : ℝ) := by
    have : Nonempty B := nonempty_state ρ
    exact_mod_cast Fintype.card_pos (α := B)
  have hd : 0 < (Fintype.card B : ℝ) := by linarith
  have hl := log_card_nonneg B
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  set L := log 2 + log (Fintype.card B) with hL
  have hL0 : 0 ≤ L := add_nonneg h2 hl
  have he : exp (-L) = (2 * Fintype.card B : ℝ)⁻¹ := by
    rw [hL, exp_neg, exp_add, exp_log hd, exp_log (by norm_num)]
  have h1 : ∀ i, ρ.p i * log (ρ.p i) ^ 2 ≤
      ρ.p i * L ^ 2 + 2 * (L + 1) * exp (-L) * (ρ.p i + 1) := by
    intro i
    have h3 := mul_le_mul_of_nonneg_left (square_split (log (ρ.p i)) hL0) (ρ.pos i)
    have h4 : ρ.p i * (exp (log (ρ.p i)) + exp (-log (ρ.p i))) ≤ ρ.p i + 1 := by
      rw [exp_neg, exp_log (hp i), mul_add, mul_inv_cancel₀ (hp i).ne']
      nlinarith [ρ.prob_le_one i, ρ.pos i]
    have h5 : 0 ≤ 2 * (L + 1) * exp (-L) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 h5]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_add_distrib, ρ.sum, sum_const, card_univ,
    nsmul_eq_mul, mul_one, one_mul, he]
  have h6 : 2 * (L + 1) * (2 * Fintype.card B : ℝ)⁻¹ * (1 + Fintype.card B) ≤ 2 * (L + 1) := by
    rw [mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_one₀ (by positivity)]
    linarith
  have h7 := Real.log_two_lt_d9
  rw [hL] at h6 ⊢
  nlinarith [mul_nonneg hl h2, mul_nonneg h2 h2, sq_nonneg (log (Fintype.card B : ℝ))]

theorem frame_hs (ρ : State B) (d : B → ℂ) :
    matHsNorm (ρ.U * diagonal d * ρ.Uᴴ) ^ 2 = ∑ i, ‖d i‖ ^ 2 := by
  have hU : ρ.U ∈ unitaryGroup B ℂ := ρ.unit
  rw [matHsNorm_mul_unitary_right (unitaryGroup_conjTranspose hU), matHsNorm_mul_unitary_left hU,
    matHsNorm_sq, matHsNormSq_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
  simp

/-- The rotation of a purification of `ρ` by `ρ^{it}` has speed at most `2 (1 + log d)`. -/
theorem root_speed {ρ : State B} (hp : ρ.Faithful) (t u : ℝ) :
    matHsNorm ((cp ρ (axis t) - cp ρ (axis u)) * ρ.eval sqrt) ≤
      2 * (1 + log (Fintype.card B)) * |t - u| := by
  have hl := log_card_nonneg B
  apply le_of_sq_le_sq _ (by positivity)
  have e : (cp ρ (axis t) - cp ρ (axis u)) * ρ.eval sqrt = ρ.U * diagonal (fun i =>
      powerEntry (ρ.p i) (edge t) - powerEntry (ρ.p i) (edge u)) * ρ.Uᴴ := by
    rw [Matrix.sub_mul, ← edge_split, ← edge_split, cp, cp, curve, curve, ← Matrix.sub_mul,
      ← Matrix.mul_sub, diagonal_sub]
  rw [e, frame_hs]
  have h1 : ∀ i, ‖powerEntry (ρ.p i) (edge t) - powerEntry (ρ.p i) (edge u)‖ ^ 2 ≤
      |t - u| ^ 2 * (ρ.p i * log (ρ.p i) ^ 2) := by
    intro i
    have h2 : ∀ s : ℝ, powerEntry (ρ.p i) (edge s) =
        (exp (log (ρ.p i) / 2) : ℂ) * Complex.exp (Complex.I * (s * log (ρ.p i) : ℝ)) := by
      intro s
      rw [powerEntry, if_neg (hp i).ne', Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [edge, line]
      push_cast
      ring
    rw [h2, h2, ← mul_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    have h3 : exp (log (ρ.p i) / 2) ^ 2 = ρ.p i := by
      rw [sq, ← exp_add, add_halves, exp_log (hp i)]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (phase_step (log (ρ.p i)) t u) 2
    rw [mul_pow, sq_abs (log (ρ.p i))] at h4
    rw [h3]
    calc _ ≤ ρ.p i * (|t - u| ^ 2 * log (ρ.p i) ^ 2) := mul_le_mul_of_nonneg_left h4 (ρ.pos i)
      _ = _ := by ring
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (second_moment hp) (by positivity)

open Columns

/-- A family that is both an isometry and stationary moves slowly under the rotation by `ρ^{it}`. -/
theorem forward_speed {J : Type} [Fintype J] [DecidableEq J] {ρ : State B} (hp : ρ.Faithful)
    {F : J → Op B} (h1 : Iso F) (h2 : Columns.Stationary ρ F) (t u : ℝ) :
    Columns.size ρ (forward ρ t F - forward ρ u F) ≤ 4 * (1 + log (Fintype.card B)) * |t - u| := by
  have hu : cp ρ (axis u) ∈ unitaryGroup B ℂ := cp_unitary ρ hp u
  have ht : (cp ρ (axis t))ᴴ ∈ unitaryGroup B ℂ := unitaryGroup_conjTranspose (cp_unitary ρ hp t)
  let D := cp ρ (axis t) - cp ρ (axis u)
  let D' := cp ρ (axis (-t)) - cp ρ (axis (-u))
  have e : amp ρ (forward ρ t F - forward ρ u F) =
      Locality.col (post D F) * ρ.eval sqrt * (cp ρ (axis t))ᴴ +
        Locality.col (post (cp ρ (axis u)) (pre F D')) * ρ.eval sqrt := by
    have h3 : ρ.eval sqrt * (cp ρ (axis t))ᴴ = (cp ρ (axis t))ᴴ * ρ.eval sqrt := by
      rw [cp_axis_star, ← cp_half, cp_mul, cp_mul, add_comm]
    rw [amp, Matrix.mul_assoc _ (ρ.eval sqrt), h3, ← Matrix.mul_assoc, ← Matrix.add_mul]
    congr 1
    ext ⟨j, b⟩ b'
    change ((forward ρ t F - forward ρ u F) j) b b' =
      (D * F j * (cp ρ (axis t))ᴴ + cp ρ (axis u) * (F j * D')) b b'
    refine congrFun (congrFun (?_ : (_ : Op B) = _) b) b'
    simp only [Pi.sub_apply, forward, Locality.rotate, D, D', cp_axis_star, axis_neg]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have h3 : Columns.size ρ (post D F) ≤ 2 * (1 + log (Fintype.card B)) * |t - u| := by
    rw [under_stationary h2]
    exact root_speed hp t u
  have h4 : Columns.size ρ (post (cp ρ (axis u)) (pre F D')) ≤
      2 * (1 + log (Fintype.card B)) * |t - u| := by
    rw [post_size hu]
    have h5 : amp ρ (pre F D') = Locality.col F * (D' * ρ.eval sqrt) := by
      rw [amp, ← Matrix.mul_assoc]
      rfl
    rw [Columns.size, h5, h1.apply]
    refine (root_speed hp (-t) (-u)).trans_eq ?_
    rw [show -t - -u = -(t - u) by ring, abs_neg]
  rw [Columns.size, e]
  refine (hs_add _ _).trans ?_
  rw [matHsNorm_mul_unitary_right ht]
  change Columns.size ρ (post D F) + Columns.size ρ (post (cp ρ (axis u)) (pre F D')) ≤ _
  linarith

/-- **The derivative bound in Eq. (185).** -/
theorem turnedProduct_speed {Ω : State ((A × B) × C)} (hp : Ω.Faithful) (t u : ℝ) :
    matHsNorm (turnedProduct Ω t - turnedProduct Ω u) ≤
      4 * (1 + log (Fintype.card B)) * |t - u| := by
  have hs := faithful_right (faithful_left hp)
  rw [← vect_hs, vect_sub, ← packet_product hp, ← packet_product hp, packet_dist]
  have e : rl (famC Ω) (forward (right (left Ω)) t (famA Ω)) -
      rl (famC Ω) (forward (right (left Ω)) u (famA Ω)) =
      rl (famC Ω) (forward (right (left Ω)) t (famA Ω) - forward (right (left Ω)) u (famA Ω)) := by
    funext p
    simp only [Pi.sub_apply, rl, Matrix.sub_mul]
  rw [e, lr_swap, stationary_change (famC_stationary hp)]
  exact forward_speed hs (famA_iso hp) (famA_stationary hp) t u

end Speed

/-! ### The tests at one time: Eqs. (190) to (193) -/

section Time
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] (Ω : State ((A × B) × C))

/-- The error `‖Z(t) - Z_*(t)‖₂` of Eq. (180). -/
def gap (t : ℝ) : ℝ := matHsNorm (turnedProduct Ω t - turnedRoot Ω t)

theorem gap_cont : Continuous (gap Ω) := by
  have c1 : Continuous (fstOp (A × B) C) :=
    (fstOp (A × B) C).toLinearMap.continuous_of_finiteDimensional
  have c2 : Continuous (sndOp A B) := (sndOp A B).toLinearMap.continuous_of_finiteDimensional
  have c3 : Continuous (tailOp A B C) := (tailOp A B C).toLinearMap.continuous_of_finiteDimensional
  have ca : Continuous axis := by unfold axis; fun_prop
  have ce : Continuous edge := by unfold edge line; fun_prop
  have cZ : Continuous (turnedProduct Ω) :=
    (((c1.comp (c2.comp ((cp_cont _).comp ca))).mul continuous_const).mul
      (c1.comp (c2.comp ((cp_cont _).comp ce.neg)))).mul continuous_const
  have cR : Continuous (turnedRoot Ω) :=
    ((c3.comp ((cp_cont _).comp ca)).mul continuous_const).mul
      (c3.comp ((cp_cont _).comp ca.neg))
  exact hs_cont.comp (cZ.sub cR)

theorem turnedRoot_star (t : ℝ) : (turnedRoot Ω t)ᴴ = turnedRoot Ω t := by
  simp only [turnedRoot, onBC, conjTranspose_mul, ← embed_star, root_star, cp_star, star_neg, star_axis,
    neg_neg, Matrix.mul_assoc]

/-- The amplitude of Eq. (193). -/
def turnedEdge (t : ℝ) : Op ((A × B) × C) :=
  onB (cp (right (left Ω)) (axis t)) * onAB (cp (left Ω) (-axis t)) * cp Ω (edge t) *
    onBC (cp (right (ungroup Ω)) (-axis t))

variable {Ω}

theorem unit_neg {ι : Type} [Fintype ι] [DecidableEq ι] {σ : State ι} (h : σ.Faithful) (t : ℝ) :
    cp σ (-axis t) ∈ unitaryGroup ι ℂ := by
  rw [← axis_neg]
  exact cp_unitary _ h (-t)

theorem turnedRoot_unit (hp : Ω.Faithful) (t : ℝ) : matHsNorm (turnedRoot Ω t) = 1 := by
  have hY := faithful_right (faithful_ungroup hp)
  have h1 : (onBC (cp (right (ungroup Ω)) (axis t)) : Op ((A × B) × C)) ∈ unitaryGroup _ ℂ :=
    embed_unitary _ (cp_unitary _ hY t)
  have h2 : (onBC (cp (right (ungroup Ω)) (-axis t)) : Op ((A × B) × C)) ∈ unitaryGroup _ ℂ :=
    embed_unitary _ (unit_neg hY t)
  rw [turnedRoot, matHsNorm_mul_unitary_right h2, matHsNorm_mul_unitary_left h1, root_hs]

/-- Eq. (116) after the multiplications that lead to Eq. (180). -/
theorem edge_near_product (hp : Ω.Faithful) (t : ℝ) :
    matHsNorm (turnedEdge Ω t - turnedProduct Ω t) =
      matHsNorm (cp Ω (edge t) - stripProduct Ω (edge t)) := by
  have hX := faithful_left hp
  have hs := faithful_right hX
  have hY := faithful_right (faithful_ungroup hp)
  have h1 : (onB (cp (right (left Ω)) (axis t)) * onAB (cp (left Ω) (-axis t)) :
      Op ((A × B) × C)) ∈ unitaryGroup _ ℂ :=
    (unitaryGroup _ ℂ).mul_mem (embed_unitary _ (embed_unitary _ (cp_unitary _ hs t)))
      (embed_unitary _ (unit_neg hX t))
  have h2 : (onBC (cp (right (ungroup Ω)) (-axis t)) : Op ((A × B) × C)) ∈ unitaryGroup _ ℂ :=
    embed_unitary _ (unit_neg hY t)
  have e1 : (onAB (cp (left Ω) (-axis t)) : Op ((A × B) × C)) * onAB (cp (left Ω) (edge t)) =
      onAB ((left Ω).eval sqrt) := by
    rw [onAB, onAB, ← map_mul, cp_mul, ← cp_half]
    congr 3
    simp [edge, line, axis]
  have e2 : (onBC (cp (right (ungroup Ω)) (edge t)) : Op ((A × B) × C)) *
      onBC (cp (right (ungroup Ω)) (-axis t)) = onBC ((right (ungroup Ω)).eval sqrt) := by
    rw [onBC, onBC, ← map_mul, edge_mul_axis, cp_half]
  have e : turnedEdge Ω t - turnedProduct Ω t =
      (onB (cp (right (left Ω)) (axis t)) * onAB (cp (left Ω) (-axis t))) *
        (cp Ω (edge t) - stripProduct Ω (edge t)) * onBC (cp (right (ungroup Ω)) (-axis t)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, turnedEdge, turnedProduct, stripProduct, ← e1, ← e2]
    simp only [Matrix.mul_assoc]
  rw [e, matHsNorm_mul_unitary_right h2, matHsNorm_mul_unitary_left h1]

/-- Eq. (117) after the multiplications that lead to Eq. (180). -/
theorem edge_near_root (hp : Ω.Faithful) (t : ℝ) :
    matHsNorm (turnedRoot Ω t - turnedEdge Ω t) = matHsNorm (turnDefect Ω t) := by
  have hY := faithful_right (faithful_ungroup hp)
  have h2 : cp Ω (axis t) * (onBC (cp (right (ungroup Ω)) (-axis t)) : Op ((A × B) × C)) ∈
      unitaryGroup _ ℂ :=
    (unitaryGroup _ ℂ).mul_mem (cp_unitary _ hp t) (embed_unitary _ (unit_neg hY t))
  have e1 : cp Ω (-axis t) * cp Ω (edge t) = Ω.eval sqrt := by
    rw [cp_mul, ← cp_half]
    congr 1
    simp [edge, line, axis]
  have e : turnedRoot Ω t - turnedEdge Ω t =
      turnDefect Ω t * (cp Ω (axis t) * onBC (cp (right (ungroup Ω)) (-axis t))) := by
    rw [turnDefect, ← Matrix.mul_assoc, Matrix.mul_assoc _ (Ω.eval sqrt), ← edge_split', Matrix.sub_mul,
      Matrix.sub_mul, Matrix.mul_assoc (onBC _), e1, turnedRoot, turnedEdge]
  rw [e, matHsNorm_mul_unitary_right h2]

/-- The unitaries in Eq. (193) act on traced indices only. -/
theorem keep_left (U : Op (A × B)) (W : Op ((A × B) × C)) :
    keep (onAB U * W) = keep W * (Uᵀ ⊗ₖ (1 : Op (B × C))) := by
  ext ⟨a', c⟩ ⟨x, ⟨b', c'⟩⟩
  rw [onAB_eq]
  simp only [keep, of_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := A × B),
    kroneckerMap_apply, one_apply, transpose_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, if_true, sum_ite_eq']
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The same for the unitary on `B'C'`. -/
theorem keep_right (V : Op (B × C)) (W : Op ((A × B) × C)) :
    keep (W * onBC V) = keep W * ((1 : Op (A × B)) ⊗ₖ V) := by
  ext ⟨a', c⟩ ⟨x, ⟨b', c'⟩⟩
  rw [onBC_eq]
  simp [keep, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, mul_ite,
    ite_mul]

/-- The replacement in Eq. (193) does not change the marginal on `A'C`. -/
theorem gram_turnedEdge (hp : Ω.Faithful) (t : ℝ) :
    gram (keep (turnedEdge Ω t)) = gram (keep (cp Ω (edge t))) := by
  have hX := faithful_left hp
  have hs := faithful_right hX
  have hY := faithful_right (faithful_ungroup hp)
  have hU : sndOp A B (cp (right (left Ω)) (axis t)) * cp (left Ω) (-axis t) ∈ unitaryGroup _ ℂ :=
    (unitaryGroup _ ℂ).mul_mem (embed_unitary _ (cp_unitary _ hs t)) (unit_neg hX t)
  have e : turnedEdge Ω t = onAB (sndOp A B (cp (right (left Ω)) (axis t)) * cp (left Ω) (-axis t)) *
      cp Ω (edge t) * onBC (cp (right (ungroup Ω)) (-axis t)) := by
    rw [turnedEdge, onB, onAB, onAB, map_mul]
  rw [e, keep_right, gram_equiv (product_unitary (unitary_one _) (unit_neg hY t)), keep_left,
    gram_equiv (product_unitary (unitary_transpose hU) (unitary_one _))]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem hs_adjoint_sub (V W : Op ((A × B) × C)) : matHsNorm (Vᴴ - Wᴴ) = matHsNorm (V - W) := by
  rw [← conjTranspose_sub, matHsNorm_conjTranspose]

/-- Eq. (185), last bound, for one test. -/
theorem probe_im (hp : Ω.Faithful) {M : Op (A × C)} (h : HermTest M) (t : ℝ) :
    |(probe Ω M (axis t)).im| ≤ 2 * gap Ω t := by
  have h1 := pairing_sub_le h.2 (turnedProduct Ω t)ᴴ (turnedProduct Ω t) (turnedRoot Ω t)
    (turnedRoot Ω t)
  rw [turnedProduct_unit hp, turnedRoot_unit hp, mul_one, one_mul] at h1
  conv at h1 => rhs; lhs; rw [← turnedRoot_star Ω t, hs_adjoint_sub]
  have h2 := (Complex.abs_im_le_norm _).trans h1
  rw [Complex.sub_im, pairing_real h.1, sub_zero, ← probe_axis hp] at h2
  unfold gap
  linarith

/-- Eq. (185), second bound, for one test. -/
theorem probe_speed (hp : Ω.Faithful) {M : Op (A × C)} (h : HermTest M) (t u : ℝ) :
    |(probe Ω M (axis t)).im - (probe Ω M (axis u)).im| ≤
      8 * (1 + log (Fintype.card B)) * |t - u| := by
  have h1 := pairing_sub_le h.2 (turnedProduct Ω t)ᴴ (turnedProduct Ω t) (turnedProduct Ω u)ᴴ
    (turnedProduct Ω u)
  rw [hs_adjoint_sub, matHsNorm_conjTranspose, turnedProduct_unit hp, turnedProduct_unit hp, mul_one,
    one_mul, ← probe_axis hp, ← probe_axis hp] at h1
  have h2 := (Complex.abs_im_le_norm _).trans h1
  rw [Complex.sub_im] at h2
  linarith [turnedProduct_speed hp t u]

/-- Eq. (193): at one time the crossed matrix is close to the marginal of `vec Ω^{1/2+it}`. -/
theorem probe_near (hp : Ω.Faithful) {M : Op (A × C)} (h : HermTest M) (t : ℝ) :
    (trace (M * gram (keep (cp Ω (edge t))))).re ≤ (probe Ω M (axis t)).re +
      2 * (matHsNorm (cp Ω (edge t) - stripProduct Ω (edge t)) + matHsNorm (turnDefect Ω t)) := by
  have h0 : matHsNorm (turnedEdge Ω t) = 1 := by
    have h1 := congrArg (fun X => (trace X).re) (gram_turnedEdge hp t)
    simp only [gram_trace, keep_hs, cp_half_hs Ω (edge_re t), one_pow] at h1
    nlinarith [matHsNorm_nonneg (turnedEdge Ω t)]
  have h1 := pairing_sub_le h.2 (turnedEdge Ω t) (turnedEdge Ω t) (turnedProduct Ω t)ᴴ
    (turnedProduct Ω t)
  rw [matHsNorm_conjTranspose, turnedProduct_unit hp, h0, mul_one, one_mul, ← probe_axis hp,
    edge_near_product hp] at h1
  have h2 := hs_triangle (turnedEdge Ω t) (turnedRoot Ω t) (turnedProduct Ω t)ᴴ
  have h3 : matHsNorm (turnedRoot Ω t - (turnedProduct Ω t)ᴴ) ≤
      matHsNorm (cp Ω (edge t) - stripProduct Ω (edge t)) + matHsNorm (turnDefect Ω t) := by
    conv_lhs => rw [← turnedRoot_star Ω t, hs_adjoint_sub, hs_flip]
    exact turned_le Ω t
  rw [hs_flip (turnedEdge Ω t) (turnedRoot Ω t), edge_near_root hp] at h2
  have h4 := (Complex.re_le_norm _).trans h1
  have e : pairing M (turnedEdge Ω t) (turnedEdge Ω t) = trace (M * gram (keep (cp Ω (edge t)))) := by
    rw [← gram_turnedEdge hp]
    rfl
  rw [Complex.sub_re, e] at h4
  linarith

/-- The error in Eq. (192) at one time, with the replacement of Eq. (193). -/
def timeError (Ω : State ((A × B) × C)) (a T t : ℝ) : ℝ :=
  16 * (1 + log (Fintype.card B)) * a + tail (gap Ω) a T t + 2 * exp (-T) +
    2 * (matHsNorm (cp Ω (edge t) - stripProduct Ω (edge t)) + matHsNorm (turnDefect Ω t))

/-- **Eqs. (190) to (193) for one test.** A Hermitian contraction sees the marginal of `vec Ω^{1/2+it}` on
`A'C` at most as much as its partial transpose allows, up to the error at the time `t`. -/
theorem time_test (hp : Ω.Faithful) {M : Op (A × C)} (h : HermTest M) {a T : ℝ} (ha : 0 < a)
    (haT : a ≤ T) (hT : 1 ≤ T) (t : ℝ) :
    (trace (M * gram (keep (cp Ω (edge t))))).re ≤ ‖ptRight M‖ + timeError Ω a T t := by
  have h1 := contour_bound (h := fun t => 2 * gap Ω t) (probe_diff hp M) (probe_uniform Ω M)
    ((gap_cont Ω).const_mul 2) ha haT hT (fun t => (Complex.re_le_norm _).trans (probe_edge hp M t))
    (fun t => (Complex.abs_im_le_norm _).trans (probe_one hp h t)) (probe_im hp h) (probe_speed hp h) t
  have h2 := probe_near hp h t
  unfold timeError tail
  linarith

/-- The marginal of `vec Ω^{1/2+it}` on `A'C`. -/
def edgeState (Ω : State ((A × B) × C)) (t : ℝ) : State (A × C) :=
  vectorState (keep (cp Ω (edge t))) ((keep_hs _).trans (cp_half_hs Ω (edge_re t)))

theorem edgeState_mat (Ω : State ((A × B) × C)) (t : ℝ) :
    (edgeState Ω t).mat = gram (keep (cp Ω (edge t))) := vector_mat _ _

theorem timeError_nonneg (Ω : State ((A × B) × C)) {a T : ℝ} (ha : 0 < a) (haT : a ≤ T) (t : ℝ) :
    0 ≤ timeError Ω a T t := by
  have hl := log_card_nonneg B
  have h1 : 0 ≤ tail (gap Ω) a T t := by
    refine intervalIntegral.integral_nonneg haT fun x hx => ?_
    have h2 := sinh_pi_pos (ha.trans_le hx.1)
    have h3 : ∀ u, 0 ≤ gap Ω u := fun u => matHsNorm_nonneg _
    exact div_nonneg (add_nonneg (mul_nonneg zero_le_two (h3 _)) (mul_nonneg zero_le_two (h3 _))) h2.le
  have h4 := matHsNorm_nonneg (cp Ω (edge t) - stripProduct Ω (edge t))
  have h5 := matHsNorm_nonneg (turnDefect Ω t)
  unfold timeError
  positivity

/-- **Eq. (197), before the change of the reference.** -/
theorem time_comparison (hp : Ω.Faithful) {a T : ℝ} (ha : 0 < a) (haT : a ≤ T) (hT : 1 ≤ T) (t : ℝ) :
    Comparison (gram (keep (cp Ω (edge t)))) (2 * timeError Ω a T t) := by
  rw [← edgeState_mat]
  refine SignedTests.to_comparison (timeError_nonneg Ω ha haT t) fun M hM => ?_
  rw [State.mean, trace_mul_comm, edgeState_mat]
  exact time_test hp hM ha haT hT t

end Time

/-! ### The recovery channel: Eqs. (194) to (196) -/

section Recovery
variable {R A B C : Type} [Fintype R] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The state on `ABC`. -/
def core (ω : State (R × A × B × C)) : State ((A × B) × C) :=
  (right ω).relabel (Equiv.prodAssoc A B C)

def turnEquiv (R A B C : Type) : ((B × C) × A) × R ≃ R × A × B × C where
  toFun p := (p.2, p.1.2, p.1.1)
  invFun q := ((q.2.2, q.2.1), q.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The same state with the partition `BC, A, R`. -/
def turned (ω : State (R × A × B × C)) : State (((B × C) × A) × R) := ω.relabel (turnEquiv R A B C)

/-- The conditional information does not depend on the order of the two ends. -/
theorem conditional_turned (ω : State (R × A × B × C)) :
    conditional (turned ω) = conditional (ω.relabel (Equiv.prodAssoc R A (B × C))) := by
  have h1 : S (left (turned ω)) = S (right (ungroup (ω.relabel (Equiv.prodAssoc R A (B × C))))) := by
    rw [← S_relabel (right (ungroup (ω.relabel (Equiv.prodAssoc R A (B × C)))))
      (Equiv.prodComm (B × C) A)]
    refine S_congr ?_
    ext i j
    simp only [turned, turnEquiv, ungroup, right_mat, left_mat, State.relabel_mat, matPtrace1,
      matPtrace2, submatrix_apply]
    rfl
  have h2 : S (right (ungroup (turned ω))) = S (left (ω.relabel (Equiv.prodAssoc R A (B × C)))) := by
    rw [← S_relabel (left (ω.relabel (Equiv.prodAssoc R A (B × C)))) (Equiv.prodComm A R)]
    refine S_congr ?_
    ext i j
    simp only [turned, turnEquiv, ungroup, right_mat, left_mat, State.relabel_mat, matPtrace1,
      matPtrace2, submatrix_apply]
    rfl
  have h3 : S (right (left (turned ω))) =
      S (right (left (ω.relabel (Equiv.prodAssoc R A (B × C))))) := by
    refine S_congr ?_
    ext i j
    simp only [turned, turnEquiv, right_mat, left_mat, State.relabel_mat, matPtrace1, matPtrace2,
      submatrix_apply, Equiv.coe_fn_mk, Equiv.prodAssoc_apply]
    exact sum_comm
  rw [conditional, conditional, h1, h2, h3, turned, S_relabel, S_relabel]
  ring

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem keep_trace (W : Op ((A × B) × C)) :
    matPtrace2 (gram (keep W)) = (matPtrace2 (matPtrace2 (Wᴴ * W)))ᵀ := by
  ext a₁ a₂
  let f : C → (A × B) → B → C → ℂ := fun c x b' c' => W (x, c) ((a₁, b'), c') * star (W (x, c) ((a₂, b'), c'))
  have h1 : matPtrace2 (gram (keep W)) a₁ a₂ = ∑ c, ∑ x, ∑ b', ∑ c', f c x b' c' := by
    simp only [matPtrace2, gram, keep, Matrix.mul_apply, conjTranspose_apply, of_apply,
      Fintype.sum_prod_type (α₁ := A × B), Fintype.sum_prod_type (α₁ := B) (α₂ := C), f]
  have h2 : (matPtrace2 (matPtrace2 (Wᴴ * W)))ᵀ a₁ a₂ = ∑ b', ∑ c', ∑ x, ∑ c, f c x b' c' := by
    simp only [matPtrace2, Matrix.mul_apply, conjTranspose_apply, transpose_apply,
      Fintype.sum_prod_type (α₁ := A × B) (α₂ := C), f, mul_comm]
  rw [h1, h2, sum_comm]
  calc _ = ∑ x, ∑ b', ∑ c', ∑ c, f c x b' c' := sum_congr rfl fun x _ => by
        rw [sum_comm]
        exact sum_congr rfl fun b' _ => sum_comm
    _ = ∑ b', ∑ x, ∑ c', ∑ c, f c x b' c' := sum_comm
    _ = _ := sum_congr rfl fun b' _ => sum_comm

theorem keep_input (W : Op ((A × B) × C)) (Q : Op A) :
    keep (W * onAB (fstOp A B Q)) = (Qᵀ ⊗ₖ (1 : Op C)) * keep W := by
  ext ⟨a, c⟩ ⟨x, ⟨b', c'⟩⟩
  rw [onAB_eq, fst_eq]
  simp [keep, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, mul_ite,
    ite_mul, mul_comm]

/-- The change of reference in the lines after Eq. (194). -/
theorem reference_keep (W : Op ((A × B) × C)) (P : Op A) :
    onReference P (gram (keep W)) = gram (keep (W * onAB (fstOp A B Pᴴᵀ))) := by
  have h : (P ⊗ₖ (1 : Op C))ᴴ = Pᴴᵀᵀ ⊗ₖ (1 : Op C) := by
    rw [conjTranspose_kronecker, conjTranspose_one, transpose_transpose]
  rw [keep_input, gram_rotate, onReference, ← h, conjTranspose_conjTranspose]

/-- `Ω^{1/2+it} ω_A^{-1/2-it}`, the kernel of the isometry in Eq. (194). -/
def recoverOp (Ω : State ((A × B) × C)) (z : ℂ) : Op ((A × B) × C) :=
  cp Ω z * onAB (fstOp A B (cp (left (left Ω)) (-z)))

/-- The Choi matrix of the recovery channel `T_t` of Eq. (194). -/
def recoverChoi (Ω : State ((A × B) × C)) (t : ℝ) : Op (A × C) := gram (keep (recoverOp Ω (edge t)))

variable {Ω : State ((A × B) × C)}

theorem recoverChoi_psd (Ω : State ((A × B) × C)) (t : ℝ) : (recoverChoi Ω t).PosSemidef :=
  posSemidef_mul_conjTranspose_self _

/-- The isometry identity below Eq. (194): the recovery channel preserves the trace. -/
theorem recoverChoi_trace (hp : Ω.Faithful) (t : ℝ) : matPtrace2 (recoverChoi Ω t) = 1 := by
  have hA := faithful_left (faithful_left hp)
  have h1 : star (edge t) + edge t = 1 := by apply Complex.ext <;> norm_num
  have h2 : (recoverOp Ω (edge t))ᴴ * recoverOp Ω (edge t) =
      onAB (fstOp A B (cp (left (left Ω)) (star (-edge t)))) * Ω.mat *
        onAB (fstOp A B (cp (left (left Ω)) (-edge t))) := by
    rw [recoverOp, conjTranspose_mul, onAB, ← embed_star, ← embed_star, cp_star, cp_star,
      Matrix.mul_assoc, ← Matrix.mul_assoc (cp Ω _), cp_mul, h1, cp_one, ← Matrix.mul_assoc]
  rw [recoverChoi, keep_trace, h2, onAB, ptr2_right, ptr2_left, ← left_mat, ptr2_right, ptr2_left,
    ← left_mat, ← cp_one (left (left Ω)), cp_mul, cp_mul,
    show star (-edge t) + 1 + -edge t = 0 by rw [star_neg, ← h1]; ring, cp_full _ hA, transpose_one]

/-- **The weighted Choi matrix.** The channel has the comparison matrix of Eq. (197) for the reference
state `ω_Aᵀ`. -/
theorem recoverChoi_comparison (hp : Ω.Faithful) {t ε : ℝ}
    (h : Comparison (gram (keep (cp Ω (edge t)))) ε) {σ : State A}
    (hσ : σ.mat = (left (left Ω)).matᵀ) : Comparison (weighted σ (recoverChoi Ω t)) ε := by
  have hA := faithful_left (faithful_left hp)
  have h1 : edge t + star (edge t) = 1 := by apply Complex.ext <;> norm_num
  refine pull_purification (cp (left (left Ω)) (edge t))ᵀ σ ?_ (recoverChoi_psd Ω t).1 ?_
  · have h2 : ((cp (left (left Ω)) (edge t))ᵀ)ᴴ = ((cp (left (left Ω)) (edge t))ᴴ)ᵀ := rfl
    rw [h2, ← transpose_mul, cp_star, cp_mul, h1, cp_one, hσ]
  · have h2 : (((cp (left (left Ω)) (edge t))ᵀ)ᴴᴴ)ᵀ = cp (left (left Ω)) (edge t) := by
      rw [conjTranspose_conjTranspose, transpose_transpose]
    rw [recoverChoi, reference_keep, h2, recoverOp, Matrix.mul_assoc, onAB, onAB, ← map_mul, ← map_mul,
      cp_mul, neg_add_cancel, cp_full _ hA, map_one, map_one, Matrix.mul_one]
    exact h

def sideEquiv (A B C : Type) : (B × C) × A ≃ (A × B) × C where
  toFun p := ((p.2, p.1.1), p.1.2)
  invFun q := ((q.1.2, q.2), q.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

def outEquiv (R A B C : Type) : (A × B) × (R × C) ≃ ((B × C) × A) × R where
  toFun p := (((p.1.2, p.2.2), p.1.1), p.2.1)
  invFun q := ((q.1.2, q.1.1.1), (q.2, q.1.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The marginal on `RC` of the amplitude in Eq. (195) is the output of the recovery channel. -/
theorem out_link (G : Op ((A × B) × C)) (Y : Op (R × A)) :
    matPtrace1 ((onAB (G.submatrix (sideEquiv A B C) (sideEquiv A B C)) *
      onBC (Y.submatrix (Equiv.prodComm A R) (Equiv.prodComm A R)) *
        (onAB (G.submatrix (sideEquiv A B C) (sideEquiv A B C)))ᴴ).submatrix (outEquiv R A B C)
          (outEquiv R A B C)) = link Y (gram (keep G)) := by
  ext ⟨r, c⟩ ⟨r', c'⟩
  let f : (A × B) → (B × C) → A → A → ℂ := fun x y a₁ a₂ =>
    G (x, c) ((a₁, y.1), y.2) * Y (r, a₁) (r', a₂) * star (G (x, c') ((a₂, y.1), y.2))
  have h1 : link Y (gram (keep G)) (r, c) (r', c') = ∑ a₁, ∑ a₂, ∑ x, ∑ y, f x y a₁ a₂ := by
    simp only [link, gram, keep, Matrix.mul_apply, conjTranspose_apply, of_apply,
      Fintype.sum_prod_type (α₁ := A × B), Finset.mul_sum, f]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => ?_
    ring
  have h2 : ∀ x : A × B, (onAB (G.submatrix (sideEquiv A B C) (sideEquiv A B C)) *
      onBC (Y.submatrix (Equiv.prodComm A R) (Equiv.prodComm A R)) *
        (onAB (G.submatrix (sideEquiv A B C) (sideEquiv A B C)))ᴴ : Op (((B × C) × A) × R))
          (((x.2, c), x.1), r) (((x.2, c'), x.1), r') = ∑ y, ∑ a₂, ∑ a₁, f x y a₁ a₂ := by
    rintro ⟨a, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [entry_first]
    simp only [onAB_eq, conjTranspose_apply, kroneckerMap_apply, one_apply]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => sum_congr rfl fun a₂ _ => ?_
    simp only [mul_ite, mul_one, mul_zero, apply_ite star, star_zero, sum_ite_eq, mem_univ, if_true]
    rw [Matrix.mul_apply, Finset.sum_mul]
    rfl
  rw [h1]
  refine (sum_congr rfl fun x _ => h2 x).trans ?_
  calc ∑ x, ∑ y, ∑ a₂, ∑ a₁, f x y a₁ a₂ = ∑ x, ∑ a₁, ∑ a₂, ∑ y, f x y a₁ a₂ :=
        sum_congr rfl fun x _ => by
          rw [sum_comm]
          refine (sum_congr rfl fun a₂ _ => sum_comm).trans ?_
          exact sum_comm
    _ = ∑ a₁, ∑ x, ∑ a₂, ∑ y, f x y a₁ a₂ := sum_comm
    _ = _ := sum_congr rfl fun a₁ _ => sum_comm

omit [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem out_marginal (X : Op (R × A × B × C)) :
    matPtrace1 ((X.submatrix (turnEquiv R A B C) (turnEquiv R A B C)).submatrix (outEquiv R A B C)
      (outEquiv R A B C)) = partRC X := by
  ext i j
  simp only [matPtrace1, partRC, submatrix_apply, of_apply, Fintype.sum_prod_type]
  rfl

/-- **Eq. (196).** The recovery error in trace norm, from the vector error of Eq. (195). -/
theorem recovery_error (ω : State (R × A × B × C)) (t : ℝ) :
    trNorm (partRC ω.mat - link (partRA ω.mat) (recoverChoi (core ω) t)) ≤
      2 * matHsNorm (cp (turned ω) (edge t) - stripProduct (turned ω) (edge t)) := by
  let ρ := turned ω
  have h1 : edge t + star (edge t) = 1 := by apply Complex.ext <;> norm_num
  have hz : (edge t).re = 1 / 2 := edge_re t
  -- the amplitude acts through the recovery operator
  have e1 : cp (left ρ) (edge t) =
      (cp (core ω) (edge t)).submatrix (sideEquiv A B C) (sideEquiv A B C) := by
    rw [← ThermalSeparability.cp_relabel]
    refine cp_congr ?_ _
    ext i j
    simp only [ρ, turned, core, left_mat, right_mat, State.relabel_mat, matPtrace1, matPtrace2,
      submatrix_apply]
    rfl
  have e2 : cp (right (left ρ)) (-edge t) = cp (left (left (core ω))) (-edge t) := by
    refine cp_congr ?_ _
    ext i j
    simp only [ρ, turned, core, left_mat, right_mat, State.relabel_mat, matPtrace1, matPtrace2,
      submatrix_apply, Fintype.sum_prod_type]
    rfl
  have e3 : (right (ungroup ρ)).mat =
      (partRA ω.mat).submatrix (Equiv.prodComm A R) (Equiv.prodComm A R) := by
    ext i j
    simp only [ρ, turned, ungroup, right_mat, State.relabel_mat, matPtrace1, partRA, submatrix_apply,
      of_apply]
    rfl
  have e4 : stripProduct ρ (edge t) =
      onAB ((recoverOp (core ω) (edge t)).submatrix (sideEquiv A B C) (sideEquiv A B C)) *
        onBC (cp (right (ungroup ρ)) (edge t)) := by
    have e5 : (recoverOp (core ω) (edge t)).submatrix (sideEquiv A B C) (sideEquiv A B C) =
        cp (left ρ) (edge t) * sndOp (B × C) A (cp (right (left ρ)) (-edge t)) := by
      rw [recoverOp, e1, e2, ← submatrix_mul_equiv _ _ _ (sideEquiv A B C)]
      congr 1
      ext ⟨⟨b, c⟩, a⟩ ⟨⟨b', c'⟩, a'⟩
      simp only [fst_eq, snd_eq, submatrix_apply, sideEquiv, Equiv.coe_fn_mk,
        kroneckerMap_apply, one_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    rw [e5, stripProduct, onAB, onAB, onB, map_mul]
  have e6 : gram (stripProduct ρ (edge t)) =
      onAB ((recoverOp (core ω) (edge t)).submatrix (sideEquiv A B C) (sideEquiv A B C)) *
        onBC ((partRA ω.mat).submatrix (Equiv.prodComm A R) (Equiv.prodComm A R)) *
          (onAB ((recoverOp (core ω) (edge t)).submatrix (sideEquiv A B C) (sideEquiv A B C)))ᴴ := by
    rw [gram, e4, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (onBC _), onBC, ← embed_star,
      ← map_mul, cp_star, cp_mul, h1, cp_one, e3, ← Matrix.mul_assoc]
  have e7 : gram (cp ρ (edge t)) = ω.mat.submatrix (turnEquiv R A B C) (turnEquiv R A B C) := by
    rw [gram, cp_star, cp_mul, h1, cp_one]
    exact State.relabel_mat _ _
  have h2 := gram_error (cp ρ (edge t)) (stripProduct ρ (edge t))
  rw [cp_half_hs _ hz, stripProduct_unit _ hz, one_add_one_eq_two] at h2
  refine le_trans ?_ h2
  have hh : (gram (cp ρ (edge t)) - gram (stripProduct ρ (edge t))).IsHermitian :=
    (posSemidef_mul_conjTranspose_self _).1.sub (posSemidef_mul_conjTranspose_self _).1
  have h3 := ptr_trace_bound (hh.submatrix (outEquiv R A B C))
  rw [← sx_one ((gram (cp ρ (edge t)) - gram (stripProduct ρ (edge t))).submatrix _ _), sx_relabel,
    sx_one, submatrix_sub] at h3
  refine le_trans (le_of_eq ?_) h3
  change _ = trNorm (matPtrace1 (_ - _))
  rw [ptr_sub, e6, e7, out_marginal, out_link]
  rfl

end Recovery

/-! ### A good time: Eqs. (192), (195), (196) and (197) -/

section Select
variable {R A B C : Type} [Fintype R] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- A larger error is also allowed. -/
theorem comparison_mono {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {Z : Op (X × Y)} {ε δ : ℝ} (h : Comparison Z ε) (k : ε ≤ δ) : Comparison Z δ := by
  obtain ⟨D, g, a, b, c⟩ := h
  exact ⟨D, g, a.trans k, b, c⟩

/-- A continuous function is somewhere at most its mean over `[-1, 1]`. -/
theorem exists_le_mean {F : ℝ → ℝ} (hF : Continuous F) {c : ℝ} (h : ∫ s in (-1 : ℝ)..1, F s ≤ 2 * c) :
    ∃ s : ℝ, F s ≤ c := by
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    hF.continuousOn
  refine ⟨s, ?_⟩
  have h1 := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    ((continuous_const (y := F s)).intervalIntegrable _ _ (μ := volume)) (hF.intervalIntegrable _ _)
    fun u hu => hmin hu
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

/-- The logarithm in Eq. (178). -/
def logTerm (B : Type) [Fintype B] (v : ℝ) : ℝ := 1 + log ((1 + log (Fintype.card B)) / v)

theorem logTerm_ge (B : Type) [Fintype B] {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : 1 ≤ logTerm B v := by
  have hl := log_card_nonneg B
  have h : 0 ≤ log ((1 + log (Fintype.card B)) / v) :=
    log_nonneg (by rw [le_div_iff₀ hv]; linarith)
  unfold logTerm; linarith

/-- **Eqs. (192) to (197) at one common time.** For a faithful state the recovery channel at a suitable
time has a small error, and its weighted Choi matrix is close to a Hermitian matrix with both trace norms
at most one. -/
theorem good_channel {ω : State (R × A × B × C)} (hp : ω.Faithful) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1)
    (h : conditional (turned ω) + conditional (core ω) ≤ v) :
    ∃ J : Op (A × C), J.PosSemidef ∧ matPtrace2 J = 1 ∧
      trNorm (partRC ω.mat - link (partRA ω.mat) J) ≤ 120 * √v ∧
      ∀ σ : State A, σ.mat = (left (left (core ω))).matᵀ →
        Comparison (weighted σ J) (8000 * (√v * logTerm B v)) := by
  have hΩ : (core ω).Faithful := faithful_relabel (faithful_right hp) _
  have hl := log_card_nonneg B
  have hr : 0 < √v := Real.sqrt_pos.mpr hv
  have hL := logTerm_ge B hv hv1
  have c1 := conditional_all (turned ω)
  have c2 := conditional_all (core ω)
  set g : ℝ := 1 + log (Fintype.card B) with hg
  have hg1 : 1 ≤ g := by linarith
  set a : ℝ := v / g with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hinv : 1 / a = g / v := by rw [ha, one_div_div]
  set T : ℝ := 1 + log (1 / a) with hT
  have hTL : T = logTerm B v := by rw [hT, hinv, logTerm]
  have haT : a ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  -- the four errors and their means
  obtain ⟨k1, i1⟩ := strip_edge_mean (core ω)
  obtain ⟨k2, i2⟩ := strip_axis_mean (core ω)
  obtain ⟨k3, i3⟩ := strip_edge_mean (turned ω)
  obtain ⟨j1, j2⟩ := turned_root (core ω)
  have k4 := tail_cont (gap_cont (core ω)) ha0 haT
  have i4 := tail_average (gap_cont (core ω)) hv j1 (j2.trans (by linarith)) ha0 ha1
  let E1 : ℝ → ℝ := fun t => matHsNorm (cp (core ω) (edge t) - stripProduct (core ω) (edge t)) ^ 2
  let E2 : ℝ → ℝ := fun t => matHsNorm (turnDefect (core ω) t) ^ 2
  let E3 : ℝ → ℝ := fun t =>
    matHsNorm (cp (turned ω) (edge t) - stripProduct (turned ω) (edge t)) ^ 2
  let F : ℝ → ℝ := fun t => (E1 t + E2 t + E3 t) / v + tail (gap (core ω)) a T t / (√v * T)
  have hF : Continuous F := (((k1.add k2).add k3).div_const _).add (k4.div_const _)
  have hsum : ∫ s in (-1 : ℝ)..1, F s ≤ 2 * 3298 := by
    have e : ∫ s in (-1 : ℝ)..1, F s = ((∫ s in (-1 : ℝ)..1, E1 s) + (∫ s in (-1 : ℝ)..1, E2 s) +
        ∫ s in (-1 : ℝ)..1, E3 s) / v + (∫ s in (-1 : ℝ)..1, tail (gap (core ω)) a T s) / (√v * T) := by
      have m1 : Continuous fun t => E1 t + E2 t := k1.add k2
      have m2 : Continuous fun t => (E1 t + E2 t + E3 t) / v := (m1.add k3).div_const _
      have m3 : Continuous fun t => tail (gap (core ω)) a T t / (√v * T) := k4.div_const _
      simp only [F]
      rw [intervalIntegral.integral_add (m2.intervalIntegrable _ _) (m3.intervalIntegrable _ _),
        intervalIntegral.integral_div, intervalIntegral.integral_div,
        intervalIntegral.integral_add (m1.intervalIntegrable _ _) (k3.intervalIntegrable _ _),
        intervalIntegral.integral_add (k1.intervalIntegrable _ _) (k2.intervalIntegrable _ _)]
    rw [e]
    have h1 : ((∫ s in (-1 : ℝ)..1, E1 s) + (∫ s in (-1 : ℝ)..1, E2 s) +
        ∫ s in (-1 : ℝ)..1, E3 s) / v ≤ 196 := by
      rw [div_le_iff₀ hv]
      linarith
    have h2 : (∫ s in (-1 : ℝ)..1, tail (gap (core ω)) a T s) / (√v * T) ≤ 6400 := by
      rw [div_le_iff₀ (by positivity)]
      exact i4
    linarith
  obtain ⟨t, ht⟩ := exists_le_mean hF hsum
  have p1 : 0 ≤ E1 t := sq_nonneg _
  have p2 : 0 ≤ E2 t := sq_nonneg _
  have p3 : 0 ≤ E3 t := sq_nonneg _
  have p4 : 0 ≤ tail (gap (core ω)) a T t := by
    refine intervalIntegral.integral_nonneg haT fun x hx => ?_
    have h3 : ∀ u, 0 ≤ gap (core ω) u := fun u => matHsNorm_nonneg _
    exact div_nonneg (add_nonneg (mul_nonneg zero_le_two (h3 _)) (mul_nonneg zero_le_two (h3 _)))
      (sinh_pi_pos (ha0.trans_le hx.1)).le
  have q1 : 0 ≤ (E1 t + E2 t + E3 t) / v := by positivity
  have q2 : 0 ≤ tail (gap (core ω)) a T t / (√v * T) := by positivity
  have r1 : E1 t + E2 t + E3 t ≤ 3298 * v := by
    rw [← div_le_iff₀ hv]
    linarith
  have r2 : tail (gap (core ω)) a T t ≤ 3298 * (√v * T) := by
    rw [← div_le_iff₀ (by positivity)]
    linarith
  have root : ∀ {x : ℝ}, x ^ 2 ≤ 3298 * v → x ≤ 58 * √v := by
    intro x hx
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hv.le]
    linarith
  have s1 := root (x := matHsNorm (cp (core ω) (edge t) - stripProduct (core ω) (edge t)))
    (by change E1 t ≤ _; linarith)
  have s2 := root (x := matHsNorm (turnDefect (core ω) t)) (by change E2 t ≤ _; linarith)
  have s3 := root (x := matHsNorm (cp (turned ω) (edge t) - stripProduct (turned ω) (edge t)))
    (by change E3 t ≤ _; linarith)
  have hvr : v ≤ √v := by
    have h3 : √v ≤ 1 := Real.sqrt_le_one.mpr hv1
    nlinarith [Real.mul_self_sqrt hv.le]
  have hexp : exp (-T) ≤ v := by
    have h3 : 0 < 1 / a := by positivity
    rw [hT, neg_add, exp_add, exp_neg (log _), exp_log h3, one_div, inv_inv]
    have h4 : exp (-1) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    have h5 : a ≤ v := div_le_self hv.le hg1
    nlinarith [exp_pos (-1 : ℝ)]
  have herr : 2 * timeError (core ω) a T t ≤ 8000 * (√v * logTerm B v) := by
    have h3 : 16 * (1 + log (Fintype.card B)) * a = 16 * v := by
      rw [← hg, ha]
      field_simp
    have h4 : √v ≤ √v * T := le_mul_of_one_le_right hr.le (by linarith)
    rw [timeError, h3, ← hTL]
    linarith
  refine ⟨recoverChoi (core ω) t, recoverChoi_psd _ _, recoverChoi_trace hΩ t, ?_, fun σ hσ => ?_⟩
  · refine (recovery_error ω t).trans ?_
    linarith
  · exact recoverChoi_comparison hΩ (comparison_mono
      (time_comparison hΩ ha0 haT (by linarith) t) herr) hσ

end Select

/-! ### The record of a measurement on `R₁` -/

section Record
variable {R₀ R₁ Y A B C : Type} [Fintype R₀] [Fintype R₁] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [DecidableEq R₀] [DecidableEq R₁] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  [DecidableEq C]

omit [DecidableEq R₁] in
/-- Entries of a recorded state. -/
theorem recorded_apply (X : Op ((R₀ × R₁) × Y)) (E : Op R₁) (i j : R₀ × Y) :
    recorded X E i j = ∑ r, ∑ s, X ((i.1, r), i.2) ((j.1, s), j.2) * E s r := by
  simp [recorded, after, matPtrace2, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := R₀ × Y),
    kroneckerMap_apply, one_apply, recordEquiv, ite_mul, mul_ite]

omit [DecidableEq R₁] in
theorem recorded_sub (X Z : Op ((R₀ × R₁) × Y)) (E : Op R₁) :
    recorded (X - Z) E = recorded X E - recorded Z E := by
  ext i j
  simp only [recorded_apply, Matrix.sub_apply, sub_mul, sum_sub_distrib]

omit [DecidableEq R₁] in
theorem recorded_partRA (X : Op ((R₀ × R₁) × A × B × C)) (E : Op R₁) :
    partRA (recorded X E) = recorded (partRA X) E := by
  ext i j
  simp only [partRA, of_apply, recorded_apply, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [DecidableEq R₁] in
theorem recorded_partRC (X : Op ((R₀ × R₁) × A × B × C)) (E : Op R₁) :
    partRC (recorded X E) = recorded (partRC X) E := by
  ext i j
  simp only [partRC, of_apply, recorded_apply, Finset.sum_mul]
  let f : A → B → R₁ → R₁ → ℂ := fun a b r s =>
    X ((i.1, r), a, b, i.2) ((j.1, s), a, b, j.2) * E s r
  change ∑ a, ∑ b, ∑ r, ∑ s, f a b r s = ∑ r, ∑ s, ∑ a, ∑ b, f a b r s
  calc _ = ∑ a, ∑ r, ∑ s, ∑ b, f a b r s := sum_congr rfl fun a _ => by
        rw [sum_comm]
        exact sum_congr rfl fun r _ => sum_comm
    _ = ∑ r, ∑ a, ∑ s, ∑ b, f a b r s := sum_comm
    _ = _ := sum_congr rfl fun r _ => sum_comm

omit [DecidableEq R₁] in
/-- The recovery channel commutes with the measurement. -/
theorem recorded_link (X : Op ((R₀ × R₁) × A)) (J : Op (A × C)) (E : Op R₁) :
    link (recorded X E) J = recorded (link X J) E := by
  ext i j
  simp only [link, of_apply, recorded_apply, Finset.sum_mul]
  let f : A → A → R₁ → R₁ → ℂ := fun a b r s =>
    X ((i.1, r), a) ((j.1, s), b) * E s r * J (a, i.2) (b, j.2)
  have h : ∀ r s, ∑ a, ∑ b, X ((i.1, r), a) ((j.1, s), b) * J (a, i.2) (b, j.2) * E s r =
      ∑ a, ∑ b, f a b r s := fun r s => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    simp only [f]; ring
  simp only [h]
  change ∑ a, ∑ b, ∑ r, ∑ s, f a b r s = ∑ r, ∑ s, ∑ a, ∑ b, f a b r s
  calc _ = ∑ a, ∑ r, ∑ s, ∑ b, f a b r s := sum_congr rfl fun a _ => by
        rw [sum_comm]
        exact sum_congr rfl fun r _ => sum_comm
    _ = ∑ r, ∑ a, ∑ s, ∑ b, f a b r s := sum_comm
    _ = _ := sum_congr rfl fun r _ => sum_comm

/-- Effects send positive operators to positive operators. -/
theorem after_psd {X : Op (Y × R₁)} (hX : X.PosSemidef) {E : Op R₁} (hE : E.PosSemidef) :
    (after X E).PosSemidef := by
  obtain ⟨K, hK⟩ := psd_gram hE
  have e : after X E = matPtrace2 (((1 : Op Y) ⊗ₖ K) * X * ((1 : Op Y) ⊗ₖ K)ᴴ) := by
    refine trace_ext fun N => ?_
    have h : ∀ Z : Op (Y × R₁), trace (matPtrace2 Z * N) = trace (Z * (N ⊗ₖ (1 : Op R₁))) :=
      fun Z => (trace_mul_matKron_left Z N).symm
    have h1 : ((1 : Op Y) ⊗ₖ K)ᴴ * (N ⊗ₖ (1 : Op R₁)) = N ⊗ₖ Kᴴ := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one]
    have h2 : (N ⊗ₖ Kᴴ) * ((1 : Op Y) ⊗ₖ K) = N ⊗ₖ E := by
      rw [← mul_kronecker_mul, Matrix.mul_one, hK]
    have h3 : ((1 : Op Y) ⊗ₖ E) * (N ⊗ₖ (1 : Op R₁)) = N ⊗ₖ E := by
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [after, h, h, Matrix.mul_assoc, h3, Matrix.mul_assoc _ _ᴴ, h1, Matrix.mul_assoc,
      trace_mul_comm ((1 : Op Y) ⊗ₖ K), Matrix.mul_assoc, h2]
  rw [e]
  exact posSemidef_matPtrace2 (hX.mul_mul_conjTranspose_same _)

theorem recorded_psd {X : Op ((R₀ × R₁) × Y)} (hX : X.PosSemidef) {E : Op R₁} (hE : E.PosSemidef) :
    (recorded X E).PosSemidef := after_psd (hX.submatrix _) hE

variable {κ : Type} [Fintype κ] {E : κ → Op R₁}

theorem recorded_sum (hE : IsPOVM E) (X : Op ((R₀ × R₁) × Y)) (i j : R₀ × Y) :
    ∑ z, recorded X (E z) i j = ∑ r, X ((i.1, r), i.2) ((j.1, r), j.2) := by
  have h : ∀ s r, ∑ z, E z s r = if s = r then 1 else 0 := fun s r => by
    rw [← Matrix.sum_apply, hE.2, one_apply]
  simp only [recorded_apply]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  simp only [← Finset.mul_sum, h]
  simp

theorem recorded_trace (hE : IsPOVM E) (X : Op ((R₀ × R₁) × Y)) :
    ∑ z, trace (recorded X (E z)) = trace X := by
  simp only [trace, diag_apply]
  rw [sum_comm]
  simp only [recorded_sum hE, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The records do not change the marginal on the unmeasured system. -/
theorem recorded_marginal (hE : IsPOVM E) (X : Op ((R₀ × R₁) × Y)) :
    ∑ z, matPtrace1 (recorded X (E z)) = matPtrace1 X := by
  ext y y'
  simp only [Matrix.sum_apply, matPtrace1]
  rw [sum_comm]
  simp only [recorded_sum hE, Fintype.sum_prod_type]

/-- A measurement contracts the trace norm. -/
theorem recorded_contract (hE : IsPOVM E) {X : Op ((R₀ × R₁) × Y)} (hX : X.IsHermitian) :
    ∑ z, trNorm (recorded X (E z)) ≤ trNorm X := by
  have ha := abs_cover hX
  have h1 : ∀ z, trNorm (recorded X (E z)) ≤ (trace (recorded (matAbs X) (E z))).re := by
    intro z
    refine Covers.trace ⟨Matrix.le_iff.mpr ?_, Matrix.le_iff.mpr ?_⟩
    · rw [← recorded_sub]
      exact recorded_psd ha.minus (hE.1 z)
    · have h2 : recorded (matAbs X) (E z) - -recorded X (E z) = recorded (matAbs X + X) (E z) := by
        rw [sub_neg_eq_add]
        ext i j
        simp only [recorded_apply, Matrix.add_apply, add_mul, sum_add_distrib]
      rw [h2]
      exact recorded_psd ha.plus (hE.1 z)
  refine (sum_le_sum fun z _ => h1 z).trans_eq ?_
  rw [← Complex.re_sum, recorded_trace hE, ← trNorm_eq_trace_matAbs, Complex.ofReal_re]

end Record

/-! ### Direct sums over the outcomes -/

section Stack
variable {R₀ A C κ : Type} [Fintype R₀] [Fintype A] [Fintype C] [Fintype κ]
  [DecidableEq R₀] [DecidableEq A] [DecidableEq C] [DecidableEq κ]

/-- The direct sum of the unnormalized states of all outcomes. -/
def stack (X : κ → Op (R₀ × A)) : Op ((κ × R₀) × A) :=
  Matrix.of fun i j => if i.1.1 = j.1.1 then X i.1.1 (i.1.2, i.2) (j.1.2, j.2) else 0

def stackEquiv (R₀ A κ : Type) : (κ × R₀) × A ≃ (R₀ × A) × κ where
  toFun p := ((p.1.2, p.2), p.1.1)
  invFun q := ((q.2, q.1.1), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype R₀] [Fintype A] [Fintype κ] [DecidableEq R₀] [DecidableEq A] in
theorem stack_eq (X : κ → Op (R₀ × A)) :
    stack X = (blockDiagonal X).submatrix (stackEquiv R₀ A κ) (stackEquiv R₀ A κ) := by
  ext i j
  simp only [stack, of_apply, submatrix_apply, blockDiagonal_apply, stackEquiv, Equiv.coe_fn_mk]

theorem block_psd {ι : Type} [Fintype ι] [DecidableEq ι] {M : κ → Op ι}
    (hM : ∀ z, (M z).PosSemidef) : (blockDiagonal M).PosSemidef := by
  choose K hK using fun z => psd_gram (hM z)
  rw [show M = fun z => (K z)ᴴ * K z from funext fun z => (hK z).symm, blockDiagonal_mul,
    ← blockDiagonal_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

/-- The trace norm of a direct sum. -/
theorem block_norm {ι : Type} [Fintype ι] [DecidableEq ι] (M : κ → Op ι) :
    trNorm (blockDiagonal M) = ∑ z, trNorm (M z) := by
  have h : matAbs (blockDiagonal M) = blockDiagonal fun z => matAbs (M z) := by
    refine posSemidef_sqrt_unique (block_psd fun z => matAbs_posSemidef (M z))
      (matAbs_posSemidef _) ?_
    rw [matAbs_sq, ← blockDiagonal_mul, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun z => (matAbs_sq (M z)).symm)
  have h1 := trNorm_eq_trace_matAbs (blockDiagonal M)
  rw [h, trace_blockDiagonal, sum_congr rfl fun z _ => (trNorm_eq_trace_matAbs (M z)).symm,
    ← Complex.ofReal_sum, Complex.ofReal_inj] at h1
  exact h1

theorem stack_psd {X : κ → Op (R₀ × A)} (hX : ∀ z, (X z).PosSemidef) : (stack X).PosSemidef := by
  rw [stack_eq]
  exact (block_psd hX).submatrix _

theorem stack_norm (X : κ → Op (R₀ × A)) : trNorm (stack X) = ∑ z, trNorm (X z) := by
  rw [stack_eq, ← sx_one, sx_relabel, sx_one, block_norm]

omit [DecidableEq R₀] [DecidableEq A] in
theorem stack_trace (X : κ → Op (R₀ × A)) : trace (stack X) = ∑ z, trace (X z) := by
  rw [stack_eq, trace_relabel, trace_blockDiagonal]

omit [Fintype A] [DecidableEq R₀] [DecidableEq A] in
theorem stack_marginal (X : κ → Op (R₀ × A)) :
    matPtrace1 (stack X) = ∑ z, matPtrace1 (X z) := by
  ext a a'
  simp only [matPtrace1, stack, of_apply, if_true, Fintype.sum_prod_type, Matrix.sum_apply]

omit [Fintype R₀] [Fintype C] [Fintype κ] [DecidableEq R₀] [DecidableEq A] [DecidableEq C] in
theorem stack_link (X : κ → Op (R₀ × A)) (J : Op (A × C)) :
    link (stack X) J = stack fun z => link (X z) J := by
  ext i j
  simp only [link, stack, of_apply, ite_mul, zero_mul]
  split_ifs <;> simp

omit [Fintype R₀] [Fintype A] [Fintype κ] [DecidableEq R₀] [DecidableEq A] in
theorem stack_sub (X Z : κ → Op (R₀ × A)) : stack X - stack Z = stack fun z => X z - Z z := by
  ext i j
  simp only [stack, of_apply, Matrix.sub_apply]
  split_ifs <;> simp

end Stack

/-! ### The product comparison and the conclusion of the proof -/

section Conclude
variable {R₀ R₁ A B C : Type} [Fintype R₀] [Fintype R₁] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq R₀] [DecidableEq R₁] [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem trace_real {ι : Type} [Fintype ι] {X : Op ι} (h : X.PosSemidef) :
    ((trace X).re : ℂ) = trace X ∧ 0 ≤ (trace X).re := by
  have h1 := Complex.nonneg_iff.mp h.trace_nonneg
  exact ⟨Complex.ext (by simp) (by simpa using h1.2), h1.1⟩

theorem prodMarg_psd {X : Op (R₀ × A)} (hX : X.PosSemidef) : (prodMarg X).PosSemidef := by
  refine ((posSemidef_matPtrace2 hX).kronecker (posSemidef_matPtrace1 hX)).smul ?_
  obtain ⟨h1, h2⟩ := trace_real hX
  rw [← h1, ← Complex.ofReal_inv]
  exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr h2, rfl⟩

omit [DecidableEq R₀] [DecidableEq A] in
theorem prodMarg_marginal {X : Op (R₀ × A)} (hX : X.PosSemidef) :
    matPtrace1 (prodMarg X) = matPtrace1 X := by
  have h1 : matPtrace1 (matPtrace2 X ⊗ₖ matPtrace1 X) = trace X • matPtrace1 X := by
    have h2 := matPtrace1_matKron (matPtrace2 X) (matPtrace1 X)
    rwa [trace_matPtrace2] at h2
  rw [prodMarg, matPtrace1_smul, h1, smul_smul]
  by_cases h0 : trace X = 0
  · have h2 : X = 0 := hX.trace_eq_zero_iff.mp h0
    rw [h2]
    ext i j
    simp [matPtrace1]
  · rw [inv_mul_cancel₀ h0, one_smul]

omit [DecidableEq R₀] [DecidableEq A] in
theorem prodMarg_trace {X : Op (R₀ × A)} (hX : X.PosSemidef) : trace (prodMarg X) = trace X := by
  rw [← trace_matPtrace1, prodMarg_marginal hX, trace_matPtrace1]

omit [Fintype C] [DecidableEq R₀] [DecidableEq A] [DecidableEq C] in
/-- The recovery channel sends conditional products to products. -/
theorem link_prodMarg (X : Op (R₀ × A)) (J : Op (A × C)) :
    link (prodMarg X) J = (trace X)⁻¹ • (matPtrace2 X ⊗ₖ matPtrace1 (link X J)) := by
  ext i j
  simp only [link, prodMarg, of_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, matPtrace1,
    Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm (s := (univ : Finset R₀))]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm (s := (univ : Finset R₀))]
  refine sum_congr rfl fun d _ => sum_congr rfl fun r _ => ?_
  ring

theorem tr_kron {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (L : Op ι)
    (M : Op κ) : trNorm (L ⊗ₖ M) = trNorm L * trNorm M := by
  simpa only [sx_one] using sx_kron_pos (by norm_num : (0 : ℝ) < 1) L M

/-- The defect of the output of a channel, from that of its input and the recovery error. -/
theorem defect_le {X : Op (R₀ × A)} {Z : Op (R₀ × C)} (hX : X.PosSemidef) (hZ : Z.PosSemidef)
    (h : matPtrace2 X = matPtrace2 Z) {J : Op (A × C)} (hJ : J.PosSemidef) :
    defect Z ≤ 2 * trNorm (Z - link X J) + trNorm (link X J - link (prodMarg X) J) := by
  have ht : trace X = trace Z := by rw [← trace_matPtrace2, h, trace_matPtrace2]
  have hh : (link X J - Z).IsHermitian := (link_pos hX hJ).1.sub hZ.1
  have e : link (prodMarg X) J - prodMarg Z =
      (trace X)⁻¹ • (matPtrace2 X ⊗ₖ matPtrace1 (link X J - Z)) := by
    rw [link_prodMarg, prodMarg, ← ht, ← h, ← smul_sub, ptr_sub, kron_sub_right]
  have h1 : trNorm (link (prodMarg X) J - prodMarg Z) ≤ trNorm (Z - link X J) := by
    rw [e, tr_smul, tr_kron, trNorm_of_posSemidef (posSemidef_matPtrace2 hX), trace_matPtrace2,
      ← mul_assoc, tr_reverse Z]
    refine (mul_le_of_le_one_left (trNorm_nonneg _) ?_).trans (ptr_trace_bound hh)
    obtain ⟨h2, h3⟩ := trace_real hX
    rw [norm_inv, ← h2, Complex.norm_real, Real.norm_of_nonneg h3, Complex.ofReal_re]
    exact inv_mul_le_one
  have h2 := tr_triangle Z (link X J) (prodMarg Z)
  have h3 := tr_triangle (link X J) (link (prodMarg X) J) (prodMarg Z)
  unfold defect
  linarith

omit [DecidableEq R₀] [DecidableEq A] in
theorem partRA_psd {X : Op (R₀ × A × B × C)} (hX : X.PosSemidef) : (partRA X).PosSemidef :=
  posSemidef_matPtrace2 (hX.submatrix (Equiv.prodAssoc R₀ A (B × C)))

omit [DecidableEq R₀] [DecidableEq C] in
theorem partRC_psd {X : Op (R₀ × A × B × C)} (hX : X.PosSemidef) : (partRC X).PosSemidef := by
  rw [← out_marginal]
  exact posSemidef_matPtrace1 ((hX.submatrix _).submatrix _)

omit [Fintype R₀] [DecidableEq R₀] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem part_marginal (X : Op (R₀ × A × B × C)) : matPtrace2 (partRA X) = matPtrace2 (partRC X) := by
  ext i j
  simp only [matPtrace2, partRA, partRC, of_apply, Fintype.sum_prod_type]
  rw [sum_comm (s := (univ : Finset C))]
  exact sum_congr rfl fun a _ => sum_comm

/-- **Eqs. (198) to (200) and the last lines of the proof.** A recovery channel whose weighted Choi matrix
has a comparison matrix turns the bounded tests into the trace norm, for every recorded state. -/
theorem record_bound (ω : State ((R₀ × R₁) × A × B × C)) {κ : Type} [Fintype κ] {E : κ → Op R₁}
    (hE : IsPOVM E) {J : Op (A × C)} (hp : J.PosSemidef) (hj : matPtrace2 J = 1) {σ : State A}
    (hσ : σ.matᵀ = matPtrace1 (partRA ω.mat)) {ε δ : ℝ} (he : 0 < ε)
    (hd : Comparison (weighted σ J) ε)
    (h : trNorm (partRC ω.mat - link (partRA ω.mat) J) ≤ δ) :
    ∑ z, defect (partRC (recorded ω.mat (E z))) ≤
      ∑ z, pptDefect (partRA (recorded ω.mat (E z))) + 2 * δ + 2 * (2 * √(4 * ε) + ε) := by
  classical
  let X : κ → Op (R₀ × A) := fun z => partRA (recorded ω.mat (E z))
  let P : κ → Op (R₀ × A) := fun z => prodMarg (X z)
  have hrec : ∀ z, (recorded ω.mat (E z)).PosSemidef := fun z => recorded_psd ω.psd (hE.1 z)
  have hX : ∀ z, (X z).PosSemidef := fun z => partRA_psd (hrec z)
  have hP : ∀ z, (P z).PosSemidef := fun z => prodMarg_psd (hX z)
  have hXe : ∀ z, X z = recorded (partRA ω.mat) (E z) := fun z => recorded_partRA _ _
  -- the recorded states and their products are extensions of the same marginal on `A`
  have ht : trace (partRA ω.mat) = 1 := by
    rw [← trace_matPtrace1, ← hσ, trace_transpose, State.trace_mat]
  have tX : trace (stack X) = 1 := by
    rw [stack_trace, ← ht, ← recorded_trace hE]
    exact sum_congr rfl fun z _ => congrArg trace (hXe z)
  have tP : trace (stack P) = 1 := by
    rw [← tX, stack_trace, stack_trace]
    exact sum_congr rfl fun z _ => prodMarg_trace (hX z)
  let U : State ((κ × R₀) × A) := State.ofMatrix _ (stack_psd hX) tX
  let V : State ((κ × R₀) × A) := State.ofMatrix _ (stack_psd hP) tP
  have eU : U.mat = stack X := State.ofMatrix_mat _ _ _
  have eV : V.mat = stack P := State.ofMatrix_mat _ _ _
  have mU : (right U).mat = σ.matᵀ := by
    rw [right_mat, eU, stack_marginal, hσ, ← recorded_marginal hE]
    exact sum_congr rfl fun z _ => congrArg matPtrace1 (hXe z)
  have mV : (right V).mat = σ.matᵀ := by
    rw [← mU, right_mat, right_mat, eU, eV, stack_marginal, stack_marginal]
    exact sum_congr rfl fun z _ => prodMarg_marginal (hX z)
  letI : Nonempty (κ × R₀) := (nonempty_state U).map Prod.fst
  letI : Nonempty R₀ := (nonempty_state U).map fun i => i.1.2
  letI : Nonempty A := (nonempty_state U).map Prod.snd
  letI : Nonempty C := (nonempty_state ω).map fun i => i.2.2.2
  obtain ⟨T, hT, hsig⟩ := signed_approx (A := κ × R₀) σ hp hj he hd
  have s1 := hsig U mU
  have s2 := hsig V mV
  rw [eU] at s1
  rw [eV, tr_reverse] at s2
  -- the signed map sees only the bounded tests
  have s3 : trNorm (link (stack X) T - link (stack P) T) ≤ ∑ z, pptDefect (X z) := by
    rw [stack_link, stack_link, stack_sub, stack_norm]
    refine sum_le_sum fun z _ => ?_
    exact hT.transfer (hX z).1 (hP z).1 fun M hM => ppt_test _ hM
  have s4 : ∑ z, trNorm (link (X z) J - link (P z) J) ≤
      ∑ z, pptDefect (X z) + 2 * (2 * √(4 * ε) + ε) := by
    rw [← stack_norm, ← stack_sub, ← stack_link, ← stack_link]
    have h1 := tr_triangle (link (stack X) J) (link (stack X) T) (link (stack P) J)
    have h2 := tr_triangle (link (stack X) T) (link (stack P) T) (link (stack P) J)
    linarith
  have hh : (partRC ω.mat - link (partRA ω.mat) J).IsHermitian :=
    (partRC_psd ω.psd).1.sub (link_pos (partRA_psd ω.psd) hp).1
  have s5 : ∑ z, trNorm (partRC (recorded ω.mat (E z)) - link (X z) J) ≤ δ := by
    refine le_trans (le_of_eq ?_) ((recorded_contract hE hh).trans h)
    refine sum_congr rfl fun z _ => ?_
    rw [recorded_partRC, hXe, recorded_link, recorded_sub]
  have s6 : ∀ z, defect (partRC (recorded ω.mat (E z))) ≤
      2 * trNorm (partRC (recorded ω.mat (E z)) - link (X z) J) +
        trNorm (link (X z) J - link (P z) J) := fun z =>
    defect_le (hX z) (partRC_psd (hrec z)) (part_marginal _) hp
  refine (sum_le_sum fun z _ => s6 z).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum]
  linarith

end Conclude

/-! ### Faithful states -/

section Faithful
variable {R₀ R₁ A B C κ : Type} [Fintype R₀] [Fintype R₁] [Fintype A] [Fintype B] [Fintype C]
  [Fintype κ] [DecidableEq R₀] [DecidableEq R₁] [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem defect_nonneg (X : Op (R₀ × A)) : 0 ≤ defect X := trNorm_nonneg _

theorem defect_le_trace {X : Op (R₀ × A)} (hX : X.PosSemidef) : defect X ≤ 2 * (trace X).re := by
  have h := tr_triangle X 0 (prodMarg X)
  rw [sub_zero, tr_reverse 0, sub_zero, trNorm_of_posSemidef hX, trNorm_of_posSemidef (prodMarg_psd hX),
    prodMarg_trace hX] at h
  unfold defect
  linarith

theorem pptDefect_nonneg [Nonempty (R₀ × A)] (X : Op (R₀ × A)) : 0 ≤ pptDefect X := by
  have h0 : Admissible (0 : Op (R₀ × A)) := by
    refine ⟨isHermitian_zero, by simp, ?_⟩
    rw [show pt (0 : Op (R₀ × A)) = 0 from rfl, norm_zero]
    exact zero_le_one
  have h := ppt_test (X - prodMarg X) h0
  simpa [evaluation] using h

theorem pptDefect_le_defect [Nonempty (R₀ × A)] (X : Op (R₀ × A)) : pptDefect X ≤ defect X :=
  ppt_le fun _ hM => (le_abs_self _).trans (tr_pair_le _ hM.2.1)

/-- The error term of Eq. (178). -/
def testError (B : Type) [Fintype B] (v : ℝ) : ℝ := v ^ (1 / 4 : ℝ) * √(logTerm B v)

theorem testError_sq (B : Type) [Fintype B] {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    testError B v ^ 2 = √v * logTerm B v := by
  have hL := logTerm_ge B hv hv1
  rw [testError, mul_pow, Real.sq_sqrt (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul hv.le,
    Real.sqrt_eq_rpow]
  norm_num

/-- The average defect is at most two. -/
theorem defect_sum_le (ω : State ((R₀ × R₁) × A × B × C)) {E : κ → Op R₁} (hE : IsPOVM E) :
    ∑ z, defect (partRC (recorded ω.mat (E z))) ≤ 2 := by
  have h1 : ∀ z, defect (partRC (recorded ω.mat (E z))) ≤
      2 * (trace (recorded ω.mat (E z))).re := fun z => by
    have hr := recorded_psd ω.psd (hE.1 z)
    refine (defect_le_trace (partRC_psd hr)).trans_eq ?_
    rw [← trace_matPtrace2 (partRC _), ← part_marginal, trace_matPtrace2]
    congr 2
    simp only [trace, diag_apply, partRA, of_apply, Fintype.sum_prod_type (α₁ := R₀)]
    exact sum_congr rfl fun r _ => (Fintype.sum_prod_type
      fun y : A × B × C => recorded ω.mat (E z) (r, y) (r, y)).symm
  refine (sum_le_sum fun z _ => h1 z).trans_eq ?_
  rw [← Finset.mul_sum, ← Complex.re_sum, recorded_trace hE, State.trace_mat, Complex.one_re, mul_one]

/-- Lemma 11 for faithful states. -/
theorem faithful_bound {ω : State ((R₀ × R₁) × A × B × C)} (hp : ω.Faithful) {E : κ → Op R₁}
    (hE : IsPOVM E) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1)
    (h : conditional (ω.relabel (Equiv.prodAssoc (R₀ × R₁) A (B × C))) +
      conditional ((right ω).relabel (Equiv.prodAssoc A B C)) ≤ v) :
    ∑ z, defect (partRC (recorded ω.mat (E z))) ≤
      ∑ z, pptDefect (partRA (recorded ω.mat (E z))) + 17000 * testError B v := by
  letI : Nonempty (R₀ × A) := (nonempty_state ω).map fun i => (i.1.1, i.2.1)
  have hr : 0 < √v := Real.sqrt_pos.mpr hv
  have hL := logTerm_ge B hv hv1
  have hq2 := testError_sq B hv hv1
  have hq : 0 ≤ testError B v := mul_nonneg (Real.rpow_nonneg hv.le _) (Real.sqrt_nonneg _)
  have hsum : 0 ≤ ∑ z, pptDefect (partRA (recorded ω.mat (E z))) :=
    sum_nonneg fun z _ => pptDefect_nonneg _
  rcases le_or_gt 1 (testError B v) with h1 | h1
  · have h2 := defect_sum_le ω hE
    linarith
  obtain ⟨J, hJ, hJ1, herr, hcmp⟩ := good_channel hp hv hv1 (by rwa [conditional_turned])
  let σ := State.ofMatrix _ (left (left (core ω))).psd.transpose (by rw [trace_transpose, State.trace_mat])
  have hσ : σ.mat = (left (left (core ω))).matᵀ := State.ofMatrix_mat _ _ _
  have hσ' : σ.matᵀ = matPtrace1 (partRA ω.mat) := by
    rw [hσ, transpose_transpose]
    ext i j
    simp only [core, left_mat, right_mat, State.relabel_mat, matPtrace1, matPtrace2, partRA, of_apply,
      submatrix_apply, Fintype.sum_prod_type (α₁ := B)]
    rw [sum_comm (s := (univ : Finset (R₀ × R₁)))]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm (s := (univ : Finset (R₀ × R₁)))]
    rfl
  have hε : 0 < 8000 * (√v * logTerm B v) := by positivity
  have h2 := record_bound ω hE hJ hJ1 hσ' hε (hcmp σ hσ) herr
  refine h2.trans ?_
  rw [← hq2] at h2 ⊢
  set q := testError B v with hqdef
  have h3 : √(4 * (8000 * q ^ 2)) ≤ 179 * q := by
    rw [show 4 * (8000 * q ^ 2) = 32000 * q ^ 2 by ring, Real.sqrt_mul' _ (sq_nonneg q),
      Real.sqrt_sq hq]
    refine mul_le_mul_of_nonneg_right ?_ hq
    rw [show (179 : ℝ) = √(179 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h4 : √v ≤ q ^ 2 := by
    rw [hq2]
    exact le_mul_of_one_le_right hr.le hL
  have h5 : q ^ 2 ≤ q := by nlinarith
  linarith

end Faithful

/-! ### All states -/

section Limits
variable {R₀ R₁ A B C κ : Type} [Fintype R₀] [Fintype R₁] [Fintype A] [Fintype B] [Fintype C]
  [Fintype κ] [DecidableEq R₀] [DecidableEq R₁] [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem conditional_eq_of_mat {ρ σ : State ((A × B) × C)} (h : ρ.mat = σ.mat) :
    conditional ρ = conditional σ := by
  have h1 : (left ρ).mat = (left σ).mat := by rw [left_mat, left_mat, h]
  have h2 : (right (ungroup ρ)).mat = (right (ungroup σ)).mat := by
    rw [right_mat, right_mat, ungroup, ungroup, State.relabel_mat, State.relabel_mat, h]
  have h3 : (right (left ρ)).mat = (right (left σ)).mat := by rw [right_mat, right_mat, h1]
  rw [conditional, conditional, S_congr h1, S_congr h2, S_congr h3, S_congr h]

omit [DecidableEq R₀] [DecidableEq A] in
theorem prodMarg_tendsto {X : ℕ → Op (R₀ × A)} {Z : Op (R₀ × A)} (h : Tendsto X atTop (𝓝 Z))
    (h0 : trace Z ≠ 0) : Tendsto (fun n => prodMarg (X n)) atTop (𝓝 (prodMarg Z)) := by
  have c1 : Continuous fun Q : Op (R₀ × A) => matPtrace2 Q ⊗ₖ matPtrace1 Q := by
    refine continuous_matrix fun i j => ?_
    simp only [kroneckerMap_apply, matPtrace1, matPtrace2]
    fun_prop
  have c2 : Continuous fun Q : Op (R₀ × A) => trace Q := by fun_prop
  exact (((c2.tendsto _).comp h).inv₀ h0).smul ((c1.tendsto _).comp h)

/-- Both defects are continuous on positive operators, also at zero. -/
theorem defect_tendsto [Nonempty (R₀ × A)] {X : ℕ → Op (R₀ × A)} {Z : Op (R₀ × A)}
    (h : Tendsto X atTop (𝓝 Z)) (hX : ∀ n, (X n).PosSemidef) (hZ : Z.PosSemidef) :
    Tendsto (fun n => defect (X n)) atTop (𝓝 (defect Z)) ∧
      Tendsto (fun n => pptDefect (X n)) atTop (𝓝 (pptDefect Z)) := by
  by_cases h0 : trace Z = 0
  · have h1 : Tendsto (fun n => 2 * (trace (X n)).re) atTop (𝓝 0) := by
      have c : Continuous fun Q : Op (R₀ × A) => 2 * (trace Q).re := by fun_prop
      have h2 := (c.tendsto _).comp h
      simpa [h0, Function.comp_def] using h2
    have d1 : defect Z = 0 :=
      le_antisymm ((defect_le_trace hZ).trans_eq (by rw [h0]; simp)) (defect_nonneg _)
    have d2 : pptDefect Z = 0 :=
      le_antisymm ((pptDefect_le_defect Z).trans_eq d1) (pptDefect_nonneg _)
    rw [d1, d2]
    exact ⟨squeeze_zero (fun n => defect_nonneg _) (fun n => defect_le_trace (hX n)) h1,
      squeeze_zero (fun n => pptDefect_nonneg _)
        (fun n => (pptDefect_le_defect _).trans (defect_le_trace (hX n))) h1⟩
  · have h1 := h.sub (prodMarg_tendsto h h0)
    exact ⟨(trace_norm_continuous.tendsto _).comp h1, (ppt_continuous.tendsto _).comp h1⟩

omit [DecidableEq R₁] in
theorem recorded_cont (E : Op R₁) :
    Continuous (fun X : Op ((R₀ × R₁) × A × B × C) => partRA (recorded X E)) ∧
      Continuous (fun X : Op ((R₀ × R₁) × A × B × C) => partRC (recorded X E)) := by
  constructor
  · refine continuous_matrix fun i j => ?_
    simp only [partRA, of_apply, recorded_apply]
    fun_prop
  · refine continuous_matrix fun i j => ?_
    simp only [partRC, of_apply, recorded_apply]
    fun_prop

theorem testError_tendsto (B : Type) [Fintype B] {u : ℕ → ℝ} {v : ℝ} (hv : 0 < v)
    (h : Tendsto u atTop (𝓝 v)) : Tendsto (fun n => testError B (u n)) atTop (𝓝 (testError B v)) := by
  have hl := log_card_nonneg B
  have h1 : Tendsto (fun n => logTerm B (u n)) atTop (𝓝 (logTerm B v)) :=
    (((tendsto_const_nhds.div h hv.ne').log (by positivity)).const_add 1)
  exact (h.rpow_const (Or.inl hv.ne')).mul h1.sqrt

/-- Lemma 11 with an explicit constant, for `v ≤ 1`. -/
theorem all_bound (ω : State ((R₀ × R₁) × A × B × C)) {E : κ → Op R₁} (hE : IsPOVM E) {v : ℝ}
    (hv : 0 < v) (hv1 : v ≤ 1)
    (h : conditional (ω.relabel (Equiv.prodAssoc (R₀ × R₁) A (B × C))) +
      conditional ((right ω).relabel (Equiv.prodAssoc A B C)) ≤ v) :
    ∑ z, defect (partRC (recorded ω.mat (E z))) ≤
      ∑ z, pptDefect (partRA (recorded ω.mat (E z))) + 17000 * testError B v := by
  letI : Nonempty R₀ := (nonempty_state ω).map fun i => i.1.1
  letI : Nonempty R₁ := (nonempty_state ω).map fun i => i.1.2
  letI : Nonempty A := (nonempty_state ω).map fun i => i.2.1
  letI : Nonempty B := (nonempty_state ω).map fun i => i.2.2.1
  letI : Nonempty C := (nonempty_state ω).map fun i => i.2.2.2
  -- the trivial bound covers `v = 1`
  rcases le_or_gt 1 (testError B v) with h1 | h1
  · have h2 := defect_sum_le ω hE
    have h3 : 0 ≤ ∑ z, pptDefect (partRA (recorded ω.mat (E z))) :=
      sum_nonneg fun z _ => pptDefect_nonneg _
    linarith
  have hv2 : v < 1 := by
    refine lt_of_le_of_ne hv1 fun h2 => ?_
    have h3 := logTerm_ge B hv hv1
    have h4 := testError_sq B hv hv1
    have h5 : √v = 1 := by rw [h2, Real.sqrt_one]
    have h6 : 0 ≤ testError B v := mul_nonneg (Real.rpow_nonneg hv.le _) (Real.sqrt_nonneg _)
    rw [h5, one_mul] at h4
    nlinarith
  let c : State ((R₀ × R₁) × A × B × C) → ℝ := fun ρ =>
    conditional (ρ.relabel (Equiv.prodAssoc (R₀ × R₁) A (B × C))) +
      conditional ((right ρ).relabel (Equiv.prodAssoc A B C))
  have hc : Tendsto (fun n => c (regular ω n)) atTop (𝓝 (c ω)) := by
    refine Tendsto.add ?_ ?_
    · refine (regular_conditional _).congr fun n => ?_
      exact (conditional_eq_of_mat (regular_rename ω _ n)).symm
    · refine (regular_conditional _).congr fun n => ?_
      refine (conditional_eq_of_mat ?_).symm
      rw [← regular_rename, State.relabel_mat, State.relabel_mat, regular_right]
  let u : ℕ → ℝ := fun n => max v (c (regular ω n))
  have hu : Tendsto u atTop (𝓝 v) := by
    have h2 := (tendsto_const_nhds (x := v)).max hc
    rwa [max_eq_left (show c ω ≤ v from h)] at h2
  have hlim : ∀ z, Tendsto (fun n => defect (partRC (recorded (regular ω n).mat (E z)))) atTop
      (𝓝 (defect (partRC (recorded ω.mat (E z))))) := fun z =>
    (defect_tendsto (((recorded_cont (E z)).2.tendsto _).comp (regular_matrix ω))
      (fun n => partRC_psd (recorded_psd (regular ω n).psd (hE.1 z)))
      (partRC_psd (recorded_psd ω.psd (hE.1 z)))).1
  have hlim' : ∀ z, Tendsto (fun n => pptDefect (partRA (recorded (regular ω n).mat (E z)))) atTop
      (𝓝 (pptDefect (partRA (recorded ω.mat (E z))))) := fun z =>
    (defect_tendsto (((recorded_cont (E z)).1.tendsto _).comp (regular_matrix ω))
      (fun n => partRA_psd (recorded_psd (regular ω n).psd (hE.1 z)))
      (partRA_psd (recorded_psd ω.psd (hE.1 z)))).2
  refine le_of_tendsto_of_tendsto (tendsto_finset_sum _ fun z _ => hlim z)
    ((tendsto_finset_sum _ fun z _ => hlim' z).add
      ((testError_tendsto B hv hu).const_mul 17000)) ?_
  filter_upwards [hu.eventually_le_const hv2] with n hn
  exact faithful_bound (regular_faithful ω n) hE (hv.trans_le (le_max_left _ _)) hn (le_max_right _ _)

/-- The error in Eq. (178) is at most a power of `g v`. -/
theorem testError_le_power (B : Type) [Fintype B] {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    testError B v ≤ 3 * ((1 + log (Fintype.card B)) * v) ^ (1 / 8 : ℝ) := by
  have hl := log_card_nonneg B
  set g : ℝ := 1 + log (Fintype.card B) with hg
  have hg0 : 0 < g := by linarith
  have hx : 1 ≤ g / v := by rw [le_div_iff₀ hv]; linarith
  have hx0 : 0 < g / v := by linarith
  have h1 : 1 ≤ (g / v) ^ (1 / 4 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have h2 : logTerm B v ≤ (3 * (g / v) ^ (1 / 8 : ℝ)) ^ 2 := by
    have h3 := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 4)
    have h4 : ((g / v) ^ (1 / 8 : ℝ)) ^ 2 = (g / v) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    rw [mul_pow, h4, logTerm, ← hg]
    linarith
  have h5 : √(logTerm B v) ≤ 3 * (g / v) ^ (1 / 8 : ℝ) :=
    (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by positivity))
  calc testError B v ≤ v ^ (1 / 4 : ℝ) * (3 * (g / v) ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hv.le _)
    _ = 3 * (g * v) ^ (1 / 8 : ℝ) := by
        rw [Real.div_rpow hg0.le hv.le, Real.mul_rpow hg0.le hv.le,
          show v ^ (1 / 4 : ℝ) = v ^ (1 / 8 : ℝ) * v ^ (1 / 8 : ℝ) by
            rw [← Real.rpow_add hv]; norm_num]
        have h6 := Real.rpow_pos_of_pos hv (1 / 8)
        field_simp

end Limits

end TestsToTrace

/-! ### Lemma 11 -/

/-- **Lemma 11, Eqs. (177) and (178).** There is an absolute constant `K` with the following property. Let
`ω` be a state on `RABC` with `R = R₀R₁` and `I(R : BC | A) + I(A : C | B) ≤ v`, where `0 < v ≤ 1/4`. For
every finite measurement of `R₁` with outcomes `z`,
`E_z def(ω^z_{R₀C}) ≤ E_z P(ω^z_{R₀A}) + K v^{1/4} √(1 + log (g / v))`, where `g = 1 + log dim B`. -/
theorem tests_to_trace :
    ∃ K : ℝ, 0 < K ∧ ∀ (R₀ R₁ A B C κ : Type) [Fintype R₀] [Fintype R₁] [Fintype A] [Fintype B]
      [Fintype C] [Fintype κ] [DecidableEq R₀] [DecidableEq R₁] [DecidableEq A] [DecidableEq B]
      [DecidableEq C] (ω : State ((R₀ × R₁) × A × B × C)) (E : κ → Op R₁) (v : ℝ),
      IsPOVM E → 0 < v → v ≤ 1 / 4 →
      conditional (ω.relabel (Equiv.prodAssoc (R₀ × R₁) A (B × C))) +
        conditional ((right ω).relabel (Equiv.prodAssoc A B C)) ≤ v →
      ∑ z, defect (partRC (recorded ω.mat (E z))) ≤
        ∑ z, pptDefect (partRA (recorded ω.mat (E z))) +
          K * v ^ (1 / 4 : ℝ) * √(1 + log ((1 + log (Fintype.card B)) / v)) := by
  refine ⟨17000, by norm_num, ?_⟩
  intro R₀ R₁ A B C κ _ _ _ _ _ _ _ _ _ _ _ ω E v hE hv hv' h
  rw [mul_assoc]
  exact TestsToTrace.all_bound ω hE hv (hv'.trans (by norm_num)) h

/-- Lemma 11 with a power of `g v` as the error. -/
theorem tests_to_trace_power :
    ∃ K : ℝ, 0 < K ∧ ∀ (R₀ R₁ A B C κ : Type) [Fintype R₀] [Fintype R₁] [Fintype A] [Fintype B]
      [Fintype C] [Fintype κ] [DecidableEq R₀] [DecidableEq R₁] [DecidableEq A] [DecidableEq B]
      [DecidableEq C] (ω : State ((R₀ × R₁) × A × B × C)) (E : κ → Op R₁) (v : ℝ),
      IsPOVM E → 0 < v → v ≤ 1 →
      conditional (ω.relabel (Equiv.prodAssoc (R₀ × R₁) A (B × C))) +
        conditional ((right ω).relabel (Equiv.prodAssoc A B C)) ≤ v →
      ∑ z, defect (partRC (recorded ω.mat (E z))) ≤
        ∑ z, pptDefect (partRA (recorded ω.mat (E z))) +
          K * ((1 + log (Fintype.card B)) * v) ^ (1 / 8 : ℝ) := by
  refine ⟨51000, by norm_num, ?_⟩
  intro R₀ R₁ A B C κ _ _ _ _ _ _ _ _ _ _ _ ω E v hE hv hv' h
  have h1 := TestsToTrace.all_bound ω hE hv hv' h
  have h2 := TestsToTrace.testError_le_power B hv hv'
  linarith

end GibbsDepth
