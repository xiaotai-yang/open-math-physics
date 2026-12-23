import GibbsDepth.CorrelationTests
import ThermalSeparability.Analysis.Gluing
import ThermalSeparability.Receivers.Finite
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lemma 9: a channel for the bounded tests

Let `ρ` be a state on `R × B × W`. There is a channel from `B` to `W` whose output on the marginal
`ρ_RB` agrees with `ρ_RW` for all tests of Eq. (154), after a partial transpose of the test, up to
`√(2 I(R : W | B))`. This is Eq. (159), with the names `R, W, B` for the systems `A, B, C` of the
paper.

The channel is the average `meanChoi`, with the weight `π / (2 cosh² πt)`, of the rotated channels of the
library `ThermalSeparability`. (On paper this average is the resolvent integral of Eq. (158). The identity
is not needed here and not proved.) In place of the quadratic argument of the paper, the comparison
integrates the two boundary errors of `ThermalSeparability.Predict.prediction` against the kernel
`z / sin² πz` (`average_prediction`). The constant is the same. States with a kernel are limits of
faithful states, and the set of channels is compact, so for them the channel is only shown to exist.
-/

noncomputable section
open Matrix Finset Gibbs JointAreaLaws CkgGap ThermalSeparability Filter Real MeasureTheory
open ThermalSeparability.Analysis
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Topology Interval

namespace GibbsDepth

section Statement
variable {R B W : Type} [Fintype R] [Fintype B] [Fintype W] [DecidableEq R] [DecidableEq B]
  [DecidableEq W]

/-- What Lemma 9 asserts about the channel with matrix `T` from `B` to `W`. In the order of factors
used here the full transpose of `T` is the Choi matrix, and `send T` applies the channel to the second
factor. `ptRight M` is the partial transpose of `M` on its second factor. The last part covers every
tensor factor `A` of the output `W`, which is given by an identification `A × C ≃ W`. -/
structure Transfers (ρ : State ((R × B) × W)) (T : Op (B × W)) : Prop where
  psd : T.PosSemidef
  trace_one : matPtrace2 T = 1
  marginal : matPtrace1 (send T (left ρ).mat) = (right ρ).matᵀ
  tests : ∀ (A C : Type) [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C] (e : A × C ≃ W)
    (M : Op (R × A)), Admissible M →
      |((rimState (Receivers.part ρ e)).mean M).re -
        (trace (ptRight M * Receivers.read R e (send T (left ρ).mat))).re| ≤
      √(2 * conditional (Receivers.part ρ e))

end Statement

namespace BoundedTests

/-! ### The scalar comparison -/

section Contour
variable {f g : ℂ → ℂ} {δ : ℝ} {m : ℝ → ℝ}

/-- The hyperbolic sine beats the square. -/
theorem sinh_lower_sq (t : ℝ) : 2 * t ^ 2 ≤ |sinh (π * t)| := by
  wlog ht : 0 ≤ t generalizing t
  · have h := this (-t) (by linarith)
    rwa [neg_sq, mul_neg, sinh_neg, abs_neg] at h
  refine le_trans ?_ (le_abs_self _)
  have h1 := quadratic_le_exp_of_nonneg (show 0 ≤ π * t by positivity)
  have h2 : exp (-(π * t)) ≤ 1 := exp_le_one_iff.mpr (by have := pi_pos; nlinarith)
  rw [sinh_eq]
  have h3 : 9 ≤ π ^ 2 := by nlinarith [pi_gt_three]
  have h4 : 0 ≤ π * t := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg t)]

theorem sine_lower_sinh (z : ℂ) : |sinh (π * z.im)| ≤ ‖sine z‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sine, Complex.sin_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re, Complex.sinh_ofReal_im,
    zero_mul, sub_zero, add_zero]
  nlinarith [Real.cosh_sq_sub_sinh_sq (π*z.im), Real.sin_sq_add_cos_sq (π*z.re),
    sq_nonneg (sin (π*z.re)), sq_nonneg (sinh (π*z.im)), sq_nonneg (cosh (π*z.im)),
    sq_nonneg (sin (π*z.re) * cosh (π*z.im)), sq_nonneg (cos (π*z.re) * sinh (π*z.im)),
    sq_nonneg (sin (π*z.re) * sinh (π*z.im))]

theorem square_diff : Differentiable ℂ fun z : ℂ => z ^ 2 := by fun_prop

theorem square_deriv : deriv (fun z : ℂ => z ^ 2) 0 = 0 := by simp

theorem horizontal_square {t : ℝ} (ht : 1 ≤ |t|) :
    ‖horizontal (regular fun z : ℂ => z ^ 2) t‖ ≤ 1 / |t| := by
  have h0 : 0 < |t| := by linarith
  have h : ∀ x ∈ Ι (0:ℝ) (1/2), ‖regular (fun z : ℂ => z ^ 2) (line x t)‖ ≤ 1 / |t| := by
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
    have hi : (line x t).im = t := line_im _ _
    have hr : (line x t).re = x := line_re _ _
    have hz : line x t ≠ 0 := by
      intro h1
      rw [h1] at hi
      rw [← hi] at ht
      norm_num at ht
    rw [regular_eq _ hz, square_deriv]
    have h2 : ‖line x t‖ ^ 2 ≤ 2 * t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hi, hr]
      nlinarith [hx.1, hx.2, abs_mul_abs_self t]
    have h3 : 2 * t ^ 2 ≤ ‖sine (line x t)‖ := by
      have := (sinh_lower_sq t).trans ((congrArg (fun s => |sinh (π * s)|) hi).symm.le.trans
        (sine_lower_sinh (line x t)))
      exact this
    have h4 : 0 < 2 * t ^ 2 := by have := sq_abs t; nlinarith
    have h6 : 0 < ‖sine (line x t)‖ := h4.trans_le h3
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero, norm_div,
      norm_pow]
    rw [div_le_div_iff₀ (by positivity) h0, one_mul]
    have h5 : |t| ≤ 2 * t ^ 2 := by nlinarith [abs_mul_abs_self t]
    calc ‖line x t‖ ^ 2 * |t| ≤ 2 * t ^ 2 * (2 * t ^ 2) := by gcongr
      _ ≤ ‖sine (line x t)‖ * ‖sine (line x t)‖ := by gcongr
      _ = _ := by ring
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const h
  refine h1.trans ?_
  rw [sub_zero, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have : 0 ≤ 1 / |t| := by positivity
  linarith

theorem square_limit :
    Tendsto (fun t => ∫ u in -t..t, cost (fun z : ℂ => z ^ 2) u) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => ∫ u in -t..t, jump (fun z : ℂ => z ^ 2) u) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t => 2 / t) _ (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have hp : 0 ≤ t := by linarith
    rw [Real.norm_eq_abs, rectangle square_diff]
    refine (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have k1 := horizontal_square (t := -t) (by rwa [abs_neg, abs_of_nonneg hp])
    have k2 := horizontal_square (t := t) (by rwa [abs_of_nonneg hp])
    rw [abs_neg, abs_of_nonneg hp] at k1
    rw [abs_of_nonneg hp] at k2
    calc _ ≤ 1 / t + 1 / t := add_le_add k1 k2
      _ = 2 / t := by ring
  have h2 : ∀ u, cost (fun z : ℂ => z ^ 2) u = π * jump (fun z : ℂ => z ^ 2) u := fun u => by
    rw [cost, square_deriv]; simp
  simp only [h2, intervalIntegral.integral_const_mul]
  simpa using h1.const_mul π

/-- The arithmetic-geometric step in the comparison. The numbers `P` and `Q` are the two kernels. -/
theorem kernel_pair {P Q t a b c e e' lam : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hl : 0 < lam)
    (he : a ^ 2 + b ^ 2 ≤ 2 * e) (he' : c ^ 2 ≤ 2 * e') :
    |P / 2 * a - P * t * b - Q * t * c| ≤
      lam / 2 * (Q * e' + P * e) + 1 / lam * (P / 2 + (Q * t ^ 2 + P * (t ^ 2 - 1 / 4))) := by
  have h1 : |a| / 2 ≤ lam / 4 * a ^ 2 + 1 / lam * (1 / 4) := by
    have h := sq_nonneg (lam * |a| - 1)
    have e : lam / 4 * a ^ 2 + 1 / lam * (1 / 4) - |a| / 2 = (lam * |a| - 1) ^ 2 / (4 * lam) := by
      rw [← sq_abs a]; field_simp; ring
    have : 0 ≤ (lam * |a| - 1) ^ 2 / (4 * lam) := by positivity
    linarith
  have h2 : ∀ x : ℝ, |t| * |x| ≤ lam / 4 * x ^ 2 + 1 / lam * t ^ 2 := by
    intro x
    have e : lam / 4 * x ^ 2 + 1 / lam * t ^ 2 - |t| * |x| = (lam * |x| - 2 * |t|) ^ 2 / (4 * lam) := by
      rw [← sq_abs x, ← sq_abs t]; field_simp; ring
    have : 0 ≤ (lam * |x| - 2 * |t|) ^ 2 / (4 * lam) := by positivity
    linarith
  have h3 : |P / 2 * a - P * t * b - Q * t * c| ≤
      P * (|a| / 2) + P * (|t| * |b|) + Q * (|t| * |c|) := by
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ P / 2)]; linarith
    · rw [abs_mul, abs_mul, abs_of_nonneg hP, mul_assoc]
    · rw [abs_mul, abs_mul, abs_of_nonneg hQ, mul_assoc]
  have k1 := mul_le_mul_of_nonneg_left h1 hP
  have k2 := mul_le_mul_of_nonneg_left (h2 b) hP
  have k3 := mul_le_mul_of_nonneg_left (h2 c) hQ
  have k4 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ P * (lam / 4))
  have k5 := mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ Q * (lam / 4))
  refine h3.trans ?_
  calc _ ≤ P * (lam / 4 * a ^ 2 + 1 / lam * (1 / 4)) + P * (lam / 4 * b ^ 2 + 1 / lam * t ^ 2) +
        Q * (lam / 4 * c ^ 2 + 1 / lam * t ^ 2) := add_le_add (add_le_add k1 k2) k3
    _ = P * (lam / 4) * (a ^ 2 + b ^ 2) + Q * (lam / 4) * c ^ 2 +
        1 / lam * (P / 2 + (Q * t ^ 2 + P * (t ^ 2 - 1 / 4))) := by ring
    _ ≤ P * (lam / 4) * (2 * e) + Q * (lam / 4) * (2 * e') +
        1 / lam * (P / 2 + (Q * t ^ 2 + P * (t ^ 2 - 1 / 4))) := by linarith
    _ = _ := by ring

theorem deriv_id_mul (hf : Differentiable ℂ f) : deriv (fun z => z * f z) 0 = f 0 := by
  have h := (hasDerivAt_id' (0:ℂ)).fun_mul (hf 0).hasDerivAt
  simpa using h.deriv

/-- The pointwise comparison of the integrands. -/
theorem integrand_bound (hg : Profile g δ) (hp : Predicts g f m) (h0 : (f 0).im = 0)
    {lam : ℝ} (hl : 0 < lam) {t : ℝ} (ht : t ≠ 0) :
    |-cost (fun z => z * f z) t - Analysis.weight t * m t| ≤
      lam / 2 * cost g t + 1 / lam * (Analysis.weight t + cost (fun z : ℂ => z ^ 2) t) := by
  obtain ⟨hf, -, h1, h2⟩ := hp
  obtain ⟨x, hx⟩ := h1 t
  have hy := h2 t
  have hs : 0 < sinh (π * t) ^ 2 := by
    have h := sinh_lower_sq t
    have : sinh (π * t) ≠ 0 := fun h' => by
      rw [h', abs_zero] at h
      exact absurd (pow_pos (abs_pos.mpr ht) 2) (by rw [sq_abs]; linarith)
    positivity
  have hc : 0 < cosh (π * t) ^ 2 := pow_pos (cosh_pos _) 2
  have e1 := cost_eq (fun z => z * f z) (by rw [deriv_id_mul hf, h0]) ht
  have e2 := cost_eq (fun z : ℂ => z ^ 2) (by rw [square_deriv]; rfl) ht
  have e3 := hg.eq ht
  have k := kernel_pair (P := π / cosh (π * t) ^ 2) (Q := π / sinh (π * t) ^ 2) (t := t)
    (a := (f (edge t)).re - m t) (b := (f (edge t)).im) (c := (f (axis t)).im)
    (e := 1 - (g (edge t)).re) (e' := 1 - (g (axis t)).re) (by positivity) (by positivity) hl ?_ ?_
  · rw [e1, e2, e3, Analysis.weight]
    convert k using 2
    · simp only [Complex.mul_re, zero_mul, Complex.zero_re, axis_re, axis_im, edge_re, edge_im]
      field_simp
      ring
    · field_simp
    · congr 1
      simp only [sq, Complex.mul_re, zero_mul, Complex.zero_re, axis_re, axis_im, edge_re, edge_im]
      field_simp
      ring
  · refine le_trans (le_of_eq ?_) hy
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  · refine le_trans ?_ hx
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    nlinarith [sq_nonneg ((f (axis t)).re - x)]

/-- A predicted signal differs from the average prediction by at most `√(2δ)`. -/
theorem average_prediction (hg : Profile g δ) (hp : Predicts g f m) (h0 : (f 0).im = 0)
    (hm : Continuous m) {L : ℝ}
    (hL : Tendsto (fun t => ∫ u in -t..t, Analysis.weight u * m u) atTop (𝓝 L)) :
    |(f 0).re - L| ≤ √(2 * δ) := by
  have hd := hg.total_nonneg
  have hF : Differentiable ℂ fun z => z * f z := differentiable_id.mul hp.1
  have key : ∀ lam : ℝ, 0 < lam → |(f 0).re - L| ≤ lam / 2 * δ + 1 / lam := by
    intro lam hl
    have l1 := cost_limit hF hp.2.1.id_mul
    rw [deriv_id_mul hp.1] at l1
    have l2 := (l1.neg.sub hL).abs
    rw [neg_neg] at l2
    have l3 := (hg.limit.const_mul (lam / 2)).add ((weight_limit.add square_limit).const_mul (1 / lam))
    rw [add_zero, mul_one] at l3
    refine le_of_tendsto_of_tendsto l2 l3 ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have c1 := cost_cont hF
    have c2 : Continuous fun u => Analysis.weight u * m u := weight_cont.mul hm
    have c3 := cost_cont hg.diff
    have c4 := cost_cont square_diff
    have c5 : Continuous fun u => 1 / lam * (Analysis.weight u + cost (fun z : ℂ => z ^ 2) u) :=
      (weight_cont.add c4).const_mul _
    have c6 : Continuous fun u => -cost (fun z => z * f z) u - Analysis.weight u * m u := c1.neg.sub c2
    have hle : -t ≤ t := by linarith
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_sub
      (c1.neg.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (weight_cont.intervalIntegrable _ _)
        (c4.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        ((c3.const_mul _).intervalIntegrable _ _) (c5.intervalIntegrable _ _)]
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
    refine intervalIntegral.integral_mono_ae hle (c6.abs.intervalIntegrable _ _)
      (((c3.const_mul _).add c5).intervalIntegrable _ _) ?_
    filter_upwards [ae_not_zero] with u hu
    exact integrand_bound hg hp h0 hl hu
  rcases hd.eq_or_lt with hz | hpos
  · rw [← hz, mul_zero, sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (1 / ε) (by positivity)
    rw [← hz, mul_zero, zero_add, one_div_one_div] at this
    linarith
  · have hs : 0 < √(2 * δ) := sqrt_pos.mpr (by positivity)
    have hsq : √(2 * δ) * √(2 * δ) = 2 * δ := mul_self_sqrt (by positivity)
    refine (key (2 / √(2 * δ)) (by positivity)).trans (le_of_eq ?_)
    field_simp
    nlinarith

end Contour

/-! ### The averaged channel -/

section Average
variable {R B W A C : Type} [Fintype R] [Fintype B] [Fintype W] [Fintype A] [Fintype C]
  [DecidableEq R] [DecidableEq B] [DecidableEq W] [DecidableEq A] [DecidableEq C]

theorem weight_integrable : Integrable Analysis.weight := by
  refine integrable_of_intervalIntegral_norm_tendsto (l := atTop) (a := fun t : ℝ => -t)
    (b := fun t => t) 1 (fun t => (weight_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    tendsto_neg_atTop_atBot tendsto_id ?_
  refine weight_limit.congr fun t => ?_
  exact intervalIntegral.integral_congr fun u _ => (Real.norm_of_nonneg (weight_pos u).le).symm

theorem weight_integral : ∫ t, Analysis.weight t = 1 :=
  tendsto_nhds_unique (intervalIntegral_tendsto_integral weight_integrable
    tendsto_neg_atTop_atBot tendsto_id) weight_limit

omit [Fintype R] [Fintype W] [DecidableEq R] [DecidableEq B] [DecidableEq W] in
/-- The output of a channel, as a linear function of the matrix of the channel. -/
def sendL (X : Op (R × B)) : Op (B × W) →ₗ[ℂ] Op (R × W) where
  toFun T := send T X
  map_add' S T := by
    ext i j; simp [send, mul_add, sum_add_distrib]
  map_smul' c T := by
    ext i j; simp [send, Finset.mul_sum, mul_left_comm]

omit [Fintype R] [Fintype W] [DecidableEq R] [DecidableEq B] [DecidableEq W] in
theorem sendL_apply (X : Op (R × B)) (T : Op (B × W)) : sendL X T = send T X := rfl

theorem edge_cont : Continuous edge := by unfold edge line; fun_prop

theorem choi_cont {ρ : State ((R × B) × W)} (hp : ρ.Faithful) : Continuous (Predict.choi ρ) := by
  have h : Continuous fun t : ℝ => cp (right (left ρ)) (-edge t) :=
    (continuous_iff_continuousAt.mpr fun z =>
      (cp_deriv (faithful_right (faithful_left hp)) z).continuousAt).comp edge_cont.neg
  have h1 : Continuous fun t : ℝ => fstOp B W (cp (right (left ρ)) (-edge t)) :=
    ((fstOp B W).toAlgHom.toLinearMap.continuous_of_finiteDimensional).comp h
  exact (h1.star.mul continuous_const).mul h1

theorem choi_bound (ρ : State ((R × B) × W)) :
    ∃ K : ℝ, ∀ t, ‖Predict.choi ρ t‖ ≤ K := by
  refine ⟨‖cp (right (left ρ)) (-1)‖ * ‖(right (ungroup ρ)).mat‖ * ‖cp (right (left ρ)) (-1)‖,
    fun t => ?_⟩
  have h : ‖fstOp B W (cp (right (left ρ)) (-edge t))‖ ≤ ‖cp (right (left ρ)) (-1)‖ :=
    (embed_norm _ _).trans (cp_neg_bound _ (by rw [edge_re]))
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) h (norm_nonneg _) (by positivity))
  rw [l2_opNorm_conjTranspose]
  exact h

/-- The average of the rotated channels with the weight `π / (2 cosh² πt)`. -/
def meanChoi (ρ : State ((R × B) × W)) : Op (B × W) :=
  ∫ t, (Analysis.weight t : ℂ) • Predict.choi ρ t

theorem choi_integrable {ρ : State ((R × B) × W)} (hp : ρ.Faithful) :
    Integrable fun t => (Analysis.weight t : ℂ) • Predict.choi ρ t := by
  obtain ⟨K, hK⟩ := choi_bound ρ
  refine (weight_integrable.mul_const K).mono'
    ((Complex.continuous_ofReal.comp weight_cont).smul (choi_cont hp)).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (weight_pos t).le]
  exact mul_le_mul_of_nonneg_left (hK t) (weight_pos t).le

theorem map_meanChoi {ρ : State ((R × B) × W)} (hp : ρ.Faithful) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (L : Op (B × W) →ₗ[ℂ] E) :
    L (meanChoi ρ) = ∫ t, (Analysis.weight t : ℂ) • L (Predict.choi ρ t) := by
  have h := (LinearMap.toContinuousLinearMap L).integral_comp_comm (choi_integrable hp)
  simp only [LinearMap.coe_toContinuousLinearMap', map_smul] at h
  exact h.symm

theorem map_meanChoi_const {ρ : State ((R × B) × W)} (hp : ρ.Faithful) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (L : Op (B × W) →ₗ[ℂ] E) {c : E}
    (h : ∀ t, L (Predict.choi ρ t) = c) : L (meanChoi ρ) = c := by
  rw [map_meanChoi hp]
  simp only [h]
  have e : ∫ t, (Analysis.weight t : ℂ) = 1 := by
    rw [integral_complex_ofReal, weight_integral, Complex.ofReal_one]
  rw [integral_smul_const]
  exact (congrArg (fun z : ℂ => z • c) e).trans (one_smul ℂ c)


theorem choi_psd (ρ : State ((R × B) × W)) (t : ℝ) : (Predict.choi ρ t).PosSemidef :=
  localChoi_psd _ _ _

theorem meanChoi_psd {ρ : State ((R × B) × W)} (hp : ρ.Faithful) : (meanChoi ρ).PosSemidef := by
  have entry : ∀ i j, meanChoi ρ i j = ∫ t, (Analysis.weight t : ℂ) • Predict.choi ρ t i j := fun i j =>
    map_meanChoi hp (Matrix.entryLinearMap ℂ ℂ i j)
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    rw [conjTranspose_apply, entry, entry]
    refine integral_conj.symm.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    have h := congrFun (congrFun (choi_psd ρ t).1 i) j
    rw [conjTranspose_apply] at h
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
    rw [← Complex.star_def, h]
  · let L : Op (B × W) →ₗ[ℂ] ℂ :=
      { toFun := fun M => star x ⬝ᵥ (M *ᵥ x)
        map_add' := fun M N => by rw [add_mulVec, dotProduct_add]
        map_smul' := fun c M => by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply] }
    have h := map_meanChoi hp L
    have h1 : ∀ t, (Analysis.weight t : ℂ) • L (Predict.choi ρ t) =
        ((Analysis.weight t * (L (Predict.choi ρ t)).re : ℝ) : ℂ) := fun t => by
      have h2 := Complex.nonneg_iff.mp ((choi_psd ρ t).dotProduct_mulVec_nonneg x)
      apply Complex.ext
      · simp
      · have h3 : (L (Predict.choi ρ t)).im = 0 := h2.2.symm
        simp [h3]
    change 0 ≤ L (meanChoi ρ)
    rw [h]
    simp only [h1]
    rw [integral_complex_ofReal]
    refine Complex.zero_le_real.mpr (integral_nonneg fun t => ?_)
    exact mul_nonneg (weight_pos t).le
      (Complex.nonneg_iff.mp ((choi_psd ρ t).dotProduct_mulVec_nonneg x)).1

/-- The partial trace over the output, as a linear function. -/
def ptr2L : Op (B × W) →ₗ[ℂ] Op B where
  toFun := matPtrace2
  map_add' := matPtrace2_add
  map_smul' := matPtrace2_smul

theorem meanChoi_trace {ρ : State ((R × B) × W)} (hp : ρ.Faithful) : matPtrace2 (meanChoi ρ) = 1 :=
  map_meanChoi_const hp ptr2L fun t =>
    localChoi_trace (same_middle ρ) (faithful_right (faithful_left hp)) (edge_re t)

theorem trace_ptr1_mul (X : Op (B × W)) (N : Op W) :
    trace (matPtrace1 X * N) = trace (X * sndOp B W N) := by
  rw [snd_eq]; exact (trace_mul_matKron_right X N).symm

/-- An operator on the traced factor can be moved to the other side. -/
theorem ptr1_cyclic (M : Op B) (X : Op (B × W)) :
    matPtrace1 (fstOp B W M * X) = matPtrace1 (X * fstOp B W M) := by
  refine trace_ext fun N => ?_
  rw [trace_ptr1_mul, trace_ptr1_mul, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, snd_fst, fst_snd]

omit [Fintype W] [DecidableEq R] [DecidableEq W] in
/-- The partial trace over the reference of the output of a channel. -/
theorem ptr1_send [DecidableEq W] [Fintype W] (T : Op (B × W)) (X : Op (R × B)) :
    matPtrace1 (send T X) = (matPtrace1 (fstOp B W (matPtrace1 X) * T))ᵀ := by
  ext y y'
  simp only [matPtrace1, send, of_apply, transpose_apply, Matrix.mul_apply, fst_eq,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, mem_univ, if_true, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

theorem right_ungroup (ρ : State ((R × B) × W)) :
    matPtrace1 (right (ungroup ρ)).mat = (right ρ).mat := by
  ext i j : 1
  simp only [right_mat, ungroup, State.relabel_mat, matPtrace1, submatrix_apply, Fintype.sum_prod_type]
  rw [sum_comm]
  rfl

/-- The rotated channel sends the input marginal to the transpose of the output marginal. -/
theorem choi_marginal {ρ : State ((R × B) × W)} (hp : ρ.Faithful) (t : ℝ) :
    matPtrace1 (send (Predict.choi ρ t) (left ρ).mat) = (right ρ).matᵀ := by
  have hμ := faithful_right (faithful_left hp)
  have h0 : -edge t + 1 + star (-edge t) = 0 := by
    apply Complex.ext <;> norm_num [edge_re t]
  set μ := right (left ρ)
  set P := fstOp B W (cp μ (-edge t))
  have h1 : P * fstOp B W μ.mat * Pᴴ = 1 := by
    rw [← embed_star, ← map_mul, ← map_mul, cp_star]
    rw [← cp_one μ, cp_mul, cp_mul, h0, cp_full _ hμ, map_one]
  rw [ptr1_send, ← right_mat]
  congr 1
  change matPtrace1 (fstOp B W μ.mat * (Pᴴ * (right (ungroup ρ)).mat * P)) = _
  rw [← Matrix.mul_assoc, ← ptr1_cyclic, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul,
    right_ungroup]

/-- The value of a test after the channel, as a linear function of the matrix of the channel. -/
def scoreL (e : A × C ≃ W) (N : Op (R × A)) (X : Op (R × B)) : Op (B × W) →ₗ[ℂ] ℂ where
  toFun T := trace (N * Receivers.read R e (send T X))
  map_add' S T := by
    rw [← sendL_apply, map_add, map_add, Matrix.mul_add, trace_add]; rfl
  map_smul' c T := by
    have h : Receivers.read R e (send (c • T) X) = c • Receivers.read R e (send T X) := by
      rw [← sendL_apply, map_smul]
      ext i j
      simp only [Receivers.read_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, sendL_apply]
    rw [h, Matrix.mul_smul, trace_smul, RingHom.id_apply]

theorem transfers_faithful {ρ : State ((R × B) × W)} (hp : ρ.Faithful) :
    Transfers ρ (meanChoi ρ) where
  psd := meanChoi_psd hp
  trace_one := meanChoi_trace hp
  marginal := by
    let L : Op (B × W) →ₗ[ℂ] Op W := (ptr R W).comp (sendL (left ρ).mat)
    exact map_meanChoi_const hp L fun t => choi_marginal hp t
  tests := by
    intro A C _ _ _ _ e M hM
    let σ := Receivers.part ρ e
    have hσ : σ.Faithful := Receivers.part_faithful hp e
    have hc : Continuous fun t => (Predict.predicted σ M t).re := by
      have h : (fun t => (Predict.predicted σ M t).re) = fun t =>
          (trace (ptRight M * send (Predict.choi σ t) (left σ).mat)).re :=
        funext fun t => congrArg Complex.re (Predict.predicted_eq σ M t)
      rw [h]
      have h1 := ((sendL (W := A) (left σ).mat).continuous_of_finiteDimensional).comp (choi_cont hσ)
      exact Complex.continuous_re.comp ((continuous_const.matrix_mul h1).matrix_trace)
    have h0 := Predict.tested_zero hσ M
    have h1 : ∀ t, scoreL e (ptRight M) (left ρ).mat (Predict.choi ρ t) = Predict.predicted σ M t :=
      fun t => by
        rw [Predict.predicted_eq, Receivers.output_part e hp]
        rfl
    have key := average_prediction (conditional_profile hσ) (Predict.prediction hσ hM)
      (by rw [h0, ← mean_real _ hM.1]; exact Complex.ofReal_im _) hc
      (L := (scoreL e (ptRight M) (left ρ).mat (meanChoi ρ)).re) ?_
    · rw [h0] at key
      exact key
    · have h2 := map_meanChoi hp (scoreL e (ptRight M) (left ρ).mat)
      have h3 : Integrable fun t => (Analysis.weight t : ℂ) • Predict.predicted σ M t := by
        have h := (LinearMap.toContinuousLinearMap (scoreL e (ptRight M) (left ρ).mat)).integrable_comp
          (choi_integrable hp)
        simpa only [LinearMap.coe_toContinuousLinearMap', map_smul, h1] using h
      simp only [h1] at h2
      have h4 := (Complex.continuous_re.tendsto _).comp
        (intervalIntegral_tendsto_integral h3 tendsto_neg_atTop_atBot tendsto_id)
      rw [← h2] at h4
      refine h4.congr fun t => ?_
      have h5 : Continuous fun t => (Analysis.weight t : ℂ) • Predict.predicted σ M t := by
        have h6 : Continuous fun t => Predict.predicted σ M t :=
          (Complex.continuous_ofReal.comp hc).congr fun t => Predict.predicted_real σ hM t
        exact (Complex.continuous_ofReal.comp weight_cont).smul h6
      change (∫ x in -t..t, (Analysis.weight x : ℂ) • Predict.predicted σ M x).re = _
      rw [← interval_re h5]
      exact intervalIntegral.integral_congr fun u _ => by simp



theorem regular_part [Nonempty R] [Nonempty B] [Nonempty W] [Nonempty A]
    (ρ : State ((R × B) × W)) (e : A × C ≃ W) (n : ℕ) :
    haveI : Nonempty C := (e.symm (Classical.arbitrary W)).2 |> Nonempty.intro
    (Receivers.part (regular ρ n) e).mat = (regular (Receivers.part ρ e) n).mat := by
  haveI : Nonempty C := ⟨(e.symm (Classical.arbitrary W)).2⟩
  have h1 : ((onRight (regular ρ n) e).relabel (Equiv.prodAssoc (R × B) A C)).mat =
      (regular ((onRight ρ e).relabel (Equiv.prodAssoc (R × B) A C)) n).mat := by
    rw [← regular_rename, State.relabel_mat, State.relabel_mat, onRight, onRight, regular_rename]
  rw [Receivers.part, pairLeft, left_mat, h1, ← left_mat, regular_left]
  rfl

theorem conditional_limit [Nonempty R] [Nonempty B] [Nonempty W] (ρ : State ((R × B) × W)) :
    Tendsto (fun n => conditional (regular ρ n)) atTop (𝓝 (conditional ρ)) := by
  have h1 : ∀ n, conditional (regular ρ n) =
      mutualInfo (regular (ungroup ρ) n) - mutualInfo (regular (left ρ) n) := fun n => by
    have h := (mi_chain (regular ρ n)).1
    rw [mi_congr (show (ungroup (regular ρ n)).mat = (regular (ungroup ρ) n).mat from
      regular_rename ρ _ n), mi_congr (regular_left ρ n)] at h
    linarith
  have h2 : conditional ρ = mutualInfo (ungroup ρ) - mutualInfo (left ρ) := by
    linarith [(mi_chain ρ).1]
  simp only [h1, h2]
  exact (regular_info _).sub (regular_info _)

theorem conditional_regular [Nonempty R] [Nonempty B] [Nonempty W] [Nonempty A]
    (ρ : State ((R × B) × W)) (e : A × C ≃ W) :
    Tendsto (fun n => conditional (Receivers.part (regular ρ n) e)) atTop
      (𝓝 (conditional (Receivers.part ρ e))) :=
  (conditional_limit (Receivers.part ρ e)).congr fun n =>
    Receivers.conditional_congr (regular_part ρ e n).symm

/-- The matrices of channels form a compact set, up to scale inside the densities. -/
theorem choi_compact [Nonempty B] {T : ℕ → Op (B × W)} (h : ∀ n, (T n).PosSemidef)
    (h1 : ∀ n, matPtrace2 (T n) = 1) :
    ∃ (S : Op (B × W)) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (T ∘ φ) atTop (𝓝 S) ∧
      S.PosSemidef ∧ matPtrace2 S = 1 := by
  have hd : (0:ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have hd' : ((Fintype.card B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have ht : ∀ n, (T n).trace = ((Fintype.card B : ℝ) : ℂ) := fun n => by
    rw [← trace_matPtrace2, h1, trace_one, Complex.ofReal_natCast]
  have hσ : ∀ n, ∃ σ : State (B × W), T n = ((Fintype.card B : ℝ) : ℂ) • σ.mat := fun n => by
    refine ⟨State.ofMatrix ((((Fintype.card B : ℝ)⁻¹ : ℝ) : ℂ) • T n)
      (posSemidef_smul_nonneg (h n) (inv_nonneg.mpr hd.le)) ?_, ?_⟩
    · rw [trace_smul, ht, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne', Complex.ofReal_one]
    · rw [State.ofMatrix_mat, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hd.ne',
        Complex.ofReal_one, one_smul]
  choose σ hσ using hσ
  obtain ⟨_, ⟨τ, rfl⟩, φ, hφ, hl⟩ := (compact_densities (B × W)).tendsto_subseq
    (x := fun n => (σ n).mat) fun n => ⟨σ n, rfl⟩
  have hT : Tendsto (T ∘ φ) atTop (𝓝 (((Fintype.card B : ℝ) : ℂ) • τ.mat)) :=
    (hl.const_smul ((Fintype.card B : ℝ) : ℂ)).congr fun n => (hσ (φ n)).symm
  refine ⟨_, φ, hφ, hT, posSemidef_smul_nonneg τ.psd hd.le, ?_⟩
  have h2 := ((ptr2L (B := B) (W := W)).continuous_of_finiteDimensional.tendsto _).comp hT
  exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => (h1 (φ n)).symm)

omit [Fintype R] [Fintype W] [DecidableEq R] [DecidableEq B] [DecidableEq W] in
theorem send_limit {S : ℕ → Op (B × W)} {X : ℕ → Op (R × B)} {S' : Op (B × W)} {X' : Op (R × B)}
    (hS : Tendsto S atTop (𝓝 S')) (hX : Tendsto X atTop (𝓝 X')) :
    Tendsto (fun n => send (S n) (X n)) atTop (𝓝 (send S' X')) := by
  have h : Tendsto (fun n => fun i j => send (S n) (X n) i j) atTop
      (𝓝 fun i j => send S' X' i j) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [send, of_apply]
    refine tendsto_finset_sum _ fun b _ => tendsto_finset_sum _ fun d _ => ?_
    exact ((continuous_id.matrix_elem _ _).tendsto _ |>.comp hX).mul
      ((continuous_id.matrix_elem _ _).tendsto _ |>.comp hS)
  exact h

/-- The value of a test on a factor of the output. -/
def testL (e : A × C ≃ W) (N : Op (R × A)) : Op (R × W) →ₗ[ℝ] ℝ :=
  (evaluation N).comp (Receivers.read R e)

theorem rim_limit [Nonempty R] [Nonempty B] [Nonempty W] (ρ : State ((R × B) × W)) (e : A × C ≃ W)
    (M : Op (R × A)) :
    Tendsto (fun n => ((rimState (Receivers.part (regular ρ n) e)).mean M).re) atTop
      (𝓝 ((rimState (Receivers.part ρ e)).mean M).re) := by
  have hL : ∀ σ : State ((R × B) × W), ((rimState (Receivers.part σ e)).mean M).re =
      testL (R := R × B) e (rims R B A M) σ.mat := fun σ => by
    rw [← rim_mean, State.mean, Receivers.part_mat, trace_mul_comm]; rfl
  rw [hL]
  exact (regular_test ρ _).congr fun n => (hL _).symm

theorem marginal_limit [Nonempty R] [Nonempty B] [Nonempty W] (ρ : State ((R × B) × W))
    {T : Op (B × W)} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hs : Tendsto (fun n => send (meanChoi (regular ρ (φ n))) (left (regular ρ (φ n))).mat) atTop
      (𝓝 (send T (left ρ).mat)))
    (hf : ∀ n, matPtrace1 (send (meanChoi (regular ρ n)) (left (regular ρ n)).mat) =
      (right (regular ρ n)).matᵀ) :
    matPtrace1 (send T (left ρ).mat) = (right ρ).matᵀ := by
  have hr : Tendsto (fun n => (right (regular ρ (φ n))).mat) atTop (𝓝 (right ρ).mat) :=
    ((regular_matrix (right ρ)).comp hφ).congr fun n => (regular_right ρ (φ n)).symm
  have h3 := ((ptr R W).continuous_of_finiteDimensional.tendsto _).comp hs
  have h4 : Tendsto (fun n => (right (regular ρ (φ n))).matᵀ) atTop (𝓝 (right ρ).matᵀ) :=
    ((continuous_id.matrix_transpose).tendsto _).comp hr
  exact tendsto_nhds_unique h3 (h4.congr fun n => (hf (φ n)).symm)

theorem tests_limit [Nonempty R] [Nonempty B] [Nonempty W] (ρ : State ((R × B) × W))
    {T : Op (B × W)} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hs : Tendsto (fun n => send (meanChoi (regular ρ (φ n))) (left (regular ρ (φ n))).mat) atTop
      (𝓝 (send T (left ρ).mat))) (e : A × C ≃ W) (M : Op (R × A))
    (hf : ∀ n, |((rimState (Receivers.part (regular ρ n) e)).mean M).re -
        testL e (ptRight M) (send (meanChoi (regular ρ n)) (left (regular ρ n)).mat)| ≤
      √(2 * conditional (Receivers.part (regular ρ n) e))) :
    |((rimState (Receivers.part ρ e)).mean M).re - testL e (ptRight M) (send T (left ρ).mat)| ≤
      √(2 * conditional (Receivers.part ρ e)) := by
  haveI : Nonempty A := ⟨(e.symm (Classical.arbitrary W)).1⟩
  have k1 : Tendsto (fun n => conditional (Receivers.part (regular ρ (φ n)) e)) atTop
      (𝓝 (conditional (Receivers.part ρ e))) := (conditional_regular ρ e).comp hφ
  have k2 : Tendsto (fun n => √(2 * conditional (Receivers.part (regular ρ (φ n)) e))) atTop
      (𝓝 √(2 * conditional (Receivers.part ρ e))) :=
    (Real.continuous_sqrt.tendsto _).comp (k1.const_mul 2)
  have k3 : Tendsto (fun n => ((rimState (Receivers.part (regular ρ (φ n)) e)).mean M).re) atTop
      (𝓝 ((rimState (Receivers.part ρ e)).mean M).re) := (rim_limit ρ e M).comp hφ
  have k4 : Tendsto (fun n => testL e (ptRight M)
      (send (meanChoi (regular ρ (φ n))) (left (regular ρ (φ n))).mat)) atTop
      (𝓝 (testL e (ptRight M) (send T (left ρ).mat))) :=
    (((testL e (ptRight M)).continuous_of_finiteDimensional).tendsto _).comp hs
  exact le_of_tendsto_of_tendsto (k3.sub k4).abs k2 (Eventually.of_forall fun n => hf (φ n))

end Average
end BoundedTests

/-! ### Lemma 9 -/

section Main
open BoundedTests
variable {R B W : Type} [Fintype R] [Fintype B] [Fintype W] [DecidableEq R] [DecidableEq B]
  [DecidableEq W]

/-- **Lemma 9 (a channel for the bounded tests).** For every state `ρ` on `R × B × W` there is a
channel from the memory `B` to the output `W`, given by the matrix `T`. It sends the marginal of `ρ`
on `B` to the transpose of the marginal on `W`, and every admissible test `M` on `R` and a tensor
factor `A` of the output satisfies Eq. (159),
`|Tr M ρ_RA - Tr M^Γ (id ⊗ T)(ρ_RB)_RA| ≤ √(2 I(R : A | B))`. In the notation of the paper
`R, W, B` are `A, B, C`. -/
theorem bounded_tests_channel (ρ : State ((R × B) × W)) : ∃ T : Op (B × W), Transfers ρ T := by
  haveI : Nonempty R := (nonempty_state ρ).map fun i => i.1.1
  haveI : Nonempty B := (nonempty_state ρ).map fun i => i.1.2
  haveI : Nonempty W := (nonempty_state ρ).map Prod.snd
  have hf : ∀ n, Transfers (JointAreaLaws.regular ρ n) (meanChoi (JointAreaLaws.regular ρ n)) := fun n =>
    transfers_faithful (regular_faithful ρ n)
  obtain ⟨T, φ, hφ, hT, h1, h2⟩ := choi_compact (T := fun n => meanChoi (JointAreaLaws.regular ρ n))
    (fun n => (hf n).psd) fun n => (hf n).trace_one
  have hφ' := hφ.tendsto_atTop
  have hl : Tendsto (fun n => (left (regular ρ (φ n))).mat) atTop (𝓝 (left ρ).mat) :=
    ((regular_matrix (left ρ)).comp hφ').congr fun n => (regular_left ρ (φ n)).symm
  have hs : Tendsto (fun n => send (meanChoi (regular ρ (φ n))) (left (regular ρ (φ n))).mat) atTop
      (𝓝 (send T (left ρ).mat)) := send_limit hT hl
  exact ⟨T, h1, h2, marginal_limit ρ hφ' hs fun n => (hf n).marginal,
    fun A C _ _ _ _ e M hM => tests_limit ρ hφ' hs e M fun n => (hf n).tests A C e M hM⟩

/-- The inequality of Lemma 9 for tests on the whole output. -/
theorem Transfers.whole {ρ : State ((R × B) × W)} {T : Op (B × W)} (h : Transfers ρ T)
    {M : Op (R × W)} (hM : Admissible M) :
    |((rimState ρ).mean M).re - (trace (ptRight M * send T (left ρ).mat)).re| ≤
      √(2 * conditional ρ) := by
  have e1 : (rimState (Receivers.part ρ (Receivers.putUnit W))).mat = (rimState ρ).mat := by
    rw [Receivers.rim_part]
    ext i j
    rw [Receivers.read_apply, Fintype.sum_unique]
    rfl
  have e2 : Receivers.read R (Receivers.putUnit W) (send T (left ρ).mat) = send T (left ρ).mat := by
    ext i j
    rw [Receivers.read_apply, Fintype.sum_unique]
    rfl
  have k := h.tests W Unit (Receivers.putUnit W) M hM
  rwa [Receivers.cost_unit, e2, State.mean, e1] at k

end Main

end GibbsDepth
