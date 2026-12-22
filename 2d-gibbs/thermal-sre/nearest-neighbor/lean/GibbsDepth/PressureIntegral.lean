import GibbsDepth.Evolution
import GibbsDepth.Support
import JointAreaLaws.Regularize
import JointAreaLaws.Mixed
import ThermalSeparability.Quantum.Legs
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The pressure integral for compatible marginals (Lemma 7)

For `K = K_AB + K_BC` and two states `X` on `AB` and `Y` on `BC` with the same reduction `s₀` to `B`,
`pressure_integral` is Eq. (126) with the constant of the paper,

  `F_K(X, Y) - P(K) ≤ (π/4) ∫ log ν(e^{-itK}) / sinh²(πt/2) dt`.

* `onAB C L` and `onBC A R` are the operators `L ⊗ 1` and `1 ⊗ R` on `ABC`.
* `freeValue` is `F_K` of Eq. (124), `pressure` is `P(K) = log Tr e^{-K}` and `nu` is the ordered norm of
  Eq. (125). `orderedNorm` is the same norm for any two matrix algebras.
* `integrable_log_nu`: the integrand is integrable, also at time zero.
* `pressure_le_of_log_nu_le`, `pressure_le_of_quadratic`, `pressure_le_of_two_regimes`: the same bound for
  majorants of `log ν(e^{-itK})`. The last one is for bounds as in Eq. (388).

The proof is the one of the paper with the strip function `Tr X^z s₀^{-z} Y^z σ_K^{1-z}`, reflected to
`z ↦ 1 - z`. The Poisson integral of `g(t) = log ν(e^{-itK})` over the edge `Re z = 0` is completed to a
holomorphic function `completed g`, and the Phragmén-Lindelöf principle is applied to the strip
`ε < Re z < 1`. There the Lipschitz continuity of `g` controls the boundary values. Since the harmonic
measure at `x` has density at most `x π / (4 sinh²(πt/2))`, no limit of the kernels is needed.
-/

noncomputable section

namespace GibbsDepth

/-! ## The strip -/

namespace PressureIntegral
section Strip
open Real MeasureTheory Filter Set
open scoped Topology

/-! ### Elementary bounds -/

theorem sq_le_sinh_sq (v : ℝ) : v ^ 2 ≤ sinh v ^ 2 := by
  rcases le_total 0 v with h | h
  · exact pow_le_pow_left₀ h (self_le_sinh_iff.mpr h) 2
  · have := self_le_sinh_iff.mpr (neg_nonneg.mpr h)
    rw [sinh_neg] at this
    nlinarith

theorem cosh_eq_one_add (v : ℝ) : cosh v = 1 + 2 * sinh (v / 2) ^ 2 := by
  have h1 := cosh_two_mul (v / 2)
  have h2 := cosh_sq (v / 2)
  rw [show 2 * (v / 2) = v by ring] at h1
  linarith

theorem cos_eq_one_sub (v : ℝ) : cos v = 1 - 2 * sin (v / 2) ^ 2 := by
  have h1 := cos_two_mul (v / 2)
  have h2 := sin_sq_add_cos_sq (v / 2)
  rw [show 2 * (v / 2) = v by ring] at h1
  linarith

theorem one_add_sq_le_cosh (v : ℝ) : 1 + v ^ 2 / 2 ≤ cosh v := by
  have h3 := sq_le_sinh_sq (v / 2)
  rw [cosh_eq_one_add]
  nlinarith

theorem one_add_sq_le_cosh_sq (v : ℝ) : 1 + v ^ 2 ≤ cosh v ^ 2 := by
  have h := one_add_sq_le_cosh v
  have h2 : (1 + v ^ 2 / 2) ^ 2 ≤ cosh v ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  nlinarith [sq_nonneg (v ^ 2)]

theorem integrable_scaled {c : ℝ} (hc : c ≠ 0) : Integrable fun t : ℝ => (1 + (c * t) ^ 2)⁻¹ :=
  integrable_inv_one_add_sq.comp_mul_left' hc

theorem inv_cosh_le (v : ℝ) : (cosh v)⁻¹ ≤ 2 * (1 + v ^ 2)⁻¹ := by
  have h := one_add_sq_le_cosh v
  have h2 : (1 + v ^ 2) / 2 ≤ cosh v := by nlinarith
  calc (cosh v)⁻¹ ≤ ((1 + v ^ 2) / 2)⁻¹ := inv_anti₀ (by positivity) h2
    _ = 2 * (1 + v ^ 2)⁻¹ := by rw [inv_div]; ring

theorem integrable_inv_cosh {c : ℝ} (hc : c ≠ 0) : Integrable fun t : ℝ => (cosh (c * t))⁻¹ := by
  refine ((integrable_scaled hc).const_mul 2).mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact (Continuous.inv₀ (by fun_prop) fun t => (cosh_pos _).ne').aestronglyMeasurable
  · rw [norm_of_nonneg (inv_nonneg.mpr (cosh_pos _).le)]
    exact inv_cosh_le _

/-- `t² / sinh²(π t / 2)` is integrable, with the bound used for Eq. (126). -/
theorem sq_div_sinh_sq_le (t : ℝ) :
    t ^ 2 / sinh (π * t / 2) ^ 2 ≤ 4 / π ^ 2 * (cosh (π / 4 * t) ^ 2)⁻¹ := by
  have hp := pi_pos
  have h1 : sinh (π * t / 2) = 2 * sinh (π / 4 * t) * cosh (π / 4 * t) := by
    rw [← sinh_two_mul]; congr 1; ring
  have h2 := sq_le_sinh_sq (π / 4 * t)
  have hc := cosh_pos (π / 4 * t)
  rcases eq_or_ne t 0 with rfl | ht
  · simp; positivity
  have hs : 0 < sinh (π / 4 * t) ^ 2 := lt_of_lt_of_le (by positivity) h2
  rw [h1, div_le_iff₀ (by positivity)]
  have e : 4 / π ^ 2 * (cosh (π / 4 * t) ^ 2)⁻¹ * (2 * sinh (π / 4 * t) * cosh (π / 4 * t)) ^ 2 =
      16 / π ^ 2 * sinh (π / 4 * t) ^ 2 := by
    field_simp; ring
  rw [e]
  calc t ^ 2 = 16 / π ^ 2 * (π / 4 * t) ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr

theorem integrable_div_sinh_sq {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ t, |g t| ≤ C * t ^ 2) :
    Integrable fun t => g t / sinh (π * t / 2) ^ 2 := by
  have hC0 : 0 ≤ C := by have := (abs_nonneg _).trans (hC 1); simpa using this
  refine ((integrable_scaled (c := π / 4) (by positivity)).const_mul (C * (4 / π ^ 2))).mono' ?_
    (Eventually.of_forall fun t => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    exact hg.measurable.div (by fun_prop)
  · rw [norm_div, norm_eq_abs, norm_of_nonneg (sq_nonneg _)]
    calc |g t| / sinh (π * t / 2) ^ 2 ≤ C * (t ^ 2 / sinh (π * t / 2) ^ 2) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hC t) (sq_nonneg _)
      _ ≤ C * (4 / π ^ 2 * (cosh (π / 4 * t) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (sq_div_sinh_sq_le t) hC0
      _ ≤ C * (4 / π ^ 2 * (1 + (π / 4 * t) ^ 2)⁻¹) := by
          gcongr; exact one_add_sq_le_cosh_sq _
      _ = _ := by ring

/-- The integral used for majorants of the form `D t² e^{π|t|/4}`. -/
theorem integral_majorant_le {D : ℝ} (hD : 0 ≤ D) :
    (Integrable fun t : ℝ => D * t ^ 2 * exp (π / 4 * |t|) / sinh (π * t / 2) ^ 2) ∧
      π / 4 * ∫ t : ℝ, D * t ^ 2 * exp (π / 4 * |t|) / sinh (π * t / 2) ^ 2 ≤ 6 * D := by
  have hp := pi_pos
  have hc : (π / 4 : ℝ) ≠ 0 := by positivity
  have hb : ∀ t : ℝ, D * t ^ 2 * exp (π / 4 * |t|) / sinh (π * t / 2) ^ 2 ≤
      16 * D / π ^ 2 * (1 + (π / 4 * t) ^ 2)⁻¹ := by
    intro t
    have hC := cosh_pos (π / 4 * t)
    have h1 : exp (π / 4 * |t|) ≤ 2 * cosh (π / 4 * t) := by
      rw [← cosh_abs, abs_mul, abs_of_pos (by positivity : 0 < π / 4), cosh_eq]
      linarith [exp_pos (-(π / 4 * |t|))]
    calc D * t ^ 2 * exp (π / 4 * |t|) / sinh (π * t / 2) ^ 2
        = D * exp (π / 4 * |t|) * (t ^ 2 / sinh (π * t / 2) ^ 2) := by ring
      _ ≤ D * (2 * cosh (π / 4 * t)) * (4 / π ^ 2 * (cosh (π / 4 * t) ^ 2)⁻¹) := by
          gcongr; exact sq_div_sinh_sq_le t
      _ = 8 * D / π ^ 2 * (cosh (π / 4 * t))⁻¹ := by field_simp; ring
      _ ≤ 8 * D / π ^ 2 * (2 * (1 + (π / 4 * t) ^ 2)⁻¹) := by
          gcongr; exact inv_cosh_le _
      _ = _ := by ring
  have hi : Integrable fun t : ℝ => 16 * D / π ^ 2 * (1 + (π / 4 * t) ^ 2)⁻¹ :=
    (integrable_scaled hc).const_mul _
  have hint : Integrable fun t : ℝ => D * t ^ 2 * exp (π / 4 * |t|) / sinh (π * t / 2) ^ 2 := by
    refine hi.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t => ?_)
    rw [norm_of_nonneg (by positivity)]
    exact hb t
  refine ⟨hint, ?_⟩
  have h2 := integral_mono hint hi hb
  have h3 : ∫ t : ℝ, (1 + (π / 4 * t) ^ 2)⁻¹ = 4 := by
    have := Measure.integral_comp_mul_left (fun t : ℝ => (1 + t ^ 2)⁻¹) (π / 4)
    rw [this, integral_univ_inv_one_add_sq, abs_of_pos (by positivity), smul_eq_mul]
    field_simp
  rw [integral_const_mul, h3] at h2
  calc π / 4 * ∫ t : ℝ, D * t ^ 2 * exp (π / 4 * |t|) / sinh (π * t / 2) ^ 2
      ≤ π / 4 * (16 * D / π ^ 2 * 4) := by gcongr
    _ = 16 / π * D := by field_simp
    _ ≤ 6 * D := by
        refine mul_le_mul_of_nonneg_right ?_ hD
        rw [div_le_iff₀ hp]; linarith [pi_gt_three]

/-- A linear bound beyond the time `T` is below a quadratic one with a factor `e^{π(|t| - T)/4}`. -/
theorem abs_le_of_lt {T t : ℝ} (hT : 0 < T) (ht : T < |t|) :
    |t| ≤ t ^ 2 / T * exp (-(π / 4 * T)) * exp (π / 4 * |t|) := by
  have h1 : 1 ≤ exp (-(π / 4 * T)) * exp (π / 4 * |t|) := by
    rw [← exp_add, one_le_exp_iff]
    have := pi_pos
    nlinarith [mul_pos pi_pos (sub_pos.mpr ht)]
  have h2 : |t| ≤ t ^ 2 / T := by
    rw [le_div_iff₀ hT, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left ht.le (abs_nonneg t)
  rw [mul_assoc]
  exact h2.trans (le_mul_of_one_le_right (by positivity) h1)

/-! ### The Poisson kernel of the strip `0 < Re z < 1` -/

/-- The density at height `u` of the harmonic measure of the edge `Re z = 0`, seen from the point `x`
(Section 5.4 for width one). -/
def poisson (x u : ℝ) : ℝ := sin (π * x) / (2 * (cosh (π * u) - cos (π * x)))

variable {x u : ℝ}

theorem poisson_nonneg (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ poisson x u := by
  refine div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_) ?_
  · nlinarith [pi_pos]
  · linarith [one_le_cosh (π * u), cos_le_one (π * x)]

theorem continuous_poisson (h0 : 0 < x) (h1 : x < 1) : Continuous (poisson x) := by
  have hc : cos (π * x) < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [pi_pos]) (by positivity)
  unfold poisson
  refine Continuous.div (by fun_prop) (by fun_prop) fun u => ?_
  have := one_le_cosh (π * u)
  linarith

/-- The bound that replaces the limit `x → 0` in the proof of Lemma 7. -/
theorem poisson_le (h0 : 0 ≤ x) (hu : u ≠ 0) :
    poisson x u ≤ x * (π / 4 / sinh (π * u / 2) ^ 2) := by
  have hp := pi_pos
  have h2 := sq_le_sinh_sq (π * u / 2)
  have hs : 0 < sinh (π * u / 2) ^ 2 := lt_of_lt_of_le (by positivity) h2
  have h3 : 4 * sinh (π * u / 2) ^ 2 ≤ 2 * (cosh (π * u) - cos (π * x)) := by
    rw [cosh_eq_one_add]; linarith [cos_le_one (π * x)]
  have h4 : sin (π * x) ≤ π * x := sin_le (by positivity)
  calc poisson x u ≤ (π * x) / (2 * (cosh (π * u) - cos (π * x))) :=
        div_le_div_of_nonneg_right h4 (by linarith)
    _ ≤ (π * x) / (4 * sinh (π * u / 2) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h3
    _ = _ := by field_simp

theorem integrable_poisson (h0 : 0 < x) (h1 : x < 1) : Integrable (poisson x) := by
  have hp := pi_pos
  have hc : cos (π * x) < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [pi_pos]) (by positivity)
  set c := min (1 - cos (π * x)) 1 with hcdef
  have hc0 : 0 < c := lt_min (by linarith) one_pos
  refine (integrable_inv_one_add_sq.const_mul ((2 * c)⁻¹)).mono'
    (continuous_poisson h0 h1).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [norm_of_nonneg (poisson_nonneg h0.le h1.le), poisson, ← mul_inv, div_eq_mul_inv]
  have h2 : c * (1 + u ^ 2) ≤ cosh (π * u) - cos (π * x) := by
    have h3 := one_add_sq_le_cosh (π * u)
    have h4 : c ≤ 1 - cos (π * x) := min_le_left _ _
    have h5 : c ≤ 1 := min_le_right _ _
    have h6 : u ^ 2 ≤ (π * u) ^ 2 / 2 := by
      nlinarith [sq_nonneg u, pi_gt_three, mul_nonneg (sq_nonneg u) (sq_nonneg (π - 3)),
        mul_nonneg (sq_nonneg u) (sub_nonneg.mpr pi_gt_three.le)]
    nlinarith [sq_nonneg u]
  calc sin (π * x) * (2 * (cosh (π * u) - cos (π * x)))⁻¹
      ≤ 1 * (2 * (cosh (π * u) - cos (π * x)))⁻¹ := by
        refine mul_le_mul_of_nonneg_right (sin_le_one _) (inv_nonneg.mpr ?_)
        linarith [one_le_cosh (π * u)]
    _ ≤ (2 * c * (1 + u ^ 2))⁻¹ := by
        rw [one_mul]
        exact inv_anti₀ (by positivity) (by nlinarith)

theorem hasDerivAt_tanh (v : ℝ) : HasDerivAt tanh (1 / cosh v ^ 2) v := by
  have h := (hasDerivAt_sinh v).div (hasDerivAt_cosh v) (cosh_pos v).ne'
  have e : (sinh / cosh : ℝ → ℝ) = tanh := by funext w; exact (tanh_eq_sinh_div_cosh w).symm
  rw [e] at h
  refine h.congr_deriv ?_
  congr 1
  nlinarith [cosh_sq v]

theorem tendsto_tanh : Tendsto tanh atTop (𝓝 1) := by
  have h : ∀ v : ℝ, tanh v = (1 - exp (-(2 * v))) / (1 + exp (-(2 * v))) := fun v => by
    have e : exp (-v) = exp v * exp (-(2 * v)) := by rw [← exp_add]; congr 1; ring
    rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, e]
    have := exp_pos v
    have := exp_pos (-(2 * v))
    field_simp
  have h2 : Tendsto (fun v : ℝ => exp (-(2 * v))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
  have h3 := (h2.const_sub 1).div (h2.const_add 1) (by norm_num)
  simp only [sub_zero, add_zero, div_one] at h3
  exact h3.congr fun v => (h v).symm

/-- The harmonic measure of the edge `Re z = 0` is `1 - x`. -/
theorem integral_poisson (h0 : 0 < x) (h1 : x < 1) : ∫ u, poisson x u = 1 - x := by
  have hp := pi_pos
  set θ := π / 2 - π * x / 2 with hθ
  have hθ1 : -(π / 2) < θ := by nlinarith
  have hθ2 : θ < π / 2 := by nlinarith
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨hθ1, hθ2⟩
  have hd : ∀ u, HasDerivAt (fun u => π⁻¹ * arctan (tan θ * tanh (π / 2 * u))) (poisson x u) u := by
    intro u
    have h := (((hasDerivAt_tanh (π / 2 * u)).comp u ((hasDerivAt_id' u).const_mul (π / 2))).const_mul
      (tan θ)).arctan.const_mul π⁻¹
    refine h.congr_deriv ?_
    have hC := cosh_pos (π / 2 * u)
    have e1 : sin (π * x) = 2 * sin θ * cos θ := by
      rw [← sin_two_mul, hθ, show 2 * (π / 2 - π * x / 2) = π - π * x by ring, sin_pi_sub]
    have e2 : cos (π * x) = sin θ ^ 2 - cos θ ^ 2 := by
      have : cos (2 * θ) = - cos (π * x) := by
        rw [hθ, show 2 * (π / 2 - π * x / 2) = π - π * x by ring, cos_pi_sub]
      rw [cos_two_mul'] at this
      linarith
    have e3 : cosh (π * u) = cosh (π / 2 * u) ^ 2 + sinh (π / 2 * u) ^ 2 := by
      rw [← cosh_two_mul]; congr 1; ring
    have e4 := cosh_sq (π / 2 * u)
    have e5 := sin_sq_add_cos_sq θ
    rw [Function.comp_apply, poisson, e1, e2, e3, tan_eq_sin_div_cos, tanh_eq_sinh_div_cosh]
    have hden : 0 < cos θ ^ 2 * cosh (π / 2 * u) ^ 2 + sin θ ^ 2 * sinh (π / 2 * u) ^ 2 := by positivity
    have hden2 : cosh (π / 2 * u) ^ 2 + sinh (π / 2 * u) ^ 2 - (sin θ ^ 2 - cos θ ^ 2) =
        2 * (cos θ ^ 2 * cosh (π / 2 * u) ^ 2 + sin θ ^ 2 * sinh (π / 2 * u) ^ 2) := by
      have : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith
      rw [this, e4]; ring
    rw [hden2]
    have h3 : (1 : ℝ) + (sin θ / cos θ * (sinh (π / 2 * u) / cosh (π / 2 * u))) ^ 2 =
        (cos θ ^ 2 * cosh (π / 2 * u) ^ 2 + sin θ ^ 2 * sinh (π / 2 * u) ^ 2) /
          (cos θ ^ 2 * cosh (π / 2 * u) ^ 2) := by
      field_simp
    rw [h3]
    field_simp
  have ht : tan θ = tan θ := rfl
  have harc : arctan (tan θ) = θ := arctan_tan hθ1 hθ2
  have htop : Tendsto (fun u => π⁻¹ * arctan (tan θ * tanh (π / 2 * u))) atTop (𝓝 (π⁻¹ * θ)) := by
    have h2 : Tendsto (fun u : ℝ => tanh (π / 2 * u)) atTop (𝓝 1) :=
      tendsto_tanh.comp (tendsto_id.const_mul_atTop (by positivity))
    have h3 := ((continuous_arctan.tendsto _).comp (h2.const_mul (tan θ))).const_mul π⁻¹
    rwa [mul_one, harc] at h3
  have hbot : Tendsto (fun u => π⁻¹ * arctan (tan θ * tanh (π / 2 * u))) atBot (𝓝 (-(π⁻¹ * θ))) := by
    have h2 := htop.neg.comp tendsto_neg_atBot_atTop
    refine h2.congr fun u => ?_
    simp [arctan_neg, tanh_neg]
  rw [integral_of_hasDerivAt_of_tendsto hd (integrable_poisson h0 h1) hbot htop, hθ]
  field_simp
  ring


theorem poisson_mul_abs_le (h0 : 0 < x) (h1 : x < 1) (u : ℝ) :
    poisson x u * |u| ≤ (cosh (π / 4 * u))⁻¹ := by
  have hp := pi_pos
  have hp3 := pi_gt_three
  have hC := cosh_pos (π / 4 * u)
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu' : 0 < |u| := abs_pos.mpr hu
  have hs : 0 < sin (π * x / 2) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have e1 : sin (π * x) ≤ 2 * sin (π * x / 2) := by
    rw [show π * x = 2 * (π * x / 2) by ring, sin_two_mul, show 2 * (π * x / 2) / 2 = π * x / 2 by ring]
    nlinarith [cos_le_one (π * x / 2)]
  have e2 : cosh (π * u) - cos (π * x) = 2 * |sinh (π * u / 2)| ^ 2 + 2 * sin (π * x / 2) ^ 2 := by
    rw [cosh_eq_one_add, cos_eq_one_sub, sq_abs]; ring
  have e3 : π * |u| / 2 * cosh (π / 4 * u) ≤ |sinh (π * u / 2)| := by
    have h1 : sinh (π * u / 2) = 2 * sinh (π / 4 * u) * cosh (π / 4 * u) := by
      rw [← sinh_two_mul]; congr 1; ring
    have h2 : |π / 4 * u| ≤ |sinh (π / 4 * u)| := sq_le_sq.mp (sq_le_sinh_sq _)
    rw [h1, abs_mul, abs_mul, abs_of_pos hC, abs_two]
    refine mul_le_mul_of_nonneg_right ?_ hC.le
    rw [abs_mul, abs_of_pos (by positivity : 0 < π / 4)] at h2
    linarith
  have hS : 0 < |sinh (π * u / 2)| := lt_of_lt_of_le (by positivity) e3
  have e4 : 8 * |sinh (π * u / 2)| * sin (π * x / 2) ≤ 2 * (cosh (π * u) - cos (π * x)) := by
    rw [e2]; nlinarith [sq_nonneg (|sinh (π * u / 2)| - sin (π * x / 2))]
  have e5 : poisson x u ≤ 1 / (4 * |sinh (π * u / 2)|) := by
    calc poisson x u ≤ 2 * sin (π * x / 2) / (2 * (cosh (π * u) - cos (π * x))) :=
          div_le_div_of_nonneg_right e1 (le_trans (by positivity) e4)
      _ ≤ 2 * sin (π * x / 2) / (8 * |sinh (π * u / 2)| * sin (π * x / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) e4
      _ = _ := by field_simp; norm_num
  calc poisson x u * |u| ≤ 1 / (4 * |sinh (π * u / 2)|) * |u| :=
        mul_le_mul_of_nonneg_right e5 hu'.le
    _ ≤ 1 / (4 * (π * |u| / 2 * cosh (π / 4 * u))) * |u| := by gcongr
    _ = (2 * π)⁻¹ * (cosh (π / 4 * u))⁻¹ := by field_simp; norm_num
    _ ≤ _ := mul_le_of_le_one_left (inv_nonneg.mpr hC.le) (inv_le_one_of_one_le₀ (by linarith))

theorem integrable_poisson_mul_abs (h0 : 0 < x) (h1 : x < 1) :
    Integrable fun u => poisson x u * |u| :=
  (integrable_inv_cosh (c := π / 4) (by positivity)).mono'
    ((continuous_poisson h0 h1).mul continuous_abs).aestronglyMeasurable
    (Eventually.of_forall fun u => by
      rw [norm_of_nonneg (mul_nonneg (poisson_nonneg h0.le h1.le) (abs_nonneg u))]
      exact poisson_mul_abs_le h0 h1 u)

/-- Close to the edge the harmonic measure concentrates at the nearest boundary point. -/
theorem tendsto_first_moment :
    Tendsto (fun x => ∫ u, poisson x u * |u|) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with x hx hx' using ⟨hx, hx'⟩
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := 𝓝[>] (0 : ℝ))
    (F := fun x u => poisson x u * |u|) (f := fun _ => 0) (fun u => (cosh (π / 4 * u))⁻¹)
    (hev.mono fun x hx => ((continuous_poisson hx.1 hx.2).mul continuous_abs).aestronglyMeasurable)
    (hev.mono fun x hx => Eventually.of_forall fun u => by
      rw [norm_of_nonneg (mul_nonneg (poisson_nonneg hx.1.le hx.2.le) (abs_nonneg u))]
      exact poisson_mul_abs_le hx.1 hx.2 u)
    (integrable_inv_cosh (by positivity)) (Eventually.of_forall fun u => ?_)
  · simpa using h
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  refine squeeze_zero' (hev.mono fun x hx =>
    mul_nonneg (poisson_nonneg hx.1.le hx.2.le) (abs_nonneg u))
    (hev.mono fun x hx => mul_le_mul_of_nonneg_right (poisson_le hx.1.le hu) (abs_nonneg u)) ?_
  have hc : Tendsto (fun x : ℝ => x * (π / 4 / sinh (π * u / 2) ^ 2) * |u|) (𝓝 0) (𝓝 (0 * _ * _)) :=
    (tendsto_id.mul_const _).mul_const _
  simp only [zero_mul] at hc
  exact hc.mono_left nhdsWithin_le_nhds

/-! ### The holomorphic Poisson integral -/

/-- `cos (π z / 2)` times this kernel is the Poisson kernel completed to a holomorphic function, up to
an imaginary constant. -/
def pole (z : ℂ) (s : ℝ) : ℂ :=
  (2 * (cosh (π / 2 * s) : ℂ) * Complex.sin (π / 2 * (z - s * Complex.I)))⁻¹

theorem arg_re (z : ℂ) (s : ℝ) : ((π : ℂ) / 2 * (z - s * Complex.I)).re = π / 2 * z.re := by
  have : (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]; simp

theorem arg_im (z : ℂ) (s : ℝ) : ((π : ℂ) / 2 * (z - s * Complex.I)).im = π / 2 * (z.im - s) := by
  have : (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.im_ofReal_mul]; simp

theorem sin_re (w : ℂ) : (Complex.sin w).re = sin w.re * cosh w.im := by
  rw [Complex.sin_eq]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]

theorem sin_im (w : ℂ) : (Complex.sin w).im = cos w.re * sinh w.im := by
  rw [Complex.sin_eq]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]

theorem cos_re (w : ℂ) : (Complex.cos w).re = cos w.re * cosh w.im := by
  rw [Complex.cos_eq]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]

theorem cos_im (w : ℂ) : (Complex.cos w).im = -(sin w.re * sinh w.im) := by
  rw [Complex.cos_eq]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]

theorem norm_sin_sq (w : ℂ) : ‖Complex.sin w‖ ^ 2 = sin w.re ^ 2 + sinh w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sin_re, sin_im]
  have h1 := cosh_sq w.im
  have h2 := sin_sq_add_cos_sq w.re
  have h3 : cos w.re ^ 2 = 1 - sin w.re ^ 2 := by linarith
  calc _ = sin w.re ^ 2 * cosh w.im ^ 2 + cos w.re ^ 2 * sinh w.im ^ 2 := by ring
    _ = _ := by rw [h1, h3]; ring

theorem norm_cos_sq (w : ℂ) : ‖Complex.cos w‖ ^ 2 = cos w.re ^ 2 + sinh w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, cos_re, cos_im]
  have h1 := cosh_sq w.im
  have h2 := sin_sq_add_cos_sq w.re
  have h3 : cos w.re ^ 2 = 1 - sin w.re ^ 2 := by linarith
  calc _ = cos w.re ^ 2 * cosh w.im ^ 2 + sin w.re ^ 2 * sinh w.im ^ 2 := by ring
    _ = _ := by rw [h1, h3]; ring

theorem norm_cos_le (w : ℂ) : ‖Complex.cos w‖ ≤ 1 + ‖Complex.sin w‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 := norm_cos_sq w
  have h2 := norm_sin_sq w
  nlinarith [cos_sq_le_one w.re, sq_nonneg (sin w.re), norm_nonneg (Complex.sin w)]

/-- The real part of the completed kernel is the Poisson kernel. -/
theorem re_cos_mul_pole {z : ℂ} (h0 : 0 < z.re) (h2 : z.re < 2) (s : ℝ) :
    (Complex.cos (π / 2 * z) * pole z s).re = poisson z.re (z.im - s) := by
  have hp := pi_pos
  set w := (π : ℂ) / 2 * (z - s * Complex.I) with hw
  have hs : 0 < sin w.re := by
    rw [hw, arg_re]; exact sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hns : 0 < ‖Complex.sin w‖ ^ 2 := by rw [norm_sin_sq]; positivity
  have hsw : Complex.sin w ≠ 0 := fun h => by simp [h] at hns
  have hC : (cosh (π / 2 * s) : ℂ) ≠ 0 := by exact_mod_cast (cosh_pos _).ne'
  have e1 : Complex.cos (π / 2 * z) =
      Complex.cos w * cosh (π / 2 * s) - Complex.sin w * sinh (π / 2 * s) * Complex.I := by
    have : (π : ℂ) / 2 * z = w + (π / 2 * s : ℝ) * Complex.I := by rw [hw]; push_cast; ring
    rw [this, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I]
    push_cast; ring
  have e2 : Complex.cos (π / 2 * z) * pole z s = (1 / 2 : ℝ) * (Complex.cos w / Complex.sin w) -
      ((sinh (π / 2 * s) / (2 * cosh (π / 2 * s)) : ℝ) : ℂ) * Complex.I := by
    rw [e1, pole, ← hw]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
    generalize (cosh (π / 2 * s) : ℂ) = C at hC ⊢
    generalize (sinh (π / 2 * s) : ℂ) = S
    field_simp
  rw [e2, Complex.sub_re, Complex.re_ofReal_mul, Complex.div_re, sin_re, sin_im, cos_re, cos_im,
    Complex.normSq_eq_norm_sq, norm_sin_sq]
  have e3 : poisson z.re (z.im - s) = sin w.re * cos w.re / (2 * (sin w.re ^ 2 + sinh w.im ^ 2)) := by
    rw [poisson, cosh_eq_one_add, cos_eq_one_sub, hw, arg_re, arg_im,
      show π * z.re = 2 * (π / 2 * z.re) by ring, sin_two_mul,
      show 2 * (π / 2 * z.re) / 2 = π / 2 * z.re by ring,
      show π * (z.im - s) / 2 = π / 2 * (z.im - s) by ring]
    rw [show 2 * (1 + 2 * sinh (π / 2 * (z.im - s)) ^ 2 - (1 - 2 * sin (π / 2 * z.re) ^ 2)) =
      2 * (2 * (sin (π / 2 * z.re) ^ 2 + sinh (π / 2 * (z.im - s)) ^ 2)) by ring]
    rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]
  rw [e3]
  have h5 := cosh_sq w.im
  have hden : sin w.re ^ 2 + sinh w.im ^ 2 ≠ 0 := by positivity
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  field_simp
  rw [h5]
  ring


/-- A bounded continuous function has a holomorphic Poisson integral. -/
def completed (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.cos (π / 2 * z) * ∫ s : ℝ, (g s : ℂ) * pole z s

variable {g : ℝ → ℝ} {M : ℝ}

theorem norm_two_cosh (s : ℝ) : ‖(2 * (cosh (π / 2 * s) : ℂ))‖ = 2 * cosh (π / 2 * s) := by
  rw [norm_mul, Complex.norm_real, norm_of_nonneg (cosh_pos _).le]; simp

theorem norm_pole_le {z : ℂ} {c : ℝ} (hc : 0 < c) (h : c ≤ sin (π / 2 * z.re)) (s : ℝ) :
    ‖pole z s‖ ≤ (2 * c)⁻¹ * (cosh (π / 2 * s))⁻¹ := by
  have hC := cosh_pos (π / 2 * s)
  have h1 : c ≤ ‖Complex.sin (π / 2 * (z - s * Complex.I))‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sin_sq, arg_re]
    nlinarith [sq_nonneg (sinh ((π : ℂ) / 2 * (z - s * Complex.I)).im)]
  rw [pole, norm_inv, norm_mul, norm_two_cosh, ← mul_inv]
  exact inv_anti₀ (by positivity) (by nlinarith)

theorem continuous_pole {z : ℂ} (h0 : 0 < z.re) (h2 : z.re < 2) : Continuous (pole z) := by
  have hp := pi_pos
  unfold pole
  refine Continuous.inv₀ (by fun_prop) fun s => mul_ne_zero ?_ fun h => ?_
  · exact mul_ne_zero two_ne_zero (by exact_mod_cast (cosh_pos _).ne')
  · have h1 := norm_sin_sq (π / 2 * (z - s * Complex.I))
    rw [h, norm_zero, arg_re] at h1
    have : 0 < sin (π / 2 * z.re) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    have := sq_nonneg (sinh ((π : ℂ) / 2 * (z - s * Complex.I)).im)
    nlinarith

theorem sin_pos_of_re {z : ℂ} (h0 : 0 < z.re) (h2 : z.re < 2) : 0 < sin (π / 2 * z.re) :=
  sin_pos_of_pos_of_lt_pi (by have := pi_pos; positivity) (by nlinarith [pi_pos])

theorem integrable_mul_pole (hg : Continuous g) (hM : ∀ s, |g s| ≤ M) {z : ℂ} (h0 : 0 < z.re)
    (h2 : z.re < 2) : Integrable fun s : ℝ => (g s : ℂ) * pole z s := by
  have hs := sin_pos_of_re h0 h2
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ((integrable_inv_cosh (c := π / 2) (by positivity)).const_mul
    (M * (2 * sin (π / 2 * z.re))⁻¹)).mono'
    ((Complex.continuous_ofReal.comp hg).mul (continuous_pole h0 h2)).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  rw [norm_mul, Complex.norm_real, mul_assoc]
  exact mul_le_mul (hM s) (norm_pole_le hs le_rfl s) (norm_nonneg _) hM0

theorem hasDerivAt_pole {z : ℂ} (h0 : 0 < z.re) (h2 : z.re < 2) (s : ℝ) :
    HasDerivAt (fun z => pole z s)
      (-(2 * (cosh (π / 2 * s) : ℂ) * (Complex.cos (π / 2 * (z - s * Complex.I)) * (π / 2))) /
        (2 * (cosh (π / 2 * s) : ℂ) * Complex.sin (π / 2 * (z - s * Complex.I))) ^ 2) z := by
  have hne : 2 * (cosh (π / 2 * s) : ℂ) * Complex.sin (π / 2 * (z - s * Complex.I)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast (cosh_pos _).ne')) fun h => ?_
    have h1 := norm_sin_sq (π / 2 * (z - s * Complex.I))
    rw [h, norm_zero, arg_re] at h1
    have := sin_pos_of_re h0 h2
    have := sq_nonneg (sinh ((π : ℂ) / 2 * (z - s * Complex.I)).im)
    nlinarith
  have h := ((((hasDerivAt_id' z).sub_const (s * Complex.I)).const_mul ((π : ℂ) / 2)).csin.const_mul
    (2 * (cosh (π / 2 * s) : ℂ))).inv hne
  refine h.congr_deriv ?_
  simp

theorem norm_deriv_pole_le {z : ℂ} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (h : c ≤ sin (π / 2 * z.re))
    (s : ℝ) :
    ‖(-(2 * (cosh (π / 2 * s) : ℂ) * (Complex.cos (π / 2 * (z - s * Complex.I)) * (π / 2))) /
        (2 * (cosh (π / 2 * s) : ℂ) * Complex.sin (π / 2 * (z - s * Complex.I))) ^ 2)‖ ≤
      π / (2 * c ^ 2) * (cosh (π / 2 * s))⁻¹ := by
  have hp := pi_pos
  have hC := cosh_pos (π / 2 * s)
  set w := (π : ℂ) / 2 * (z - s * Complex.I) with hw
  have h1 : c ≤ ‖Complex.sin w‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sin_sq, hw, arg_re]
    nlinarith [sq_nonneg (sinh ((π : ℂ) / 2 * (z - s * Complex.I)).im)]
  have hS : 0 < ‖Complex.sin w‖ := hc.trans_le h1
  have h2 := norm_cos_le w
  have h3 : ‖(π : ℂ) / 2‖ = π / 2 := by
    rw [norm_div, Complex.norm_real, norm_of_nonneg hp.le]; simp
  rw [norm_div, norm_neg, norm_mul, norm_two_cosh, norm_mul, h3, norm_pow, norm_mul, norm_two_cosh]
  have h4 : ‖Complex.cos w‖ / ‖Complex.sin w‖ ^ 2 ≤ 2 / c ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : c ^ 2 ≤ ‖Complex.sin w‖ ^ 2 := pow_le_pow_left₀ hc.le h1 2
    have h5 : c ^ 2 * ‖Complex.sin w‖ ≤ ‖Complex.sin w‖ ^ 2 := by
      rw [sq ‖Complex.sin w‖]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hS.le
    nlinarith
  calc 2 * cosh (π / 2 * s) * (‖Complex.cos w‖ * (π / 2)) / (2 * cosh (π / 2 * s) * ‖Complex.sin w‖) ^ 2
      = π / 4 * (cosh (π / 2 * s))⁻¹ * (‖Complex.cos w‖ / ‖Complex.sin w‖ ^ 2) := by field_simp; ring
    _ ≤ π / 4 * (cosh (π / 2 * s))⁻¹ * (2 / c ^ 2) := by gcongr
    _ = _ := by field_simp; ring

theorem differentiableAt_completed (hg : Continuous g) (hM : ∀ s, |g s| ≤ M) {z : ℂ} (h0 : 0 < z.re)
    (h2 : z.re < 2) : DifferentiableAt ℂ (completed g) z := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  -- a uniform lower bound for the sine near `z`
  have hs := sin_pos_of_re h0 h2
  set c := min (sin (π / 2 * z.re) / 2) 1 with hcdef
  have hc : 0 < c := lt_min (by linarith) one_pos
  have hopen : {w : ℂ | 0 < w.re ∧ w.re < 2 ∧ c < sin (π / 2 * w.re)} ∈ 𝓝 z := by
    refine IsOpen.mem_nhds ?_ ⟨h0, h2, (min_le_left _ _).trans_lt (by linarith)⟩
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt continuous_const (by fun_prop : Continuous fun w : ℂ => sin (π / 2 * w.re))))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ)
    (F := fun z s => (g s : ℂ) * pole z s) (x₀ := z)
    (F' := fun z s => (g s : ℂ) *
      (-(2 * (cosh (π / 2 * s) : ℂ) * (Complex.cos (π / 2 * (z - s * Complex.I)) * (π / 2))) /
        (2 * (cosh (π / 2 * s) : ℂ) * Complex.sin (π / 2 * (z - s * Complex.I))) ^ 2))
    (bound := fun s => M * (π / (2 * c ^ 2)) * (cosh (π / 2 * s))⁻¹) hopen
    (by
      filter_upwards [hopen] with w hw
      exact ((Complex.continuous_ofReal.comp hg).mul (continuous_pole hw.1 hw.2.1)).aestronglyMeasurable)
    (integrable_mul_pole hg hM h0 h2)
    (by
      refine Measurable.aestronglyMeasurable ?_
      refine (Complex.measurable_ofReal.comp hg.measurable).mul (Measurable.div ?_ ?_)
      · exact Continuous.measurable (by fun_prop)
      · exact Continuous.measurable (by fun_prop))
    (Eventually.of_forall fun s w hw => by
      rw [norm_mul, Complex.norm_real]
      exact (mul_le_mul (hM s) (norm_deriv_pole_le hc (min_le_right _ _) hw.2.2.le s)
        (norm_nonneg _) hM0).trans_eq (mul_assoc _ _ _).symm)
    ((integrable_inv_cosh (c := π / 2) (by have := pi_pos; positivity)).const_mul _)
    (Eventually.of_forall fun s w hw => (hasDerivAt_pole hw.1 hw.2.1 s).const_mul _)
  exact DifferentiableAt.mul (by fun_prop) h.2.differentiableAt

theorem re_completed (hg : Continuous g) (hM : ∀ s, |g s| ≤ M) {z : ℂ} (h0 : 0 < z.re)
    (h2 : z.re < 2) : (completed g z).re = ∫ s, poisson z.re (z.im - s) * g s := by
  have h := (integrable_mul_pole hg hM h0 h2).const_mul (Complex.cos (π / 2 * z))
  have h1 : completed g z = ∫ s : ℝ, Complex.cos (π / 2 * z) * ((g s : ℂ) * pole z s) :=
    (integral_const_mul _ _).symm
  have h3 := Complex.reCLM.integral_comp_comm h
  simp only [Complex.reCLM_apply] at h3
  rw [h1, ← h3]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  rw [← re_cos_mul_pole h0 h2 s, mul_left_comm, Complex.re_ofReal_mul, mul_comm]


theorem poisson_neg (x u : ℝ) : poisson x (-u) = poisson x u := by
  rw [poisson, poisson, mul_neg, cosh_neg]

theorem re_completed_nonneg (hg : Continuous g) (hg0 : ∀ s, 0 ≤ g s) (hM : ∀ s, g s ≤ M) {z : ℂ}
    (h0 : 0 < z.re) (h1 : z.re ≤ 1) : 0 ≤ (completed g z).re := by
  rw [re_completed hg (fun s => (abs_of_nonneg (hg0 s)).trans_le (hM s)) h0 (by linarith)]
  exact integral_nonneg fun s => mul_nonneg (poisson_nonneg h0.le h1) (hg0 s)

/-- Close to the edge the Poisson integral of a Lipschitz function is close to the function. -/
theorem le_re_completed (hg : Continuous g) (hg0 : ∀ s, 0 ≤ g s) (hM : ∀ s, g s ≤ M) {L : ℝ}
    (hL : ∀ s t, |g s - g t| ≤ L * |s - t|) {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    g z.im ≤ (completed g z).re + (z.re * M + L * ∫ u, poisson z.re u * |u|) := by
  have hi := integrable_poisson h0 h1
  have hi1 := integrable_poisson_mul_abs h0 h1
  rw [re_completed hg (fun s => (abs_of_nonneg (hg0 s)).trans_le (hM s)) h0 (by linarith)]
  have e1 : ∫ s, poisson z.re (z.im - s) * g s = ∫ u, poisson z.re u * g (z.im - u) := by
    rw [← integral_sub_left_eq_self (fun u => poisson z.re u * g (z.im - u)) volume z.im]
    simp only [sub_sub_cancel]
  have h2 : ∫ u, (poisson z.re u * g z.im - L * (poisson z.re u * |u|)) ≤
      ∫ u, poisson z.re u * g (z.im - u) := by
    refine integral_mono ((hi.mul_const _).sub (hi1.const_mul L)) ?_ fun u => ?_
    · refine (hi.mul_const M).mono'
        ((continuous_poisson h0 h1).mul (hg.comp (by fun_prop))).aestronglyMeasurable
        (Eventually.of_forall fun u => ?_)
      rw [norm_of_nonneg (mul_nonneg (poisson_nonneg h0.le h1.le) (hg0 _))]
      exact mul_le_mul_of_nonneg_left (hM _) (poisson_nonneg h0.le h1.le)
    · have h3 := (abs_le.mp (hL z.im (z.im - u))).2
      rw [sub_sub_cancel] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (poisson_nonneg (u := u) h0.le h1.le)
      simp only
      linarith
  rw [integral_sub (hi.mul_const _) (hi1.const_mul L), integral_mul_const, integral_const_mul,
    integral_poisson h0 h1] at h2
  rw [e1]
  nlinarith [hM z.im]

/-- The log-modulus inequality of Section 5.4, for an entire function that is bounded on vertical
strips and has modulus at most one on the right edge. -/
theorem norm_le_exp_poisson {f : ℂ → ℂ} (hf : Differentiable ℂ f) {N : ℝ}
    (hN : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → ‖f z‖ ≤ N) (hg : Continuous g) (hg0 : ∀ s, 0 ≤ g s)
    (hM : ∀ s, g s ≤ M) {L : ℝ} (hL : ∀ s t, |g s - g t| ≤ L * |s - t|)
    (h0 : ∀ t : ℝ, ‖f (t * Complex.I)‖ ≤ exp (g t)) (h1 : ∀ t : ℝ, ‖f (1 + t * Complex.I)‖ ≤ 1)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ‖f x‖ ≤ exp (∫ s, poisson x s * g s) := by
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 (by simp) (by simp))
  have hM0 : 0 ≤ M := (hg0 0).trans (hM 0)
  have hL0 : 0 ≤ L := by have := (abs_nonneg _).trans (hL 1 0); simpa using this
  -- the derivative of `f` is bounded near the left edge
  have hder : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖deriv f z‖ ≤ N := by
    intro z hz hz1
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1) (C := N) one_pos
      hf.diffContOnCl (fun w hw => by
        have h2 : |w.re - z.re| ≤ 1 := by
          rw [← Complex.sub_re]
          exact (Complex.abs_re_le_norm _).trans (mem_sphere_iff_norm.mp hw).le
        have := abs_le.mp h2
        exact hN w (by linarith) (by linarith))
    simpa using h
  have hlip : ∀ (ε t : ℝ), 0 ≤ ε → ε ≤ 1 → ‖f (ε + t * Complex.I) - f (t * Complex.I)‖ ≤ N * ε := by
    intro ε t he he1
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := f) (C := N)
      (s := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1}) (x := t * Complex.I) (y := ε + t * Complex.I)
      (fun z _ => hf z) (fun z hz => hder z hz.1 hz.2)
      ((convex_halfSpace_re_ge 0).inter (convex_halfSpace_re_le 1)) (by simp) (by simp [he, he1])
    simpa [abs_of_nonneg he] using h
  set J := fun ε : ℝ => ∫ u, poisson ε u * |u| with hJ
  have key : ∀ ε : ℝ, 0 < ε → ε < x →
      ‖f x‖ ≤ exp ((completed g x).re + (N * ε + (ε * M + L * J ε))) := by
    intro ε he hex
    have he1 : ε < 1 := hex.trans hx1
    have hJ0 : 0 ≤ J ε := integral_nonneg fun u => mul_nonneg (poisson_nonneg he.le he1.le) (abs_nonneg u)
    set F : ℂ → ℂ := fun z => f z * Complex.exp (-completed g z) with hF
    have hnorm : ∀ z, ‖F z‖ = ‖f z‖ * exp (-(completed g z).re) := fun z => by
      rw [hF]; simp only; rw [norm_mul, Complex.norm_exp, Complex.neg_re]
    have hdiff : DiffContOnCl ℂ F (Complex.re ⁻¹' Ioo ε 1) := by
      refine DifferentiableOn.diffContOnCl fun z hz => ?_
      rw [Complex.closure_preimage_re, closure_Ioo he1.ne] at hz
      have hz1 : 0 < z.re := he.trans_le hz.1
      have hz2 : z.re < 2 := lt_of_le_of_lt hz.2 one_lt_two
      exact ((hf z).mul (differentiableAt_completed hg
        (fun s => (abs_of_nonneg (hg0 s)).trans_le (hM s)) hz1 hz2).neg.cexp).differentiableWithinAt
    have hF1 : ∀ z : ℂ, 0 < z.re → z.re ≤ 1 → ‖F z‖ ≤ ‖f z‖ := fun z hz hz1 => by
      rw [hnorm]
      refine mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr ?_)
      exact neg_nonpos.mpr (re_completed_nonneg hg hg0 hM hz hz1)
    have h2 := PhragmenLindelof.vertical_strip (z := (x : ℂ))
      (C := exp (N * ε + (ε * M + L * J ε))) hdiff
      ⟨0, div_pos pi_pos (by linarith), 0, by
        refine Asymptotics.IsBigO.of_bound N ?_
        refine Filter.eventually_of_mem (Filter.mem_inf_of_right (Filter.mem_principal_self _)) ?_
        intro z hz
        have hz' : ε < z.re ∧ z.re < 1 := hz
        simp only [zero_mul, exp_zero, norm_one, mul_one]
        exact (hF1 z (by linarith) hz'.2.le).trans (hN z (by linarith) (by linarith))⟩
      (fun z hz => by
        have hz0 : 0 < z.re := by rw [hz]; exact he
        have hz1 : z.re < 1 := by rw [hz]; exact he1
        have e : z = (ε : ℂ) + z.im * Complex.I := by
          rw [← hz]; exact (Complex.re_add_im z).symm
        have h3 : ‖f z‖ ≤ exp (g z.im + N * ε) := by
          have h4 := hlip ε z.im he.le he1.le
          rw [← e] at h4
          have h5 : ‖f z‖ ≤ exp (g z.im) + N * ε := by
            have := norm_le_insert' (f z) (f (z.im * Complex.I))
            linarith [h0 z.im]
          have h6 := one_le_exp (hg0 z.im)
          have h7 := add_one_le_exp (N * ε)
          have h8 : 0 ≤ N * ε := by positivity
          rw [exp_add]
          nlinarith
        have h9 := le_re_completed hg hg0 hM hL hz0 hz1
        rw [hz] at h9
        rw [hnorm]
        calc ‖f z‖ * exp (-(completed g z).re) ≤
            exp (g z.im + N * ε) * exp (-(completed g z).re) := by gcongr
          _ = exp (g z.im + N * ε - (completed g z).re) := by rw [← exp_add]; ring_nf
          _ ≤ _ := exp_le_exp.mpr (by linarith))
      (fun z hz => by
        have e : z = 1 + z.im * Complex.I := by
          have := (Complex.re_add_im z).symm
          rwa [hz, Complex.ofReal_one] at this
        refine (hF1 z (by rw [hz]; exact one_pos) hz.le).trans ?_
        rw [e]
        exact (h1 z.im).trans (one_le_exp (by positivity)))
      (by simpa using hex.le) (by simpa using hx1.le)
    rw [hnorm] at h2
    rw [exp_add]
    calc ‖f x‖ = ‖f x‖ * exp (-(completed g x).re) * exp ((completed g x).re) := by
          rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      _ ≤ exp (N * ε + (ε * M + L * J ε)) * exp ((completed g x).re) := by gcongr
      _ = _ := mul_comm _ _
  -- let `ε` tend to zero
  have hlim : Tendsto (fun ε : ℝ => exp ((completed g x).re + (N * ε + (ε * M + L * J ε)))) (𝓝[>] 0)
      (𝓝 (exp ((completed g x).re + (N * 0 + (0 * M + L * 0))))) := by
    have h3 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact (continuous_exp.tendsto _).comp
      (((h3.const_mul N).add ((h3.mul_const M).add (tendsto_first_moment.const_mul L))).const_add _)
  have h4 := ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)]
      with ε he he' using key ε he he')
  have e : (completed g x).re = ∫ s, poisson x s * g s := by
    rw [re_completed hg (fun s => (abs_of_nonneg (hg0 s)).trans_le (hM s)) (by simpa using hx)
      (by simp; linarith)]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_sub, poisson_neg]
  simpa [e] using h4

/-- The derivative form of the log-modulus inequality: the density of the harmonic measure at `x`,
divided by `x`, is at most `π / (4 sinh²(π t / 2))`. -/
theorem deriv_re_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {N : ℝ}
    (hN : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → ‖f z‖ ≤ N) (hg : Continuous g) (hg0 : ∀ s, 0 ≤ g s)
    (hM : ∀ s, g s ≤ M) {L : ℝ} (hL : ∀ s t, |g s - g t| ≤ L * |s - t|)
    (h0 : ∀ t : ℝ, ‖f (t * Complex.I)‖ ≤ exp (g t)) (h1 : ∀ t : ℝ, ‖f (1 + t * Complex.I)‖ ≤ 1)
    (hf0 : f 0 = 1) {d : ℂ} (hd : HasDerivAt f d 0)
    (hint : Integrable fun t => g t / sinh (π * t / 2) ^ 2) :
    d.re ≤ π / 4 * ∫ t, g t / sinh (π * t / 2) ^ 2 := by
  set I := π / 4 * ∫ t, g t / sinh (π * t / 2) ^ 2 with hI
  have hb : ∀ x : ℝ, 0 < x → x < 1 → (f x).re ≤ exp (x * I) := by
    intro x hx hx1
    refine (Complex.re_le_norm _).trans
      ((norm_le_exp_poisson hf hN hg hg0 hM hL h0 h1 hx hx1).trans (exp_le_exp.mpr ?_))
    rw [hI, ← mul_assoc, ← integral_const_mul]
    refine integral_mono_ae ?_ (hint.const_mul _) ?_
    · refine ((integrable_poisson hx hx1).mul_const M).mono'
        ((continuous_poisson hx hx1).mul hg).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
      rw [norm_of_nonneg (mul_nonneg (poisson_nonneg hx.le hx1.le) (hg0 _))]
      exact mul_le_mul_of_nonneg_left (hM _) (poisson_nonneg hx.le hx1.le)
    · have h2 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
      filter_upwards [h2] with s hs
      calc poisson x s * g s ≤ x * (π / 4 / sinh (π * s / 2) ^ 2) * g s :=
            mul_le_mul_of_nonneg_right (poisson_le hx.le hs) (hg0 s)
        _ = _ := by ring
  have h3 : HasDerivAt (fun x : ℝ => (f x).re - exp (x * I)) (d.re - I) 0 := by
    have h4 : HasDerivAt f d ((0 : ℝ) : ℂ) := by simpa using hd
    have h5 := (((hasDerivAt_id' (0 : ℝ)).mul_const I).exp)
    simp only [zero_mul, exp_zero, one_mul] at h5
    exact h4.real_of_complex.sub h5
  have h6 := h3.tendsto_slope_zero_right
  have h7 : d.re - I ≤ 0 := by
    refine le_of_tendsto h6 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with x hx hx1
    have hx' : 0 < x := hx
    have := hb x hx' hx1
    simp only [zero_add, Complex.ofReal_zero, hf0, Complex.one_re, zero_mul, exp_zero, sub_self,
      sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hx'.le) (by linarith)
  linarith

end Strip
end PressureIntegral

open Matrix Finset
open scoped Matrix.Norms.L2Operator

/-! ## Exponentials of Hermitian matrices -/

namespace PressureIntegral
section Exponentials
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exp_mem_subalgebra {𝓛 : Subalgebra ℂ (Matrix n n ℂ)} {A : Matrix n n ℂ} (hA : A ∈ 𝓛) :
    NormedSpace.exp A ∈ 𝓛 := by
  have hc : IsClosed (𝓛 : Set (Matrix n n ℂ)) := 𝓛.toSubmodule.closed_of_finiteDimensional
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine hc.mem_of_tendsto (NormedSpace.expSeries_summable' (𝕂 := ℂ) A).hasSum
    (Filter.Eventually.of_forall fun s => ?_)
  exact sum_mem fun k _ => Subalgebra.smul_mem _ (pow_mem hA k) _

theorem norm_exp_sub_exp_le {K : Matrix n n ℂ} (hK : K.IsHermitian) (s t : ℝ) :
    ‖NormedSpace.exp (-(Complex.I * s) • K) - NormedSpace.exp (-(Complex.I * t) • K)‖ ≤
      ‖K‖ * |s - t| := by
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => NormedSpace.exp (-(Complex.I * r) • K))
      (-Complex.I • (K * NormedSpace.exp (-(Complex.I * r) • K))) r := fun r => by
    simpa [neg_mul] using EvoAux.hasDerivAt_exp_comp K (-Complex.I) (hasDerivAt_id' r)
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ‖K‖)
    (fun r _ => (hd r).hasDerivWithinAt) (fun r _ => by
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul,
        CStarRing.norm_mul_mem_unitary _ (exp_neg_I_smul_mem_unitary hK r)])
    (Set.mem_univ t) (Set.mem_univ s)
  simpa using h

theorem norm_unitary_le {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) : ‖U‖ ≤ 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim U 0, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hU).le

end Exponentials
end PressureIntegral
open PressureIntegral

/-! ## The ordered norm -/

section OrderedNorm
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The costs `∑ ‖L j‖ ‖R j‖` of the finite decompositions `W = ∑ L j * R j` with left factors in `𝓛`
and right factors in `𝓡`. -/
def orderedCosts (𝓛 𝓡 : Subalgebra ℂ (Matrix n n ℂ)) (W : Matrix n n ℂ) : Set ℝ :=
  {c | ∃ (J : Type) (_ : Fintype J) (L R : J → Matrix n n ℂ), (∀ j, L j ∈ 𝓛) ∧ (∀ j, R j ∈ 𝓡) ∧
    W = ∑ j, L j * R j ∧ c = ∑ j, ‖L j‖ * ‖R j‖}

/-- The ordered norm `ν` of Eq. (125) for two algebras `𝓛` (operators on `AB`) and `𝓡` (operators on
`BC`). -/
def orderedNorm (𝓛 𝓡 : Subalgebra ℂ (Matrix n n ℂ)) (W : Matrix n n ℂ) : ℝ :=
  sInf (orderedCosts 𝓛 𝓡 W)

/-- Every operator is a finite sum of ordered products. -/
def OrderedSpan (𝓛 𝓡 : Subalgebra ℂ (Matrix n n ℂ)) : Prop := ∀ W, (orderedCosts 𝓛 𝓡 W).Nonempty

variable {𝓛 𝓡 : Subalgebra ℂ (Matrix n n ℂ)} {W W' X Y : Matrix n n ℂ} {c c' : ℝ}

theorem norm_le_of_mem_orderedCosts (h : c ∈ orderedCosts 𝓛 𝓡 W) : ‖W‖ ≤ c := by
  obtain ⟨J, _, L, R, -, -, rfl, rfl⟩ := h
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  exact norm_mul_le _ _

theorem orderedNorm_le_of_mem (h : c ∈ orderedCosts 𝓛 𝓡 W) : orderedNorm 𝓛 𝓡 W ≤ c :=
  csInf_le ⟨‖W‖, fun _ => norm_le_of_mem_orderedCosts⟩ h

theorem orderedNorm_sum_mul_le {J : Type} [Fintype J] {L R : J → Matrix n n ℂ} (hL : ∀ j, L j ∈ 𝓛)
    (hR : ∀ j, R j ∈ 𝓡) : orderedNorm 𝓛 𝓡 (∑ j, L j * R j) ≤ ∑ j, ‖L j‖ * ‖R j‖ :=
  orderedNorm_le_of_mem ⟨J, inferInstance, L, R, hL, hR, rfl, rfl⟩

theorem orderedNorm_mul_le (hX : X ∈ 𝓛) (hY : Y ∈ 𝓡) : orderedNorm 𝓛 𝓡 (X * Y) ≤ ‖X‖ * ‖Y‖ := by
  simpa using orderedNorm_sum_mul_le (J := Unit) (L := fun _ => X) (R := fun _ => Y)
    (fun _ => hX) fun _ => hY

theorem orderedNorm_nonneg (𝓛 𝓡 : Subalgebra ℂ (Matrix n n ℂ)) (W : Matrix n n ℂ) :
    0 ≤ orderedNorm 𝓛 𝓡 W :=
  Real.sInf_nonneg fun _ h => (norm_nonneg W).trans (norm_le_of_mem_orderedCosts h)

theorem orderedNorm_one_le : orderedNorm 𝓛 𝓡 1 ≤ 1 := by
  have h := orderedNorm_mul_le (one_mem 𝓛) (one_mem 𝓡)
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty n with h | h
    · rw [Subsingleton.elim (1 : Matrix n n ℂ) 0, norm_zero]; exact zero_le_one
    · exact CStarRing.norm_one.le
  rw [mul_one] at h
  exact h.trans (mul_le_one₀ h1 (norm_nonneg _) h1)

theorem add_mem_orderedCosts (h : c ∈ orderedCosts 𝓛 𝓡 W) (h' : c' ∈ orderedCosts 𝓛 𝓡 W') :
    c + c' ∈ orderedCosts 𝓛 𝓡 (W + W') := by
  obtain ⟨J, _, L, R, hL, hR, rfl, rfl⟩ := h
  obtain ⟨J', _, L', R', hL', hR', rfl, rfl⟩ := h'
  refine ⟨J ⊕ J', inferInstance, Sum.elim L L', Sum.elim R R', ?_, ?_, ?_, ?_⟩
  · rintro (j | j); exacts [hL j, hL' j]
  · rintro (j | j); exacts [hR j, hR' j]
  · rw [Fintype.sum_sum_type]; rfl
  · rw [Fintype.sum_sum_type]; rfl

/-- Left multiplication by `X` and right multiplication by `Y` act on the factors separately, provided
`X` belongs to `𝓛`, or belongs to `𝓡` and commutes with `𝓛`. -/
theorem mul_mem_orderedCosts (h : c ∈ orderedCosts 𝓛 𝓡 W) (hX : X ∈ 𝓛) :
    ∃ c' ∈ orderedCosts 𝓛 𝓡 (X * W), c' ≤ ‖X‖ * c := by
  obtain ⟨J, _, L, R, hL, hR, rfl, rfl⟩ := h
  refine ⟨_, ⟨J, inferInstance, fun j => X * L j, R, fun j => mul_mem hX (hL j), hR, ?_, rfl⟩, ?_⟩
  · rw [Matrix.mul_sum]; exact sum_congr rfl fun j _ => (Matrix.mul_assoc _ _ _).symm
  · rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)

theorem comm_mul_mem_orderedCosts (h : c ∈ orderedCosts 𝓛 𝓡 W) (hX : X ∈ 𝓡)
    (hc : ∀ L ∈ 𝓛, X * L = L * X) : ∃ c' ∈ orderedCosts 𝓛 𝓡 (X * W), c' ≤ ‖X‖ * c := by
  obtain ⟨J, _, L, R, hL, hR, rfl, rfl⟩ := h
  refine ⟨_, ⟨J, inferInstance, L, fun j => X * R j, hL, fun j => mul_mem hX (hR j), ?_, rfl⟩, ?_⟩
  · rw [Matrix.mul_sum]
    exact sum_congr rfl fun j _ => by rw [← Matrix.mul_assoc, hc _ (hL j), Matrix.mul_assoc]
  · rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)

theorem mul_mem_orderedCosts' (h : c ∈ orderedCosts 𝓛 𝓡 W) (hY : Y ∈ 𝓡) :
    ∃ c' ∈ orderedCosts 𝓛 𝓡 (W * Y), c' ≤ c * ‖Y‖ := by
  obtain ⟨J, _, L, R, hL, hR, rfl, rfl⟩ := h
  refine ⟨_, ⟨J, inferInstance, L, fun j => R j * Y, hL, fun j => mul_mem (hR j) hY, ?_, rfl⟩, ?_⟩
  · rw [Matrix.sum_mul]; exact sum_congr rfl fun j _ => Matrix.mul_assoc _ _ _
  · rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)

variable (h : OrderedSpan 𝓛 𝓡)
include h

theorem norm_le_orderedNorm (W : Matrix n n ℂ) : ‖W‖ ≤ orderedNorm 𝓛 𝓡 W :=
  le_csInf (h W) fun _ => norm_le_of_mem_orderedCosts

/-- Bounds on all costs pass to the infimum. -/
theorem le_mul_orderedNorm {a b : ℝ} (ha : 0 ≤ a) (hb : ∀ c ∈ orderedCosts 𝓛 𝓡 W, b ≤ a * c) :
    b ≤ a * orderedNorm 𝓛 𝓡 W := by
  rcases ha.eq_or_lt with rfl | ha
  · obtain ⟨c, hc⟩ := h W
    simpa using hb c hc
  · rw [← div_le_iff₀' ha]
    exact le_csInf (h W) fun c hc => (div_le_iff₀' ha).mpr (hb c hc)

theorem orderedNorm_add_le (W W' : Matrix n n ℂ) :
    orderedNorm 𝓛 𝓡 (W + W') ≤ orderedNorm 𝓛 𝓡 W + orderedNorm 𝓛 𝓡 W' := by
  have h1 : ∀ c ∈ orderedCosts 𝓛 𝓡 W, orderedNorm 𝓛 𝓡 (W + W') - c ≤ 1 * orderedNorm 𝓛 𝓡 W' :=
    fun c hc => le_mul_orderedNorm h zero_le_one fun c' hc' => by
      have := orderedNorm_le_of_mem (add_mem_orderedCosts hc hc'); linarith
  have h2 := le_mul_orderedNorm (W := W) (a := 1)
    (b := orderedNorm 𝓛 𝓡 (W + W') - orderedNorm 𝓛 𝓡 W') h zero_le_one
    fun c hc => by have := h1 c hc; linarith
  linarith

/-- Operators on `AB` can be absorbed on the left. -/
theorem orderedNorm_mul_left_le (hX : X ∈ 𝓛) (W : Matrix n n ℂ) :
    orderedNorm 𝓛 𝓡 (X * W) ≤ ‖X‖ * orderedNorm 𝓛 𝓡 W :=
  le_mul_orderedNorm h (norm_nonneg _) fun _ hc =>
    let ⟨_, h1, h2⟩ := mul_mem_orderedCosts hc hX; (orderedNorm_le_of_mem h1).trans h2

/-- Operators on `C` can be absorbed on the left. -/
theorem orderedNorm_comm_mul_left_le (hX : X ∈ 𝓡) (hc : ∀ L ∈ 𝓛, X * L = L * X) (W : Matrix n n ℂ) :
    orderedNorm 𝓛 𝓡 (X * W) ≤ ‖X‖ * orderedNorm 𝓛 𝓡 W :=
  le_mul_orderedNorm h (norm_nonneg _) fun _ hc' =>
    let ⟨_, h1, h2⟩ := comm_mul_mem_orderedCosts hc' hX hc; (orderedNorm_le_of_mem h1).trans h2

/-- Operators on `BC` can be absorbed on the right. -/
theorem orderedNorm_mul_right_le (hY : Y ∈ 𝓡) (W : Matrix n n ℂ) :
    orderedNorm 𝓛 𝓡 (W * Y) ≤ orderedNorm 𝓛 𝓡 W * ‖Y‖ := by
  rw [mul_comm]
  exact le_mul_orderedNorm h (norm_nonneg _) fun c hc =>
    let ⟨_, h1, h2⟩ := mul_mem_orderedCosts' hc hY
    (orderedNorm_le_of_mem h1).trans (h2.trans_eq (mul_comm _ _))

theorem orderedNorm_smul_le (a : ℂ) (W : Matrix n n ℂ) :
    orderedNorm 𝓛 𝓡 (a • W) ≤ ‖a‖ * orderedNorm 𝓛 𝓡 W := by
  have h1 : a • W = algebraMap ℂ (Matrix n n ℂ) a * W := (Algebra.smul_def a W)
  rw [h1]
  refine (orderedNorm_mul_left_le h (Subalgebra.algebraMap_mem 𝓛 a) W).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (orderedNorm_nonneg _ _ _)
  rw [Algebra.algebraMap_eq_smul_one, norm_smul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim (1 : Matrix n n ℂ) 0, norm_zero]; exact zero_le_one
  · exact CStarRing.norm_one.le

theorem orderedNorm_smul (a : ℂ) (W : Matrix n n ℂ) :
    orderedNorm 𝓛 𝓡 (a • W) = ‖a‖ * orderedNorm 𝓛 𝓡 W := by
  refine (orderedNorm_smul_le h a W).antisymm ?_
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using orderedNorm_nonneg 𝓛 𝓡 (0 : Matrix n n ℂ)
  · have h1 := orderedNorm_smul_le h a⁻¹ (a • W)
    rw [inv_smul_smul₀ ha, norm_inv] at h1
    rwa [← div_eq_inv_mul, le_div_iff₀' (norm_pos_iff.mpr ha)] at h1

/-- The ordered norm as a seminorm. -/
def orderedSeminorm : Seminorm ℂ (Matrix n n ℂ) :=
  Seminorm.of (orderedNorm 𝓛 𝓡) (orderedNorm_add_le h) (orderedNorm_smul h)

theorem orderedNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) :
    orderedNorm 𝓛 𝓡 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, orderedNorm 𝓛 𝓡 (f i) :=
  le_sum_of_subadditive _ (map_zero (orderedSeminorm h)).le (orderedNorm_add_le h) s f

theorem abs_orderedNorm_sub_le (W W' : Matrix n n ℂ) :
    |orderedNorm 𝓛 𝓡 W - orderedNorm 𝓛 𝓡 W'| ≤ orderedNorm 𝓛 𝓡 (W - W') :=
  abs_sub_map_le_sub (orderedSeminorm h) W W'

/-- The ordered norm is equivalent to the operator norm in a fixed finite dimension. -/
theorem exists_orderedNorm_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ W, orderedNorm 𝓛 𝓡 W ≤ C * ‖W‖ := by
  refine ⟨1 + ∑ i : n, ∑ j : n, orderedNorm 𝓛 𝓡 (single i j 1), le_add_of_nonneg_right
    (sum_nonneg fun i _ => sum_nonneg fun j _ => orderedNorm_nonneg _ _ _), fun W => ?_⟩
  have h1 : W = ∑ i, ∑ j, W i j • single i j (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single W]
    simp
  calc orderedNorm 𝓛 𝓡 W ≤ ∑ i, ∑ j, ‖W i j‖ * orderedNorm 𝓛 𝓡 (single i j 1) := by
        conv_lhs => rw [h1]
        refine (orderedNorm_sum_le h _ _).trans (sum_le_sum fun i _ => ?_)
        refine (orderedNorm_sum_le h _ _).trans (sum_le_sum fun j _ => ?_)
        exact orderedNorm_smul_le h _ _
    _ ≤ ∑ i, ∑ j, ‖W‖ * orderedNorm 𝓛 𝓡 (single i j 1) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (Gibbs.entry_le_norm W i j) (orderedNorm_nonneg _ _ _)
    _ = (∑ i, ∑ j, orderedNorm 𝓛 𝓡 (single i j 1)) * ‖W‖ := by
        simp only [← mul_sum]; exact mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

theorem continuous_orderedNorm : Continuous (orderedNorm 𝓛 𝓡) := by
  obtain ⟨C, hC, hb⟩ := exists_orderedNorm_le h
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, zero_le_one.trans hC⟩) fun W W' => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact (abs_orderedNorm_sub_le h W W').trans (hb _)


/-! ### Real-time evolutions of `K = K_AB + K_BC` -/

/-- **Eq. (134).** The logarithm of the ordered norm of `e^{-itK}` is quadratic at time zero. -/
theorem exists_orderedNorm_exp_le {KL KR : Matrix n n ℂ} (hKL : KL ∈ 𝓛) (hKR : KR ∈ 𝓡)
    (hL : KL.IsHermitian) (hR : KR.IsHermitian) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      orderedNorm 𝓛 𝓡 (NormedSpace.exp (-(Complex.I * t) • (KL + KR))) ≤ 1 + C * t ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_orderedNorm_le h
  have hK := hL.add hR
  set K := KL + KR with hKdef
  refine ⟨C * (2 * ‖KL‖ * ‖K‖), by positivity, fun t => ?_⟩
  -- the evolution in the interaction picture on both sides
  let U : ℝ → Matrix n n ℂ := fun r => NormedSpace.exp (-(Complex.I * r) • K)
  let P : ℝ → Matrix n n ℂ := fun r => NormedSpace.exp ((Complex.I * r) • KL)
  let Q : ℝ → Matrix n n ℂ := fun r => NormedSpace.exp ((Complex.I * r) • KR)
  let Z : ℝ → Matrix n n ℂ := fun r => P r * U r * Q r
  have hd : ∀ r, HasDerivAt Z (Complex.I • (P r * (KL * (U r - 1) - (U r - 1) * KL) * Q r)) r := by
    intro r
    have h1 : HasDerivAt P (Complex.I • (KL * P r)) r := by
      simpa using EvoAux.hasDerivAt_exp_comp KL Complex.I (hasDerivAt_id' r)
    have h2 : HasDerivAt U (-Complex.I • (K * U r)) r := by
      simpa [U, neg_mul] using EvoAux.hasDerivAt_exp_comp K (-Complex.I) (hasDerivAt_id' r)
    have h3 : HasDerivAt Q (Complex.I • (KR * Q r)) r := by
      simpa using EvoAux.hasDerivAt_exp_comp KR Complex.I (hasDerivAt_id' r)
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    have e1 : KL * P r = P r * KL := (((Commute.refl KL).smul_right (Complex.I * r)).exp_right).eq
    have e2 : K * U r = U r * K := (((Commute.refl K).smul_right (-(Complex.I * r))).exp_right).eq
    have e3 : KR = K - KL := by rw [hKdef]; abel
    simp only [Pi.mul_apply]
    rw [e1, e2, e3]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, neg_smul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, smul_sub,
      Matrix.mul_assoc]
    abel
  have hnorm : ∀ r ∈ Set.Icc (-|t|) |t|,
      ‖Complex.I • (P r * (KL * (U r - 1) - (U r - 1) * KL) * Q r)‖ ≤ 2 * ‖KL‖ * ‖K‖ * |t| := by
    intro r hr
    have h1 : ‖U r - 1‖ ≤ ‖K‖ * |t| := by
      have h2 := norm_exp_sub_exp_le hK r 0
      simp only [Complex.ofReal_zero, mul_zero, neg_zero, zero_smul, NormedSpace.exp_zero,
        sub_zero] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hr) (norm_nonneg _))
    rw [norm_smul, Complex.norm_I, one_mul,
      CStarRing.norm_mul_mem_unitary _ (exp_I_smul_mem_unitary hR r),
      CStarRing.norm_mem_unitary_mul _ (exp_I_smul_mem_unitary hL r)]
    calc ‖KL * (U r - 1) - (U r - 1) * KL‖ ≤ ‖KL‖ * ‖U r - 1‖ + ‖U r - 1‖ * ‖KL‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = 2 * ‖KL‖ * ‖U r - 1‖ := by ring
      _ ≤ 2 * ‖KL‖ * (‖K‖ * |t|) := by gcongr
      _ = _ := by ring
  have hZ : ‖Z t - 1‖ ≤ 2 * ‖KL‖ * ‖K‖ * t ^ 2 := by
    have h1 := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hd r).hasDerivWithinAt) hnorm (x := 0) (y := t) (by simp) (abs_le.mp le_rfl)
    have h0 : Z 0 = 1 := by simp [Z, P, U, Q]
    rw [h0, sub_zero, Real.norm_eq_abs, mul_assoc _ |t| |t|, abs_mul_abs_self, ← sq] at h1
    exact h1
  have e : U t = NormedSpace.exp (-(Complex.I * t) • KL) * Z t *
      NormedSpace.exp (-(Complex.I * t) • KR) := by
    have h1 := EvoAux.exp_neg_mul_exp KL (Complex.I * t)
    have h2 := EvoAux.exp_mul_exp_neg KR (Complex.I * t)
    simp only [Z, P, Q, Matrix.mul_assoc]
    rw [h2, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hL1 : NormedSpace.exp (-(Complex.I * t) • KL) ∈ 𝓛 :=
    exp_mem_subalgebra (Subalgebra.smul_mem _ hKL _)
  have hR1 : NormedSpace.exp (-(Complex.I * t) • KR) ∈ 𝓡 :=
    exp_mem_subalgebra (Subalgebra.smul_mem _ hKR _)
  change orderedNorm 𝓛 𝓡 (U t) ≤ _
  rw [e]
  have hn := orderedNorm_nonneg 𝓛 𝓡
  calc _ ≤ orderedNorm 𝓛 𝓡 (NormedSpace.exp (-(Complex.I * t) • KL) * Z t) * 1 :=
        (orderedNorm_mul_right_le h hR1 _).trans (mul_le_mul_of_nonneg_left
          (norm_unitary_le (exp_neg_I_smul_mem_unitary hR t)) (hn _))
    _ ≤ 1 * orderedNorm 𝓛 𝓡 (Z t) := by
        rw [mul_one]
        exact (orderedNorm_mul_left_le h hL1 _).trans (mul_le_mul_of_nonneg_right
          (norm_unitary_le (exp_neg_I_smul_mem_unitary hL t)) (hn _))
    _ ≤ orderedNorm 𝓛 𝓡 1 + orderedNorm 𝓛 𝓡 (Z t - 1) := by
        rw [one_mul]
        have := orderedNorm_add_le h 1 (Z t - 1)
        rwa [add_sub_cancel] at this
    _ ≤ 1 + C * (2 * ‖KL‖ * ‖K‖ * t ^ 2) :=
        add_le_add orderedNorm_one_le ((hb _).trans (mul_le_mul_of_nonneg_left hZ (by linarith)))
    _ = _ := by ring

end OrderedNorm

open CkgGap
open Gibbs (State Energy)
open JointAreaLaws (S left right cp invRoot restrictTo includeAt)
open scoped Kronecker ComplexOrder

/-! ## Three systems -/

section Tripartite
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]
  [DecidableEq C]

/-- The operator `L ⊗ 1` on `ABC`, for `L` on `AB`. -/
def onAB (C : Type) [Fintype C] [DecidableEq C] :
    Matrix (A × B) (A × B) ℂ →⋆ₐ[ℂ] Matrix ((A × B) × C) ((A × B) × C) ℂ :=
  Gibbs.leftOp (A × B) C

/-- The operator `1 ⊗ R` on `ABC`, for `R` on `BC`. -/
def onBC (A : Type) [Fintype A] [DecidableEq A] :
    Matrix (B × C) (B × C) ℂ →⋆ₐ[ℂ] Matrix ((A × B) × C) ((A × B) × C) ℂ :=
  Gibbs.onFactor ((Equiv.prodAssoc A B C).trans (Equiv.prodComm _ _))

theorem onAB_eq (L : Matrix (A × B) (A × B) ℂ) : onAB C L = L ⊗ₖ (1 : Matrix C C ℂ) := rfl

theorem onBC_eq (R : Matrix (B × C) (B × C) ℂ) : onBC A R =
    ((1 : Matrix A A ℂ) ⊗ₖ R).submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) :=
  ThermalSeparability.tail_eq R

theorem onAB_apply (L : Matrix (A × B) (A × B) ℂ) (i j : A × B) (c c' : C) :
    onAB C L (i, c) (j, c') = if c = c' then L i j else 0 := by
  rw [onAB_eq, kroneckerMap_apply, one_apply]; split_ifs <;> simp

theorem onBC_apply (R : Matrix (B × C) (B × C) ℂ) (a a' : A) (b b' : B) (c c' : C) :
    onBC A R ((a, b), c) ((a', b'), c') = if a = a' then R (b, c) (b', c') else 0 := by
  rw [onBC_eq, submatrix_apply, kroneckerMap_apply]
  simp only [Equiv.prodAssoc_apply, one_apply]
  split_ifs <;> simp

namespace PressureIntegral

/-- An operator on `B`, seen on `AB`. -/
abbrev midAB (A : Type) [Fintype A] [DecidableEq A] :
    Matrix B B ℂ →⋆ₐ[ℂ] Matrix (A × B) (A × B) ℂ :=
  Gibbs.onFactor (Equiv.prodComm A B)

theorem trace_onAB_mul_onBC (L : Matrix (A × B) (A × B) ℂ) (R : Matrix (B × C) (B × C) ℂ) :
    trace (onAB C L * onBC A R) = trace (matPtrace1 L * matPtrace2 R) := by
  have h : matPtrace2 (onBC A R) = midAB A (matPtrace2 R) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [matPtrace2, onBC_apply, Gibbs.onFactor_apply, submatrix_apply, kroneckerMap_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, one_apply]
    split_ifs <;> simp
  rw [trace_mul_comm]
  refine (trace_mul_matKron_left (onBC A R) L).trans ?_
  rw [h, trace_mul_comm]
  exact (JointAreaLaws.restrict_pair (Equiv.prodComm B A) L (matPtrace2 R)).symm

variable (X : State (A × B)) (Y : State (B × C))

/-- The operator that multiplies the ordered product in Eq. (127), as a linear functional of the
middle factor. Its argument is reflected to `z ↦ 1 - z`. -/
def ell (z : ℂ) (W : Matrix ((A × B) × C) ((A × B) × C) ℂ) : ℂ :=
  trace (onAB C (midAB A (cp (right X) (z - 1)) * cp X (1 - z)) * W * onBC A (cp Y (1 - z)))

theorem ell_sum {J : Type} [Fintype J] (z : ℂ) (W : J → Matrix ((A × B) × C) ((A × B) × C) ℂ) :
    ell X Y z (∑ j, W j) = ∑ j, ell X Y z (W j) := by
  simp only [ell, Matrix.mul_sum, Matrix.sum_mul, trace_sum]

theorem ell_smul (z a : ℂ) (W : Matrix ((A × B) × C) ((A × B) × C) ℂ) :
    ell X Y z (a • W) = a * ell X Y z W := by
  simp only [ell, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]

theorem restrict_midAB_mul (M : Matrix B B ℂ) (T : Matrix (A × B) (A × B) ℂ) :
    matPtrace1 (midAB A M * T) = M * matPtrace1 T :=
  JointAreaLaws.restrict_mul' (Equiv.prodComm B A) T M

theorem ell_mul (z : ℂ) (L : Matrix (A × B) (A × B) ℂ) (R : Matrix (B × C) (B × C) ℂ) :
    ell X Y z (onAB C L * onBC A R) =
      trace (cp (right X) (z - 1) * matPtrace1 (cp X (1 - z) * L) * matPtrace2 (R * cp Y (1 - z))) := by
  have e : onAB C (midAB A (cp (right X) (z - 1)) * cp X (1 - z)) * (onAB C L * onBC A R) *
      onBC A (cp Y (1 - z)) =
      onAB C (midAB A (cp (right X) (z - 1)) * (cp X (1 - z) * L)) * onBC A (R * cp Y (1 - z)) := by
    simp only [map_mul, Matrix.mul_assoc]
  rw [ell, e, trace_onAB_mul_onBC, restrict_midAB_mul]

variable {X Y}

/-- **Eq. (132)** and the bound on one term of Eq. (131), for contractions. -/
theorem norm_ell_mul_le_one (hX : X.Faithful) (hXY : (right X).mat = (left Y).mat)
    {L : Matrix (A × B) (A × B) ℂ} {R : Matrix (B × C) (B × C) ℂ} (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1)
    (t : ℝ) : ‖ell X Y (t * Complex.I) (onAB C L * onBC A R)‖ ≤ 1 := by
  have hs : (right X).Faithful := ThermalSeparability.faithful_right hX
  have h1 := JointAreaLaws.hs_partial (ρ := X) hs (Equiv.prodComm B A)
    (by rw [JointAreaLaws.right_mat]; rfl) L hL t
  have h2 := JointAreaLaws.hs_partial_right (ρ := Y) hs (Equiv.refl (B × C))
    (by rw [hXY, JointAreaLaws.left_mat]; rfl) R hR t
  set P := matPtrace1 (cp X (1 - t * Complex.I) * L)
  set Q := matPtrace2 (R * cp Y (1 - t * Complex.I))
  change matHsNorm (invRoot (right X) * P) ≤ 1 at h1
  change matHsNorm (Q * invRoot (right X)) ≤ 1 at h2
  set G := invRoot (right X) with hG
  set U := cp (right X) (t * Complex.I)
  have h3 : G * U * G = cp (right X) (t * Complex.I - 1) := by
    simp only [hG, U, invRoot]
    rw [JointAreaLaws.cp_mul, JointAreaLaws.cp_mul]
    congr 1; ring
  have e : trace (G * U * G * P * Q) = trace (U * (G * P) * (Q * G)) := by
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm G]
    simp only [Matrix.mul_assoc]
  rw [ell_mul, ← h3, e]
  refine (norm_trace_mul_le_hsNorm _ _).trans (mul_le_one₀ ?_ (matHsNorm_nonneg _) h2)
  rw [matHsNorm_mul_unitary_left (JointAreaLaws.cp_unitary _ hs t)]
  exact h1

theorem norm_ell_mul_le (hX : X.Faithful) (hXY : (right X).mat = (left Y).mat)
    (L : Matrix (A × B) (A × B) ℂ) (R : Matrix (B × C) (B × C) ℂ) (t : ℝ) :
    ‖ell X Y (t * Complex.I) (onAB C L * onBC A R)‖ ≤ ‖L‖ * ‖R‖ := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp [ell]
  rcases eq_or_ne R 0 with rfl | hR
  · simp [ell]
  have hL' : (‖L‖ : ℂ) ≠ 0 := by simpa using hL
  have hR' : (‖R‖ : ℂ) ≠ 0 := by simpa using hR
  have h := norm_ell_mul_le_one hX hXY (L := (‖L‖ : ℂ)⁻¹ • L) (R := (‖R‖ : ℂ)⁻¹ • R)
    (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (by simpa using hL)])
    (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (by simpa using hR)]) t
  have e : onAB C L * onBC A R = ((‖L‖ : ℂ) * ‖R‖) •
      (onAB C ((‖L‖ : ℂ)⁻¹ • L) * onBC A ((‖R‖ : ℂ)⁻¹ • R)) := by
    rw [map_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      show (‖L‖ : ℂ) * ‖R‖ * (‖L‖ : ℂ)⁻¹ * (‖R‖ : ℂ)⁻¹ = 1 by field_simp, one_smul]
  rw [e, ell_smul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_norm, norm_norm]
  exact mul_le_of_le_one_right (by positivity) h


/-- The right edge of the strip: all outer factors are unitary there. -/
theorem norm_ell_right_le (hX : X.Faithful) (hY : Y.Faithful) (t : ℝ)
    (W : Matrix ((A × B) × C) ((A × B) × C) ℂ) :
    ‖ell X Y (1 + t * Complex.I) W‖ ≤ trNorm W := by
  have hs : (right X).Faithful := ThermalSeparability.faithful_right hX
  have e1 : (1 + t * Complex.I - 1 : ℂ) = t * Complex.I := by ring
  have e2 : (1 - (1 + t * Complex.I) : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h1 : ‖onAB C (midAB A (cp (right X) (t * Complex.I)) * cp X (((-t : ℝ) : ℂ) * Complex.I))‖ ≤ 1 := by
    refine norm_unitary_le (Unitary.map_mem _ (mul_mem (Unitary.map_mem _ ?_) ?_))
    · exact JointAreaLaws.cp_unitary _ hs t
    · exact JointAreaLaws.cp_unitary _ hX (-t)
  have h2 : ‖onBC A (cp Y (((-t : ℝ) : ℂ) * Complex.I))‖ ≤ 1 :=
    norm_unitary_le (Unitary.map_mem _ (JointAreaLaws.cp_unitary _ hY (-t)))
  rw [ell, e1, e2, trace_mul_cycle]
  refine (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
    (mul_le_of_le_one_left (trNorm_nonneg _) ?_)
  exact (norm_mul_le _ _).trans (mul_le_one₀ h2 (norm_nonneg _) h1)

theorem ell_zero_onAB (hX : X.Faithful) (hXY : (right X).mat = (left Y).mat)
    (L : Matrix (A × B) (A × B) ℂ) : ell X Y 0 (onAB C L) = X.mean L := by
  have hs : (right X).Faithful := ThermalSeparability.faithful_right hX
  have h := ell_mul X Y 0 L (1 : Matrix (B × C) (B × C) ℂ)
  rw [map_one, Matrix.mul_one, zero_sub, sub_zero, JointAreaLaws.cp_one, JointAreaLaws.cp_one,
    Matrix.one_mul, ← JointAreaLaws.left_mat, ← hXY, trace_mul_cycle,
    JointAreaLaws.cp_inverse_r hs, Matrix.one_mul, trace_matPtrace1] at h
  exact h

theorem ell_zero_onBC (hX : X.Faithful) (R : Matrix (B × C) (B × C) ℂ) :
    ell X Y 0 (onBC A R) = Y.mean R := by
  have hs : (right X).Faithful := ThermalSeparability.faithful_right hX
  have h := ell_mul X Y 0 (1 : Matrix (A × B) (A × B) ℂ) R
  rw [map_one, Matrix.one_mul, zero_sub, sub_zero, JointAreaLaws.cp_one, JointAreaLaws.cp_one,
    Matrix.mul_one, ← JointAreaLaws.right_mat, JointAreaLaws.cp_inverse_l hs, Matrix.one_mul,
    trace_matPtrace2, trace_mul_comm] at h
  exact h

theorem ell_zero_one (hX : X.Faithful) (hXY : (right X).mat = (left Y).mat) : ell X Y 0 1 = 1 := by
  have := ell_zero_onAB hX hXY 1
  simpa using this

/-- The function of Eq. (127), reflected to `z ↦ 1 - z`. -/
def witness (X : State (A × B)) (Y : State (B × C)) (σ : State ((A × B) × C)) (z : ℂ) : ℂ :=
  ell X Y z (cp σ z)

variable {σ : State ((A × B) × C)}

theorem witness_zero (hX : X.Faithful) (hσ : σ.Faithful) (hXY : (right X).mat = (left Y).mat) :
    witness X Y σ 0 = 1 := by
  rw [witness, JointAreaLaws.cp_full _ hσ, ell_zero_one hX hXY]

/-- **Eq. (128)**: the derivative of the strip function. -/
theorem hasDerivAt_witness (hX : X.Faithful) (hY : Y.Faithful) (hσ : σ.Faithful)
    (hXY : (right X).mat = (left Y).mat) :
    HasDerivAt (witness X Y σ) ((right X).mean ((right X).eval Real.log) - X.mean (X.eval Real.log) +
      ell X Y 0 (σ.eval Real.log) - Y.mean (Y.eval Real.log)) 0 := by
  have hs : (right X).Faithful := ThermalSeparability.faithful_right hX
  have hm : HasDerivAt (fun z => midAB A (cp (right X) (z - 1)))
      (midAB A (cp (right X) (-1) * (right X).eval Real.log)) 0 := by
    have e := (JointAreaLaws.cp_deriv hs ((0 : ℂ) - 1)).scomp 0 ((hasDerivAt_id' (0 : ℂ)).sub_const 1)
    simpa only [Function.comp_def, zero_sub, one_smul] using JointAreaLaws.alg_deriv (midAB A) e
  have hl : HasDerivAt (fun z => cp X (1 - z)) (-(X.mat * X.eval Real.log)) 0 := by
    have e := (JointAreaLaws.cp_deriv hX (1 - (0 : ℂ))).scomp 0 ((hasDerivAt_id' (0 : ℂ)).const_sub 1)
    simpa only [Function.comp_def, sub_zero, JointAreaLaws.cp_one, neg_smul, one_smul] using e
  have hr : HasDerivAt (fun z => onBC A (cp Y (1 - z))) (-(onBC A (Y.eval Real.log) * onBC A Y.mat)) 0 := by
    have e := (JointAreaLaws.cp_deriv' hY (1 - (0 : ℂ))).scomp 0 ((hasDerivAt_id' (0 : ℂ)).const_sub 1)
    simpa only [Function.comp_def, sub_zero, JointAreaLaws.cp_one, neg_smul, one_smul, map_neg,
      map_mul] using JointAreaLaws.alg_deriv (onBC A) e
  have hσ' : HasDerivAt (cp σ) (σ.eval Real.log) 0 := by
    simpa only [JointAreaLaws.cp_full _ hσ, one_mul] using JointAreaLaws.cp_deriv hσ 0
  have h := JointAreaLaws.trace_deriv (((JointAreaLaws.alg_deriv (onAB C) (hm.mul hl)).mul hσ').mul hr)
  refine h.congr_deriv ?_
  -- the four terms
  have t1 : trace (onAB C (midAB A (cp (right X) (-1) * (right X).eval Real.log) * X.mat) *
      onBC A Y.mat) = (right X).mean ((right X).eval Real.log) := by
    rw [trace_onAB_mul_onBC, restrict_midAB_mul, ← JointAreaLaws.right_mat, ← JointAreaLaws.left_mat,
      ← hXY, trace_mul_cycle, ← Matrix.mul_assoc, JointAreaLaws.cp_inverse_r hs, Matrix.one_mul,
      trace_mul_comm]
    rfl
  have t2 := ell_zero_onAB hX hXY (X.eval Real.log)
  have t4 := ell_zero_onBC (Y := Y) hX (Y.eval Real.log)
  simp only [ell, zero_sub, sub_zero, JointAreaLaws.cp_one] at t2 t4 ⊢
  simp only [Pi.mul_apply, zero_sub, sub_zero, JointAreaLaws.cp_one, JointAreaLaws.cp_full _ hσ,
    Matrix.mul_one, Matrix.add_mul, map_add, Matrix.mul_neg, Matrix.neg_mul, map_neg, trace_add,
    trace_neg]
  rw [t1, ← t2, ← t4]
  simp only [map_mul, Matrix.mul_assoc]
  ring

theorem differentiable_witness (hX : X.Faithful) (hY : Y.Faithful) (hσ : σ.Faithful) :
    Differentiable ℂ (witness X Y σ) := by
  have hs : (right X).Faithful := ThermalSeparability.faithful_right hX
  intro z
  have hm := JointAreaLaws.alg_deriv (midAB A)
    ((JointAreaLaws.cp_deriv hs (z - 1)).scomp z ((hasDerivAt_id' z).sub_const 1))
  have hl := (JointAreaLaws.cp_deriv hX (1 - z)).scomp z ((hasDerivAt_id' z).const_sub 1)
  have hr := JointAreaLaws.alg_deriv (onBC A)
    ((JointAreaLaws.cp_deriv hY (1 - z)).scomp z ((hasDerivAt_id' z).const_sub 1))
  exact (JointAreaLaws.trace_deriv (((JointAreaLaws.alg_deriv (onAB C) (hm.mul hl)).mul
    (JointAreaLaws.cp_deriv hσ z)).mul hr)).differentiableAt

/-- Complex powers of a faithful state are bounded on vertical strips. -/
theorem exists_norm_cp_le {n : Type} [Fintype n] [DecidableEq n] {ρ : State n} (h : ρ.Faithful) (T : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ z : ℂ, |z.re| ≤ T → ‖cp ρ z‖ ≤ N := by
  have hc : Continuous fun x : ℝ => cp ρ (x : ℂ) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (JointAreaLaws.cp_deriv h (x : ℂ)).continuousAt.comp Complex.continuous_ofReal.continuousAt
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max N 0, le_max_right _ _, fun z hz => ?_⟩
  have e : cp ρ z = cp ρ (z.re : ℂ) * cp ρ (z.im * Complex.I) := by
    rw [JointAreaLaws.cp_mul, Complex.re_add_im]
  rw [e]
  refine (norm_mul_le _ _).trans ?_
  have h1 : ‖cp ρ (z.im * Complex.I)‖ ≤ 1 := norm_unitary_le (JointAreaLaws.cp_unitary _ h _)
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans
    ((hN z.re (abs_le.mp hz)).trans (le_max_left _ _))

theorem exists_norm_witness_le (hX : X.Faithful) (hY : Y.Faithful) (hσ : σ.Faithful) :
    ∃ N : ℝ, ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → ‖witness X Y σ z‖ ≤ N := by
  have hs : (right X).Faithful := ThermalSeparability.faithful_right hX
  obtain ⟨N1, h1, b1⟩ := exists_norm_cp_le hs 2
  obtain ⟨N2, h2, b2⟩ := exists_norm_cp_le hX 2
  obtain ⟨N3, h3, b3⟩ := exists_norm_cp_le hσ 2
  obtain ⟨N4, h4, b4⟩ := exists_norm_cp_le hY 2
  refine ⟨Fintype.card ((A × B) × C) * (N1 * N2 * N3 * N4), fun z hz hz' => ?_⟩
  have c1 : |(z - 1).re| ≤ 2 := by rw [abs_le]; simp; constructor <;> linarith
  have c2 : |(1 - z).re| ≤ 2 := by rw [abs_le]; simp; constructor <;> linarith
  have c3 : |z.re| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  refine (JointAreaLaws.trace_op _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ ((Gibbs.embed_norm _ _).trans (b4 _ c2))
    (norm_nonneg _) (by positivity))
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ (b3 _ c3) (norm_nonneg _) (by positivity))
  refine (Gibbs.embed_norm _ _).trans ((norm_mul_le _ _).trans (mul_le_mul ?_ (b2 _ c2)
    (norm_nonneg _) h1))
  exact (Gibbs.embed_norm _ _).trans (b1 _ c1)


/-! ### The algebras on `AB` and on `BC` -/

variable (A B C) in
/-- The algebra of the operators `L ⊗ 1`, for `L` on `AB`. -/
abbrev algAB : Subalgebra ℂ (Matrix ((A × B) × C) ((A × B) × C) ℂ) :=
  (onAB (A := A) (B := B) C).toAlgHom.range

variable (A B C) in
/-- The algebra of the operators `1 ⊗ R`, for `R` on `BC`. -/
abbrev algBC : Subalgebra ℂ (Matrix ((A × B) × C) ((A × B) × C) ℂ) :=
  (onBC (B := B) (C := C) A).toAlgHom.range

theorem onAB_mem (L : Matrix (A × B) (A × B) ℂ) : onAB C L ∈ algAB A B C := ⟨L, rfl⟩

theorem onBC_mem (R : Matrix (B × C) (B × C) ℂ) : onBC A R ∈ algBC A B C := ⟨R, rfl⟩

theorem onAB_mul_onBC_one (L : Matrix (A × B) (A × B) ℂ) (M : Matrix C C ℂ) :
    onAB C L * onBC A ((1 : Matrix B B ℂ) ⊗ₖ M) = L ⊗ₖ M := by
  have h : onBC A ((1 : Matrix B B ℂ) ⊗ₖ M) = (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ M := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    rw [onBC_apply, kroneckerMap_apply, kroneckerMap_apply]
    simp only [one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [h, onAB_eq, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem orderedSpan_onAB_onBC : OrderedSpan (algAB A B C) (algBC A B C) := by
  intro W
  obtain ⟨L, R, e, -, -⟩ := JointAreaLaws.schmidt_decomposition W
  refine ⟨_, _, inferInstance, fun i => onAB C (L i), fun i => onBC A ((1 : Matrix B B ℂ) ⊗ₖ R i),
    fun i => ⟨L i, rfl⟩, fun i => ⟨_, rfl⟩, ?_, rfl⟩
  simp only [onAB_mul_onBC_one]
  exact e

theorem norm_onAB [Nonempty C] (L : Matrix (A × B) (A × B) ℂ) : ‖onAB C L‖ = ‖L‖ := by
  refine (norm_starAlgHom_le _ _).antisymm ?_
  obtain ⟨c⟩ := ‹Nonempty C›
  have h := norm_submatrix_le (onAB C L) (f := fun i : A × B => (i, c)) (g := fun i : A × B => (i, c))
    (fun i j h => (Prod.mk.inj h).1) (fun i j h => (Prod.mk.inj h).1)
  have e : (onAB C L).submatrix (fun i : A × B => (i, c)) (fun i : A × B => (i, c)) = L := by
    ext i j; rw [submatrix_apply, onAB_apply, if_pos rfl]
  rwa [e] at h

theorem norm_onBC [Nonempty A] (R : Matrix (B × C) (B × C) ℂ) : ‖onBC A R‖ = ‖R‖ := by
  refine (norm_starAlgHom_le _ _).antisymm ?_
  obtain ⟨a⟩ := ‹Nonempty A›
  have hf : Function.Injective fun i : B × C => ((a, i.1), i.2) := fun i j h => by
    simpa [Prod.ext_iff] using h
  have h := norm_submatrix_le (onBC A R) hf hf
  have e : (onBC A R).submatrix (fun i : B × C => ((a, i.1), i.2)) (fun i : B × C => ((a, i.1), i.2)) =
      R := by
    ext ⟨b, c⟩ ⟨b', c'⟩; rw [submatrix_apply, onBC_apply, if_pos rfl]
  rwa [e] at h

end PressureIntegral
open PressureIntegral

/-! ### The free entropy, the pressure and the ordered norm -/

/-- `P(K) = log Tr e^{-K}`. -/
def pressure {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) : ℝ :=
  Real.log (trace (NormedSpace.exp (-K))).re

/-- **Eq. (124).** `F_K(X, Y) = S(X) + S(Y) - S(s₀) - Tr K_AB X - Tr K_BC Y`, for `K = K_AB + K_BC` and two
states `X` on `AB` and `Y` on `BC` with the same reduction `s₀` to `B`. -/
def freeValue (KL : Matrix (A × B) (A × B) ℂ) (KR : Matrix (B × C) (B × C) ℂ) (X : State (A × B))
    (Y : State (B × C)) : ℝ :=
  S X + S Y - S (right X) - (X.mean KL).re - (Y.mean KR).re

/-- **Eq. (125).** The infimum of `∑ ‖L j‖ ‖R j‖` over the finite decompositions `W = ∑ L j * R j` with
`L j` on `AB` and `R j` on `BC`. -/
def nu (W : Matrix ((A × B) × C) ((A × B) × C) ℂ) : ℝ :=
  sInf {c | ∃ (J : Type) (_ : Fintype J) (L : J → Matrix (A × B) (A × B) ℂ)
    (R : J → Matrix (B × C) (B × C) ℂ),
    W = ∑ j, onAB C (L j) * onBC A (R j) ∧ c = ∑ j, ‖L j‖ * ‖R j‖}

theorem nu_eq_orderedNorm [Nonempty A] [Nonempty C] (W : Matrix ((A × B) × C) ((A × B) × C) ℂ) :
    nu W = orderedNorm (algAB A B C) (algBC A B C) W := by
  unfold nu orderedNorm orderedCosts
  congr 1
  ext c
  constructor
  · rintro ⟨J, _, L, R, e, rfl⟩
    exact ⟨J, inferInstance, fun j => onAB C (L j), fun j => onBC A (R j), fun j => ⟨L j, rfl⟩,
      fun j => ⟨R j, rfl⟩, e, by simp only [norm_onAB, norm_onBC]⟩
  · rintro ⟨J, _, L, R, hL, hR, e, rfl⟩
    choose L' hL' using hL
    choose R' hR' using hR
    have h1 : ∀ j, onAB C (L' j) = L j := hL'
    have h2 : ∀ j, onBC A (R' j) = R j := hR'
    refine ⟨J, inferInstance, L', R', by simp only [h1, h2]; exact e, ?_⟩
    simp only [← h1, ← h2, norm_onAB, norm_onBC]

/-- Every operator has a finite ordered decomposition, so `ν` is an infimum over a nonempty set. -/
theorem exists_ordered_decomposition (W : Matrix ((A × B) × C) ((A × B) × C) ℂ) :
    ∃ (J : Type) (_ : Fintype J)
    (L : J → Matrix (A × B) (A × B) ℂ) (R : J → Matrix (B × C) (B × C) ℂ),
    W = ∑ j, onAB C (L j) * onBC A (R j) := by
  obtain ⟨c, J, _, L, R, hL, hR, e, -⟩ := orderedSpan_onAB_onBC W
  choose L' hL' using hL
  choose R' hR' using hR
  have h1 : ∀ j, onAB C (L' j) = L j := hL'
  have h2 : ∀ j, onBC A (R' j) = R j := hR'
  exact ⟨J, inferInstance, L', R', by simp only [h1, h2]; exact e⟩

section NuFacts
variable [Nonempty A] [Nonempty C] (W W' : Matrix ((A × B) × C) ((A × B) × C) ℂ)

theorem nu_sum_mul_le {J : Type} [Fintype J] (L : J → Matrix (A × B) (A × B) ℂ)
    (R : J → Matrix (B × C) (B × C) ℂ) :
    nu (∑ j, onAB C (L j) * onBC A (R j)) ≤ ∑ j, ‖L j‖ * ‖R j‖ := by
  rw [nu_eq_orderedNorm]
  refine (orderedNorm_sum_mul_le (fun j => onAB_mem (L j)) fun j => onBC_mem (R j)).trans_eq ?_
  simp only [norm_onAB, norm_onBC]

theorem nu_nonneg : 0 ≤ nu W := by
  rw [nu_eq_orderedNorm]; exact orderedNorm_nonneg _ _ _

theorem norm_le_nu : ‖W‖ ≤ nu W := by
  rw [nu_eq_orderedNorm]; exact norm_le_orderedNorm orderedSpan_onAB_onBC W

theorem nu_add_le : nu (W + W') ≤ nu W + nu W' := by
  simp only [nu_eq_orderedNorm]; exact orderedNorm_add_le orderedSpan_onAB_onBC W W'

theorem nu_smul (a : ℂ) : nu (a • W) = ‖a‖ * nu W := by
  simp only [nu_eq_orderedNorm]; exact orderedNorm_smul orderedSpan_onAB_onBC a W

/-- Operators on `AB` are absorbed on the left. -/
theorem nu_onAB_mul_le (L : Matrix (A × B) (A × B) ℂ) : nu (onAB C L * W) ≤ ‖L‖ * nu W := by
  simp only [nu_eq_orderedNorm]
  rw [← norm_onAB (C := C) L]
  exact orderedNorm_mul_left_le orderedSpan_onAB_onBC (onAB_mem L) W

/-- Operators on `BC` are absorbed on the right. -/
theorem nu_mul_onBC_le (R : Matrix (B × C) (B × C) ℂ) : nu (W * onBC A R) ≤ nu W * ‖R‖ := by
  simp only [nu_eq_orderedNorm]
  rw [← norm_onBC (A := A) R]
  exact orderedNorm_mul_right_le orderedSpan_onAB_onBC (onBC_mem R) W

theorem continuous_nu : Continuous (nu (A := A) (B := B) (C := C)) := by
  have h : (nu : Matrix ((A × B) × C) ((A × B) × C) ℂ → ℝ) =
      orderedNorm (algAB A B C) (algBC A B C) := funext nu_eq_orderedNorm
  rw [h]
  exact continuous_orderedNorm orderedSpan_onAB_onBC

end NuFacts

namespace PressureIntegral
variable {X : State (A × B)} {Y : State (B × C)}

/-- **Eq. (133).** -/
theorem norm_ell_le_nu (hX : X.Faithful) (hXY : (right X).mat = (left Y).mat) (t : ℝ)
    (W : Matrix ((A × B) × C) ((A × B) × C) ℂ) : ‖ell X Y (t * Complex.I) W‖ ≤ nu W := by
  haveI : Nonempty A := (ThermalSeparability.nonempty_state X).map Prod.fst
  haveI : Nonempty C := (ThermalSeparability.nonempty_state Y).map Prod.snd
  rw [nu_eq_orderedNorm]
  refine le_csInf (orderedSpan_onAB_onBC W) ?_
  rintro c ⟨J, _, L, R, hL, hR, rfl, rfl⟩
  choose L' hL' using hL
  choose R' hR' using hR
  have h1 : ∀ j, onAB C (L' j) = L j := hL'
  have h2 : ∀ j, onBC A (R' j) = R j := hR'
  rw [ell_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← h1, ← h2, norm_onAB, norm_onBC]
  exact norm_ell_mul_le hX hXY _ _ t

end PressureIntegral

section Main
variable {KL : Matrix (A × B) (A × B) ℂ} {KR : Matrix (B × C) (B × C) ℂ}

theorem PressureIntegral.isHermitian_total (hL : KL.IsHermitian) (hR : KR.IsHermitian) :
    (onAB C KL + onBC A KR).IsHermitian :=
  (Gibbs.embed_hermitian _ hL).add (Gibbs.embed_hermitian _ hR)

/-- The ordered norm of a unitary is at least one, and its logarithm is quadratic at time zero. -/
theorem PressureIntegral.exists_log_nu_le [Nonempty A] [Nonempty B] [Nonempty C] (hL : KL.IsHermitian)
    (hR : KR.IsHermitian) :
    (∀ t : ℝ, 1 ≤ nu (NormedSpace.exp (-(Complex.I * t) • (onAB C KL + onBC A KR)))) ∧
    (∃ M, ∀ t : ℝ, Real.log (nu (NormedSpace.exp (-(Complex.I * t) • (onAB C KL + onBC A KR)))) ≤ M) ∧
    (∃ Λ, ∀ s t : ℝ, |Real.log (nu (NormedSpace.exp (-(Complex.I * s) • (onAB C KL + onBC A KR)))) -
      Real.log (nu (NormedSpace.exp (-(Complex.I * t) • (onAB C KL + onBC A KR))))| ≤ Λ * |s - t|) ∧
    ∃ D, ∀ t : ℝ, Real.log (nu (NormedSpace.exp (-(Complex.I * t) • (onAB C KL + onBC A KR)))) ≤
      D * t ^ 2 := by
  have hK := isHermitian_total (C := C) hL hR
  have hspan := orderedSpan_onAB_onBC (A := A) (B := B) (C := C)
  obtain ⟨M, hM1, hM⟩ := exists_orderedNorm_le hspan
  obtain ⟨D, hD0, hD⟩ := exists_orderedNorm_exp_le hspan (KL := onAB C KL) (KR := onBC A KR)
    ⟨KL, rfl⟩ ⟨KR, rfl⟩ (Gibbs.embed_hermitian _ hL) (Gibbs.embed_hermitian _ hR)
  simp only [nu_eq_orderedNorm]
  set U : ℝ → Matrix ((A × B) × C) ((A × B) × C) ℂ := fun t =>
    NormedSpace.exp (-(Complex.I * t) • (onAB C KL + onBC A KR))
  have hU : ∀ t, ‖U t‖ = 1 := fun t => CStarRing.norm_of_mem_unitary (exp_neg_I_smul_mem_unitary hK t)
  have h1 : ∀ t, 1 ≤ orderedNorm (algAB A B C) (algBC A B C) (U t) := fun t =>
    (hU t).symm.trans_le (norm_le_orderedNorm hspan (U t))
  refine ⟨h1, ⟨Real.log M, fun t => ?_⟩, ⟨M * ‖onAB C KL + onBC A KR‖, fun s t => ?_⟩, D, fun t => ?_⟩
  · refine Real.log_le_log (zero_lt_one.trans_le (h1 t)) ((hM (U t)).trans_eq ?_)
    rw [hU, mul_one]
  · have key : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → Real.log x - Real.log y ≤ |x - y| := by
      intro x y hx hy
      have hy0 : 0 < y := by linarith
      have hx0 : 0 < x := by linarith
      rw [← Real.log_div hx0.ne' hy0.ne']
      have h2 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
      refine h2.trans ?_
      rw [div_sub_one hy0.ne', div_le_iff₀ hy0]
      nlinarith [le_abs_self (x - y), abs_nonneg (x - y)]
    have h3 : |Real.log (orderedNorm (algAB A B C) (algBC A B C) (U s)) -
        Real.log (orderedNorm (algAB A B C) (algBC A B C) (U t))| ≤
        |orderedNorm (algAB A B C) (algBC A B C) (U s) - orderedNorm (algAB A B C) (algBC A B C) (U t)| := by
      rw [abs_le]
      constructor
      · have := key _ _ (h1 t) (h1 s)
        rw [abs_sub_comm] at this; linarith
      · exact key _ _ (h1 s) (h1 t)
    refine h3.trans ((abs_orderedNorm_sub_le hspan _ _).trans ((hM _).trans ?_))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_exp_sub_exp_le hK s t) (by linarith)
  · refine (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (h1 t))).trans ?_
    linarith [hD t]

/-- The integrand of Eq. (126) is integrable, including at time zero. -/
theorem integrable_log_nu [Nonempty A] [Nonempty B] [Nonempty C] (hL : KL.IsHermitian)
    (hR : KR.IsHermitian) : MeasureTheory.Integrable fun t : ℝ =>
      Real.log (nu (NormedSpace.exp (-(Complex.I * t) • (onAB C KL + onBC A KR)))) /
        Real.sinh (Real.pi * t / 2) ^ 2 := by
  obtain ⟨h1, -, ⟨Λ, hΛ⟩, D, hD⟩ := exists_log_nu_le (C := C) hL hR
  refine integrable_div_sinh_sq ?_ (C := D) fun t => ?_
  · refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Λ) fun s t => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]
    exact (hΛ s t).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))
  · rw [abs_of_nonneg (Real.log_nonneg (h1 t))]
    exact hD t

theorem PressureIntegral.pressure_integral_of_faithful {X : State (A × B)} {Y : State (B × C)}
    (hX : X.Faithful) (hY : Y.Faithful) (hXY : (right X).mat = (left Y).mat) (hL : KL.IsHermitian)
    (hR : KR.IsHermitian) :
    freeValue KL KR X Y - pressure (onAB C KL + onBC A KR) ≤
      Real.pi / 4 * ∫ t : ℝ,
        Real.log (nu (NormedSpace.exp (-(Complex.I * t) • (onAB C KL + onBC A KR)))) /
          Real.sinh (Real.pi * t / 2) ^ 2 := by
  haveI : Nonempty A := (ThermalSeparability.nonempty_state X).map Prod.fst
  haveI : Nonempty B := (ThermalSeparability.nonempty_state X).map Prod.snd
  haveI : Nonempty C := (ThermalSeparability.nonempty_state Y).map Prod.snd
  have hK := isHermitian_total (C := C) hL hR
  obtain ⟨h1, ⟨M, hM⟩, ⟨Λ, hΛ⟩, D, hD⟩ := exists_log_nu_le (C := C) hL hR
  have hint := integrable_log_nu (C := C) hL hR
  set E : Energy ((A × B) × C) := Energy.ofHermitian _ hK with hE
  have hEm : E.mat = onAB C KL + onBC A KR := Energy.ofHermitian_mat _ hK
  have hσ : E.gibbs.Faithful := E.faithful
  obtain ⟨N, hN⟩ := exists_norm_witness_le hX hY hσ
  have hcont : Continuous fun t : ℝ =>
      Real.log (nu (NormedSpace.exp (-(Complex.I * t) • (onAB C KL + onBC A KR)))) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Λ) fun s t => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]
    exact (hΛ s t).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))
  have h := deriv_re_le (differentiable_witness hX hY hσ) hN hcont
    (fun t => Real.log_nonneg (h1 t)) hM hΛ (fun t => ?_) (fun t => ?_) (witness_zero hX hσ hXY)
    (hasDerivAt_witness hX hY hσ hXY) hint
  · refine le_trans (le_of_eq ?_) h
    have e1 : ell X Y 0 (E.gibbs.eval Real.log) = -X.mean KL - Y.mean KR - (Real.log E.Z : ℂ) := by
      have e2 : E.gibbs.eval Real.log = (-1 : ℂ) • onAB C KL + (-1 : ℂ) • onBC A KR +
          (-(Real.log E.Z : ℂ)) • 1 := by
        rw [E.log_matrix, hEm]
        simp only [neg_smul, one_smul]
        abel
      have e3 : ∀ V W : Matrix ((A × B) × C) ((A × B) × C) ℂ,
          ell X Y 0 (V + W) = ell X Y 0 V + ell X Y 0 W := fun V W => by
        simp only [ell, Matrix.mul_add, Matrix.add_mul, trace_add]
      rw [e2, e3, e3, ell_smul, ell_smul, ell_smul, ell_zero_onAB hX hXY, ell_zero_onBC hX,
        ell_zero_one hX hXY]
      ring
    have e4 : pressure (onAB C KL + onBC A KR) = Real.log E.Z := by
      have := E.partition_mat
      rw [Gibbs.partition, hEm] at this
      rw [pressure, this, Complex.ofReal_re]
    rw [e1, e4, freeValue]
    simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re, State.log_self, S]
    ring
  · rw [Real.exp_log (zero_lt_one.trans_le (h1 t))]
    have e1 : cp E.gibbs (t * Complex.I) = Complex.exp (-(Real.log E.Z * (t * Complex.I))) •
        NormedSpace.exp (-(Complex.I * t) • (onAB C KL + onBC A KR)) := by
      rw [JointAreaLaws.cp_from_heat, JointAreaLaws.heat, hEm, mul_comm (t : ℂ)]
    have e2 : ‖Complex.exp (-(Real.log E.Z * (t * Complex.I)))‖ = 1 := by
      rw [show -(Real.log E.Z * (t * Complex.I) : ℂ) = ((-(Real.log E.Z * t) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [witness, e1, ell_smul, norm_mul, e2, one_mul]
    exact norm_ell_le_nu hX hXY t _
  · refine (norm_ell_right_le hX hY t _).trans ?_
    have e : (1 + t * Complex.I).re = 1 := by simp
    have h2 := (JointAreaLaws.unitBall_iff _ _).mp
      (JointAreaLaws.cp_ball E.gibbs (zero_le_one.trans_eq e.symm))
    rwa [e, JointAreaLaws.sx_one] at h2

/-- Depolarization commutes with both reductions to `B`. -/
theorem PressureIntegral.right_regular (X : State (A × B)) [Nonempty A] [Nonempty B] (n : ℕ) :
    (right (JointAreaLaws.regular X n)).mat = (JointAreaLaws.regular (right X) n).mat := by
  rw [JointAreaLaws.right_mat, JointAreaLaws.regular_mat, JointAreaLaws.regular_mat, JointAreaLaws.mix,
    JointAreaLaws.mix, matPtrace1_add, matPtrace1_smul, matPtrace1_smul, matPtrace1_one, smul_smul,
    JointAreaLaws.right_mat, Fintype.card_prod]
  congr 2
  push_cast
  field_simp

theorem PressureIntegral.left_regular (Y : State (B × C)) [Nonempty B] [Nonempty C] (n : ℕ) :
    (left (JointAreaLaws.regular Y n)).mat = (JointAreaLaws.regular (left Y) n).mat := by
  rw [JointAreaLaws.left_mat, JointAreaLaws.regular_mat, JointAreaLaws.regular_mat, JointAreaLaws.mix,
    JointAreaLaws.mix, matPtrace2_add, matPtrace2_smul, matPtrace2_smul, matPtrace2_one, smul_smul,
    JointAreaLaws.left_mat, Fintype.card_prod]
  congr 2
  push_cast
  field_simp

/-- **Lemma 7 (pressure integral), Eq. (126).** For arbitrary Hermitian `K = K_AB + K_BC` and two states
`X` on `AB` and `Y` on `BC` with the same reduction to `B`,
`F_K(X, Y) - P(K) ≤ (π/4) ∫ log ν(e^{-itK}) / sinh²(πt/2) dt`.
No joint extension of `X` and `Y` is assumed. The integrand is integrable by `integrable_log_nu`. -/
theorem pressure_integral (hL : KL.IsHermitian) (hR : KR.IsHermitian) (X : State (A × B))
    (Y : State (B × C)) (hXY : (right X).mat = (left Y).mat) :
    freeValue KL KR X Y - pressure (onAB C KL + onBC A KR) ≤
      Real.pi / 4 * ∫ t : ℝ,
        Real.log (nu (NormedSpace.exp (-(Complex.I * t) • (onAB C KL + onBC A KR)))) /
          Real.sinh (Real.pi * t / 2) ^ 2 := by
  haveI : Nonempty A := (ThermalSeparability.nonempty_state X).map Prod.fst
  haveI : Nonempty B := (ThermalSeparability.nonempty_state X).map Prod.snd
  haveI : Nonempty C := (ThermalSeparability.nonempty_state Y).map Prod.snd
  have h : ∀ n, freeValue KL KR (JointAreaLaws.regular X n) (JointAreaLaws.regular Y n) -
      pressure (onAB C KL + onBC A KR) ≤ Real.pi / 4 * ∫ t : ℝ,
        Real.log (nu (NormedSpace.exp (-(Complex.I * t) • (onAB C KL + onBC A KR)))) /
          Real.sinh (Real.pi * t / 2) ^ 2 := fun n => by
    refine pressure_integral_of_faithful ?_ ?_ ?_ hL hR
    · exact fun i => (JointAreaLaws.mix_pd X n).eigenvalues_pos i
    · exact fun i => (JointAreaLaws.mix_pd Y n).eigenvalues_pos i
    · rw [right_regular, left_regular, JointAreaLaws.regular_mat, JointAreaLaws.regular_mat,
        JointAreaLaws.mix, JointAreaLaws.mix, hXY]
  have hlim : Filter.Tendsto (fun n => freeValue KL KR (JointAreaLaws.regular X n)
      (JointAreaLaws.regular Y n) - pressure (onAB C KL + onBC A KR)) Filter.atTop
      (nhds (freeValue KL KR X Y - pressure (onAB C KL + onBC A KR))) := by
    have h3 : Filter.Tendsto (fun n => S (right (JointAreaLaws.regular X n))) Filter.atTop
        (nhds (S (right X))) :=
      (JointAreaLaws.regular_entropy (right X)).congr fun n =>
        JointAreaLaws.S_congr (right_regular X n).symm
    exact ((((((JointAreaLaws.regular_entropy X).add (JointAreaLaws.regular_entropy Y)).sub h3).sub
      (JointAreaLaws.regular_mean X KL)).sub (JointAreaLaws.regular_mean Y KR)).sub_const _)
  exact le_of_tendsto' hlim h

/-- The pressure integral for a majorant of `log ν(e^{-itK})`. -/
theorem pressure_le_of_log_nu_le (hL : KL.IsHermitian) (hR : KR.IsHermitian) (X : State (A × B))
    (Y : State (B × C)) (hXY : (right X).mat = (left Y).mat) {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, Real.log (nu (NormedSpace.exp (-(Complex.I * t) • (onAB C KL + onBC A KR)))) ≤ g t)
    (hint : MeasureTheory.Integrable fun t => g t / Real.sinh (Real.pi * t / 2) ^ 2) :
    freeValue KL KR X Y - pressure (onAB C KL + onBC A KR) ≤
      Real.pi / 4 * ∫ t : ℝ, g t / Real.sinh (Real.pi * t / 2) ^ 2 := by
  haveI : Nonempty A := (ThermalSeparability.nonempty_state X).map Prod.fst
  haveI : Nonempty B := (ThermalSeparability.nonempty_state X).map Prod.snd
  haveI : Nonempty C := (ThermalSeparability.nonempty_state Y).map Prod.snd
  refine (pressure_integral hL hR X Y hXY).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact MeasureTheory.integral_mono (integrable_log_nu hL hR) hint fun t =>
    div_le_div_of_nonneg_right (hg t) (sq_nonneg _)

/-- The pressure integral for a majorant that is quadratic up to an exponential factor. -/
theorem pressure_le_of_quadratic (hL : KL.IsHermitian) (hR : KR.IsHermitian) (X : State (A × B))
    (Y : State (B × C)) (hXY : (right X).mat = (left Y).mat) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ t : ℝ, Real.log (nu (NormedSpace.exp (-(Complex.I * t) • (onAB C KL + onBC A KR)))) ≤
      D * t ^ 2 * Real.exp (Real.pi / 4 * |t|)) :
    freeValue KL KR X Y - pressure (onAB C KL + onBC A KR) ≤ 6 * D :=
  (pressure_le_of_log_nu_le hL hR X Y hXY h (integral_majorant_le hD).1).trans
    (integral_majorant_le hD).2

/-- The pressure integral for a bound with two regimes, as in Eq. (388): quadratic with a small constant
`a` up to the time `T`, and linear with an arbitrary slope `b` after it. -/
theorem pressure_le_of_two_regimes (hL : KL.IsHermitian) (hR : KR.IsHermitian) (X : State (A × B))
    (Y : State (B × C)) (hXY : (right X).mat = (left Y).mat) {a b T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hT : 0 < T)
    (h1 : ∀ t : ℝ, |t| ≤ T →
      Real.log (nu (NormedSpace.exp (-(Complex.I * t) • (onAB C KL + onBC A KR)))) ≤ a * t ^ 2)
    (h2 : ∀ t : ℝ, T < |t| →
      Real.log (nu (NormedSpace.exp (-(Complex.I * t) • (onAB C KL + onBC A KR)))) ≤ b * |t|) :
    freeValue KL KR X Y - pressure (onAB C KL + onBC A KR) ≤
      6 * (a + b / T * Real.exp (-(Real.pi / 4 * T))) := by
  refine pressure_le_of_quadratic hL hR X Y hXY (by positivity) fun t => ?_
  have hp := Real.pi_pos
  have he : 1 ≤ Real.exp (Real.pi / 4 * |t|) := Real.one_le_exp (by positivity)
  rcases le_or_gt |t| T with ht | ht
  · refine (h1 t ht).trans ?_
    calc a * t ^ 2 = a * t ^ 2 * 1 := (mul_one _).symm
      _ ≤ (a + b / T * Real.exp (-(Real.pi / 4 * T))) * t ^ 2 * Real.exp (Real.pi / 4 * |t|) := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  · refine (h2 t ht).trans ?_
    calc b * |t| ≤ b * (t ^ 2 / T * Real.exp (-(Real.pi / 4 * T)) * Real.exp (Real.pi / 4 * |t|)) :=
          mul_le_mul_of_nonneg_left (abs_le_of_lt hT ht) hb
      _ = b / T * Real.exp (-(Real.pi / 4 * T)) * t ^ 2 * Real.exp (Real.pi / 4 * |t|) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left ha

/-- **The Gibbs identity.** For the marginals `X`, `Y` of the Gibbs state of `K = K_AB + K_BC` the difference
`F_K(X, Y) - P(K)` is the conditional mutual information `I(A : C | B)`. -/
theorem conditional_eq_freeValue_sub_pressure (hL : KL.IsHermitian) (hR : KR.IsHermitian)
    (ρ : State ((A × B) × C))
    (hρ : ρ.mat = (trace (NormedSpace.exp (-(onAB C KL + onBC A KR))))⁻¹ •
      NormedSpace.exp (-(onAB C KL + onBC A KR))) :
    ThermalSeparability.conditional ρ =
      freeValue KL KR (left ρ) (right (ThermalSeparability.ungroup ρ)) -
        pressure (onAB C KL + onBC A KR) := by
  haveI := ThermalSeparability.nonempty_state ρ
  have hK := isHermitian_total (C := C) hL hR
  set E : Energy ((A × B) × C) := Energy.ofHermitian _ hK with hE
  have hEm : E.mat = onAB C KL + onBC A KR := Energy.ofHermitian_mat _ hK
  have hZ : trace (NormedSpace.exp (-(onAB C KL + onBC A KR))) = (E.Z : ℂ) := by
    have := E.partition_mat
    rwa [Gibbs.partition, hEm] at this
  have hZ0 : (E.Z : ℂ) ≠ 0 := by exact_mod_cast E.Z_pos.ne'
  have hm : ρ.mat = E.gibbs.mat := by
    rw [hρ, hZ, ← hEm, ← E.boltzmann, smul_smul, inv_mul_cancel₀ hZ0, one_smul]
  have h1 := E.entropy_formula E.gibbs
  rw [State.entropy_self, hEm] at h1
  have h2 : (E.gibbs.mean (onAB C KL + onBC A KR)).re =
      ((left ρ).mean KL).re + ((right (ThermalSeparability.ungroup ρ)).mean KR).re := by
    have h3 : E.gibbs.mean (onAB C KL + onBC A KR) = ρ.mean (onAB C KL + onBC A KR) := by
      rw [State.mean, State.mean, hm]
    rw [h3, State.mean_add, Complex.add_re]
    congr 2
    · exact ThermalSeparability.mean_fst ρ KL
    · exact ThermalSeparability.mean_tail ρ KR
  have h4 : S ρ = -E.gibbs.negEntropy := JointAreaLaws.S_congr hm
  have h5 : pressure (onAB C KL + onBC A KR) = Real.log E.Z := by
    rw [pressure, hZ, Complex.ofReal_re]
  rw [ThermalSeparability.conditional, freeValue, h4, h5]
  linarith

end Main

end Tripartite

end GibbsDepth
