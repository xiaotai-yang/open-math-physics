import GibbsDepth.PolarLog
import GibbsDepth.BoundaryTest
import GibbsDepth.AlternatingSum
import GibbsDepth.FlowProducts
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order

/-!
# Proposition 9: moving a pressure correction

For a test `N = R²` and `S = e^{-K/2}` put `J = log(S N S)`. The pressure correction is
`B(K, N) = J + K`. If `K` is changed far away from the test, then `B` barely changes.

The paper differentiates the logarithm along a path of Hamiltonians. Here two Hamiltonians are compared
in one step. The entire function
`f(z) = e^{-izJ₁} e^{-izK₁} e^{izK₂} e^{izJ₂}`
has slope `-i (B(K₁, N) - B(K₂, N))` at the origin. On the lines `Im z = ± 1/2` it is `R Q R⁻¹` and
`R⁻¹ Q R` between unitaries, where `Q = e^{-itK₁} e^{itK₂}` is the evolution in the interaction picture.
This `Q` acts where the Hamiltonians differ, so it nearly commutes with the test, and the contour identity
for the slope gives the result.
-/

noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

open PolarLog EvoAux

/-! ### A slope estimate with damping -/

/-- The absolute constant of the slope estimate. -/
def slopeBound : ℝ := 200 * ‖Strip.slopeConst‖⁻¹

theorem slopeBound_pos : 0 < slopeBound := by
  have h2 : 0 < ‖Strip.slopeConst‖ := norm_pos_iff.mpr Strip.slopeConst_ne_zero
  unfold slopeBound; positivity

/-- An entire function whose values on the two edges of the strip nearly agree for times up to `T`, and
grow at most by a factor `e^Λ` afterwards, has a small slope at the origin. -/
theorem damped_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E}
    (hf : Differentiable ℂ f) {M T δ Λ : ℝ}
    (hb : ∀ x y : ℝ, |y| ≤ 1 / 2 → ‖f (x + y * Complex.I)‖ ≤ M) (h0 : ‖f 0‖ ≤ 1) (hT : 1 ≤ T)
    (hΛ : 0 ≤ Λ) (hTΛ : 2 * Λ ≤ Real.cosh T) (hδ : 0 ≤ δ)
    (small : ∀ t : ℝ, |t| ≤ T → ‖f (t + (1 / 2 : ℝ) * Complex.I) - f (t + (-(1 / 2) : ℝ) * Complex.I)‖ ≤ δ)
    (edge : ∀ t : ℝ, |t| ≤ T → ‖f (t + (-(1 / 2) : ℝ) * Complex.I)‖ ≤ 2)
    (up : ∀ t : ℝ, ‖f (t + (1 / 2 : ℝ) * Complex.I)‖ ≤ Real.exp Λ)
    (down : ∀ t : ℝ, ‖f (t + (-(1 / 2) : ℝ) * Complex.I)‖ ≤ Real.exp Λ) :
    ‖deriv f 0‖ ≤ slopeBound * (δ + Λ / Real.cosh T + Real.exp (-T)) := by
  have hcT : 0 < Real.cosh T := Real.cosh_pos T
  set η : ℝ := 2 * Λ / Real.cosh T with hη
  have hη0 : 0 ≤ η := div_nonneg (by linarith) hcT.le
  have hη1 : η ≤ 1 := (div_le_one hcT).mpr hTΛ
  have hηT : Λ ≤ 4 / 5 * (η * Real.cosh T) := by
    rw [hη, div_mul_cancel₀ _ hcT.ne']; linarith
  have hηΛ : η = 2 * (Λ / Real.cosh T) := by rw [hη]; ring
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 0 (by norm_num))
  set g : ℂ → E := fun z => damp η z • (f z - f 0) with hg
  have hgd : Differentiable ℂ g := (differentiable_damp η).smul (hf.sub_const _)
  have hg0 : g 0 = 0 := by simp [hg]
  have hgb : ∀ x y : ℝ, |y| ≤ 1 / 2 → ‖g (x + y * Complex.I)‖ ≤ Real.exp 1 * (M + 1) := by
    intro x y hy
    refine (norm_smul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_pos _).le)
    · refine (norm_damp_le hη0 x hy).trans (Real.exp_le_exp.mpr ?_)
      have : 0 ≤ η * Real.cosh x := mul_nonneg hη0 (Real.cosh_pos x).le
      linarith
    · exact (norm_sub_le _ _).trans (add_le_add (hb x y hy) h0)
  have hg1 : deriv g 0 = deriv f 0 := by
    have h1 := (differentiable_damp η 0).hasDerivAt
    have h2 := ((hf 0).hasDerivAt).sub_const (f 0)
    have h3 := (h1.smul h2).deriv
    have h4 : deriv g 0 = damp η 0 • deriv f 0 + deriv (damp η) 0 • (f 0 - f 0) := h3
    rw [h4, damp_zero, one_smul, deriv_damp_zero, zero_smul, add_zero]
  -- the jump across the strip
  have hy1 : |(1 / 2 : ℝ)| ≤ 1 / 2 := by rw [abs_of_pos (by norm_num)]
  have hy2 : |(-(1 / 2) : ℝ)| ≤ 1 / 2 := by rw [abs_neg, abs_of_pos (by norm_num)]
  have jump : ∀ t : ℝ,
      (|t| ≤ T → ‖g (t + (1 / 2 : ℝ) * Complex.I) - g (t + (-(1 / 2) : ℝ) * Complex.I)‖ ≤
        3 * δ + 9 * (η * |Real.sinh t|)) ∧
      (T < |t| → ‖g (t + (1 / 2 : ℝ) * Complex.I) - g (t + (-(1 / 2) : ℝ) * Complex.I)‖ ≤ 12) := by
    intro t
    have d1 := norm_damp_le hη0 t hy1
    have d2 := norm_damp_le hη0 t hy2
    have d3 := norm_damp_diff_le hη0 t
    have u1 := up t
    have u2 := down t
    have s1 := small t
    have s2 := edge t
    set zp := (t : ℂ) + (1 / 2 : ℝ) * Complex.I
    set zm := (t : ℂ) + (-(1 / 2) : ℝ) * Complex.I
    have hc : 0 < Real.cosh t := Real.cosh_pos t
    have hE : Real.exp (η - 4 / 5 * (η * Real.cosh t)) ≤ 3 := by
      refine le_trans (Real.exp_le_exp.mpr ?_) he3
      have : 0 ≤ η * Real.cosh t := by positivity
      linarith
    constructor
    · intro ht
      have b2 : ‖f zm - f 0‖ ≤ 3 := by
        calc _ ≤ ‖f zm‖ + ‖f 0‖ := norm_sub_le _ _
          _ ≤ 2 + 1 := add_le_add (s2 ht) h0
          _ = 3 := by norm_num
      have e : g zp - g zm = damp η zp • (f zp - f zm) + (damp η zp - damp η zm) • (f zm - f 0) := by
        simp only [hg, smul_sub, sub_smul]; abel
      rw [e]
      have hs : 0 ≤ η * |Real.sinh t| := by positivity
      calc _ ≤ ‖damp η zp‖ * ‖f zp - f zm‖ + ‖damp η zp - damp η zm‖ * ‖f zm - f 0‖ := by
            refine (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) (norm_smul_le _ _))
        _ ≤ 3 * δ + 3 * (η * |Real.sinh t|) * 3 := by
            refine add_le_add (mul_le_mul (d1.trans hE) (s1 ht) (norm_nonneg _) (by norm_num))
              (mul_le_mul (d3.trans (mul_le_mul_of_nonneg_right hE hs)) b2 (norm_nonneg _) (by positivity))
        _ = _ := by ring
    · intro ht
      have hΛ1 : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
      have b1 : ∀ z, ‖f z‖ ≤ Real.exp Λ → ‖f z - f 0‖ ≤ 2 * Real.exp Λ := by
        intro z hz
        calc _ ≤ ‖f z‖ + ‖f 0‖ := norm_sub_le _ _
          _ ≤ Real.exp Λ + 1 := add_le_add hz h0
          _ ≤ _ := by linarith
      have hF : Real.exp (η - 4 / 5 * (η * Real.cosh t)) * Real.exp Λ ≤ 3 := by
        rw [← Real.exp_add]
        refine le_trans (Real.exp_le_exp.mpr ?_) he3
        have h3 : Real.cosh T ≤ Real.cosh t := by
          rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith)]; exact ht.le
        have h4 := mul_le_mul_of_nonneg_left h3 hη0
        linarith
      calc _ ≤ ‖g zp‖ + ‖g zm‖ := norm_sub_le _ _
        _ ≤ Real.exp (η - 4 / 5 * (η * Real.cosh t)) * (2 * Real.exp Λ) +
            Real.exp (η - 4 / 5 * (η * Real.cosh t)) * (2 * Real.exp Λ) := by
            refine add_le_add ?_ ?_
            · exact (norm_smul_le _ _).trans (mul_le_mul d1 (b1 zp u1) (norm_nonneg _) (Real.exp_pos _).le)
            · exact (norm_smul_le _ _).trans (mul_le_mul d2 (b1 zm u2) (norm_nonneg _) (Real.exp_pos _).le)
        _ = 4 * (Real.exp (η - 4 / 5 * (η * Real.cosh t)) * Real.exp Λ) := by ring
        _ ≤ 4 * 3 := mul_le_mul_of_nonneg_left hF (by norm_num)
        _ = 12 := by norm_num
  -- integrate
  have hid := Strip.slope_identity hgd hgb hg0
  rw [hg1] at hid
  have hi3 := Strip.integrable_exp_abs
  have hbound : ∀ᵐ t : ℝ, ‖((Real.cosh (Real.pi * t) ^ 2 : ℝ) : ℂ)⁻¹ •
      (g (t + (1 / 2 : ℝ) * Complex.I) - g (t + (-(1 / 2) : ℝ) * Complex.I))‖ ≤
      (12 * δ + 36 * η + 96 * Real.exp (-T)) * Real.exp (-|t|) := by
    refine Eventually.of_forall fun t => ?_
    obtain ⟨j1, j2⟩ := jump t
    have q1 := Strip.cosh_ratio_le t
    have hS : 0 < Real.cosh (Real.pi * t) ^ 2 := pow_pos (Real.cosh_pos _) 2
    have hEp := Real.exp_pos (-|t|)
    have hET := Real.exp_pos (-T)
    have hc1 := Real.one_le_cosh t
    have hc0 : 0 < Real.cosh t := by linarith
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hS.le]
    set A := (Real.cosh (Real.pi * t) ^ 2)⁻¹
    have hA : 0 ≤ A := inv_nonneg.mpr hS.le
    have key : ∀ c x : ℝ, 0 ≤ c → x ≤ c * Real.cosh t → A * x ≤ c * (4 * Real.exp (-|t|)) := by
      intro c x hc hx
      calc A * x ≤ A * (c * Real.cosh t) := mul_le_mul_of_nonneg_left hx hA
        _ = c * (A * Real.cosh t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left q1 hc
    rcases le_or_gt |t| T with hc | hc
    · have m2 : |Real.sinh t| ≤ Real.cosh t := by
        rw [Real.abs_sinh, ← Real.cosh_abs]; exact (Real.sinh_lt_cosh _).le
      have k1 := key (3 * δ + 9 * η) _ (by positivity) ((j1 hc).trans (by
        have : η * |Real.sinh t| ≤ η * Real.cosh t := mul_le_mul_of_nonneg_left m2 hη0
        nlinarith))
      refine k1.trans ?_
      have : 0 ≤ 96 * Real.exp (-T) * Real.exp (-|t|) := by positivity
      linarith
    · have k1 := key (24 * Real.exp (-T)) _ (by positivity) ((j2 hc).trans (by
        have k2 : Real.exp T / 2 ≤ Real.cosh t := by
          have k3 := Strip.exp_le_cosh t
          have k4 : Real.exp T ≤ Real.exp |t| := Real.exp_le_exp.mpr hc.le
          linarith
        have k5 : Real.exp (-T) * Real.exp T = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc (12 : ℝ) = 24 * Real.exp (-T) * (Real.exp T / 2) := by linear_combination (-12 : ℝ) * k5
          _ ≤ _ := mul_le_mul_of_nonneg_left k2 (by positivity)))
      refine k1.trans ?_
      have : 0 ≤ (12 * δ + 36 * η) * Real.exp (-|t|) := by positivity
      linarith
  have hn := norm_integral_le_of_norm_le (hi3.const_mul _) hbound
  rw [hid, integral_const_mul, integral_exp_abs, norm_smul, hηΛ] at hn
  have hvc : 0 < ‖Strip.slopeConst‖ := norm_pos_iff.mpr Strip.slopeConst_ne_zero
  have hq : 0 ≤ Λ / Real.cosh T := div_nonneg hΛ hcT.le
  have hEp := Real.exp_pos (-T)
  have h6 : ‖deriv f 0‖ ≤ ‖Strip.slopeConst‖⁻¹ * (200 * (δ + Λ / Real.cosh T + Real.exp (-T))) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hvc, mul_comm]
    refine hn.trans ?_
    linarith
  refine h6.trans_eq ?_
  rw [slopeBound]; ring

/-! ### Two Hamiltonians with the same test -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `e^{-izJ₁} e^{-izK₁} e^{izK₂} e^{izJ₂}`. -/
def twoPath (J₁ K₁ K₂ J₂ : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  ex (-Complex.I * z) J₁ * ex (-Complex.I * z) K₁ * ex (Complex.I * z) K₂ * ex (Complex.I * z) J₂

/-- The evolution in the interaction picture, `e^{-itK₁} e^{itK₂}`. -/
def interaction (K₁ K₂ : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  ex (-Complex.I * t) K₁ * ex (Complex.I * t) K₂

theorem hasDerivAt_twoPath (J₁ K₁ K₂ J₂ : Matrix n n ℂ) (z : ℂ) : HasDerivAt (twoPath J₁ K₁ K₂ J₂)
    (((-Complex.I • (J₁ * ex (-Complex.I * z) J₁) * ex (-Complex.I * z) K₁ +
      ex (-Complex.I * z) J₁ * (-Complex.I • (K₁ * ex (-Complex.I * z) K₁))) * ex (Complex.I * z) K₂ +
      ex (-Complex.I * z) J₁ * ex (-Complex.I * z) K₁ * (Complex.I • (K₂ * ex (Complex.I * z) K₂))) *
      ex (Complex.I * z) J₂ + ex (-Complex.I * z) J₁ * ex (-Complex.I * z) K₁ * ex (Complex.I * z) K₂ *
      (Complex.I • (J₂ * ex (Complex.I * z) J₂))) z := by
  have h1 := hasDerivAt_ex J₁ (-Complex.I) z
  have h2 := hasDerivAt_ex K₁ (-Complex.I) z
  have h3 := hasDerivAt_ex K₂ Complex.I z
  have h4 := hasDerivAt_ex J₂ Complex.I z
  exact ((h1.mul h2).mul h3).mul h4

theorem twoPath_zero (J₁ K₁ K₂ J₂ : Matrix n n ℂ) : twoPath J₁ K₁ K₂ J₂ 0 = 1 := by
  simp [twoPath, ex_zero]

theorem deriv_twoPath_zero (J₁ K₁ K₂ J₂ : Matrix n n ℂ) :
    deriv (twoPath J₁ K₁ K₂ J₂) 0 = -Complex.I • ((J₁ + K₁) - (J₂ + K₂)) := by
  rw [(hasDerivAt_twoPath J₁ K₁ K₂ J₂ 0).deriv]
  simp only [mul_zero, ex_zero, Matrix.mul_one, Matrix.one_mul]
  simp only [smul_sub, smul_add, neg_smul]
  abel

theorem norm_twoPath_le {J₁ K₁ K₂ J₂ : Matrix n n ℂ} (hJ₁ : J₁.IsHermitian) (hK₁ : K₁.IsHermitian)
    (hK₂ : K₂.IsHermitian) (hJ₂ : J₂.IsHermitian) {y : ℝ} (hy : |y| ≤ 1 / 2) (x : ℝ) :
    ‖twoPath J₁ K₁ K₂ J₂ (x + y * Complex.I)‖ ≤
      Real.exp (1 / 2 * ‖J₁‖) * Real.exp (1 / 2 * ‖K₁‖) * Real.exp (1 / 2 * ‖K₂‖) *
        Real.exp (1 / 2 * ‖J₂‖) := by
  have r1 : ∀ s : ℂ, s = Complex.I ∨ s = -Complex.I → |(s * ((x : ℂ) + y * Complex.I)).re| ≤ 1 / 2 := by
    rintro s (rfl | rfl) <;> simpa using hy
  have b : ∀ (X : Matrix n n ℂ), X.IsHermitian → ∀ s : ℂ, s = Complex.I ∨ s = -Complex.I →
      ‖ex (s * ((x : ℂ) + y * Complex.I)) X‖ ≤ Real.exp (1 / 2 * ‖X‖) := fun X hX s hs =>
    (norm_ex_le hX _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (r1 s hs) (norm_nonneg _)))
  rw [twoPath]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ (b J₂ hJ₂ _ (Or.inl rfl)) (norm_nonneg _) (by positivity))
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ (b K₂ hK₂ _ (Or.inl rfl)) (norm_nonneg _) (by positivity))
  exact (norm_mul_le _ _).trans (mul_le_mul (b J₁ hJ₁ _ (Or.inr rfl)) (b K₁ hK₁ _ (Or.inr rfl))
    (norm_nonneg _) (by positivity))

/-- A Hamiltonian `K`, a test `R²` and the logarithm `J` of `e^{-K/2} R² e^{-K/2}`. -/
structure LogTest (J K R Ri : Matrix n n ℂ) : Prop where
  hermJ : J.IsHermitian
  hermK : K.IsHermitian
  hermR : Rᴴ = R
  inv : R * Ri = 1
  rel : NormedSpace.exp J = gibbsRoot K * (R * R) * gibbsRoot K

namespace LogTest
variable {J K R Ri : Matrix n n ℂ} (h : LogTest J K R Ri)
include h

theorem rel' : ex 1 J = ex (-(1 / 2)) K * (R * R) * ex (-(1 / 2)) K := by
  rw [ex, one_smul]; exact h.rel

theorem polar_unitary : polarU J K R ∈ unitary (Matrix n n ℂ) :=
  polarU_mem_unitary h.hermJ h.hermK h.hermR h.rel'

theorem upper_left : ex (1 / 2) J * ex (1 / 2) K = polarU J K R * R :=
  polarU_eq h.inv h.rel'

theorem lower_left : ex (-(1 / 2)) J * ex (-(1 / 2)) K = polarU J K R * Ri := polarU_eq' h.inv

theorem upper_right : ex (-(1 / 2)) K * ex (-(1 / 2)) J = Ri * (polarU J K R)ᴴ :=
  adj_eq h.hermJ h.hermK h.hermR h.inv

theorem lower_right : ex (1 / 2) K * ex (1 / 2) J = R * (polarU J K R)ᴴ :=
  adj_eq' h.hermJ h.hermK h.hermR h.inv h.rel'

end LogTest

section Edges
variable {J₁ K₁ J₂ K₂ R Ri : Matrix n n ℂ} (h₁ : LogTest J₁ K₁ R Ri) (h₂ : LogTest J₂ K₂ R Ri)
include h₁ h₂

theorem twoPath_upper (t : ℝ) : twoPath J₁ K₁ K₂ J₂ (t + (1 / 2 : ℝ) * Complex.I) =
    ex (-Complex.I * t) J₁ * polarU J₁ K₁ R * (R * interaction K₁ K₂ t * Ri) *
      ((polarU J₂ K₂ R)ᴴ * ex (Complex.I * t) J₂) := by
  have e1 : -Complex.I * ((t : ℂ) + (1 / 2 : ℝ) * Complex.I) = -Complex.I * t + 1 / 2 := by
    push_cast; linear_combination (-(1 / 2 : ℂ)) * Complex.I_mul_I
  have e2 : Complex.I * ((t : ℂ) + (1 / 2 : ℝ) * Complex.I) = Complex.I * t + -(1 / 2) := by
    push_cast; linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
  rw [twoPath, e1, e2, ex_add, add_comm (-Complex.I * (t : ℂ)) (1 / 2), ex_add (1 / 2), ex_add,
    add_comm (Complex.I * (t : ℂ)) (-(1 / 2)), ex_add (-(1 / 2)), interaction]
  calc ex (-Complex.I * t) J₁ * ex (1 / 2) J₁ * (ex (1 / 2) K₁ * ex (-Complex.I * t) K₁) *
        (ex (Complex.I * t) K₂ * ex (-(1 / 2)) K₂) * (ex (-(1 / 2)) J₂ * ex (Complex.I * t) J₂)
      = ex (-Complex.I * t) J₁ * (ex (1 / 2) J₁ * ex (1 / 2) K₁) *
          (ex (-Complex.I * t) K₁ * ex (Complex.I * t) K₂) *
          ((ex (-(1 / 2)) K₂ * ex (-(1 / 2)) J₂) * ex (Complex.I * t) J₂) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h₁.upper_left, h₂.upper_right]; simp only [Matrix.mul_assoc]

theorem twoPath_lower (t : ℝ) : twoPath J₁ K₁ K₂ J₂ (t + (-(1 / 2) : ℝ) * Complex.I) =
    ex (-Complex.I * t) J₁ * polarU J₁ K₁ R * (Ri * interaction K₁ K₂ t * R) *
      ((polarU J₂ K₂ R)ᴴ * ex (Complex.I * t) J₂) := by
  have e1 : -Complex.I * ((t : ℂ) + (-(1 / 2) : ℝ) * Complex.I) = -Complex.I * t + -(1 / 2) := by
    push_cast; linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
  have e2 : Complex.I * ((t : ℂ) + (-(1 / 2) : ℝ) * Complex.I) = Complex.I * t + 1 / 2 := by
    push_cast; linear_combination (-(1 / 2 : ℂ)) * Complex.I_mul_I
  rw [twoPath, e1, e2, ex_add, add_comm (-Complex.I * (t : ℂ)) (-(1 / 2)), ex_add (-(1 / 2)), ex_add,
    add_comm (Complex.I * (t : ℂ)) (1 / 2), ex_add (1 / 2), interaction]
  calc ex (-Complex.I * t) J₁ * ex (-(1 / 2)) J₁ * (ex (-(1 / 2)) K₁ * ex (-Complex.I * t) K₁) *
        (ex (Complex.I * t) K₂ * ex (1 / 2) K₂) * (ex (1 / 2) J₂ * ex (Complex.I * t) J₂)
      = ex (-Complex.I * t) J₁ * (ex (-(1 / 2)) J₁ * ex (-(1 / 2)) K₁) *
          (ex (-Complex.I * t) K₁ * ex (Complex.I * t) K₂) *
          ((ex (1 / 2) K₂ * ex (1 / 2) J₂) * ex (Complex.I * t) J₂) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h₁.lower_left, h₂.lower_right]; simp only [Matrix.mul_assoc]

theorem norm_between_le (t : ℝ) (X : Matrix n n ℂ) :
    ‖ex (-Complex.I * t) J₁ * polarU J₁ K₁ R * X * ((polarU J₂ K₂ R)ᴴ * ex (Complex.I * t) J₂)‖ ≤ ‖X‖ := by
  have b1 : ‖ex (-Complex.I * t) J₁‖ ≤ 1 := by simpa using norm_ex_le h₁.hermJ (-Complex.I * t)
  have b2 : ‖ex (Complex.I * t) J₂‖ ≤ 1 := by simpa using norm_ex_le h₂.hermJ (Complex.I * t)
  have b3 : ‖polarU J₁ K₁ R‖ ≤ 1 := norm_unitary_le h₁.polar_unitary
  have b4 : ‖(polarU J₂ K₂ R)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact norm_unitary_le h₂.polar_unitary
  calc _ ≤ ‖ex (-Complex.I * t) J₁‖ * ‖polarU J₁ K₁ R‖ * ‖X‖ *
        (‖(polarU J₂ K₂ R)ᴴ‖ * ‖ex (Complex.I * t) J₂‖) := by
        refine (norm_mul_le _ _).trans (mul_le_mul ?_ (norm_mul_le _ _) (norm_nonneg _) (by positivity))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * 1 * ‖X‖ * (1 * 1) := by gcongr
    _ = _ := by ring

theorem norm_interaction_le (t : ℝ) : ‖interaction K₁ K₂ t‖ ≤ 1 := by
  have b1 : ‖ex (-Complex.I * t) K₁‖ ≤ 1 := by simpa using norm_ex_le h₁.hermK (-Complex.I * t)
  have b2 : ‖ex (Complex.I * t) K₂‖ ≤ 1 := by simpa using norm_ex_le h₂.hermK (Complex.I * t)
  calc _ ≤ ‖ex (-Complex.I * t) K₁‖ * ‖ex (Complex.I * t) K₂‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul b1 b2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- **Proposition 9 (Moving a pressure correction).** Two Hamiltonians `K₁`, `K₂` with the same test
`R²` have nearly the same pressure correction `J + K`, if their evolution in the interaction picture
nearly commutes with the test for times up to `T`. -/
theorem pressure_move {T δ Λ : ℝ} (hT : 1 ≤ T) (hΛ : 0 ≤ Λ) (hTΛ : 2 * Λ ≤ Real.cosh T) (hδ : 0 ≤ δ)
    (cost : ‖R‖ * ‖Ri‖ ≤ Real.exp Λ)
    (edge : ∀ t : ℝ, |t| ≤ T → ‖Ri * interaction K₁ K₂ t * R‖ ≤ 2)
    (small : ∀ t : ℝ, |t| ≤ T →
      ‖R * interaction K₁ K₂ t * Ri - Ri * interaction K₁ K₂ t * R‖ ≤ δ) :
    ‖(J₁ + K₁) - (J₂ + K₂)‖ ≤ slopeBound * (δ + Λ / Real.cosh T + Real.exp (-T)) := by
  have hd : Differentiable ℂ (twoPath J₁ K₁ K₂ J₂) :=
    fun z => (hasDerivAt_twoPath J₁ K₁ K₂ J₂ z).differentiableAt
  have glob : ∀ (A B : Matrix n n ℂ) (t : ℝ), ‖A‖ * ‖B‖ ≤ Real.exp Λ →
      ‖A * interaction K₁ K₂ t * B‖ ≤ Real.exp Λ := by
    intro A B t hAB
    calc _ ≤ ‖A‖ * ‖interaction K₁ K₂ t‖ * ‖B‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖A‖ * 1 * ‖B‖ := by gcongr; exact norm_interaction_le h₁ h₂ t
      _ ≤ _ := by rw [mul_one]; exact hAB
  have key := damped_slope hd
    (fun x y hy => norm_twoPath_le h₁.hermJ h₁.hermK h₂.hermK h₂.hermJ hy x)
    (by rw [twoPath_zero]; exact norm_one_matrix_le) hT hΛ hTΛ hδ
    (fun t ht => by
      rw [twoPath_upper h₁ h₂, twoPath_lower h₁ h₂, ← Matrix.sub_mul, ← Matrix.mul_sub]
      exact (norm_between_le h₁ h₂ t _).trans (small t ht))
    (fun t ht => by
      rw [twoPath_lower h₁ h₂]; exact (norm_between_le h₁ h₂ t _).trans (edge t ht))
    (fun t => by
      rw [twoPath_upper h₁ h₂]; exact (norm_between_le h₁ h₂ t _).trans (glob R Ri t cost))
    (fun t => by
      rw [twoPath_lower h₁ h₂]
      exact (norm_between_le h₁ h₂ t _).trans (glob Ri R t (by rw [mul_comm]; exact cost)))
  rwa [deriv_twoPath_zero, norm_smul, norm_neg, Complex.norm_I, one_mul] at key

end Edges

/-! ### The evolution in the interaction picture and a similarity -/

theorem interaction_eq (K₁ K₂ : Matrix n n ℂ) (t : ℝ) : interaction K₁ K₂ t =
    NormedSpace.exp ((-Complex.I * t) • K₁) * NormedSpace.exp ((Complex.I * t) • K₂) := rfl

theorem interaction_mem_unitary {K₁ K₂ : Matrix n n ℂ} (h₁ : K₁.IsHermitian) (h₂ : K₂.IsHermitian)
    (t : ℝ) : interaction K₁ K₂ t ∈ unitary (Matrix n n ℂ) := by
  rw [interaction_eq]
  refine mul_mem ?_ (exp_I_smul_mem_unitary h₂ t)
  have h := exp_I_smul_mem_unitary h₁ (-t)
  have e : (Complex.I * ((-t : ℝ) : ℂ)) = -Complex.I * t := by push_cast; ring
  rwa [e] at h

theorem interaction_zero (K₁ K₂ : Matrix n n ℂ) : interaction K₁ K₂ 0 = 1 := by
  simp [interaction, ex_zero]

theorem interaction_mul_evo (K₁ K₂ X : Matrix n n ℂ) (t : ℝ) :
    interaction K₁ K₂ t * evo K₂ (-t) X = ex (-Complex.I * t) K₁ * X * ex (Complex.I * t) K₂ := by
  rw [interaction, evo_neg_eq]
  have h : ex (Complex.I * t) K₂ * ex (-Complex.I * t) K₂ = 1 := by
    rw [← ex_add, neg_mul, add_neg_cancel, ex_zero]
  calc _ = ex (-Complex.I * t) K₁ * (ex (Complex.I * t) K₂ * ex (-Complex.I * t) K₂) * X *
        ex (Complex.I * t) K₂ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]

theorem hasDerivAt_interaction (K₁ K₂ : Matrix n n ℂ) (t : ℝ) : HasDerivAt (interaction K₁ K₂)
    (interaction K₁ K₂ t * (-Complex.I • evo K₂ (-t) (K₁ - K₂))) t := by
  have h1 : HasDerivAt (fun s : ℝ => ex (-Complex.I * s) K₁)
      (-Complex.I • (K₁ * ex (-Complex.I * t) K₁)) t := by
    have h := hasDerivAt_exp_comp K₁ (-Complex.I) (hasDerivAt_id t)
    rw [Complex.ofReal_one, mul_one] at h
    exact h
  have h2 : HasDerivAt (fun s : ℝ => ex (Complex.I * s) K₂)
      (Complex.I • (K₂ * ex (Complex.I * t) K₂)) t := by
    have h := hasDerivAt_exp_comp K₂ Complex.I (hasDerivAt_id t)
    rw [Complex.ofReal_one, mul_one] at h
    exact h
  have h := h1.mul h2
  have c1 : K₁ * ex (-Complex.I * t) K₁ = ex (-Complex.I * t) K₁ * K₁ := (commute_exp_smul K₁ _).symm
  have e : (-Complex.I • (K₁ * ex (-Complex.I * t) K₁)) * ex (Complex.I * t) K₂ +
      ex (-Complex.I * t) K₁ * (Complex.I • (K₂ * ex (Complex.I * t) K₂)) =
      interaction K₁ K₂ t * (-Complex.I • evo K₂ (-t) (K₁ - K₂)) := by
    rw [Matrix.mul_smul (interaction K₁ K₂ t), interaction_mul_evo, c1]
    simp only [neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub,
      Matrix.sub_mul, smul_sub, Matrix.mul_assoc]
    abel
  rw [e] at h
  exact h

/-- **Locality in the interaction picture.** If the evolved difference of two Hamiltonians is barely
changed by a similarity, so is the evolution in the interaction picture and its inverse. -/
theorem interaction_conj {G Gi K₁ K₂ : Matrix n n ℂ} (hG : Gi * G = 1) (h₁ : K₁.IsHermitian)
    (h₂ : K₂.IsHermitian) {ε T : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s, |s| ≤ T → ‖Gi * evo K₂ s (K₁ - K₂) * G - evo K₂ s (K₁ - K₂)‖ ≤ ε) {t : ℝ}
    (ht : |t| ≤ T) :
    ‖Gi * interaction K₁ K₂ t * G - interaction K₁ K₂ t‖ ≤ Real.exp (ε * |t|) - 1 ∧
      ‖Gi * (interaction K₁ K₂ t)ᴴ * G - (interaction K₁ K₂ t)ᴴ‖ ≤ Real.exp (ε * |t|) - 1 := by
  have hG' : G * Gi = 1 := mul_eq_one_comm.mp hG
  set Q : ℝ → Matrix n n ℂ := fun s => interaction K₁ K₂ (s * t) with hQ
  set A : ℝ → Matrix n n ℂ := fun s => (t : ℂ) • (-Complex.I • evo K₂ (-(s * t)) (K₁ - K₂)) with hA
  have hU : ∀ s, Q s ∈ unitary (Matrix n n ℂ) := fun s => interaction_mem_unitary h₁ h₂ _
  have hU1 : ∀ s, Q s * (Q s)ᴴ = 1 := fun s => (Unitary.mem_iff.mp (hU s)).2
  have hU2 : ∀ s, (Q s)ᴴ * Q s = 1 := fun s => (Unitary.mem_iff.mp (hU s)).1
  have hAc : Continuous A :=
    (((continuous_evo K₂ (K₁ - K₂)).comp ((continuous_id.mul continuous_const).neg)).const_smul _).const_smul _
  have hAs : ∀ s, (A s)ᴴ = -A s := by
    intro s
    have h3 : (evo K₂ (-(s * t)) (K₁ - K₂))ᴴ = evo K₂ (-(s * t)) (K₁ - K₂) :=
      evo_isHermitian h₂ _ (h₁.sub h₂)
    rw [hA]
    beta_reduce
    rw [conjTranspose_smul, conjTranspose_smul, h3, star_neg, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal]
    simp only [neg_smul, smul_neg, neg_neg]
    exact (neg_neg _).symm
  have hQd : ∀ s, HasDerivAt Q (Q s * A s) s := by
    intro s
    have h3 := (hasDerivAt_interaction K₁ K₂ (s * t)).scomp s ((hasDerivAt_id s).mul_const t)
    refine h3.congr_deriv ?_
    rw [one_mul]
    exact (Complex.coe_smul t _).symm.trans (Matrix.mul_smul (Q s) (t : ℂ) _).symm
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap ((Matrix.conjTransposeAddEquiv n n ℂ).toAddMonoidHom.toRealLinearMap
      (continuous_id.matrix_conjTranspose)).toLinearMap
  have hL : ∀ M : Matrix n n ℂ, L M = Mᴴ := fun M => rfl
  have hQd' : ∀ s, HasDerivAt (fun s => (Q s)ᴴ) (-(A s * (Q s)ᴴ)) s := by
    intro s
    have h3 := L.hasFDerivAt.comp_hasDerivAt s (hQd s)
    rw [hL, conjTranspose_mul, hAs, Matrix.neg_mul] at h3
    exact h3
  -- the relative propagator
  set C : ℝ → Matrix n n ℂ := fun s => Q s * (Gi * A s * G - A s) * (Q s)ᴴ with hC
  have hCc : Continuous C := by
    have q1 : Continuous Q := continuous_iff_continuousAt.mpr fun s => (hQd s).continuousAt
    have q2 : Continuous fun s => (Q s)ᴴ := q1.matrix_conjTranspose
    exact (q1.mul (((continuous_const.mul hAc).mul continuous_const).sub hAc)).mul q2
  have hY : ∀ s, HasDerivAt (fun s => Gi * Q s * G * (Q s)ᴴ) (Gi * Q s * G * (Q s)ᴴ * C s) s := by
    intro s
    have h3 := (((hQd s).const_mul Gi).mul_const G).mul (hQd' s)
    have e : Gi * (Q s * A s) * G * (Q s)ᴴ + Gi * Q s * G * -(A s * (Q s)ᴴ) =
        Gi * Q s * G * (Q s)ᴴ * C s := by
      rw [hC]
      calc _ = Gi * Q s * (G * Gi) * A s * G * (Q s)ᴴ - Gi * Q s * G * A s * (Q s)ᴴ := by
            rw [hG', Matrix.mul_one, Matrix.mul_neg, ← sub_eq_add_neg]
            simp only [Matrix.mul_assoc]
        _ = Gi * Q s * G * ((Q s)ᴴ * Q s) * (Gi * A s * G - A s) * (Q s)ᴴ := by
            rw [hU2, Matrix.mul_one]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e] at h3
    exact h3
  have hY0 : Gi * Q 0 * G * (Q 0)ᴴ = 1 := by
    have : Q 0 = 1 := by simp only [hQ, zero_mul, interaction_zero]
    rw [this, conjTranspose_one, Matrix.mul_one, Matrix.mul_one, hG]
  have hY1 : Gi * Q 1 * G * (Q 1)ᴴ = prop C 1 := by
    have h3 := prop_unique hCc hY 1
    beta_reduce at h3
    rwa [hY0, Matrix.one_mul] at h3
  have hCn : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖C s‖ ≤ ε * |t| := by
    intro s hs
    have h3 : Gi * A s * G - A s = (t : ℂ) • (-Complex.I •
        (Gi * evo K₂ (-(s * t)) (K₁ - K₂) * G - evo K₂ (-(s * t)) (K₁ - K₂))) := by
      simp only [hA, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have h4 : |-(s * t)| ≤ T := by
      rw [abs_neg, abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans ht
    have h5 : ‖Gi * A s * G - A s‖ ≤ ε * |t| := by
      rw [h3, norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (h _ h4) (abs_nonneg t)
    calc ‖C s‖ ≤ ‖Q s‖ * ‖Gi * A s * G - A s‖ * ‖(Q s)ᴴ‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (ε * |t|) * 1 := by
          rw [Matrix.l2_opNorm_conjTranspose]
          have := norm_unitary_le (hU s)
          gcongr
      _ = _ := by ring
  have hεt : 0 ≤ ε * |t| := by positivity
  have n1 := norm_prop_sub_one_le hCc hεt hCn
  have n2 := norm_propInv_sub_one_le hCc hεt hCn
  have eQ : Q 1 = interaction K₁ K₂ t := by simp only [hQ, one_mul]
  rw [← eQ]
  have hu : ‖Q 1‖ ≤ 1 := norm_unitary_le (hU 1)
  have hu' : ‖(Q 1)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hu
  constructor
  · have e : Gi * Q 1 * G - Q 1 = (prop C 1 - 1) * Q 1 := by
      rw [← hY1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc _ (Q 1)ᴴ, hU2, Matrix.mul_one]
    rw [e]
    calc _ ≤ ‖prop C 1 - 1‖ * ‖Q 1‖ := norm_mul_le _ _
      _ ≤ (Real.exp (ε * |t|) - 1) * 1 := mul_le_mul n1 hu (norm_nonneg _) (by
          have := Real.one_le_exp hεt; linarith)
      _ = _ := mul_one _
  · -- the inverse
    have e1 : prop C 1 * (Q 1 * (Gi * (Q 1)ᴴ * G)) = 1 := by
      rw [← hY1]
      calc _ = Gi * Q 1 * G * ((Q 1)ᴴ * Q 1) * Gi * (Q 1)ᴴ * G := by simp only [Matrix.mul_assoc]
        _ = Gi * (Q 1 * (G * Gi) * (Q 1)ᴴ) * G := by rw [hU2]; simp only [Matrix.mul_assoc, Matrix.one_mul]
        _ = 1 := by rw [hG', Matrix.mul_one, hU1, Matrix.mul_one, hG]
    have e2 : Q 1 * (Gi * (Q 1)ᴴ * G) = propInv C 1 := by
      calc _ = propInv C 1 * prop C 1 * (Q 1 * (Gi * (Q 1)ᴴ * G)) := by
            rw [propInv_mul_prop hCc, Matrix.one_mul]
        _ = propInv C 1 := by rw [Matrix.mul_assoc, e1, Matrix.mul_one]
    have e : Gi * (Q 1)ᴴ * G - (Q 1)ᴴ = (Q 1)ᴴ * (propInv C 1 - 1) := by
      rw [← e2, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    rw [e]
    calc _ ≤ ‖(Q 1)ᴴ‖ * ‖propInv C 1 - 1‖ := norm_mul_le _ _
      _ ≤ 1 * (Real.exp (ε * |t|) - 1) := mul_le_mul hu' n2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

/-! ### Proposition 9 for a boundary test -/

/-- An intertwining relation passes to the exponentials. -/
theorem ex_intertwine {m : Type*} [Fintype m] [DecidableEq m] {O : Matrix n n ℂ} {o : Matrix m m ℂ}
    {B : Matrix n m ℂ} (h : O * B = B * o) (c : ℂ) : ex c O * B = B * ex c o := by
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix m m ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hk : ∀ k : ℕ, (c • O) ^ k * B = B * (c • o) ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, Matrix.smul_mul, h, ← Matrix.mul_smul, ← Matrix.mul_assoc,
        ih, Matrix.mul_assoc]
  let L₁ : Matrix n n ℂ →L[ℂ] Matrix n m ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun X => X * B
      map_add' := fun X Y => Matrix.add_mul X Y B
      map_smul' := fun c X => Matrix.smul_mul c X B }
  let L₂ : Matrix m m ℂ →L[ℂ] Matrix n m ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun X => B * X
      map_add' := fun X Y => Matrix.mul_add B X Y
      map_smul' := fun c X => Matrix.mul_smul B c X }
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • O)).mapL L₁
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • o)).mapL L₂
  have e : (fun k : ℕ => L₁ ((k.factorial⁻¹ : ℂ) • (c • O) ^ k)) =
      fun k : ℕ => L₂ ((k.factorial⁻¹ : ℂ) • (c • o) ^ k) := by
    funext k
    rw [map_smul, map_smul]
    exact congrArg _ (hk k)
  rw [e] at h1
  exact h1.unique h2

variable {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ]

theorem interaction_conjTranspose {l : Type*} [Fintype l] [DecidableEq l] {A B : Matrix l l ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) : (interaction A B t)ᴴ = interaction B A t := by
  rw [interaction, conjTranspose_mul, ex_conjTranspose _ hA, ex_conjTranspose _ hB, interaction]
  congr 2
  · rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  · rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]

/-- An operator on the large space that restricts to one on the small space restricts together with its
evolution in the interaction picture. -/
theorem unchanged_interaction {Kr : κ → Matrix n m ℂ} {K₁' K₂' : Matrix n n ℂ} {K₁ K₂ : Matrix m m ℂ}
    (h₁' : K₁'.IsHermitian) (h₂' : K₂'.IsHermitian) (h₁ : K₁.IsHermitian) (h₂ : K₂.IsHermitian)
    (u₁ : ∀ a, K₁' * Kr a = Kr a * K₁) (u₂ : ∀ a, K₂' * Kr a = Kr a * K₂) (t : ℝ) :
    Unchanged Kr (interaction K₁' K₂' t) (interaction K₁ K₂ t) := by
  have b : ∀ {A' B' : Matrix n n ℂ} {A B : Matrix m m ℂ}, (∀ a, A' * Kr a = Kr a * A) →
      (∀ a, B' * Kr a = Kr a * B) → ∀ a, interaction A' B' t * Kr a = Kr a * interaction A B t := by
    intro A' B' A B hA hB a
    rw [interaction, Matrix.mul_assoc, ex_intertwine (hB a), ← Matrix.mul_assoc, ex_intertwine (hA a),
      Matrix.mul_assoc, interaction]
  exact ⟨b u₁ u₂, fun a => by
    rw [interaction_conjTranspose h₁' h₂', interaction_conjTranspose h₁ h₂]; exact b u₂ u₁ a⟩

/-- **Proposition 9, first statement.** The test `N = E(G G†)` of a boundary product `G` is held fixed and
the Hamiltonian is changed from `K₂` to `K₁`. If the similarity by `G` moves the evolved difference
`K₁ - K₂` by at most `ε` for times up to `T`, the pressure correction `log(S N S) + K` moves by at most
a constant times `ε T + Λ / cosh T + e^{-T}`. Here `e^Λ` bounds the condition number of `N^{1/2}`. -/
theorem BoundaryTest.pressure_move {Kr : κ → Matrix n m ℂ} {G Gi : Matrix n n ℂ} {R Ri : Matrix m m ℂ}
    (h : BoundaryTest Kr G Gi R Ri) {J₁ K₁ J₂ K₂ : Matrix m m ℂ} (h₁ : LogTest J₁ K₁ R Ri)
    (h₂ : LogTest J₂ K₂ R Ri) {K₁' K₂' : Matrix n n ℂ} (h₁' : K₁'.IsHermitian) (h₂' : K₂'.IsHermitian)
    (u₁ : ∀ a, K₁' * Kr a = Kr a * K₁) (u₂ : ∀ a, K₂' * Kr a = Kr a * K₂) {T ε Λ : ℝ} (hT : 1 ≤ T)
    (hΛ : 0 ≤ Λ) (hTΛ : 2 * Λ ≤ Real.cosh T) (hε : 0 ≤ ε) (hεT : ε * T ≤ 1 / 2)
    (cost : ‖R‖ * ‖Ri‖ ≤ Real.exp Λ)
    (local_ : ∀ s, |s| ≤ T → ‖Gi * evo K₂' s (K₁' - K₂') * G - evo K₂' s (K₁' - K₂')‖ ≤ ε) :
    ‖(J₁ + K₁) - (J₂ + K₂)‖ ≤ slopeBound * (4 * (ε * T) + Λ / Real.cosh T + Real.exp (-T)) := by
  have hGi : Gi * G = 1 := mul_eq_one_comm.mp h.inv
  have hun := unchanged_interaction h₁' h₂' h₁.hermK h₂.hermK u₁ u₂
  have hn : ∀ t, ‖interaction K₁' K₂' t‖ ≤ 1 := fun t =>
    norm_unitary_le (interaction_mem_unitary h₁' h₂' t)
  have hx : ∀ t : ℝ, |t| ≤ T → Real.exp (ε * |t|) - 1 ≤ 2 * (ε * T) := by
    intro t ht
    have b0 : 0 ≤ ε * |t| := by positivity
    have b1 : ε * |t| ≤ ε * T := mul_le_mul_of_nonneg_left ht hε
    have b2 := Real.abs_exp_sub_one_le (x := ε * |t|) (by rw [abs_of_nonneg b0]; linarith)
    rw [abs_of_nonneg b0] at b2
    linarith [le_abs_self (Real.exp (ε * |t|) - 1)]
  have key : ∀ t : ℝ, |t| ≤ T →
      ‖Gi * interaction K₁' K₂' t * G - interaction K₁' K₂' t‖ ≤ 2 * (ε * T) ∧
      ‖Gi * (interaction K₁' K₂' t)ᴴ * G - (interaction K₁' K₂' t)ᴴ‖ ≤ 2 * (ε * T) := by
    intro t ht
    obtain ⟨c1, c2⟩ := interaction_conj hGi h₁' h₂' hε local_ ht
    exact ⟨c1.trans (hx t ht), c2.trans (hx t ht)⟩
  refine GibbsDepth.pressure_move h₁ h₂ hT hΛ hTΛ (by positivity) cost (fun t ht => ?_) fun t ht => ?_
  · refine ((h.norm_conj_le (hun t)).1).trans ?_
    calc ‖Gi * interaction K₁' K₂' t * G‖ =
          ‖(Gi * interaction K₁' K₂' t * G - interaction K₁' K₂' t) + interaction K₁' K₂' t‖ := by
          rw [sub_add_cancel]
      _ ≤ 2 * (ε * T) + 1 := (norm_add_le _ _).trans (add_le_add (key t ht).1 (hn t))
      _ ≤ 2 := by linarith
  · exact (h.norm_conj_sub_le (hun t)).trans (by linarith [(key t ht).1, (key t ht).2])

/-! ### Size of the correction, and the trace against an amplitude -/

section Size
variable {J K R Ri : Matrix n n ℂ}

theorem LogTest.neg (h : LogTest J K R Ri) : LogTest (-J) (-K) Ri R where
  hermJ := h.hermJ.neg
  hermK := h.hermK.neg
  hermR := by
    have h1 : Riᴴ * R = 1 := by
      have := congrArg conjTranspose h.inv
      rwa [conjTranspose_mul, conjTranspose_one, h.hermR] at this
    calc Riᴴ = Riᴴ * (R * Ri) := by rw [h.inv, Matrix.mul_one]
      _ = Ri := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  inv := mul_eq_one_comm.mp h.inv
  rel := by
    have hi : Ri * R = 1 := mul_eq_one_comm.mp h.inv
    have e1 : NormedSpace.exp (-J) * NormedSpace.exp J = 1 := by
      have := ex_neg_mul 1 J
      rwa [ex, ex, neg_smul, one_smul] at this
    have e2 : gibbsRoot (-K) * gibbsRoot K = 1 := by
      have := ex_mul_neg (1 / 2) K
      rw [gibbsRoot, gibbsRoot, smul_neg, ← neg_smul, neg_neg]
      exact this
    have e3 : gibbsRoot K * gibbsRoot (-K) = 1 := mul_eq_one_comm.mp e2
    have e4 : NormedSpace.exp J * (gibbsRoot (-K) * (Ri * Ri) * gibbsRoot (-K)) = 1 := by
      rw [h.rel]
      calc _ = gibbsRoot K * (R * R) * (gibbsRoot K * gibbsRoot (-K)) * (Ri * Ri) * gibbsRoot (-K) := by
            simp only [Matrix.mul_assoc]
        _ = gibbsRoot K * (R * (R * Ri) * Ri) * gibbsRoot (-K) := by
            rw [e3, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h.inv, Matrix.mul_one, h.inv, Matrix.mul_one, e3]
    calc NormedSpace.exp (-J) = NormedSpace.exp (-J) *
          (NormedSpace.exp J * (gibbsRoot (-K) * (Ri * Ri) * gibbsRoot (-K))) := by rw [e4, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]

theorem posSemidef_of_quad {A : Matrix n n ℂ} (hA : A.IsHermitian) (h : ∀ v, 0 ≤ quad A v) :
    A.PosSemidef :=
  hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i => by
    have := h (eigvec hA i)
    rwa [quad_eigvec] at this

open scoped MatrixOrder in
/-- The exponential reflects the order of Hermitian matrices, since the logarithm is monotone. -/
theorem le_of_exp_le_exp {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : NormedSpace.exp A ≤ NormedSpace.exp B) : A ≤ B := by
  have eA := CkgGap.hermFn_exp_eq_normedExp hA
  have eB := CkgGap.hermFn_exp_eq_normedExp hB
  rw [eA, eB] at h
  have h1 := CkgGap.op_monotone_log (CkgGap.hermFn_posDef hA fun i => Real.exp_pos _)
    (CkgGap.hermFn_posDef hB fun i => Real.exp_pos _) h
  rwa [CkgGap.hermFn_log_exp hA, CkgGap.hermFn_log_exp hB] at h1

open scoped MatrixOrder in
/-- One side of Eq. (271), by monotonicity of the logarithm. -/
theorem LogTest.le_log (h : LogTest J K R Ri) {a : ℝ} (ha : 0 < a) (hR : ‖R‖ ≤ a) :
    J + K ≤ ((2 * Real.log a : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  have h1 : NormedSpace.exp J ≤ NormedSpace.exp (-K + ((2 * Real.log a : ℝ) : ℂ) • 1) := by
    have c : Commute (-K) (((2 * Real.log a : ℝ) : ℂ) • (1 : Matrix n n ℂ)) :=
      (Commute.one_right _).smul_right _
    have e1 : NormedSpace.exp (((2 * Real.log a : ℝ) : ℂ) • (1 : Matrix n n ℂ)) =
        ((a ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      have h2 := NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Matrix n n ℂ) ((2 * Real.log a : ℝ) : ℂ)
      rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one] at h2
      rw [← h2]
      congr 2
      rw [two_mul, Real.exp_add, Real.exp_log ha, sq]
    have e2 : NormedSpace.exp (-K) = gibbsRoot K * gibbsRoot K := by
      have := ex_add (-(1 / 2)) (-(1 / 2)) K
      rw [show (-(1 / 2) + -(1 / 2) : ℂ) = -1 by norm_num, ex, neg_smul, one_smul] at this
      exact this
    have hS : (gibbsRoot K)ᴴ = gibbsRoot K := by
      have := ex_conjTranspose (-(1 / 2)) h.hermK
      rw [conj_half] at this
      exact this
    rw [Matrix.exp_add_of_commute _ _ c, e1, e2, h.rel, Matrix.mul_smul, Matrix.mul_one, Matrix.le_iff]
    have h3 : (((a ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - R * R).PosSemidef := by
      have h4 : (((‖R‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Rᴴ * R).PosSemidef := by
        refine posSemidef_of_quad ?_ fun v => ?_
        · refine IsHermitian.sub ?_ (isHermitian_conjTranspose_mul_self R)
          rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
        · rw [quad_sub, quad_real_smul, quad_one, quad_gram]
          have := vnorm_mulVec_le R v
          have h5 := pow_le_pow_left₀ (vnorm_nonneg _) this 2
          rw [mul_pow] at h5
          linarith
      rw [h.hermR] at h4
      have h5 : (((a ^ 2 - ‖R‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef :=
        CkgGap.posSemidef_smul_nonneg PosSemidef.one (by
          have := pow_le_pow_left₀ (norm_nonneg R) hR 2; linarith)
      have h6 := h4.add h5
      convert h6 using 1
      push_cast
      rw [sub_smul]; abel
    have h7 := h3.mul_mul_conjTranspose_same (gibbsRoot K)
    rw [hS] at h7
    convert h7 using 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hB : (-K + ((2 * Real.log a : ℝ) : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
    refine h.hermK.neg.add ?_
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have h2 := le_of_exp_le_exp h.hermJ hB h1
  have h3 := add_le_add_left h2 K
  rwa [neg_add_cancel_comm] at h3

theorem quad_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef) (v : n → ℂ) : 0 ≤ quad A v :=
  (Complex.le_def.mp (hA.dotProduct_mulVec_nonneg v)).1

/-- **Eq. (271).** The pressure correction is bounded by the logarithmic size of the test. -/
theorem LogTest.norm_correction_le (h : LogTest J K R Ri) {a : ℝ} (ha : 1 ≤ a) (hR : ‖R‖ ≤ a)
    (hRi : ‖Ri‖ ≤ a) : ‖J + K‖ ≤ 2 * Real.log a := by
  have h1 := quad_nonneg (Matrix.le_iff.mp (h.le_log (by linarith) hR))
  have h2 := quad_nonneg (Matrix.le_iff.mp (h.neg.le_log (by linarith) hRi))
  refine norm_le_of_quad (h.hermJ.add h.hermK) (by have := Real.log_nonneg ha; linarith) fun v => ?_
  have h3 := h1 v
  have h4 := h2 v
  rw [quad_sub, quad_real_smul, quad_one] at h3 h4
  have h5 : quad (-J + -K) v = -quad (J + K) v := by
    have := quad_sub 0 (J + K) v
    rw [zero_sub, neg_add] at this
    rw [this, quad, zero_mulVec, dotProduct_zero, Complex.zero_re, zero_sub]
  rw [h5] at h4
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem gibbsRoot_conjTranspose (hK : K.IsHermitian) : (gibbsRoot K)ᴴ = gibbsRoot K := by
  have := ex_conjTranspose (-(1 / 2)) hK
  rw [conj_half] at this
  exact this

theorem posSemidef_exp {A : Matrix n n ℂ} (hA : A.IsHermitian) : (NormedSpace.exp A).PosDef := by
  rw [CkgGap.hermFn_exp_eq_normedExp hA]; exact CkgGap.hermFn_posDef_exp hA

/-- **Eq. (270).** If an amplitude is `L = U S E` with a unitary `U` and a factor `E` that is nearly the
identity after the similarity by the root of the test, then the logarithm of `Tr L† L N` is the pressure of
the corrected Hamiltonian, `log Tr e^J` with `J = -(K - B)`. -/
theorem LogTest.log_trace_amplitude [Nonempty n] (h : LogTest J K R Ri) {U E : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) {ε : ℝ} (hε : ε ≤ 1 / 6) (hE : ‖Ri * E * R - 1‖ ≤ ε) :
    |Real.log (trace ((U * gibbsRoot K * E)ᴴ * (U * gibbsRoot K * E) * (R * R))).re -
      Real.log (trace (NormedSpace.exp J)).re| ≤ 6 * ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hE
  set M := gibbsRoot K * R with hM
  set X := Ri * E * R - 1 with hX
  have hU2 : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have hS := gibbsRoot_conjTranspose h.hermK
  have e1 : gibbsRoot K * E * R = M * (1 + X) := by
    rw [hX, hM, add_sub_cancel]
    calc _ = gibbsRoot K * (R * Ri) * E * R := by rw [h.inv, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have e2 : trace ((U * gibbsRoot K * E)ᴴ * (U * gibbsRoot K * E) * (R * R)) =
      trace (((1 + X) * (1 + X)ᴴ) * (Mᴴ * M)) := by
    have f1 : (U * gibbsRoot K * E)ᴴ * (U * gibbsRoot K * E) = (gibbsRoot K * E)ᴴ * (gibbsRoot K * E) := by
      rw [Matrix.mul_assoc U, conjTranspose_mul U]
      calc _ = (gibbsRoot K * E)ᴴ * (Uᴴ * U) * (gibbsRoot K * E) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU2, Matrix.mul_one]
    rw [f1]
    calc _ = trace ((R * (gibbsRoot K * E)ᴴ) * (gibbsRoot K * E * R)) := by
          rw [← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = trace ((gibbsRoot K * E * R)ᴴ * (gibbsRoot K * E * R)) := by
          rw [conjTranspose_mul (gibbsRoot K * E) R, h.hermR]
      _ = trace ((1 + X)ᴴ * (Mᴴ * M * (1 + X))) := by
          rw [e1, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]
  have e3 : trace (NormedSpace.exp J) = trace (Mᴴ * M) := by
    rw [h.rel, hM, conjTranspose_mul, h.hermR, hS, trace_mul_comm (gibbsRoot K * (R * R))]
    calc _ = trace ((gibbsRoot K * gibbsRoot K * R) * R) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hP : (Mᴴ * M).PosSemidef := posSemidef_conjTranspose_mul_self M
  set t := (trace (Mᴴ * M)).re with ht
  have ht0 : 0 < t := by
    have h1 := (posSemidef_exp h.hermJ).trace_pos
    rw [e3] at h1
    exact (Complex.lt_def.mp h1).1
  have hA : ‖(1 + X) * (1 + X)ᴴ - 1‖ ≤ 3 * ε := by
    have f1 : (1 + X) * (1 + X)ᴴ - 1 = X + Xᴴ + X * Xᴴ := by
      rw [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
        Matrix.mul_one]; abel
    rw [f1]
    calc _ ≤ ‖X‖ + ‖Xᴴ‖ + ‖X‖ * ‖Xᴴ‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_mul_le _ _))
      _ ≤ ε + ε + ε * ε := by rw [Matrix.l2_opNorm_conjTranspose]; gcongr
      _ ≤ _ := by nlinarith
  have h1 : |(trace (((1 + X) * (1 + X)ᴴ) * (Mᴴ * M))).re - t| ≤ 3 * ε * t := by
    have f1 : (trace (((1 + X) * (1 + X)ᴴ) * (Mᴴ * M))).re - t =
        (trace (((1 + X) * (1 + X)ᴴ - 1) * (Mᴴ * M))).re := by
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]
    rw [f1]
    refine (Complex.abs_re_le_norm _).trans ((CkgGap.norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_)
    have f2 : CkgGap.trNorm (Mᴴ * M) = t := CkgGap.trNorm_of_posSemidef hP
    rw [f2]
    exact mul_le_mul_of_nonneg_right hA ht0.le
  rw [e2, e3]
  set u := (trace (((1 + X) * (1 + X)ᴴ) * (Mᴴ * M))).re with hu
  obtain ⟨b1, b2⟩ := abs_le.mp h1
  have hu0 : 0 < u := by nlinarith
  have hr : u / t = 1 + (u - t) / t := by field_simp; ring
  have hx : |(u - t) / t| ≤ 3 * ε := by
    rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]; exact h1
  obtain ⟨c1, c2⟩ := abs_le.mp hx
  have hr0 : 0 < u / t := div_pos hu0 ht0
  rw [← Real.log_div hu0.ne' ht0.ne', abs_le]
  constructor
  · have d1 := Real.one_sub_inv_le_log_of_pos hr0
    have d2 : (u / t)⁻¹ ≤ 1 + 6 * ε := by
      rw [inv_le_iff_one_le_mul₀ hr0, hr]
      nlinarith
    linarith
  · have d1 := Real.log_le_sub_one_of_pos hr0
    linarith

end Size

end GibbsDepth
