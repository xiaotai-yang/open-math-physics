import LocalExpectations.DigitFlows
import GibbsDepth.EvolutionWords
import GibbsDepth.FlowProducts

/-!
# The digit norm of evolutions and of the restoration steps

`DigitFlows.lean` bounds the digit norm of `e^{itK} P e^{-itK}` by
  `exp (2 |t| ‖K‖)` times the digit norm of `P`. For
a step this gives a bound of the form `exp
  (exp (C ‖K‖))`. The bounds here use that the low digits change `K` very
little. The part of `K` without digits generates unitary matrices,
  so only the digit norm `κ` of the change of `K`
enters.

* `digitNorm_evo_low_le`: evolutions increase the digit norm at most by the factor `exp (2 |t| κ)`.
* `digitNorm_flowGen_low_le`: for `κ ≤
  1 / 5` the generators (87) satisfy the same bound as in the operator norm.
* `digitNorm_stepV_le`, `digitNorm_stepVi_le`: the right steps and their inverses have digit norm at most
  `exp (C p)`, where `p` bounds the digit norm of the slope.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset GibbsDepth MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

variable {J n : Type*} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n] [Nonempty n] {R : J → ℝ}

theorem digitNorm_const_mul_le (hR : ∀ j, 1 ≤ R j) (B C : Matrix n n ℂ) (f : (J → Bool) → Matrix n n ℂ) :
    digitNorm R (fun y => B * f y * C) ≤ ‖B‖ * digitNorm R f * ‖C‖ := by
  have h1 := digitNorm_mul_le hR (fun y => B * f y) fun _ => C
  have h2 := digitNorm_mul_le hR (fun _ => B) f
  rw [digitNorm_const] at h1 h2
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-- An evolution with a Hamiltonian that does not depend on the digits. -/
theorem digitNorm_evo_const_le (hR : ∀ j, 1 ≤ R j) {K : Matrix n n ℂ} (hK : K.IsHermitian) (t : ℝ)
    (f : (J → Bool) → Matrix n n ℂ) : digitNorm R (fun y => evo K t (f y)) ≤ digitNorm R f := by
  have h1 := digitNorm_const_mul_le hR (NormedSpace.exp ((Complex.I * t) • K))
    (NormedSpace.exp (-(Complex.I * t) • K)) f
  have h2 := (CStarRing.norm_of_mem_unitary (exp_I_smul_mem_unitary hK t)).le
  have h3 := (CStarRing.norm_of_mem_unitary (exp_neg_I_smul_mem_unitary hK t)).le
  have h0 := digitNorm_nonneg hR (f := f)
  refine h1.trans ?_
  calc _ ≤ 1 * digitNorm R f * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_right h2 h0) h3 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **Evolutions increase the digit norm very little**, if the digits change the Hamiltonian very little. -/
theorem digitNorm_evo_low_le (hR : ∀ j, 1 ≤ R j) {K f : (J → Bool) → Matrix n n ℂ}
    (hK : ∀ y, (K y).IsHermitian)
    {κ p : ℝ} (hκ : digitNorm R (fun y => K y - K fun _ => false) ≤ κ) (hf : digitNorm R f ≤ p) (t : ℝ) :
    digitNorm R (fun y => evo (K y) t (f y)) ≤ Real.exp (2 * |t| * κ) * p := by
  set K₀ := K fun _ => false with hK₀
  have hκ0 : 0 ≤ κ := (digitNorm_nonneg hR).trans hκ
  have hp : 0 ≤ p := (digitNorm_nonneg hR).trans hf
  set B : (J → Bool) → ℝ → Matrix n n ℂ := fun y s => -(Complex.I • evo K₀ s (K₀ - K y)) with hB
  have hBc : ∀ y, Continuous (B y) := fun y => ((continuous_evo _ _).const_smul _).neg
  have hBd : ∀ s, digitNorm R (fun y => B y s) ≤ κ := fun s => by
    have h1 : digitNorm R (fun y => K₀ - K y) ≤ κ := by
      have h2 := digitNorm_neg (R := R) fun y => K y - K₀
      simp only [neg_sub] at h2
      rw [h2]; exact hκ
    rw [hB]
    beta_reduce
    rw [digitNorm_neg, digitNorm_smul, Complex.norm_I, one_mul]
    exact (digitNorm_evo_const_le hR (hK _) s _).trans h1
  -- the interaction picture
  have h1 : ∀ y, pathUi K₀ (K₀ - K y) t = prop (B y) t := fun y => by
    have h := prop_unique (X := pathUi K₀ (K₀ - K y)) (hBc y) (fun s => by
      refine (hasDerivAt_pathUi K₀ (K₀ - K y) s).congr_deriv ?_
      rw [hB]; beta_reduce
      rw [Matrix.mul_neg, Matrix.mul_smul]) t
    have h0 : pathUi K₀ (K₀ - K y) 0 = 1 := by simp [pathUi]
    rwa [h0, Matrix.one_mul] at h
  have h2 : ∀ y, pathU K₀ (K₀ - K y) t = propInv (B y) t := fun y => by
    have h := propInv_unique (Y := pathU K₀ (K₀ - K y)) (hBc y) (fun s => by
      refine (hasDerivAt_pathU K₀ (K₀ - K y) s).congr_deriv ?_
      rw [hB]; beta_reduce
      rw [Matrix.neg_mul, Matrix.smul_mul]
      exact (neg_neg _).symm) t
    have h0 : pathU K₀ (K₀ - K y) 0 = 1 := by simp [pathU]
    rwa [h0, Matrix.mul_one] at h
  have e : ∀ y, evo (K y) t (f y) = prop (B y) t * evo K₀ t (f y) * propInv (B y) t := fun y => by
    rw [← h1, ← h2, pathUi, pathU, sub_sub_cancel]
    symm
    rw [evo]
    calc _ = NormedSpace.exp ((Complex.I * t) • K y) * (NormedSpace.exp (-(Complex.I * t) • K₀) *
          NormedSpace.exp ((Complex.I * t) • K₀)) * f y * (NormedSpace.exp (-(Complex.I * t) • K₀) *
          NormedSpace.exp ((Complex.I * t) • K₀)) * NormedSpace.exp (-(Complex.I * t) • K y) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [EvoAux.exp_neg_mul_exp, Matrix.mul_one, Matrix.mul_one]; rfl
  have h3 := digitNorm_prop_le hR hBc hκ0 (t := t) fun s _ => hBd s
  have h4 := digitNorm_propInv_le hR hBc hκ0 (t := t) fun s _ => hBd s
  have h5 := (digitNorm_evo_const_le hR (hK fun _ => false) t f).trans hf
  simp only [e]
  calc _ ≤ digitNorm R (fun y => prop (B y) t * evo K₀ t (f y)) * digitNorm R (fun y => propInv (B y) t) :=
        digitNorm_mul_le hR _ _
    _ ≤ (Real.exp (κ * |t|) * p) * Real.exp (κ * |t|) := by
        refine mul_le_mul ((digitNorm_mul_le hR _ _).trans (mul_le_mul h3 h5 (digitNorm_nonneg hR)
          (Real.exp_pos _).le)) h4 (digitNorm_nonneg hR) (by positivity)
    _ = _ := by rw [mul_right_comm, ← Real.exp_add]; congr 2; ring

/-- **The generators of the steps.** -/
theorem digitNorm_flowGen_low_le (hR : ∀ j, 1 ≤ R j) {ν : ℝ → ℂ} (hν : RapidKernel ν)
    {K f : (J → Bool) → Matrix n n ℂ} (hK : ∀ y, (K y).IsHermitian) {κ p : ℝ} (hκ5 : κ ≤ 1 / 5)
    (hκ : digitNorm R (fun y => K y - K fun _ => false) ≤ κ) (hf : digitNorm R f ≤ p) :
    digitNorm R (fun y => flowGen ν (K y) (f y)) ≤ flowConst * p := by
  have hκ0 : 0 ≤ κ := (digitNorm_nonneg hR).trans hκ
  have hp : 0 ≤ p := (digitNorm_nonneg hR).trans hf
  have h1 : digitNorm R (fun y => ∫ u, ν u • timeInt (K y) (f y) u) ≤
      ∫ u, Kernel.mass⁻¹ * (|u| * Real.exp (-(2 / 5) * Real.cosh u)) * p := by
    refine digitNorm_integral_le hR (fun y => hν.cont.smul (continuous_timeInt _ _))
      (integrable_moment.mul_const p)
      fun u => ?_
    have h2 : digitNorm R (fun y => timeInt (K y) (f y) u) ≤ |u| * (Real.exp (2 * |u| * κ) * p) := by
      refine
        (digitNorm_intervalIntegral_le hR (f := fun t y => evo (K y) t (f y)) (fun y => continuous_evo _ _)
        (g := fun _ => Real.exp (2 * |u| * κ) * p) continuous_const u fun t ht => ?_).trans ?_
      · refine (digitNorm_evo_low_le hR hK hκ hf t).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hp)
        gcongr
      · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h3 : |u| ≤ Real.cosh u := by
      have h4 := Kernel.one_add_sq_le_cosh u
      nlinarith [sq_nonneg (|u| / 2 - 1), sq_abs u]
    have h5 : Real.exp (-(4 / 5) * Real.cosh u) * Real.exp (2 * |u| * κ) ≤
      Real.exp (-(2 / 5) * Real.cosh u) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h6 : 2 * |u| * κ ≤ 2 * Real.cosh u * (1 / 5) := by gcongr
      linarith
    have hm : 0 ≤ Kernel.mass⁻¹ := inv_nonneg.mpr Kernel.mass_pos.le
    rw [digitNorm_smul]
    calc _ ≤ Kernel.mass⁻¹ * Real.exp (-(4 / 5) * Real.cosh u) * (|u| * (Real.exp (2 * |u| * κ) * p)) :=
          mul_le_mul (hν.bound u) h2 (digitNorm_nonneg hR) (by positivity)
      _ = Kernel.mass⁻¹ * (|u| * (Real.exp (-(4 / 5) * Real.cosh u) * Real.exp (2 * |u| * κ))) * p := by ring
      _ ≤ _ := by gcongr
  have h2 := digitNorm_smul (R := R) (-Complex.I) fun y => ∫ u, ν u • timeInt (K y) (f y) u
  rw [norm_neg, Complex.norm_I, one_mul] at h2
  refine h2.le.trans (h1.trans (le_of_eq ?_))
  rw [integral_mul_const]
  rfl

section Step
variable {K f : (J → Bool) → Matrix n n ℂ} {κ p : ℝ}

theorem digitNorm_stepGen_low_le (hR : ∀ j, 1 ≤ R j) {ν : ℝ → ℂ} (hν : RapidKernel ν)
    (hK : ∀ y, (K y).IsHermitian) (hf : ∀ y, (f y).IsHermitian) (hκ5 : κ ≤ 1 / 5)
    (hκ : digitNorm R (fun y => K y - K fun _ => false) + digitNorm R (fun y => f y - f fun _ => false) ≤ κ)
    (hp : digitNorm R f ≤ p) {w : ℝ} (hw : |w| ≤ 1) :
    digitNorm R (fun y => stepGen ν (K y) (f y) w) ≤ flowConst * p := by
  refine digitNorm_flowGen_low_le hR hν (K := fun y => K y + (w : ℂ) • f y)
    (fun y => isHermitian_path (hK y) (hf y) w) hκ5 (le_trans ?_ hκ) hp
  have e : (fun y => K y + (w : ℂ) • f y - (K (fun _ => false) + (w : ℂ) • f fun _ => false)) =
      fun y => (K y - K fun _ => false) + (w : ℂ) • (f y - f fun _ => false) := by
    funext y; rw [smul_sub]; abel
  rw [e]
  refine (digitNorm_add_le hR _ _).trans (add_le_add le_rfl ?_)
  rw [digitNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (digitNorm_nonneg hR) hw

/-- **The right steps.** -/
theorem digitNorm_stepV_le (hR : ∀ j, 1 ≤ R j) (hK : ∀ y, (K y).IsHermitian) (hf : ∀ y, (f y).IsHermitian)
    (hκ5 : κ ≤ 1 / 5)
    (hκ : digitNorm R (fun y => K y - K fun _ => false) + digitNorm R (fun y => f y - f fun _ => false) ≤ κ)
    (hp : digitNorm R f ≤ p) : digitNorm R (fun y => stepV (K y) (f y)) ≤ Real.exp (flowConst * p) := by
  have hp0 : 0 ≤ p := (digitNorm_nonneg hR).trans hp
  have h := digitNorm_prop_le hR (A := fun y => stepGen Kernel.nuF (K y) (f y))
    (fun y => continuous_stepGen rapid_F (hK y) (hf y)) (M := flowConst * p) (t := 1)
    (mul_nonneg flowConst_nonneg hp0) fun s hs =>
      digitNorm_stepGen_low_le hR rapid_F hK hf hκ5 hκ hp (by simpa using hs)
  rwa [abs_one, mul_one] at h

theorem digitNorm_stepVi_le (hR : ∀ j, 1 ≤ R j) (hK : ∀ y, (K y).IsHermitian) (hf : ∀ y, (f y).IsHermitian)
    (hκ5 : κ ≤ 1 / 5)
    (hκ : digitNorm R (fun y => K y - K fun _ => false) + digitNorm R (fun y => f y - f fun _ => false) ≤ κ)
    (hp : digitNorm R f ≤ p) : digitNorm R (fun y => stepVi (K y) (f y)) ≤ Real.exp (flowConst * p) := by
  have hp0 : 0 ≤ p := (digitNorm_nonneg hR).trans hp
  have h := digitNorm_propInv_le hR (A := fun y => stepGen Kernel.nuF (K y) (f y))
    (fun y => continuous_stepGen rapid_F (hK y) (hf y)) (M := flowConst * p) (t := 1)
    (mul_nonneg flowConst_nonneg hp0) fun s hs =>
      digitNorm_stepGen_low_le hR rapid_F hK hf hκ5 hκ hp (by simpa using hs)
  rwa [abs_one, mul_one] at h

end Step

end LocalExpectations
