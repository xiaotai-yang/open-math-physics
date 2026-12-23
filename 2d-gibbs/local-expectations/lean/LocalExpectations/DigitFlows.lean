import LocalExpectations.DigitAlgebra
import GibbsDepth.ExactFlow

/-!
# Digit norms of integrals, evolutions and time-ordered exponentials

If matrices depend on low digits, then so do their evolutions and the solutions of linear differential equations.
This file bounds the digit norms of these functions. The bounds are crude: only their logarithms matter.

* `digitNorm_low_le`: larger weights give smallness. If `R ≤ θ R'`, then the part of a function that depends on the
  digits has digit norm at most `θ` times the digit norm for the weights `R'`. So no Lipschitz estimates are needed.
* `digitNorm_intervalIntegral_le`, `digitNorm_integral_le`: integrals.
* `digitNorm_evo_le`, `digitNorm_timeInt_le`, `digitNorm_flowGen_le`: evolutions and the generators of the flows.
* `digitNorm_prop_le`, `digitNorm_propInv_le`: time-ordered exponentials.
-/

noncomputable section
open Matrix Finset MeasureTheory GibbsDepth
open scoped Matrix.Norms.L2Operator Interval

namespace LocalExpectations

/-! ### Larger weights -/

section Weights
variable {J E : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup E] {R R' : J → ℝ}

theorem digitNorm_mono (hR : ∀ j, 0 ≤ R j) (h : ∀ j, R j ≤ R' j) (f : (J → Bool) → E) :
    digitNorm R f ≤ digitNorm R' f :=
  sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (prod_le_prod (fun j _ => hR j) fun j _ => h j) (norm_nonneg _)

theorem digitCoeff_sub (f g : (J → Bool) → E) (T : Finset J) :
    digitCoeff (fun y => f y - g y) T = digitCoeff f T - digitCoeff g T := by
  simp only [digitCoeff, smul_sub, sum_sub_distrib]

/-- **Larger weights give smallness.** -/
theorem digitNorm_low_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) (hR : ∀ j, 0 ≤ R j) (hR' : ∀ j, 0 ≤ R' j)
    (h : ∀ j, R j ≤ θ * R' j) (f : (J → Bool) → E) :
    digitNorm R (fun y => f y - f fun _ => false) ≤ θ * digitNorm R' f := by
  rw [digitNorm, digitNorm, mul_sum]
  refine sum_le_sum fun T _ => ?_
  rw [digitCoeff_sub, digitCoeff_const]
  by_cases hT : T = ∅
  · subst hT
    rw [if_pos rfl]
    have h3 : digitCoeff f ∅ = f fun _ => false := by simp [digitCoeff]
    rw [h3, sub_self, norm_zero, mul_zero]
    have : 0 ≤ ∏ j ∈ (∅ : Finset J), R' j := by simp
    positivity
  · rw [if_neg hT, sub_zero, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hT
    have h4 : ∏ i ∈ T, R i ≤ ∏ i ∈ T, θ * R' i := prod_le_prod (fun i _ => hR i) fun i _ => h i
    rw [prod_mul_distrib, prod_const] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => hR' i))
    exact pow_le_of_le_one hθ0 hθ (card_pos.mpr ⟨j, hj⟩).ne'

end Weights

/-! ### Integrals -/

section Integrals
variable {J E : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup E] [NormedSpace ℝ E] {R : J → ℝ}

theorem digitCoeff_eq_real (f : (J → Bool) → E) (T : Finset J) :
    digitCoeff f T = ∑ T' ∈ T.powerset, ((-1 : ℝ) ^ (#T - #T')) • f fun j => decide (j ∈ T') := by
  refine sum_congr rfl fun T' _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rfl

theorem continuous_digitCoeff {f : ℝ → (J → Bool) → E} (hf : ∀ y, Continuous fun t => f t y) (T : Finset J) :
    Continuous fun t => digitCoeff (f t) T := by
  simp only [digitCoeff_eq_real]
  exact continuous_finset_sum _ fun T' _ => (hf _).const_smul _

theorem continuous_digitNorm {f : ℝ → (J → Bool) → E} (hf : ∀ y, Continuous fun t => f t y) :
    Continuous fun t => digitNorm R (f t) :=
  continuous_finset_sum _ fun T _ => (continuous_digitCoeff hf T).norm.const_mul _

theorem digitNorm_intervalIntegral_le_of_le (hR : ∀ j, 1 ≤ R j) {f : ℝ → (J → Bool) → E}
    (hf : ∀ y, Continuous fun t => f t y) {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, digitNorm R (f t) ≤ g t) :
    digitNorm R (fun y => ∫ t in a..b, f t y) ≤ ∫ t in a..b, g t := by
  have h0 : ∀ T : Finset J, 0 ≤ ∏ j ∈ T, R j := fun T => prod_nonneg fun j _ => zero_le_one.trans (hR j)
  have h1 : ∀ T : Finset J, digitCoeff (fun y => ∫ t in a..b, f t y) T = ∫ t in a..b, digitCoeff (f t) T :=
    fun T => by
      simp only [digitCoeff_eq_real]
      rw [intervalIntegral.integral_finset_sum fun T' _ => ((hf _).const_smul _).intervalIntegrable a b]
      exact sum_congr rfl fun T' _ => (intervalIntegral.integral_smul _ _).symm
  calc digitNorm R (fun y => ∫ t in a..b, f t y)
      ≤ ∑ T, ∫ t in a..b, (∏ j ∈ T, R j) * ‖digitCoeff (f t) T‖ := by
        refine sum_le_sum fun T _ => ?_
        rw [h1 T, intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hab) (h0 T)
    _ = ∫ t in a..b, digitNorm R (f t) := by
        rw [← intervalIntegral.integral_finset_sum fun T _ =>
          ((continuous_digitCoeff hf T).norm.const_mul _).intervalIntegrable a b]
        rfl
    _ ≤ ∫ t in a..b, g t := intervalIntegral.integral_mono_on hab
        ((continuous_digitNorm hf).intervalIntegrable a b) (hg.intervalIntegrable a b) h

theorem digitNorm_neg' (f : (J → Bool) → E) : digitNorm R (fun y => -f y) = digitNorm R f := by
  refine sum_congr rfl fun T _ => ?_
  have h : digitCoeff (fun y => -f y) T = -digitCoeff f T := by
    simp only [digitCoeff, smul_neg, sum_neg_distrib]
  rw [h, norm_neg]

/-- **Integrals over an interval that starts at zero.** -/
theorem digitNorm_intervalIntegral_le (hR : ∀ j, 1 ≤ R j) {f : ℝ → (J → Bool) → E}
    (hf : ∀ y, Continuous fun t => f t y) {g : ℝ → ℝ} (hg : Continuous g) (u : ℝ)
    (h : ∀ t, |t| ≤ |u| → digitNorm R (f t) ≤ g |t|) :
    digitNorm R (fun y => ∫ t in (0 : ℝ)..u, f t y) ≤ ∫ t in (0 : ℝ)..|u|, g t := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu] at h ⊢
    refine digitNorm_intervalIntegral_le_of_le hR hf hg hu fun t ht => ?_
    have h1 := h t (by rw [abs_of_nonneg ht.1]; exact ht.2)
    rwa [abs_of_nonneg ht.1] at h1
  · have h1 : ∀ y, ∫ t in (0 : ℝ)..u, f t y = -∫ t in (0 : ℝ)..(-u), f (-t) y := fun y => by
      rw [intervalIntegral.integral_comp_neg fun t => f t y, neg_neg, neg_zero, intervalIntegral.integral_symm]
    simp only [h1]
    rw [digitNorm_neg', abs_of_nonpos hu]
    rw [abs_of_nonpos hu] at h
    refine digitNorm_intervalIntegral_le_of_le hR (fun y => (hf y).comp continuous_neg) hg (by linarith)
      fun t ht => ?_
    have h2 := h (-t) (by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2)
    rwa [abs_neg, abs_of_nonneg ht.1] at h2

/-- **Integrals over the line.** -/
theorem digitNorm_integral_le (hR : ∀ j, 1 ≤ R j) {f : ℝ → (J → Bool) → E}
    (hf : ∀ y, Continuous fun t => f t y) {g : ℝ → ℝ} (hg : Integrable g)
    (h : ∀ t, digitNorm R (f t) ≤ g t) : digitNorm R (fun y => ∫ t, f t y) ≤ ∫ t, g t := by
  have h0 : ∀ T : Finset J, 0 ≤ ∏ j ∈ T, R j := fun T => prod_nonneg fun j _ => zero_le_one.trans (hR j)
  have hle : ∀ (T : Finset J) t, (∏ j ∈ T, R j) * ‖digitCoeff (f t) T‖ ≤ g t := fun T t =>
    (single_le_sum (f := fun T : Finset J => (∏ j ∈ T, R j) * ‖digitCoeff (f t) T‖)
      (fun T _ => mul_nonneg (h0 T) (norm_nonneg _)) (mem_univ T)).trans (h t)
  have hc : ∀ T : Finset J, Integrable fun t => digitCoeff (f t) T := fun T =>
    hg.mono' (continuous_digitCoeff hf T).aestronglyMeasurable (Filter.Eventually.of_forall fun t =>
      (le_mul_of_one_le_left (norm_nonneg _) (Finset.one_le_prod fun j _ => hR j)).trans (hle T t))
  have hint : ∀ y, Integrable fun t => f t y := fun y => by
    have h1 : (fun t => f t y) = fun t =>
        ∑ T ∈ (univ.filter fun j => y j = true).powerset, digitCoeff (f t) T := funext fun t =>
      (sum_digitCoeff (f t) y).symm
    rw [h1]
    exact integrable_finset_sum _ fun T _ => hc T
  have h1 : ∀ T : Finset J, digitCoeff (fun y => ∫ t, f t y) T = ∫ t, digitCoeff (f t) T := fun T => by
    simp only [digitCoeff_eq_real]
    have h2 := integral_finset_sum (μ := volume) T.powerset
      (f := fun T' t => ((-1 : ℝ) ^ (#T - #T')) • f t fun j => decide (j ∈ T')) fun T' _ => (hint _).smul _
    rw [h2]
    exact sum_congr rfl fun T' _ => (integral_smul _ _).symm
  calc digitNorm R (fun y => ∫ t, f t y) ≤ ∑ T, ∫ t, (∏ j ∈ T, R j) * ‖digitCoeff (f t) T‖ := by
        refine sum_le_sum fun T _ => ?_
        rw [h1 T, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (h0 T)
    _ = ∫ t, digitNorm R (f t) := by
        rw [← integral_finset_sum _ fun T _ => (hc T).norm.const_mul _]; rfl
    _ ≤ ∫ t, g t := integral_mono (integrable_finset_sum _ fun T _ => (hc T).norm.const_mul _) hg h

/-- **Limits.** -/
theorem digitNorm_le_of_tendsto {F : ℕ → (J → Bool) → E} {f : (J → Bool) → E} {M : ℝ}
    (hF : ∀ y, Filter.Tendsto (fun N => F N y) Filter.atTop (nhds (f y))) (h : ∀ N, digitNorm R (F N) ≤ M) :
    digitNorm R f ≤ M := by
  refine le_of_tendsto' (f := fun N => digitNorm R (F N)) (x := Filter.atTop) ?_ h
  refine tendsto_finset_sum _ fun T _ => Filter.Tendsto.const_mul _ (Filter.Tendsto.norm ?_)
  simp only [digitCoeff_eq_real]
  exact tendsto_finset_sum _ fun T' _ => (hF _).const_smul _

end Integrals

/-! ### Evolutions and generators -/

section Flows
variable {J n : Type*} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n] [Nonempty n] {R : J → ℝ}

theorem digitNorm_evo_le (hR : ∀ j, 1 ≤ R j) {K P : (J → Bool) → Matrix n n ℂ} {κ p : ℝ}
    (hK : digitNorm R K ≤ κ) (hP : digitNorm R P ≤ p) (t : ℝ) :
    digitNorm R (fun y => evo (K y) t (P y)) ≤ Real.exp (2 * |t| * κ) * p := by
  have hp : 0 ≤ p := (digitNorm_nonneg hR).trans hP
  have hI : ∀ c : ℂ, ‖c‖ = |t| → digitNorm R (fun y => NormedSpace.exp (c • K y)) ≤ Real.exp (|t| * κ) :=
    fun c hc => (digitNorm_exp_le hR _).trans (Real.exp_le_exp.mpr (by
      rw [digitNorm_smul, hc]; exact mul_le_mul_of_nonneg_left hK (abs_nonneg t)))
  have h1 := hI (Complex.I * t) (by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs])
  have h2 := hI (-(Complex.I * t)) (by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs])
  refine (digitNorm_mul_le hR (fun y => NormedSpace.exp ((Complex.I * t) • K y) * P y)
    fun y => NormedSpace.exp (-(Complex.I * t) • K y)).trans ?_
  calc _ ≤ Real.exp (|t| * κ) * p * Real.exp (|t| * κ) := by
        refine mul_le_mul ((digitNorm_mul_le hR _ P).trans
          (mul_le_mul h1 hP (digitNorm_nonneg hR) (Real.exp_pos _).le)) h2 (digitNorm_nonneg hR) ?_
        positivity
    _ = Real.exp (2 * |t| * κ) * p := by
        rw [mul_right_comm, ← Real.exp_add]; congr 2; ring

theorem digitNorm_timeInt_le (hR : ∀ j, 1 ≤ R j) {K P : (J → Bool) → Matrix n n ℂ} {κ p : ℝ}
    (hK : digitNorm R K ≤ κ) (hP : digitNorm R P ≤ p) (u : ℝ) :
    digitNorm R (fun y => timeInt (K y) (P y) u) ≤ |u| * (Real.exp (2 * |u| * κ) * p) := by
  have hκ : 0 ≤ κ := (digitNorm_nonneg hR).trans hK
  have hp : 0 ≤ p := (digitNorm_nonneg hR).trans hP
  refine (digitNorm_intervalIntegral_le hR (f := fun t y => evo (K y) t (P y)) (fun y => continuous_evo _ _)
    (g := fun _ => Real.exp (2 * |u| * κ) * p) continuous_const u fun t ht => ?_).trans ?_
  · refine (digitNorm_evo_le hR hK hP t).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hp)
    gcongr
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem digitNorm_flowGen_le (hR : ∀ j, 1 ≤ R j) {ν : ℝ → ℂ} (hν : Continuous ν)
    {K P : (J → Bool) → Matrix n n ℂ} {κ p : ℝ} (hK : digitNorm R K ≤ κ) (hP : digitNorm R P ≤ p)
    (hi : Integrable fun u => ‖ν u‖ * (|u| * (Real.exp (2 * |u| * κ) * p))) :
    digitNorm R (fun y => flowGen ν (K y) (P y)) ≤ ∫ u, ‖ν u‖ * (|u| * (Real.exp (2 * |u| * κ) * p)) := by
  have h1 : digitNorm R (fun y => ∫ u, ν u • timeInt (K y) (P y) u) ≤
      ∫ u, ‖ν u‖ * (|u| * (Real.exp (2 * |u| * κ) * p)) := by
    refine digitNorm_integral_le hR (fun y => hν.smul (continuous_timeInt _ _)) hi fun u => ?_
    rw [digitNorm_smul]
    exact mul_le_mul_of_nonneg_left (digitNorm_timeInt_le hR hK hP u) (norm_nonneg _)
  have h2 := digitNorm_smul (R := R) (-Complex.I) fun y => ∫ u, ν u • timeInt (K y) (P y) u
  rw [norm_neg, Complex.norm_I, one_mul] at h2
  exact h2.le.trans h1

/-! ### Time-ordered exponentials -/

theorem integral_mul_pow (M t : ℝ) (k : ℕ) : ∫ s in (0 : ℝ)..t, (M * s) ^ k / k.factorial * M =
    (M * t) ^ (k + 1) / (k + 1).factorial := by
  have e : (fun s : ℝ => (M * s) ^ k / k.factorial * M) = fun s => (M ^ (k + 1) / k.factorial) * s ^ k := by
    funext s; rw [mul_pow, pow_succ]; ring
  rw [e, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
  push_cast
  field_simp
  ring

variable {A : (J → Bool) → ℝ → Matrix n n ℂ}

theorem digitNorm_dyson_le (hR : ∀ j, 1 ≤ R j) (hA : ∀ y, Continuous (A y)) {M T : ℝ} (hM : 0 ≤ M)
    (h : ∀ s, |s| ≤ T → digitNorm R (fun y => A y s) ≤ M) (k : ℕ) :
    ∀ t, |t| ≤ T → digitNorm R (fun y => dyson (A y) k t) ≤ (M * |t|) ^ k / k.factorial := by
  induction k with
  | zero =>
    intro t _
    have h1 := digitNorm_const (R := R) (1 : Matrix n n ℂ)
    change digitNorm R (fun _ => (1 : Matrix n n ℂ)) ≤ _
    rw [h1]
    simpa using norm_one_matrix_le
  | succ k ih =>
    intro t ht
    rw [← integral_mul_pow]
    refine digitNorm_intervalIntegral_le hR (f := fun s y => dyson (A y) k s * A y s)
      (fun y => (continuous_dyson (hA y) k).mul (hA y)) (by fun_prop) t fun s hs => ?_
    refine (digitNorm_mul_le hR _ _).trans ?_
    exact mul_le_mul (ih s (hs.trans ht)) (h s (hs.trans ht)) (digitNorm_nonneg hR) (by positivity)

/-- **Time-ordered exponentials.** -/
theorem digitNorm_prop_le (hR : ∀ j, 1 ≤ R j) (hA : ∀ y, Continuous (A y)) {M t : ℝ} (hM : 0 ≤ M)
    (h : ∀ s, |s| ≤ |t| → digitNorm R (fun y => A y s) ≤ M) :
    digitNorm R (fun y => prop (A y) t) ≤ Real.exp (M * |t|) := by
  refine digitNorm_le_of_tendsto (F := fun N y => ∑ k ∈ range N, dyson (A y) k t)
    (fun y => (summable_dyson (hA y) t).hasSum.tendsto_sum_nat) fun N => ?_
  have h1 : digitNorm R (fun y => ∑ k ∈ range N, dyson (A y) k t) ≤
      ∑ k ∈ range N, (M * |t|) ^ k / k.factorial := by
    induction N with
    | zero => simp [digitNorm_const]
    | succ N ih =>
      simp only [sum_range_succ]
      exact (digitNorm_add_le hR _ _).trans (add_le_add ih (digitNorm_dyson_le hR hA hM h N t le_rfl))
  exact h1.trans (Real.sum_le_exp_of_nonneg (by positivity) N)

theorem digitNorm_transpose (f : (J → Bool) → Matrix n n ℂ) : digitNorm R (fun y => (f y)ᵀ) = digitNorm R f := by
  refine sum_congr rfl fun T _ => ?_
  have h1 : digitCoeff (fun y => (f y)ᵀ) T = (digitCoeff f T)ᵀ := by
    ext i j
    simp only [digitCoeff, transpose_apply, Matrix.sum_apply, Matrix.smul_apply]
  rw [h1, GibbsDepth.norm_transpose]

theorem digitNorm_propInv_le (hR : ∀ j, 1 ≤ R j) (hA : ∀ y, Continuous (A y)) {M t : ℝ} (hM : 0 ≤ M)
    (h : ∀ s, |s| ≤ |t| → digitNorm R (fun y => A y s) ≤ M) :
    digitNorm R (fun y => propInv (A y) t) ≤ Real.exp (M * |t|) := by
  change digitNorm R (fun y => (prop (fun s => -(A y s)ᵀ) t)ᵀ) ≤ _
  rw [digitNorm_transpose fun y => prop (fun s => -(A y s)ᵀ) t]
  refine digitNorm_prop_le hR (fun y => ((hA y).matrix_transpose).neg) hM fun s hs => ?_
  rw [digitNorm_neg' fun y => (A y s)ᵀ, digitNorm_transpose fun y => A y s]
  exact h s hs

end Flows

end LocalExpectations
