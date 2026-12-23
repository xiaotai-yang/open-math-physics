import GibbsDepth.OneAngle
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Time-ordered exponentials

For a continuous path `A : ℝ → Matrix n n ℂ`, `prop A` is the solution of `X' = X A`, `X(0) = 1`,
built as its Dyson series. These propagators are the flows `U' = U A`, `V' = V F` of Eq. (89), and
the individual Dyson terms are used for the expansions of Section 8.

* `hasDerivAt_prop`, `prop_zero`, `prop_unique`: existence and uniqueness.
* `prop_mul_propInv`: the inverse, which solves `Y' = -A Y`.
* `prop_mem_unitary`: skew-adjoint generators give unitaries.
* `norm_prop_le`, `norm_propInv_le`: norm bounds.
* `prop_compare`: variation of constants for two generators.
-/

noncomputable section
open Matrix Finset intervalIntegral MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder Topology

namespace GibbsDepth

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `k`-th term of the Dyson series for `X' = X A`. -/
def dyson (A : ℝ → Matrix n n ℂ) : ℕ → ℝ → Matrix n n ℂ
  | 0 => fun _ => 1
  | k + 1 => fun t => ∫ s in (0 : ℝ)..t, dyson A k s * A s

variable {A B : ℝ → Matrix n n ℂ}

theorem continuous_dyson (hA : Continuous A) (k : ℕ) : Continuous (dyson A k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact continuous_primitive (fun a b => (ih.mul hA).intervalIntegrable a b) 0

theorem hasDerivAt_dyson_succ (hA : Continuous A) (k : ℕ) (t : ℝ) :
    HasDerivAt (dyson A (k + 1)) (dyson A k t * A t) t :=
  integral_hasDerivAt_right (((continuous_dyson hA k).mul hA).intervalIntegrable 0 t)
    (((continuous_dyson hA k).mul hA).stronglyMeasurableAtFilter _ _)
    ((continuous_dyson hA k).mul hA).continuousAt

theorem norm_one_matrix_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty n with h | h
  · have : (1 : Matrix n n ℂ) = 0 := by ext i; exact h.elim i
    rw [this, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_one).le

/-- The `k`-th term is at most `(M |t|)^k / k!`. -/
theorem norm_dyson_le (hA : Continuous A) {M T : ℝ} (hM : 0 ≤ M) (h : ∀ s, |s| ≤ T → ‖A s‖ ≤ M)
    (k : ℕ) : ∀ t, |t| ≤ T → ‖dyson A k t‖ ≤ (M * |t|) ^ k / k.factorial := by
  induction k with
  | zero => intro t _; simpa [dyson] using norm_one_matrix_le
  | succ k ih =>
    intro t ht
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun s => M * ((M * |s|) ^ k / k.factorial)) volume a b :=
      fun a b => (by fun_prop : Continuous fun s : ℝ => M * ((M * |s|) ^ k / k.factorial)).intervalIntegrable a b
    have hval : ∀ x : ℝ, 0 ≤ x → ∫ s in (0 : ℝ)..x, M * ((M * |s|) ^ k / k.factorial) =
        (M * x) ^ (k + 1) / (k + 1).factorial := by
      intro x hx
      have e : ∫ s in (0 : ℝ)..x, M * ((M * |s|) ^ k / k.factorial) =
          ∫ s in (0 : ℝ)..x, (M ^ (k + 1) / k.factorial) * s ^ k := by
        apply integral_congr
        intro s hs
        rw [Set.uIcc_of_le hx] at hs
        simp only [abs_of_nonneg hs.1, mul_pow, pow_succ]
        ring
      rw [e, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    have hb : ∀ s, |s| ≤ |t| → ‖dyson A k s * A s‖ ≤ M * ((M * |s|) ^ k / k.factorial) := by
      intro s hs
      refine (norm_mul_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul (h s (hs.trans ht)) (ih s (hs.trans ht)) (norm_nonneg _) hM
    have key : ‖∫ s in (0 : ℝ)..t, dyson A k s * A s‖ ≤ (M * |t|) ^ (k + 1) / (k + 1).factorial := by
      rcases le_total 0 t with h0 | h0
      · rw [abs_of_nonneg h0, ← hval t h0]
        refine norm_integral_le_of_norm_le h0 (Filter.Eventually.of_forall fun s hs => ?_) (hint 0 t)
        exact hb s (by rw [abs_of_pos hs.1, abs_of_nonneg h0]; exact hs.2)
      · rw [integral_symm, norm_neg, abs_of_nonpos h0, ← hval (-t) (by linarith)]
        have e : ∫ s in (0 : ℝ)..(-t), M * ((M * |s|) ^ k / k.factorial) =
            ∫ s in t..(0 : ℝ), M * ((M * |s|) ^ k / k.factorial) := by
          have := integral_comp_neg (a := t) (b := 0)
            (fun s : ℝ => M * ((M * |s|) ^ k / k.factorial))
          simp only [abs_neg, neg_zero] at this
          exact this.symm
        rw [e]
        refine norm_integral_le_of_norm_le h0 (Filter.Eventually.of_forall fun s hs => ?_) (hint t 0)
        exact hb s (by rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1])
    exact key

/-- The propagator: the solution of `X' = X A` with `X(0) = 1`. -/
def prop (A : ℝ → Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ := ∑' k, dyson A k t

theorem exists_bound (hA : Continuous A) (T : ℝ) : ∃ M, 0 ≤ M ∧ ∀ s, |s| ≤ T → ‖A s‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hA.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun s hs => (hM s ?_).trans (le_max_left _ _)⟩
  exact abs_le.mp hs

theorem summable_dyson (hA : Continuous A) (t : ℝ) : Summable fun k => dyson A k t := by
  obtain ⟨M, hM, h⟩ := exists_bound hA |t|
  exact Summable.of_norm_bounded (Real.summable_pow_div_factorial (M * |t|))
    fun k => norm_dyson_le hA hM h k t le_rfl

theorem hasDerivAt_prop (hA : Continuous A) (t : ℝ) : HasDerivAt (prop A) (prop A t * A t) t := by
  obtain ⟨M, hM, h⟩ := exists_bound hA (|t| + 1)
  set g' : ℕ → ℝ → Matrix n n ℂ := fun k => match k with
    | 0 => fun _ => 0
    | k + 1 => fun s => dyson A k s * A s with hg'
  have hball : ∀ y ∈ Metric.ball t 1, |y| ≤ |t| + 1 := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have := abs_sub_abs_le_abs_sub y t
    linarith
  have hsum : Summable fun k => (match k with
      | 0 => (0 : ℝ)
      | k + 1 => (M * (|t| + 1)) ^ k / k.factorial * M : ℝ) := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial (M * (|t| + 1))).mul_right M
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun k => dyson A k) (g' := g') hsum
    Metric.isOpen_ball (convex_ball t 1).isPreconnected
    (fun k y _ => by
      cases k with
      | zero => exact hasDerivAt_const y (1 : Matrix n n ℂ)
      | succ k => exact hasDerivAt_dyson_succ hA k y)
    (fun k y hy => by
      cases k with
      | zero => simp [hg']
      | succ k =>
        refine (norm_mul_le _ _).trans ?_
        refine mul_le_mul ((norm_dyson_le hA hM h k y (hball y hy)).trans ?_) (h y (hball y hy))
          (norm_nonneg _) (by positivity)
        have := hball y hy
        gcongr)
    (Metric.mem_ball_self one_pos) (summable_dyson hA t) (Metric.mem_ball_self one_pos)
  have e : ∑' k, g' k t = prop A t * A t := by
    have hs : Summable fun k => dyson A k t * A t := (summable_dyson hA t).mul_right _
    have h1 : Summable fun k => g' k t := (summable_nat_add_iff 1).mp hs
    rw [h1.tsum_eq_zero_add]
    simp only [hg', zero_add]
    rw [prop, (summable_dyson hA t).tsum_mul_right]
  rw [← e]
  exact key

theorem prop_zero (A : ℝ → Matrix n n ℂ) : prop A 0 = 1 := by
  rw [prop, tsum_eq_single 0]
  · rfl
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [dyson]

theorem continuous_prop (hA : Continuous A) : Continuous (prop A) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_prop hA t).continuousAt

/-- The inverse propagator: the solution of `Y' = -A Y` with `Y(0) = 1`. -/
def propInv (A : ℝ → Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ := (prop (fun s => -(A s)ᵀ) t)ᵀ

theorem hasDerivAt_propInv (hA : Continuous A) (t : ℝ) :
    HasDerivAt (propInv A) (-(A t * propInv A t)) t := by
  have hc : Continuous fun s => -(A s)ᵀ := hA.matrix_transpose.neg
  have h := (hasDerivAt_prop hc t)
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap ((Matrix.transposeLinearEquiv n n ℝ ℂ).toLinearMap)
  have h2 := L.hasFDerivAt.comp_hasDerivAt t h
  have e : L (prop (fun s => -(A s)ᵀ) t * -(A t)ᵀ) = -(A t * propInv A t) := by
    change (prop (fun s => -(A s)ᵀ) t * -(A t)ᵀ)ᵀ = _
    rw [transpose_mul, transpose_neg, transpose_transpose, Matrix.neg_mul]
    rfl
  rw [e] at h2
  exact h2

theorem propInv_zero (A : ℝ → Matrix n n ℂ) : propInv A 0 = 1 := by
  rw [propInv, prop_zero, transpose_one]

theorem eq_of_deriv_zero {X : ℝ → Matrix n n ℂ} (h : ∀ t, HasDerivAt X 0 t) (t : ℝ) :
    X t = X 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

/-- A solution of `X' = X A` times the inverse propagator is constant. -/
theorem solution_mul_propInv (hA : Continuous A) {X : ℝ → Matrix n n ℂ}
    (hX : ∀ t, HasDerivAt X (X t * A t) t) (t : ℝ) : X t * propInv A t = X 0 := by
  have h : ∀ s, HasDerivAt (fun s => X s * propInv A s) 0 s := fun s => by
    have := (hX s).mul (hasDerivAt_propInv hA s)
    have e : X s * A s * propInv A s + X s * -(A s * propInv A s) = 0 := by
      rw [Matrix.mul_neg, Matrix.mul_assoc]; exact add_neg_cancel _
    rwa [e] at this
  have := eq_of_deriv_zero h t
  simpa [propInv_zero] using this

theorem prop_mul_propInv (hA : Continuous A) (t : ℝ) : prop A t * propInv A t = 1 := by
  rw [solution_mul_propInv hA (hasDerivAt_prop hA) t, prop_zero]

theorem propInv_mul_prop (hA : Continuous A) (t : ℝ) : propInv A t * prop A t = 1 :=
  mul_eq_one_comm.mp (prop_mul_propInv hA t)

/-- Uniqueness for `X' = X A`. -/
theorem prop_unique (hA : Continuous A) {X : ℝ → Matrix n n ℂ}
    (hX : ∀ t, HasDerivAt X (X t * A t) t) (t : ℝ) : X t = X 0 * prop A t := by
  rw [← solution_mul_propInv hA hX t, Matrix.mul_assoc, propInv_mul_prop hA, Matrix.mul_one]

/-- Uniqueness for `Y' = -A Y`. -/
theorem propInv_unique (hA : Continuous A) {Y : ℝ → Matrix n n ℂ}
    (hY : ∀ t, HasDerivAt Y (-(A t * Y t)) t) (t : ℝ) : Y t = propInv A t * Y 0 := by
  have h : ∀ s, HasDerivAt (fun s => prop A s * Y s) 0 s := fun s => by
    have := (hasDerivAt_prop hA s).mul (hY s)
    have e : prop A s * A s * Y s + prop A s * -(A s * Y s) = 0 := by
      rw [Matrix.mul_neg, Matrix.mul_assoc]; exact add_neg_cancel _
    rwa [e] at this
  have h2 := eq_of_deriv_zero h t
  simp only [prop_zero, Matrix.one_mul] at h2
  rw [← h2, ← Matrix.mul_assoc, propInv_mul_prop hA, Matrix.one_mul]

/-- Skew-adjoint generators give unitary propagators. -/
theorem prop_mem_unitary (hA : Continuous A) (hs : ∀ t, (A t)ᴴ = -A t) (t : ℝ) :
    prop A t ∈ unitary (Matrix n n ℂ) := by
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap ((Matrix.conjTransposeAddEquiv n n ℂ).toAddMonoidHom.toRealLinearMap
      (continuous_id.matrix_conjTranspose)).toLinearMap
  have hL : ∀ M : Matrix n n ℂ, L M = Mᴴ := fun M => rfl
  have h : ∀ s, HasDerivAt (fun s => (prop A s)ᴴ) (-(A s * (prop A s)ᴴ)) s := fun s => by
    have h2 := L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prop hA s)
    rw [hL, conjTranspose_mul, hs, Matrix.neg_mul] at h2
    exact h2
  have h3 := propInv_unique hA h t
  rw [prop_zero, conjTranspose_one, Matrix.mul_one] at h3
  have h4 : prop A t * (prop A t)ᴴ = 1 := by rw [h3, prop_mul_propInv hA]
  exact Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp h4, h4⟩

theorem norm_prop_le (hA : Continuous A) {M T : ℝ} (hM : 0 ≤ M) (h : ∀ s, |s| ≤ T → ‖A s‖ ≤ M)
    {t : ℝ} (ht : |t| ≤ T) : ‖prop A t‖ ≤ Real.exp (M * |t|) := by
  have hs := Real.summable_pow_div_factorial (M * |t|)
  have h1 : ‖∑' k, dyson A k t‖ ≤ ∑' k, (M * |t|) ^ k / k.factorial :=
    tsum_of_norm_bounded hs.hasSum fun k => norm_dyson_le hA hM h k t ht
  rw [prop, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact h1

theorem norm_transpose (M : Matrix n n ℂ) : ‖Mᵀ‖ = ‖M‖ := by
  have hle : ∀ N : Matrix n n ℂ, ‖Nᵀ‖ ≤ ‖N‖ := by
    intro N
    rw [← Matrix.l2_opNorm_conjTranspose Nᵀ]
    -- `Nᵀᴴ` is the entrywise conjugate of `N`
    have hconj : ∀ v : n → ℂ, vnorm (Nᵀᴴ *ᵥ v) = vnorm (N *ᵥ star v) := by
      intro v
      have e : Nᵀᴴ *ᵥ v = star (N *ᵥ star v) := by
        funext i
        simp only [mulVec, dotProduct, Pi.star_apply, conjTranspose_apply, transpose_apply, star_sum,
          star_mul', star_star]
      rw [e]
      have h2 : ∀ w : n → ℂ, vnorm (star w) = vnorm w := by
        intro w
        have : vnorm (star w) ^ 2 = vnorm w ^ 2 := by
          rw [vnorm_sq, vnorm_sq]; simp
        exact (pow_left_inj₀ (vnorm_nonneg _) (vnorm_nonneg _) two_ne_zero).mp this
      rw [h2]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg N) fun v => ?_
    have h3 := hconj v.ofLp
    have h4 : vnorm (star v.ofLp) = vnorm v.ofLp := by
      have : vnorm (star v.ofLp) ^ 2 = vnorm v.ofLp ^ 2 := by rw [vnorm_sq, vnorm_sq]; simp
      exact (pow_left_inj₀ (vnorm_nonneg _) (vnorm_nonneg _) two_ne_zero).mp this
    calc _ = vnorm (Nᵀᴴ *ᵥ v.ofLp) := rfl
      _ = vnorm (N *ᵥ star v.ofLp) := h3
      _ ≤ ‖N‖ * vnorm (star v.ofLp) := vnorm_mulVec_le _ _
      _ = ‖N‖ * ‖v‖ := by rw [h4]; rfl
  exact le_antisymm (hle M) (by simpa using hle Mᵀ)

theorem norm_propInv_le (hA : Continuous A) {M T : ℝ} (hM : 0 ≤ M) (h : ∀ s, |s| ≤ T → ‖A s‖ ≤ M)
    {t : ℝ} (ht : |t| ≤ T) : ‖propInv A t‖ ≤ Real.exp (M * |t|) := by
  rw [propInv, norm_transpose]
  exact norm_prop_le hA.matrix_transpose.neg hM
    (fun s hs => by rw [norm_neg, norm_transpose]; exact h s hs) ht

/-- Variation of constants: the relative change between two propagators. -/
theorem prop_compare (hA : Continuous A) (hB : Continuous B) (t : ℝ) :
    prop A t * propInv B t - 1 = ∫ s in (0 : ℝ)..t, prop A s * (A s - B s) * propInv B s := by
  have h : ∀ s, HasDerivAt (fun s => prop A s * propInv B s)
      (prop A s * (A s - B s) * propInv B s) s := fun s => by
    have := (hasDerivAt_prop hA s).mul (hasDerivAt_propInv hB s)
    have e : prop A s * A s * propInv B s + prop A s * -(B s * propInv B s) =
        prop A s * (A s - B s) * propInv B s := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
      exact (sub_eq_add_neg _ _).symm
    rwa [e] at this
  have hc : Continuous fun s => prop A s * (A s - B s) * propInv B s :=
    ((continuous_prop hA).mul (hA.sub hB)).mul
      (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_propInv hB s).continuousAt)
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => h s) (hc.intervalIntegrable 0 t), prop_zero,
    propInv_zero, Matrix.one_mul]

theorem norm_prop_compare_le (hA : Continuous A) (hB : Continuous B) {M δ T : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ s, |s| ≤ T → ‖A s‖ ≤ M) (h2 : ∀ s, |s| ≤ T → ‖B s‖ ≤ M)
    (h3 : ∀ s, |s| ≤ T → ‖A s - B s‖ ≤ δ) (hδ : 0 ≤ δ) {t : ℝ} (ht : |t| ≤ T) :
    ‖prop A t * propInv B t - 1‖ ≤ δ * |t| * Real.exp (2 * M * |t|) := by
  rw [prop_compare hA hB]
  have hb : ∀ s ∈ Set.uIoc 0 t, ‖prop A s * (A s - B s) * propInv B s‖ ≤
      δ * Real.exp (2 * M * |t|) := by
    intro s hs
    have hs' : |s| ≤ |t| := by
      rcases le_total 0 t with h0 | h0
      · rw [Set.uIoc_of_le h0] at hs
        rw [abs_of_pos hs.1, abs_of_nonneg h0]; exact hs.2
      · rw [Set.uIoc_of_ge h0] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
    have e1 := norm_prop_le hA hM h1 (hs'.trans ht)
    have e2 := norm_propInv_le hB hM h2 (hs'.trans ht)
    have e3 : Real.exp (M * |s|) ≤ Real.exp (M * |t|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs' hM)
    calc ‖prop A s * (A s - B s) * propInv B s‖
        ≤ ‖prop A s‖ * ‖A s - B s‖ * ‖propInv B s‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp (M * |t|) * δ * Real.exp (M * |t|) := by
          gcongr
          · exact e1.trans e3
          · exact h3 s (hs'.trans ht)
          · exact e2.trans e3
      _ = δ * Real.exp (2 * M * |t|) := by
          rw [show 2 * M * |t| = M * |t| + M * |t| by ring, Real.exp_add]; ring
  refine (norm_integral_le_of_norm_le_const hb).trans_eq ?_
  rw [sub_zero]; ring

end GibbsDepth
