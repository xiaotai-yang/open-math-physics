import D0

noncomputable section
open Matrix Finset intervalIntegral MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

namespace GibbsDepth

namespace IntervalDyson

/-! ### Dyson series of linear differential equations -/

section Linear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : ℝ → E →L[ℝ] E} {U : ℝ → E}

/-- The iterated integrals `∫₀ᵗ Λ(s_k) ∫₀^{s_k} Λ(s_{k-1}) ⋯ U`. For constant `U` these are the terms of the Dyson
series for `X' = Λ X`. -/
def iter (Λ : ℝ → E →L[ℝ] E) (U : ℝ → E) : ℕ → ℝ → E
  | 0 => U
  | k + 1 => fun t => ∫ s in (0 : ℝ)..t, Λ s (iter Λ U k s)

theorem continuous_iter (hΛ : Continuous Λ) (hU : Continuous U) (k : ℕ) : Continuous (iter Λ U k) := by
  induction k with
  | zero => exact hU
  | succ k ih => exact continuous_primitive (fun a b => (hΛ.clm_apply ih).intervalIntegrable a b) 0

/-- The iterated integrals are at most `C (M |t|)^k / k!`. -/
theorem norm_iter_le {M C T : ℝ} (hM : 0 ≤ M) (h : ∀ s, |s| ≤ T → ‖Λ s‖ ≤ M) (hC : ∀ s, |s| ≤ T → ‖U s‖ ≤ C)
    (k : ℕ) : ∀ t, |t| ≤ T → ‖iter Λ U k t‖ ≤ C * ((M * |t|) ^ k / k.factorial) := by
  induction k with
  | zero => intro t ht; simpa [iter] using hC t ht
  | succ k ih =>
    intro t ht
    have h₁ : ∀ s ∈ Set.uIoc 0 t, ‖Λ s (iter Λ U k s)‖ ≤ M * C * M ^ k / k.factorial * |s - 0| ^ k := fun s hs => by
      have hs' : |s| ≤ |t| := by
        rcases le_total 0 t with h0 | h0
        · rw [Set.uIoc_of_le h0] at hs
          rw [abs_of_pos hs.1, abs_of_nonneg h0]; exact hs.2
        · rw [Set.uIoc_of_ge h0] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
      calc ‖Λ s (iter Λ U k s)‖ ≤ ‖Λ s‖ * ‖iter Λ U k s‖ := (Λ s).le_opNorm _
        _ ≤ M * (C * ((M * |s|) ^ k / k.factorial)) :=
          mul_le_mul (h s (hs'.trans ht)) (ih s (hs'.trans ht)) (norm_nonneg _) hM
        _ = _ := by rw [sub_zero, mul_pow]; ring
    have h₂ : IntervalIntegrable (fun s : ℝ => M * C * M ^ k / k.factorial * |s - 0| ^ k) volume 0 t :=
      (by fun_prop : Continuous fun s : ℝ => M * C * M ^ k / k.factorial * |s - 0| ^ k).intervalIntegrable 0 t
    have h₃ : 0 ≤ C := (norm_nonneg (U t)).trans (hC t ht)
    refine (norm_integral_le_abs_of_norm_le ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ h₁)) h₂).trans
      (le_of_eq ?_)
    rw [abs_intervalIntegral_eq, MeasureTheory.integral_const_mul, integral_pow_abs_sub_uIoc, sub_zero, abs_of_nonneg (by positivity),
      Nat.factorial_succ, mul_pow]
    push_cast
    field_simp
    ring

/-- One more term of the expansion. -/
theorem iter_eq_add (hΛ : Continuous Λ) (hU : Continuous U) {x₀ : E} (h : ∀ t, U t = x₀ + ∫ s in (0 : ℝ)..t, Λ s (U s))
    (k : ℕ) (t : ℝ) : iter Λ U k t = iter Λ (fun _ => x₀) k t + iter Λ U (k + 1) t := by
  induction k generalizing t with
  | zero => exact h t
  | succ k ih =>
    change ∫ s in (0 : ℝ)..t, Λ s (iter Λ U k s) = (∫ s in (0 : ℝ)..t, Λ s (iter Λ (fun _ => x₀) k s)) +
      ∫ s in (0 : ℝ)..t, Λ s (iter Λ U (k + 1) s)
    rw [← intervalIntegral.integral_add
      ((hΛ.clm_apply (continuous_iter hΛ continuous_const k)).intervalIntegrable 0 t)
      ((hΛ.clm_apply (continuous_iter hΛ hU (k + 1))).intervalIntegrable 0 t)]
    refine integral_congr fun s _ => ?_
    rw [ih s, map_add]

/-- **The Dyson series of a linear equation** `X' = Λ X` converges to the solution. -/
theorem hasSum_iter [CompleteSpace E] (hΛ : Continuous Λ) {X : ℝ → E} (h : ∀ t, HasDerivAt X (Λ t (X t)) t) (t : ℝ) :
    HasSum (fun k => iter Λ (fun _ => X 0) k t) (X t) := by
  have hX : Continuous X := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have h₁ : ∀ t, X t = X 0 + ∫ s in (0 : ℝ)..t, Λ s (X s) := fun t => by
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => h s) ((hΛ.clm_apply hX).intervalIntegrable 0 t), add_sub_cancel]
  -- bounds on the time interval
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_bound_of_continuousOn hΛ.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_bound_of_continuousOn hX.continuousOn
  have hM' : ∀ s, |s| ≤ |t| → ‖Λ s‖ ≤ max M 0 := fun s hs => (hM s (abs_le.mp hs)).trans (le_max_left _ _)
  have h₂ : Summable fun k => iter Λ (fun _ => X 0) k t := Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (max M 0 * |t|)).mul_left ‖X 0‖) fun k =>
      norm_iter_le (le_max_right _ _) hM' (fun _ _ => le_rfl) k t le_rfl
  -- the remainder
  have h₃ : ∀ N, ∑ k ∈ range N, iter Λ (fun _ => X 0) k t = X t - iter Λ X N t := fun N => by
    induction N with
    | zero => simp [iter]
    | succ N ih =>
      rw [sum_range_succ, ih, iter_eq_add hΛ hX h₁ N t]
      abel
  have h₄ : Filter.Tendsto (fun N => iter Λ X N t) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => norm_iter_le (le_max_right _ _) hM' (fun s hs => hC s (abs_le.mp hs)) N t le_rfl) ?_
    have := (Real.summable_pow_div_factorial (max M 0 * |t|)).tendsto_atTop_zero.const_mul C
    rwa [mul_zero] at this
  refine h₂.hasSum_iff_tendsto_nat.mpr ?_
  simp only [h₃]
  simpa using h₄.const_sub (X t)

end Linear

end IntervalDyson

end GibbsDepth
