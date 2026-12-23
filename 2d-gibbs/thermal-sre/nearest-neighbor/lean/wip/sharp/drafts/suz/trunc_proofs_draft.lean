/-! ### The truncated propagator -/

section Trunc
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem norm_list_prod_le_exp {ι : Type*} {f : ι → Matrix n n ℂ} {m : ι → ℝ} {l : List ι}
    (h : ∀ x ∈ l, ‖f x‖ ≤ Real.exp (m x)) : ‖(l.map f).prod‖ ≤ Real.exp (l.map m).sum := by
  induction l with
  | nil => simpa using norm_one_matrix_le (n := n)
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem x hy)) (norm_nonneg _) (Real.exp_pos _).le)

/-- The error of the truncation of the main propagator at the degree `N`: `e^{m |τ|} ∑ |τ| ^ i ‖R_i‖`. -/
def truncErr (D : ℕ → Matrix n n ℂ) (N M : ℕ) (m τ : ℝ) : ℝ :=
  Real.exp (m * |τ|) * ∑ i ∈ range (N + M + 1), |τ| ^ i * ‖remPart D N i‖

theorem truncErr_nonneg (D : ℕ → Matrix n n ℂ) (N M : ℕ) (m τ : ℝ) : 0 ≤ truncErr D N M m τ :=
  mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => by positivity)

theorem continuous_genSum (D : ℕ → Matrix n n ℂ) (M : ℕ) : Continuous (genSum D M) :=
  continuous_finset_sum _ fun i _ => (continuous_pow i).smul continuous_const

theorem continuous_remSum (D : ℕ → Matrix n n ℂ) (N M : ℕ) : Continuous (remSum D N M) :=
  continuous_finset_sum _ fun i _ => (continuous_pow i).smul continuous_const

theorem norm_remSum_le (D : ℕ → Matrix n n ℂ) (N M : ℕ) {s τ : ℝ} (hs : |s| ≤ |τ|) :
    ‖remSum D N M s‖ ≤ ∑ i ∈ range (N + M + 1), |τ| ^ i * ‖remPart D N i‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul, norm_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s) hs i) (norm_nonneg _)

/-- **Variation of constants.** The truncated propagator is the exact propagator of the polynomial generator up
to a factor `1 - Y` with `Y = ∫ R V⁻¹`, and `Y` contains only the remainder. -/
theorem exists_truncProp_eq {D : ℕ → Matrix n n ℂ} {N M : ℕ} (hD : ∀ i, M < i → D i = 0) {m τ : ℝ}
    (hm : ∀ s, |s| ≤ |τ| → ‖genSum D M s‖ ≤ m) :
    ∃ Y : Matrix n n ℂ, ‖Y‖ ≤ |τ| * truncErr D N M m τ ∧
      truncProp D N τ = (1 - Y) * prop (genSum D M) τ := by
  have hA := continuous_genSum D M
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 (by rw [abs_zero]; exact abs_nonneg τ))
  have hX (s : ℝ) : HasDerivAt (fun s => truncProp D N s * propInv (genSum D M) s)
      (-(remSum D N M s * propInv (genSum D M) s)) s := by
    refine ((hasDerivAt_truncProp D hD N s).fun_mul (hasDerivAt_propInv hA s)).congr_deriv ?_
    change (truncProp D N s * genSum D M s - remSum D N M s) * propInv (genSum D M) s +
      truncProp D N s * -(genSum D M s * propInv (genSum D M) s) = _
    noncomm_ring
  have hcont : Continuous fun s => remSum D N M s * propInv (genSum D M) s :=
    (continuous_remSum D N M).mul (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_propInv hA s).continuousAt)
  refine ⟨∫ s in (0 : ℝ)..τ, remSum D N M s * propInv (genSum D M) s, ?_, ?_⟩
  · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
      (f := fun s => remSum D N M s * propInv (genSum D M) s) (C := truncErr D N M m τ) fun s hs => by
        have hs' := IntervalDyson.abs_le_of_mem_uIoc hs
        rw [truncErr, mul_comm]
        refine (norm_mul_le _ _).trans (mul_le_mul (norm_remSum_le D N M hs') ?_ (norm_nonneg _)
          (sum_nonneg fun _ _ => by positivity))
        exact (norm_propInv_le hA hm0 hm hs').trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hs' hm0))
    rw [sub_zero] at h1
    linarith
  · have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hX s)
      (hcont.neg.intervalIntegrable 0 τ)
    rw [intervalIntegral.integral_neg, StepWords.truncProp_zero, propInv_zero, mul_one] at h2
    have h3 : truncProp D N τ * propInv (genSum D M) τ =
        1 - ∫ s in (0 : ℝ)..τ, remSum D N M s * propInv (genSum D M) s := by
      rw [← sub_eq_zero, ← neg_eq_zero, ← sub_eq_zero.mpr h2]; abel
    rw [← h3, mul_assoc, propInv_mul_prop hA, mul_one]

/-- **The norm of the truncated main propagator.** If the polynomial generator has norm at most `m`, then
`‖U(τ)‖ ≤ exp (|τ| (m + truncErr))`: the norms of the coefficients of the generator do not enter. -/
theorem norm_truncProp_le_exp {D : ℕ → Matrix n n ℂ} {N M : ℕ} (hD : ∀ i, M < i → D i = 0) {m τ : ℝ}
    (hm : ∀ s, |s| ≤ |τ| → ‖genSum D M s‖ ≤ m) :
    ‖truncProp D N τ‖ ≤ Real.exp (|τ| * (m + truncErr D N M m τ)) := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 (by rw [abs_zero]; exact abs_nonneg τ))
  obtain ⟨Y, hY, e⟩ := exists_truncProp_eq (N := N) hD hm
  have h1 : ‖(1 : Matrix n n ℂ) - Y‖ ≤ Real.exp (|τ| * truncErr D N M m τ) := by
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_one_matrix_le (n := n), Real.add_one_le_exp (|τ| * truncErr D N M m τ)]
  rw [e, mul_add, add_comm, Real.exp_add]
  refine (norm_mul_le _ _).trans (mul_le_mul h1 ?_ (norm_nonneg _) (Real.exp_pos _).le)
  rw [mul_comm]
  exact norm_prop_le (continuous_genSum D M) hm0 hm le_rfl

/-- **The norm of the inverse** `U(τ)⁻¹ = Ũ(τ) ∑_k Q(τ) ^ k`. -/
theorem norm_truncInv_mul_tsum_le_exp {D : ℕ → Matrix n n ℂ} {N M : ℕ} (hD : ∀ i, M < i → D i = 0)
    {m τ : ℝ} (hm : ∀ s, |s| ≤ |τ| → ‖genSum D M s‖ ≤ m)
    (hτ : ∑ i ∈ range (2 * N + 1), |τ| ^ i * ‖defectPart D N i‖ ≤ 1 / 2)
    (hr : |τ| * truncErr D N M m τ ≤ 1 / 2) :
    ‖truncInv D N τ * ∑' k : ℕ, defectSum D N τ ^ k‖ ≤
      Real.exp (|τ| * (m + 2 * truncErr D N M m τ)) := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 (by rw [abs_zero]; exact abs_nonneg τ))
  have hA := continuous_genSum D M
  obtain ⟨Y, hY, e⟩ := exists_truncProp_eq (N := N) hD hm
  set x := |τ| * truncErr D N M m τ with hx
  have hx0 : 0 ≤ x := mul_nonneg (abs_nonneg τ) (truncErr_nonneg D N M m τ)
  have hY1 : ‖Y‖ < 1 := by linarith
  have hQ : ‖defectSum D N τ‖ < 1 := (StepWords.norm_defectSum_le D N τ).trans_lt (by linarith)
  obtain ⟨hu, hi⟩ := StepWords.isUnit_truncProp (D := D) (N := N) (fun _ _ h => mul_eq_one_comm.mp h) hQ
  -- the inverse through the exact propagator
  have hW : truncProp D N τ * (propInv (genSum D M) τ * ∑' k : ℕ, Y ^ k) = 1 := by
    rw [e]
    calc (1 - Y) * prop (genSum D M) τ * (propInv (genSum D M) τ * ∑' k : ℕ, Y ^ k)
        = (1 - Y) * (prop (genSum D M) τ * propInv (genSum D M) τ) * ∑' k : ℕ, Y ^ k := by noncomm_ring
      _ = 1 := by rw [prop_mul_propInv hA, mul_one]; exact mul_neg_geom_series Y hY1
  have e2 : truncInv D N τ * ∑' k : ℕ, defectSum D N τ ^ k =
      propInv (genSum D M) τ * ∑' k : ℕ, Y ^ k := by
    rw [← hi]
    calc Ring.inverse (truncProp D N τ)
        = Ring.inverse (truncProp D N τ) *
            (truncProp D N τ * (propInv (genSum D M) τ * ∑' k : ℕ, Y ^ k)) := by rw [hW, mul_one]
      _ = _ := Ring.inverse_mul_cancel_left _ _ hu
  have hsum : ‖∑' k : ℕ, Y ^ k‖ ≤ Real.exp (2 * x) := by
    have h1 : Summable fun k : ℕ => ‖Y‖ ^ k := summable_geometric_of_lt_one (norm_nonneg _) hY1
    have h2 : Summable fun k : ℕ => ‖Y ^ k‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => StepWords.norm_pow_le_of norm_one_matrix_le Y k) h1
    refine (norm_tsum_le_tsum_norm h2).trans ((h2.tsum_le_tsum
      (fun k => StepWords.norm_pow_le_of norm_one_matrix_le Y k) h1).trans ?_)
    rw [tsum_geometric_of_lt_one (norm_nonneg _) hY1, inv_le_iff_one_le_mul₀ (by linarith)]
    have h3 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
    have h4 : 1 - x ≤ 1 - ‖Y‖ := by linarith
    calc (1 : ℝ) ≤ (1 + 2 * x) * (1 - x) := by nlinarith
      _ ≤ Real.exp (2 * x) * (1 - ‖Y‖) := mul_le_mul h3 h4 (by linarith) (Real.exp_pos _).le
  rw [e2, show |τ| * (m + 2 * truncErr D N M m τ) = m * |τ| + 2 * x by rw [hx]; ring, Real.exp_add]
  exact (norm_mul_le _ _).trans (mul_le_mul (norm_propInv_le hA hm0 hm le_rfl) hsum (norm_nonneg _)
    (Real.exp_pos _).le)

end Trunc

