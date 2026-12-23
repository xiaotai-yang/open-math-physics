import GibbsDepth.IntervalDyson

/-!
# Dyson series of generators with a finite radius of convergence

The expansions of `IntervalDyson.lean` assume a generator `G(s) = ∑ s ^ deg a G a` that converges for
all times. Here the generator only has to converge at the radius `T`, and the differential equation only has
to hold for `|s| ≤ T`.
This is needed for generators that contain a geometric series, as in the interaction picture of a step.

* `IntervalDyson.hasSum_words_le`: the solution of `X' = (∑ s ^ deg a • L a) X` for `|s| ≤ T` is the sum over
  all words.
* `IntervalDyson.tsum_words_le`: the sum of the majorants over all words is at most
  `exp (∑ ℓ a |t| ^ (deg a + 1))`.
* `IntervalDyson.hasSum_mul_right_le`, `IntervalDyson.hasSum_neg_mul_left_le`: the equations `X' = X G(s)` and
  `X' = -G(s) X` in a Banach algebra.
-/

noncomputable section
open Matrix Finset intervalIntegral MeasureTheory
open scoped Topology

namespace GibbsDepth

namespace IntervalDyson

/-! ### Iterated integrals on an interval -/

section Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ Λ' : ℝ → E →L[ℝ] E} {U : ℝ → E}

/-- The iterated integrals depend only on the generator on the interval of the times. -/
theorem iter_congr {T : ℝ} (h : ∀ s, |s| ≤ T → Λ s = Λ' s) (k : ℕ) :
    ∀ t, |t| ≤ T → iter Λ U k t = iter Λ' U k t := by
  induction k with
  | zero => intro t _; rfl
  | succ k ih =>
    intro t ht
    change ∫ s in (0 : ℝ)..t, Λ s (iter Λ U k s) = ∫ s in (0 : ℝ)..t, Λ' s (iter Λ' U k s)
    refine integral_congr fun s hs => ?_
    have hs' : |s| ≤ T := by
      have : |s| ≤ |t| := by
        rcases le_total 0 t with h0 | h0
        · rw [Set.uIcc_of_le h0] at hs
          rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
        · rw [Set.uIcc_of_ge h0] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
      exact this.trans ht
    rw [h s hs', ih s hs']

/-- **The Dyson series of a linear equation on an interval.** -/
theorem hasSum_iter_of_le [CompleteSpace E] {T : ℝ} (hΛ : Continuous Λ) {X : ℝ → E} (hX : Continuous X)
    (h₁ : ∀ t, |t| ≤ T → X t = X 0 + ∫ s in (0 : ℝ)..t, Λ s (X s)) {t : ℝ} (ht : |t| ≤ T) :
    HasSum (fun k => iter Λ (fun _ => X 0) k t) (X t) := by
  -- one more term, on the interval
  have hadd : ∀ k, ∀ t, |t| ≤ T → iter Λ X k t = iter Λ (fun _ => X 0) k t + iter Λ X (k + 1) t := by
    intro k
    induction k with
    | zero => intro t ht; exact h₁ t ht
    | succ k ih =>
      intro t ht
      change ∫ s in (0 : ℝ)..t, Λ s (iter Λ X k s) = (∫ s in (0 : ℝ)..t, Λ s (iter Λ (fun _ => X 0) k s)) +
        ∫ s in (0 : ℝ)..t, Λ s (iter Λ X (k + 1) s)
      rw [← intervalIntegral.integral_add
        ((hΛ.clm_apply (continuous_iter hΛ continuous_const k)).intervalIntegrable 0 t)
        ((hΛ.clm_apply (continuous_iter hΛ hX (k + 1))).intervalIntegrable 0 t)]
      refine integral_congr fun s hs => ?_
      have hs' : |s| ≤ T := by
        have : |s| ≤ |t| := by
          rcases le_total 0 t with h0 | h0
          · rw [Set.uIcc_of_le h0] at hs
            rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
          · rw [Set.uIcc_of_ge h0] at hs
            rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
        exact this.trans ht
      rw [ih s hs', map_add]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_bound_of_continuousOn hΛ.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_bound_of_continuousOn hX.continuousOn
  have hM' : ∀ s, |s| ≤ |t| → ‖Λ s‖ ≤ max M 0 := fun s hs => (hM s (abs_le.mp hs)).trans (le_max_left _ _)
  have h₂ : Summable fun k => iter Λ (fun _ => X 0) k t := Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (max M 0 * |t|)).mul_left ‖X 0‖) fun k =>
      norm_iter_le (le_max_right _ _) hM' (fun _ _ => le_rfl) k t le_rfl
  have h₃ : ∀ N, ∑ k ∈ range N, iter Λ (fun _ => X 0) k t = X t - iter Λ X N t := fun N => by
    induction N with
    | zero => simp [iter]
    | succ N ih =>
      rw [sum_range_succ, ih, hadd N t ht]
      abel
  have h₄ : Filter.Tendsto (fun N => iter Λ X N t) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => norm_iter_le (le_max_right _ _) hM' (fun s hs => hC s (abs_le.mp hs)) N
      t le_rfl) ?_
    have := (Real.summable_pow_div_factorial (max M 0 * |t|)).tendsto_atTop_zero.const_mul C
    rwa [mul_zero] at this
  refine h₂.hasSum_iff_tendsto_nat.mpr ?_
  simp only [h₃]
  simpa using h₄.const_sub (X t)

end Interval

/-! ### Words at a finite radius -/

section Words
variable {α : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {deg : α → ℕ} {L : α → E →L[ℝ] E}

theorem hasSum_mul_of_nonneg' {β γ : Type*} {f : β → ℝ} {g : γ → ℝ} {s t : ℝ} (hf : HasSum f s)
    (hg : HasSum g t) (hf' : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x) :
    HasSum (fun x : β × γ => f x.1 * g x.2) (s * t) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf' hg')

/-- The sum over all functions on `Fin k` of a product is a power of the sum. -/
theorem hasSum_pi_prod' {β : Type*} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) {s : ℝ} (h : HasSum f s) (k : ℕ) :
    HasSum (fun x : Fin k → β => ∏ j, f (x j)) (s ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (Fin.snocEquiv fun _ => β).hasSum_iff.mp ?_
    rw [pow_succ']
    refine (hasSum_mul_of_nonneg' h ih hf fun x => prod_nonneg fun j _ => hf _).congr_fun fun p => ?_
    simp only [Function.comp_apply, Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]
    exact (mul_comm _ _).symm

/-- The coefficient of a word with the factor `1 / n!` of the simplex. -/
theorem abs_coef_le (t : ℝ) (l : List α) :
    |coef deg t l| ≤ (l.map fun a => |t| ^ (deg a + 1)).prod / l.length.factorial := by
  rw [abs_coef, coef]
  have h1 : |t| ^ (l.length + (l.map deg).sum) = (l.map fun a => |t| ^ (deg a + 1)).prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
      rw [← ih, ← pow_add]
      congr 1
      ring
  have h2 := simplexWeight_le (l.map deg)
  rw [List.length_map] at h2
  rw [h1, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h2 (by rw [← h1]; positivity)

/-- **The sum of the majorants over all words**, at any radius where the letters are summable. -/
theorem tsum_words_le [Countable α] {ℓ : α → ℝ} (hℓ : ∀ a, 0 ≤ ℓ a) {t : ℝ}
    (h : Summable fun a => ℓ a * |t| ^ deg a) :
    Summable (fun l : List α => |coef deg t l| * (l.map ℓ).prod) ∧
      ∑' l : List α, |coef deg t l| * (l.map ℓ).prod ≤ Real.exp (∑' a, ℓ a * |t| ^ (deg a + 1)) := by
  set g : α → ℝ := fun a => ℓ a * |t| ^ (deg a + 1) with hg
  have hg0 : ∀ a, 0 ≤ g a := fun a => mul_nonneg (hℓ a) (by positivity)
  have hgs : Summable g := (h.mul_left |t|).congr fun a => by
    show |t| * (ℓ a * |t| ^ deg a) = ℓ a * |t| ^ (deg a + 1)
    rw [pow_succ]; ring
  have hle (l : List α) : |coef deg t l| * (l.map ℓ).prod ≤ (l.map g).prod / l.length.factorial := by
    have h1 : 0 ≤ (l.map ℓ).prod := List.prod_nonneg fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      exact hℓ a
    calc |coef deg t l| * (l.map ℓ).prod
        ≤ (l.map fun a => |t| ^ (deg a + 1)).prod / l.length.factorial * (l.map ℓ).prod :=
          mul_le_mul_of_nonneg_right (abs_coef_le t l) h1
      _ = _ := by
          rw [div_mul_eq_mul_div, ← List.prod_map_mul]
          congr 2
          exact List.map_congr_left fun a _ => mul_comm _ _
  have hB : HasSum (fun k : ℕ => (∑' a, g a) ^ k / k.factorial) (Real.exp (∑' a, g a)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial _).hasSum
  have hk (k : ℕ) : HasSum (fun x : Fin k → α => ((List.ofFn x).map g).prod / (List.ofFn x).length.factorial)
      ((∑' a, g a) ^ k / k.factorial) := by
    have h1 := (hasSum_pi_prod' hg0 hgs.hasSum k).div_const (k.factorial : ℝ)
    refine h1.congr_fun fun x => ?_
    rw [List.length_ofFn, List.map_ofFn, List.prod_ofFn]
    rfl
  have hnn (l : List α) : 0 ≤ |coef deg t l| * (l.map ℓ).prod := mul_nonneg (abs_nonneg _)
    (List.prod_nonneg fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      exact hℓ a)
  obtain ⟨h1, h2⟩ := summable_list (f := fun l : List α => |coef deg t l| * (l.map ℓ).prod) hnn hB.summable
    (fun k => Summable.of_nonneg_of_le (fun x => hnn _) (fun x => hle _) (hk k).summable)
    fun k => ((Summable.of_nonneg_of_le (fun x => hnn _) (fun x => hle _) (hk k).summable).tsum_le_tsum
      (fun x => hle _) (hk k).summable).trans_eq (hk k).tsum_eq
  exact ⟨h1, h2.trans_eq hB.tsum_eq⟩

/-- The words of a fixed length are absolutely summable at the radius `|t|`. -/
theorem summable_norm_word_le {t : ℝ} (hL : Summable fun a => ‖L a‖ * |t| ^ deg a) (x₀ : E) (k : ℕ) :
    Summable fun a : Fin k → α => ‖coef deg t (List.ofFn a) • act L (List.ofFn a) x₀‖ := by
  have h₁ : Summable fun a => |t| ^ (deg a + 1) * ‖L a‖ := (hL.mul_left |t|).congr fun a => by
    rw [pow_succ]; ring
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
    ((summable_prod (fun a => by positivity) h₁ k).mul_right ‖x₀‖)
  rw [norm_smul, Real.norm_eq_abs, List.prod_map_mul, mul_assoc]
  exact mul_le_mul (coef_le _ _) (norm_act_le _ _) (norm_nonneg _) ((abs_nonneg _).trans (coef_le _ _))

section Gen
variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {G : α → F}

omit [NormedSpace ℝ F] in
theorem summable_radius {T : ℝ} (hL : Summable fun a => ‖G a‖ * T ^ deg a) {s : ℝ} (hs : |s| ≤ T) :
    Summable fun a => ‖G a‖ * |s| ^ deg a :=
  Summable.of_nonneg_of_le (fun a => by positivity)
    (fun a => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs _) (norm_nonneg _)) hL

theorem hasSum_gen_le [CompleteSpace F] {T : ℝ} (hL : Summable fun a => ‖G a‖ * T ^ deg a) {s : ℝ}
    (hs : |s| ≤ T) : HasSum (fun a => s ^ deg a • G a) (gen deg G s) := by
  refine (Summable.of_norm ((summable_radius hL hs).congr fun a => ?_)).hasSum
  rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]

/-- A continuous linear map can be applied to the letters. -/
theorem map_gen_le [CompleteSpace F] {T : ℝ} (hL : Summable fun a => ‖G a‖ * T ^ deg a) (R : F →L[ℝ] F')
    {s : ℝ} (hs : |s| ≤ T) : gen deg (fun a => R (G a)) s = R (gen deg G s) :=
  HasSum.tsum_eq ((R.hasSum (hasSum_gen_le hL hs)).congr_fun fun a => by rw [map_smul])

theorem summable_map_le {T : ℝ} (hT : 0 ≤ T) (hL : Summable fun a => ‖G a‖ * T ^ deg a) (R : F →L[ℝ] F') :
    Summable fun a => ‖R (G a)‖ * T ^ deg a :=
  Summable.of_nonneg_of_le (fun a => by positivity)
    (fun a => by
      calc ‖R (G a)‖ * T ^ deg a ≤ ‖R‖ * ‖G a‖ * T ^ deg a :=
            mul_le_mul_of_nonneg_right (R.le_opNorm _) (by positivity)
        _ = ‖R‖ * (‖G a‖ * T ^ deg a) := by ring) (hL.mul_left ‖R‖)

end Gen

variable [Countable α] [CompleteSpace E]

/-- **The iterated integrals** are sums over the words of a fixed length, at a finite radius. -/
theorem hasSum_iter_gen_le {T : ℝ} (hL : Summable fun a => ‖L a‖ * T ^ deg a) (x₀ : E) (k : ℕ) :
    ∀ t, |t| ≤ T → HasSum (fun a : Fin k → α => coef deg t (List.ofFn a) • act L (List.ofFn a) x₀)
      (iter (gen deg L) (fun _ => x₀) k t) := by
  induction k with
  | zero =>
    intro t _
    simp [iter]
  | succ k ih =>
    intro t ht
    let f : α × (Fin k → α) → ℝ → E := fun p s =>
      (s ^ deg p.1 * coef deg s (List.ofFn p.2)) • L p.1 (act L (List.ofFn p.2) x₀)
    let c : α × (Fin k → α) → ℝ := fun p =>
      ‖L p.1‖ * |t| ^ deg p.1 * ‖coef deg |t| (List.ofFn p.2) • act L (List.ofFn p.2) x₀‖
    have hLt := summable_radius hL ht
    have hc : Summable c := hLt.mul_of_nonneg
      (summable_norm_word_le (t := |t|) (by simpa only [abs_abs] using hLt) x₀ k)
      (fun a => by positivity) fun a => norm_nonneg _
    have hf : ∀ p s, |s| ≤ |t| → ‖f p s‖ ≤ c p := fun p s hs => by
      have h₁ := abs_nonneg s
      simp only [f, c, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_coef, abs_abs]
      calc |s| ^ deg p.1 * coef deg |s| (List.ofFn p.2) * ‖L p.1 (act L (List.ofFn p.2) x₀)‖
          ≤ |t| ^ deg p.1 * coef deg |t| (List.ofFn p.2) * (‖L p.1‖ * ‖act L (List.ofFn p.2) x₀‖) := by
            refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ h₁ hs _) (coef_mono h₁ hs _) (coef_nonneg h₁ _)
              (by positivity)) ((L p.1).le_opNorm _) (norm_nonneg _) ?_
            exact mul_nonneg (by positivity) (coef_nonneg (abs_nonneg t) _)
        _ = _ := by ring
    have hlim : ∀ s, |s| ≤ |t| →
        HasSum (fun p => f p s) (gen deg L s (iter (gen deg L) (fun _ => x₀) k s)) := fun s hs => by
      have hsT : |s| ≤ T := hs.trans ht
      have h₁ : Summable fun p => f p s := Summable.of_norm_bounded hc fun p => hf p s hs
      have h₂ := h₁.hasSum.prod_fiberwise fun b => by
        have h₃ := ((L b).hasSum (ih s hsT)).const_smul (s ^ deg b)
        refine h₃.congr_fun fun a => ?_
        simp only [f, map_smul, smul_smul]
      have h₄ := (ContinuousLinearMap.apply ℝ E (iter (gen deg L) (fun _ => x₀) k s)).hasSum
        (hasSum_gen_le hL hsT)
      have h₅ := h₁.hasSum
      rw [h₂.unique h₄] at h₅
      exact h₅
    have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := t)
      (F := f) (f := fun s => gen deg L s (iter (gen deg L) (fun _ => x₀) k s)) (fun p _ => c p)
      (fun p => ((((continuous_pow _).mul (continuous_coef _)).smul continuous_const :
        Continuous fun s : ℝ => f p s)).aestronglyMeasurable)
      (fun p => ae_of_all _ fun s hs => hf p s (abs_le_of_mem_uIoc hs)) (ae_of_all _ fun _ _ => hc)
      _root_.intervalIntegrable_const (ae_of_all _ fun s hs => hlim s (abs_le_of_mem_uIoc hs))
    refine (Fin.snocEquiv fun _ => α).hasSum_iff.mp (key.congr_fun fun p => ?_)
    change coef deg t (List.ofFn (Fin.snoc p.2 p.1 : Fin (k + 1) → α)) •
      act L (List.ofFn (Fin.snoc p.2 p.1 : Fin (k + 1) → α)) x₀ = _
    rw [ofFn_snoc, act_concat, ← integral_coef, ← intervalIntegral.integral_smul_const]

omit [Countable α] in
/-- The generator is continuous on the interval of the radius. -/
theorem continuousOn_gen {T : ℝ} (hL : Summable fun a => ‖L a‖ * T ^ deg a) :
    ContinuousOn (gen deg L) (Set.Icc (-T) T) := by
  refine continuousOn_tsum (fun a => ((continuous_pow (deg a)).smul continuous_const).continuousOn) hL
    fun a s hs => ?_
  rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) _) (norm_nonneg _)

/-- **The expansion of a solution in words, at a finite radius.** If `X' = (∑ s ^ deg a • L a) X` for
`|s| ≤ T` and the letters are summable at the radius `T`, then `X t` is the sum over all words for
`|t| ≤ T`. -/
theorem hasSum_words_le {T : ℝ} (hL : Summable fun a => ‖L a‖ * T ^ deg a) {X : ℝ → E}
    (hX : ∀ s, |s| ≤ T → HasDerivAt X (gen deg L s (X s)) s) {t : ℝ} (ht : |t| ≤ T) :
    HasSum (fun l : List α => coef deg t l • act L l (X 0)) (X t) := by
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  set p : ℝ → ℝ := fun s => max (-T) (min T s) with hp
  have hpc : Continuous p := by fun_prop
  have hpm : ∀ s, p s ∈ Set.Icc (-T) T := fun s => ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hpid : ∀ s, |s| ≤ T → p s = s := fun s hs => by
    obtain ⟨h1, h2⟩ := abs_le.mp hs
    simp only [hp, min_eq_right h2, max_eq_right h1]
  have hXc : ContinuousOn X (Set.Icc (-T) T) := fun s hs =>
    (hX s (abs_le.mpr hs)).continuousAt.continuousWithinAt
  have hΛ := continuousOn_gen hL
  set Λc : ℝ → E →L[ℝ] E := fun s => gen deg L (p s) with hΛc
  set Xc : ℝ → E := fun s => X (p s) with hXcd
  have hΛcc : Continuous Λc := hΛ.comp_continuous hpc hpm
  have hXcc : Continuous Xc := hXc.comp_continuous hpc hpm
  have h₁ : ∀ t, |t| ≤ T → Xc t = Xc 0 + ∫ s in (0 : ℝ)..t, Λc s (Xc s) := fun t ht => by
    have hsub : ∀ s ∈ Set.uIcc 0 t, |s| ≤ T := fun s hs => by
      have : |s| ≤ |t| := by
        rcases le_total 0 t with h0 | h0
        · rw [Set.uIcc_of_le h0] at hs
          rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
        · rw [Set.uIcc_of_ge h0] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
      exact this.trans ht
    have e1 : ∫ s in (0 : ℝ)..t, Λc s (Xc s) = ∫ s in (0 : ℝ)..t, gen deg L s (X s) :=
      integral_congr fun s hs => by simp only [Λc, Xc, hpid s (hsub s hs)]
    have hcont : ContinuousOn (fun s => gen deg L s (X s)) (Set.uIcc 0 t) :=
      ((hΛ.clm_apply hXc).mono fun s hs => abs_le.mp (hsub s hs))
    rw [e1, integral_eq_sub_of_hasDerivAt (fun s hs => hX s (hsub s hs)) (hcont.intervalIntegrable)]
    simp only [Xc, hpid t ht, hpid 0 (by rw [abs_zero]; exact hT)]
    abel
  have h₂ := hasSum_iter_of_le hΛcc hXcc h₁ ht
  have e2 : Xc 0 = X 0 := by simp only [Xc, hpid 0 (by rw [abs_zero]; exact hT)]
  have e3 : Xc t = X t := by simp only [Xc, hpid t ht]
  rw [e2, e3] at h₂
  have h₃ : ∀ k, iter Λc (fun _ => X 0) k t = iter (gen deg L) (fun _ => X 0) k t := fun k =>
    iter_congr (fun s hs => by simp only [Λc, hpid s hs]) k t ht
  simp only [h₃] at h₂
  have hLt := summable_radius hL ht
  have h₄ := (tsum_words_le (fun a => norm_nonneg (L a)) hLt).1
  refine hasSum_list (fun k => hasSum_iter_gen_le hL (X 0) k t ht) h₂ ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) (h₄.mul_right ‖X 0‖)
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_act_le l (X 0)) (abs_nonneg _)

end Words

/-! ### Banach algebras -/

section Algebra
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] [CompleteSpace 𝔹] {α : Type*} [Countable α]
  {deg : α → ℕ} {D : α → 𝔹}

omit [CompleteSpace 𝔹] [Countable α] in
theorem act_mul_right' (l : List α) (x : 𝔹) :
    act (fun a => (ContinuousLinearMap.mul ℝ 𝔹).flip (D a)) l x = x * (l.map D).prod := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [act_concat, ih, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      ← mul_assoc]
    rfl

omit [CompleteSpace 𝔹] [Countable α] in
theorem act_neg_mul_left (l : List α) (x : 𝔹) :
    act (fun a => (-(ContinuousLinearMap.mul ℝ 𝔹)) (D a)) l x =
      (-1 : ℝ) ^ l.length • ((l.map D).reverse.prod * x) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [act_concat, ih, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons, List.length_append, List.length_singleton, pow_succ]
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply', mul_smul_comm, mul_assoc,
      neg_smul, mul_neg_one]

/-- **The equation `X' = X G(s)` at a finite radius**, the earliest letter first. -/
theorem hasSum_mul_right_le {T : ℝ} (hD : Summable fun a => ‖D a‖ * T ^ deg a) {X : ℝ → 𝔹}
    (hX : ∀ s, |s| ≤ T → HasDerivAt X (X s * gen deg D s) s) {t : ℝ} (ht : |t| ≤ T) :
    HasSum (fun l : List α => coef deg t l • (X 0 * (l.map D).prod)) (X t) := by
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have h1 := hasSum_words_le (L := fun a => (ContinuousLinearMap.mul ℝ 𝔹).flip (D a))
    (summable_map_le hT hD _) (X := X) (fun s hs => by
      rw [map_gen_le hD (ContinuousLinearMap.mul ℝ 𝔹).flip hs]
      exact hX s hs) ht
  simpa only [act_mul_right'] using h1

/-- **The equation `X' = -G(s) X` at a finite radius**, the latest letter first. -/
theorem hasSum_neg_mul_left_le {T : ℝ} (hD : Summable fun a => ‖D a‖ * T ^ deg a) {X : ℝ → 𝔹}
    (hX : ∀ s, |s| ≤ T → HasDerivAt X (-(gen deg D s * X s)) s) {t : ℝ} (ht : |t| ≤ T) :
    HasSum (fun l : List α => ((-1 : ℝ) ^ l.length * coef deg t l) • ((l.map D).reverse.prod * X 0))
      (X t) := by
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have h1 := hasSum_words_le (L := fun a => (-(ContinuousLinearMap.mul ℝ 𝔹)) (D a))
    (summable_map_le hT hD _) (X := X) (fun s hs => by
      rw [map_gen_le hD (-(ContinuousLinearMap.mul ℝ 𝔹)) hs]
      exact hX s hs) ht
  refine h1.congr_fun fun l => ?_
  rw [act_neg_mul_left, smul_smul, mul_comm]

end Algebra

end IntervalDyson

end GibbsDepth
