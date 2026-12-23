import GibbsDepth.Propagator
import GibbsDepth.GateCalculus

/-!
# Dyson series with polynomial generators on an interval (P1b)

The ordered exponential of a generator that is a convergent power series in the time, `G(s) = ∑ s^m G_m`, is a sum over
words of letters. A letter `a` carries the operator `G a` and the degree `deg a`; the coefficient of a word is the integral
of the monomials of its letters over a simplex of times, `t^(n + ∑ deg) κ(deg)` with `κ(m) = ∏_j 1/(j + m₁ + ⋯ + m_j)`
(`simplexWeight`). Sums over local pieces `G_m = ∑_Y G_{m,Y}` are covered by taking the pairs `(Y, m)` as letters.

* `IntervalDyson.hasSum_words`: the solution of `X' = (∑' a, s ^ deg a • L a) X` in a real Banach space is the sum over all
  words, with the coefficients `IntervalDyson.coef`. `IntervalDyson.norm_all_words` bounds the sum of the norms by
  `exp (∫₀^|t| ∑ ℓ_a s ^ deg a ds)`, and `IntervalDyson.hasSum_coef_mul_prod` is the exact sum of the majorants.
* `nestedComm`: nested commutators, the last letter outermost. `nestedComm_eq_sum_sides` expands them into words with
  sides (`sideWord`, `sideSign`, `sideWord_eq_prod`), and `nestedComm_eq_zero_of_commute` is the vanishing when a letter
  commutes with the nested commutator of the earlier ones.
* The matrix cases (`W Y W†` and `W† Y W` for `W' = i G(s) W`, and `X' = X D(s)`) are in `DriftDyson.lean`.
-/

noncomputable section
open Matrix Finset intervalIntegral MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

namespace GibbsDepth

/-! ### The weights of the monomials on a simplex -/

/-- **The integral of a monomial over a simplex.** The integral of `s₁^{m₁} ⋯ s_k^{m_k}` over `0 < s₁ < ⋯ < s_k < 1` is the
product of the numbers `1 / (j + m₁ + ⋯ + m_j)` for `j = 1, …, k`. -/
def simplexWeight (m : List ℕ) : ℝ :=
  ((List.range m.length).map fun j => ((j + 1 + (m.take (j + 1)).sum : ℕ) : ℝ)⁻¹).prod

@[simp] theorem simplexWeight_nil : simplexWeight [] = 1 := by simp [simplexWeight]

/-- The last time variable is integrated last. -/
theorem simplexWeight_concat (m : List ℕ) (a : ℕ) :
    simplexWeight (m ++ [a]) = simplexWeight m * ((m.length + 1 + (m.sum + a) : ℕ) : ℝ)⁻¹ := by
  rw [simplexWeight, List.length_append, List.length_singleton, List.range_succ, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton, List.take_of_length_le (by simp), List.sum_append,
    List.sum_singleton, simplexWeight]
  congr 2
  refine List.map_congr_left fun j hj => ?_
  rw [List.take_append_of_le_length (Nat.succ_le_of_lt (List.mem_range.mp hj))]

theorem simplexWeight_pos (m : List ℕ) : 0 < simplexWeight m :=
  List.prod_pos fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact inv_pos.mpr (by exact_mod_cast (by omega : 0 < j + 1 + (m.take (j + 1)).sum))

theorem simplexWeight_nonneg (m : List ℕ) : 0 ≤ simplexWeight m := (simplexWeight_pos m).le

/-- The weight is at most the volume of the simplex. -/
theorem simplexWeight_le (m : List ℕ) : simplexWeight m ≤ 1 / (m.length).factorial := by
  induction m using List.reverseRecOn with
  | nil => simp
  | append_singleton m a ih =>
    rw [simplexWeight_concat, List.length_append, List.length_singleton, Nat.factorial_succ, Nat.cast_mul,
      one_div, mul_inv, mul_comm, ← one_div (m.length.factorial : ℝ)]
    refine mul_le_mul (inv_anti₀ (by positivity) ?_) ih (simplexWeight_nonneg m) (by positivity)
    exact_mod_cast (by omega : m.length + 1 ≤ m.length + 1 + (m.sum + a))

theorem simplexWeight_le_one (m : List ℕ) : simplexWeight m ≤ 1 :=
  (simplexWeight_le m).trans (div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos _) (Nat.cast_nonneg _))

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

namespace IntervalDyson

/-! ### Letters with degrees -/

section Letters
variable {α : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {deg : α → ℕ} {L : α → E →L[ℝ] E}
  {x₀ : E}

/-- Apply the maps `L a` for the letters `a` of a list, the first letter first. -/
def act (L : α → E →L[ℝ] E) (l : List α) (x : E) : E := l.foldl (fun y a => L a y) x

@[simp] theorem act_nil (x : E) : act L [] x = x := rfl

theorem act_concat (l : List α) (a : α) (x : E) : act L (l ++ [a]) x = L a (act L l x) := by
  rw [act, List.foldl_append]; rfl

theorem norm_act_le (l : List α) (x : E) : ‖act L l x‖ ≤ (l.map fun a => ‖L a‖).prod * ‖x‖ := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [act_concat, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    calc ‖L a (act L l x)‖ ≤ ‖L a‖ * ‖act L l x‖ := (L a).le_opNorm _
      _ ≤ ‖L a‖ * ((l.map fun a => ‖L a‖).prod * ‖x‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = _ := by ring

/-- **The coefficient of a word** `l` at the time `t`. The letter `a` carries the monomial `s ^ deg a` in its time
variable, and the variables are ordered as the letters of the word. -/
def coef (deg : α → ℕ) (t : ℝ) (l : List α) : ℝ := t ^ (l.length + (l.map deg).sum) * simplexWeight (l.map deg)

@[simp] theorem coef_nil (t : ℝ) : coef deg t [] = 1 := by simp [coef]

theorem abs_coef (t : ℝ) (l : List α) : |coef deg t l| = coef deg |t| l := by
  rw [coef, coef, abs_mul, abs_pow, abs_of_nonneg (simplexWeight_nonneg _)]

theorem coef_nonneg {t : ℝ} (ht : 0 ≤ t) (l : List α) : 0 ≤ coef deg t l :=
  mul_nonneg (pow_nonneg ht _) (simplexWeight_nonneg _)

theorem coef_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (l : List α) : coef deg s l ≤ coef deg t l :=
  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst _) (simplexWeight_nonneg _)

/-- The integral over the last time variable. -/
theorem integral_coef (t : ℝ) (l : List α) (a : α) :
    ∫ s in (0 : ℝ)..t, s ^ deg a * coef deg s l = coef deg t (l ++ [a]) := by
  have e : ∀ s : ℝ, s ^ deg a * coef deg s l =
      simplexWeight (l.map deg) * s ^ (l.length + (l.map deg).sum + deg a) := fun s => by
    rw [coef, pow_add s _ (deg a)]; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, integral_pow, coef, List.map_append, List.map_singleton, simplexWeight_concat,
    List.length_append, List.length_singleton, List.length_map, List.sum_append, List.sum_singleton,
    show l.length + 1 + ((l.map deg).sum + deg a) = l.length + (l.map deg).sum + deg a + 1 by ring]
  push_cast
  rw [zero_pow (Nat.succ_ne_zero _), sub_zero]
  ring

/-- A product of one factor for every letter. -/
theorem coef_le (t : ℝ) (l : List α) : |coef deg t l| ≤ (l.map fun a => |t| ^ (deg a + 1)).prod := by
  rw [abs_coef, coef]
  refine (mul_le_of_le_one_right (by positivity) (simplexWeight_le_one _)).trans (le_of_eq ?_)
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
    rw [← ih, ← pow_add]
    congr 1
    ring

/-- The sum over the words of length `k` of a product of one factor for every letter. -/
theorem summable_prod {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (h : Summable f) (k : ℕ) :
    Summable fun a : Fin k → α => ((List.ofFn a).map f).prod := by
  induction k with
  | zero => exact (hasSum_fintype _).summable
  | succ k ih =>
    refine (Fin.snocEquiv fun _ => α).summable_iff.mp ?_
    refine (h.mul_of_nonneg ih hf fun a => List.prod_nonneg fun x hx => ?_).congr fun p => ?_
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
      exact hf b
    · simp only [Function.comp_apply, Fin.snocEquiv_apply, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
        List.concat_eq_append, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      ring

/-- The letters define a generator that is an entire function of the time. -/
def gen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (deg : α → ℕ) (G : α → F) (s : ℝ) : F :=
  ∑' a, s ^ deg a • G a

section Gen
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {G : α → F}

omit [CompleteSpace F] in
theorem summable_norm_gen (h : ∀ ρ : ℝ, Summable fun a => ‖G a‖ * ρ ^ deg a) (s : ℝ) :
    Summable fun a => ‖s ^ deg a • G a‖ := by
  refine (h |s|).congr fun a => ?_
  rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]

theorem hasSum_gen (h : ∀ ρ : ℝ, Summable fun a => ‖G a‖ * ρ ^ deg a) (s : ℝ) :
    HasSum (fun a => s ^ deg a • G a) (gen deg G s) := (summable_norm_gen h s).of_norm.hasSum

theorem continuous_gen (h : ∀ ρ : ℝ, Summable fun a => ‖G a‖ * ρ ^ deg a) : Continuous (gen deg G) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  refine (continuousOn_tsum (s := Metric.ball s 1) (fun a => ((continuous_pow (deg a)).smul continuous_const).continuousOn)
    (h (|s| + 1)) fun a x hx => ?_).continuousAt (Metric.ball_mem_nhds s one_pos)
  rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (norm_nonneg _)
  have h₁ := abs_sub_abs_le_abs_sub x s
  rw [Metric.mem_ball, Real.dist_eq] at hx
  linarith

end Gen

end Letters

end IntervalDyson

namespace IntervalDyson

/-! ### The expansion in words -/

theorem ofFn_snoc {α : Type*} {k : ℕ} (a : Fin k → α) (b : α) :
    List.ofFn (Fin.snoc a b : Fin (k + 1) → α) = List.ofFn a ++ [b] := by
  simp only [List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]

theorem abs_le_of_mem_uIoc {s t : ℝ} (hs : s ∈ Set.uIoc 0 t) : |s| ≤ |t| := by
  rcases le_total 0 t with h0 | h0
  · rw [Set.uIoc_of_le h0] at hs
    rw [abs_of_pos hs.1, abs_of_nonneg h0]; exact hs.2
  · rw [Set.uIoc_of_ge h0] at hs
    rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]

section Expansion
variable {α : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {deg : α → ℕ} {L : α → E →L[ℝ] E}

theorem continuous_coef (l : List α) : Continuous fun s : ℝ => coef deg s l := by
  unfold coef
  fun_prop

/-- The words of a fixed length are absolutely summable. -/
theorem summable_norm_word (hL : ∀ ρ : ℝ, Summable fun a => ‖L a‖ * ρ ^ deg a) (x₀ : E) (k : ℕ) (t : ℝ) :
    Summable fun a : Fin k → α => ‖coef deg t (List.ofFn a) • act L (List.ofFn a) x₀‖ := by
  have h₁ : Summable fun a => |t| ^ (deg a + 1) * ‖L a‖ := ((hL |t|).mul_left |t|).congr fun a => by
    rw [pow_succ]; ring
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
    ((summable_prod (fun a => by positivity) h₁ k).mul_right ‖x₀‖)
  rw [norm_smul, Real.norm_eq_abs, List.prod_map_mul, mul_assoc]
  exact mul_le_mul (coef_le _ _) (norm_act_le _ _) (norm_nonneg _) ((abs_nonneg _).trans (coef_le _ _))

variable [Countable α] [CompleteSpace E]

/-- **The iterated integrals of an entire generator** are sums over the words of a fixed length. -/
theorem hasSum_iter_gen (hL : ∀ ρ : ℝ, Summable fun a => ‖L a‖ * ρ ^ deg a) (x₀ : E) (k : ℕ) (t : ℝ) :
    HasSum (fun a : Fin k → α => coef deg t (List.ofFn a) • act L (List.ofFn a) x₀)
      (iter (gen deg L) (fun _ => x₀) k t) := by
  induction k generalizing t with
  | zero =>
    simp [iter]
  | succ k ih =>
    -- the last letter and the word of the other letters
    let f : α × (Fin k → α) → ℝ → E := fun p s =>
      (s ^ deg p.1 * coef deg s (List.ofFn p.2)) • L p.1 (act L (List.ofFn p.2) x₀)
    let c : α × (Fin k → α) → ℝ := fun p =>
      ‖L p.1‖ * |t| ^ deg p.1 * ‖coef deg |t| (List.ofFn p.2) • act L (List.ofFn p.2) x₀‖
    have hc : Summable c := (hL |t|).mul_of_nonneg (summable_norm_word hL x₀ k |t|) (fun a => by positivity)
      fun a => norm_nonneg _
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
      have h₁ : Summable fun p => f p s := Summable.of_norm_bounded hc fun p => hf p s hs
      have h₂ := h₁.hasSum.prod_fiberwise fun b => by
        have h₃ := ((L b).hasSum (ih s)).const_smul (s ^ deg b)
        refine h₃.congr_fun fun a => ?_
        simp only [f, map_smul, smul_smul]
      have h₄ := (ContinuousLinearMap.apply ℝ E (iter (gen deg L) (fun _ => x₀) k s)).hasSum (hasSum_gen hL s)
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

/-! ### The sum of the norms -/

/-- The integral over `[0, t]` of the function `∑ ℓ a s ^ deg a`. -/
def mass (deg : α → ℕ) (ℓ : α → ℝ) (t : ℝ) : ℝ := ∑' a, ℓ a * (t ^ (deg a + 1) / (deg a + 1))

omit [Countable α] in
theorem summable_mass {ℓ : α → ℝ} (hℓ : ∀ a, 0 ≤ ℓ a) (h : ∀ ρ : ℝ, Summable fun a => ℓ a * ρ ^ deg a) (t : ℝ) :
    Summable fun a => ℓ a * (t ^ (deg a + 1) / (deg a + 1)) := by
  refine Summable.of_norm_bounded ((h |t|).mul_left |t|) fun a => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (hℓ a),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ deg a + 1)]
  calc ℓ a * (|t| ^ (deg a + 1) / (deg a + 1)) ≤ ℓ a * |t| ^ (deg a + 1) :=
        mul_le_mul_of_nonneg_left (div_le_self (by positivity) (by linarith [(Nat.cast_nonneg (deg a) : (0 : ℝ) ≤ _)]))
          (hℓ a)
    _ = _ := by rw [pow_succ]; ring

omit [Countable α] in
theorem act_smul_id (ℓ : α → ℝ) (l : List α) :
    act (fun a => ℓ a • ContinuousLinearMap.id ℝ ℝ) l 1 = (l.map ℓ).prod := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [act_concat, ih, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    simp [mul_comm]

/-- **The sum of the majorants, exactly.** The simplices of all orders of the times fill the cube, so the sum over the
words of length `k` is `(∫₀ᵗ ∑ ℓ a s ^ deg a)^k / k!`. -/
theorem hasSum_coef_mul_prod {ℓ : α → ℝ} (hℓ : ∀ a, 0 ≤ ℓ a) (h : ∀ ρ : ℝ, Summable fun a => ℓ a * ρ ^ deg a) (k : ℕ)
    (t : ℝ) : HasSum (fun a : Fin k → α => coef deg t (List.ofFn a) * ((List.ofFn a).map ℓ).prod)
      (mass deg ℓ t ^ k / k.factorial) := by
  let L : α → ℝ →L[ℝ] ℝ := fun a => ℓ a • ContinuousLinearMap.id ℝ ℝ
  have hL : ∀ ρ : ℝ, Summable fun a => ‖L a‖ * ρ ^ deg a := fun ρ => (h ρ).congr fun a => by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_of_nonneg (hℓ a)]
  have hsum := fun k t => hasSum_iter_gen (deg := deg) hL (1 : ℝ) k t
  simp only [L, act_smul_id, smul_eq_mul] at hsum
  -- the first iterated integral
  let g : ℝ → ℝ := fun s => gen deg L s 1
  have hg : Continuous g := (continuous_gen hL).clm_apply continuous_const
  have hg' : ∀ s x, gen deg L s x = g s * x := fun s x => by
    have := (gen deg L s).map_smul x 1
    rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at this
    exact this
  have h₁ : ∀ t, iter (gen deg L) (fun _ => 1) 1 t = mass deg ℓ t := fun t => by
    refine (hsum 1 t).unique ?_
    refine (Equiv.funUnique (Fin 1) α).symm.hasSum_iff.mp ((summable_mass hℓ h t).hasSum.congr_fun fun a => ?_)
    simp [coef, simplexWeight]
    ring
  have h₂ : ∀ t, HasDerivAt (mass deg ℓ) (g t) t := fun t => by
    have h₃ := integral_hasDerivAt_right (hg.intervalIntegrable 0 t) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    refine h₃.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    exact (h₁ s).symm
  have h₃ : mass deg ℓ 0 = 0 := by rw [← h₁]; exact integral_same
  -- all iterated integrals
  have h₄ : ∀ k t, iter (gen deg L) (fun _ => 1) k t = mass deg ℓ t ^ k / k.factorial := fun k => by
    induction k with
    | zero => intro t; simp [iter]
    | succ k ih =>
      intro t
      have h₅ : ∀ s, HasDerivAt (fun s => mass deg ℓ s ^ (k + 1) / (k + 1).factorial)
          (g s * (mass deg ℓ s ^ k / k.factorial)) s := fun s => by
        refine (((h₂ s).pow (k + 1)).div_const _).congr_deriv ?_
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      have h₆ : Continuous fun s => g s * (mass deg ℓ s ^ k / k.factorial) :=
        hg.mul (((continuous_iff_continuousAt.mpr fun s => (h₂ s).continuousAt).pow k).div_const _)
      change ∫ s in (0 : ℝ)..t, gen deg L s (iter (gen deg L) (fun _ => 1) k s) = _
      simp only [hg', ih]
      rw [integral_eq_sub_of_hasDerivAt (fun s _ => h₅ s) (h₆.intervalIntegrable 0 t), h₃,
        zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero]
  rw [← h₄]
  exact hsum k t

end Expansion

end IntervalDyson

namespace IntervalDyson

/-! ### Sums over all words -/

section Words
variable {α : Type*} {F : Type*} [NormedAddCommGroup F] {deg : α → ℕ} {ℓ : α → ℝ}

/-- A sum over all lists from the sums over the lists of a fixed length. -/
theorem hasSum_list [CompleteSpace F] {f : List α → F} {g : ℕ → F} {x : F}
    (h₁ : ∀ k, HasSum (fun a : Fin k → α => f (List.ofFn a)) (g k)) (h₂ : HasSum g x)
    (h₃ : Summable fun l => ‖f l‖) : HasSum f x := by
  have h₄ : Summable (f ∘ (List.equivSigmaTuple (α := α)).symm) :=
    (List.equivSigmaTuple (α := α)).symm.summable_iff.mpr h₃.of_norm
  refine (List.equivSigmaTuple (α := α)).symm.hasSum_iff.mp (HasSum.sigma_of_hasSum h₂ (fun k => ?_) h₄)
  exact h₁ k

/-- Summability over all lists from bounds for the lists of a fixed length. -/
theorem summable_list {f : List α → ℝ} (hf : ∀ l, 0 ≤ f l) {B : ℕ → ℝ} (hB : Summable B)
    (h₁ : ∀ k, Summable fun a : Fin k → α => f (List.ofFn a)) (h₂ : ∀ k, ∑' a : Fin k → α, f (List.ofFn a) ≤ B k) :
    Summable f ∧ ∑' l, f l ≤ ∑' k, B k := by
  have h₃ : Summable (f ∘ (List.equivSigmaTuple (α := α)).symm) := by
    refine (summable_sigma_of_nonneg fun p => hf _).mpr ⟨h₁, ?_⟩
    exact Summable.of_nonneg_of_le (fun k => tsum_nonneg fun a => hf _) h₂ hB
  have h₄ : Summable f := (List.equivSigmaTuple (α := α)).symm.summable_iff.mp h₃
  refine ⟨h₄, ?_⟩
  rw [← (List.equivSigmaTuple (α := α)).symm.tsum_eq f]
  change ∑' p, (f ∘ (List.equivSigmaTuple (α := α)).symm) p ≤ _
  rw [h₃.tsum_sigma]
  exact Summable.tsum_le_tsum h₂ (Summable.of_nonneg_of_le (fun k => tsum_nonneg fun a => hf _) h₂ hB) hB

variable [NormedSpace ℝ F] [Countable α]

/-- **Bounds for sums over words.** If the vector `v l` of a word is at most the product of the numbers `ℓ a` of its
letters times `C`, the words of length `k` contribute at most `C (∫ ∑ ℓ a s ^ deg a)^k / k!`. -/
theorem norm_words (hℓ : ∀ a, 0 ≤ ℓ a) (h : ∀ ρ : ℝ, Summable fun a => ℓ a * ρ ^ deg a) {v : List α → F} {C : ℝ}
    (hv : ∀ l, ‖v l‖ ≤ (l.map ℓ).prod * C) (k : ℕ) (t : ℝ) :
    Summable (fun a : Fin k → α => ‖coef deg t (List.ofFn a) • v (List.ofFn a)‖) ∧
      ∑' a : Fin k → α, ‖coef deg t (List.ofFn a) • v (List.ofFn a)‖ ≤ mass deg ℓ |t| ^ k / k.factorial * C := by
  have h₁ := (hasSum_coef_mul_prod hℓ h k |t|).mul_right C
  have h₂ : ∀ a : Fin k → α, ‖coef deg t (List.ofFn a) • v (List.ofFn a)‖ ≤
      coef deg |t| (List.ofFn a) * ((List.ofFn a).map ℓ).prod * C := fun a => by
    rw [norm_smul, Real.norm_eq_abs, abs_coef, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv _) (coef_nonneg (abs_nonneg t) _)
  have h₃ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h₂ h₁.summable
  exact ⟨h₃, (h₃.tsum_le_tsum h₂ h₁.summable).trans_eq h₁.tsum_eq⟩

theorem norm_all_words (hℓ : ∀ a, 0 ≤ ℓ a) (h : ∀ ρ : ℝ, Summable fun a => ℓ a * ρ ^ deg a) {v : List α → F} {C : ℝ}
    (hv : ∀ l, ‖v l‖ ≤ (l.map ℓ).prod * C) (t : ℝ) :
    Summable (fun l : List α => ‖coef deg t l • v l‖) ∧
      ∑' l : List α, ‖coef deg t l • v l‖ ≤ Real.exp (mass deg ℓ |t|) * C := by
  have h₁ := (Real.summable_pow_div_factorial (mass deg ℓ |t|)).mul_right C
  obtain ⟨h₂, h₃⟩ := summable_list (f := fun l : List α => ‖coef deg t l • v l‖) (fun l => norm_nonneg _) h₁
    (fun k => (norm_words hℓ h hv k t).1) fun k => (norm_words hℓ h hv k t).2
  refine ⟨h₂, h₃.trans_eq ?_⟩
  rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

end Words

section Solution
variable {α : Type*} [Countable α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {deg : α → ℕ} {L : α → E →L[ℝ] E}

/-- **The expansion of a solution in words.** If `X' = Λ X` with the generator `Λ s = ∑ s ^ deg a L a`, then `X t` is the
sum over all words. -/
theorem hasSum_words (hL : ∀ ρ : ℝ, Summable fun a => ‖L a‖ * ρ ^ deg a) {X : ℝ → E}
    (hX : ∀ s, HasDerivAt X (gen deg L s (X s)) s) (t : ℝ) :
    HasSum (fun l : List α => coef deg t l • act L l (X 0)) (X t) :=
  hasSum_list (fun k => hasSum_iter_gen hL (X 0) k t) (hasSum_iter (continuous_gen hL) hX t)
    (norm_all_words (fun a => norm_nonneg (L a)) hL (fun l => norm_act_le l (X 0)) t).1

end Solution

/-- A continuous linear map can be applied to the coefficients of a generator. -/
theorem map_gen {α F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {deg : α → ℕ} {G : α → F} (h : ∀ ρ : ℝ, Summable fun a => ‖G a‖ * ρ ^ deg a) (R : F →L[ℝ] F')
    (s : ℝ) : gen deg (fun a => R (G a)) s = R (gen deg G s) := by
  refine HasSum.tsum_eq ((R.hasSum (hasSum_gen h s)).congr_fun fun a => ?_)
  rw [map_smul]

theorem summable_map {α F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {deg : α → ℕ} {G : α → F} (h : ∀ ρ : ℝ, Summable fun a => ‖G a‖ * ρ ^ deg a) (R : F →L[ℝ] F')
    (ρ : ℝ) : Summable fun a => ‖R (G a)‖ * ρ ^ deg a := by
  refine Summable.of_norm_bounded ((h |ρ|).mul_left ‖R‖) fun a => ?_
  rw [norm_mul, norm_norm, norm_pow, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (R.le_opNorm _) (by positivity)

end IntervalDyson

/-! ### Nested commutators and their sides -/

section NestedComm
variable {R : Type*} [Ring R]

/-- **Nested commutators.** `nestedComm [g₀, g₁, …, g_{k-1}] O = [g_{k-1}, …, [g₁, [g₀, O]] …]`, so the last letter of the
list is outermost. -/
def nestedComm (l : List R) (O : R) : R := l.foldl (fun X g => g * X - X * g) O

@[simp] theorem nestedComm_nil (O : R) : nestedComm [] O = O := rfl

theorem nestedComm_cons (g : R) (l : List R) (O : R) : nestedComm (g :: l) O = nestedComm l (g * O - O * g) := rfl

theorem nestedComm_append (l l' : List R) (O : R) : nestedComm (l ++ l') O = nestedComm l' (nestedComm l O) := by
  rw [nestedComm, List.foldl_append]; rfl

theorem nestedComm_concat (l : List R) (g : R) (O : R) :
    nestedComm (l ++ [g]) O = g * nestedComm l O - nestedComm l O * g := nestedComm_append l [g] O

@[simp] theorem nestedComm_zero (l : List R) : nestedComm l (0 : R) = 0 := by
  induction l with
  | nil => rfl
  | cons g l ih => rw [nestedComm_cons, mul_zero, zero_mul, sub_zero, ih]

theorem nestedComm_smul {𝕜 : Type*} [Monoid 𝕜] [DistribMulAction 𝕜 R] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]
    (c : 𝕜) (l : List R) (O : R) : nestedComm l (c • O) = c • nestedComm l O := by
  induction l generalizing O with
  | nil => rfl
  | cons g l ih => rw [nestedComm_cons, nestedComm_cons, ← ih, mul_smul_comm, smul_mul_assoc, smul_sub]

theorem nestedComm_add (l : List R) (O O' : R) : nestedComm l (O + O') = nestedComm l O + nestedComm l O' := by
  induction l generalizing O O' with
  | nil => rfl
  | cons g l ih =>
    rw [nestedComm_cons, nestedComm_cons, nestedComm_cons, ← ih]
    congr 1
    noncomm_ring

/-- **Vanishing.** If a letter commutes with the nested commutator of the letters before it, the nested commutator
vanishes. -/
theorem nestedComm_eq_zero_of_commute {l₁ l₂ : List R} {g O : R} (h : Commute g (nestedComm l₁ O)) :
    nestedComm (l₁ ++ g :: l₂) O = 0 := by
  rw [nestedComm_append, nestedComm_cons, h.eq, sub_self, nestedComm_zero]

/-- **Letters with sides**, applied in the order of the list. A letter with the side `true` multiplies from the right,
a letter with the side `false` from the left. -/
def sideWord (c : List (R × Bool)) (O : R) : R := c.foldl (fun X p => if p.2 then X * p.1 else p.1 * X) O

@[simp] theorem sideWord_nil (O : R) : sideWord [] O = O := rfl

theorem sideWord_append (c c' : List (R × Bool)) (O : R) : sideWord (c ++ c') O = sideWord c' (sideWord c O) := by
  rw [sideWord, List.foldl_append]; rfl

theorem sideWord_concat (c : List (R × Bool)) (p : R × Bool) (O : R) :
    sideWord (c ++ [p]) O = if p.2 then sideWord c O * p.1 else p.1 * sideWord c O := by
  rw [sideWord_append]; rfl

/-- The letters on the left side, the latest one first. -/
def leftLetters (c : List (R × Bool)) : List R := ((c.filter fun p => !p.2).map Prod.fst).reverse

/-- The letters on the right side, the earliest one first. -/
def rightLetters (c : List (R × Bool)) : List R := (c.filter fun p => p.2).map Prod.fst

/-- A word with sides is a product: the left letters, the middle, the right letters. -/
theorem sideWord_eq_prod (c : List (R × Bool)) (O : R) :
    sideWord c O = (leftLetters c).prod * O * (rightLetters c).prod := by
  induction c using List.reverseRecOn with
  | nil => simp [leftLetters, rightLetters]
  | append_singleton c p ih =>
    rw [sideWord_concat, ih]
    rcases p with ⟨g, _ | _⟩ <;> simp [leftLetters, rightLetters, List.filter_append, mul_assoc]

omit [Ring R] in
/-- The sign of the sides: `-1` for every letter on the right. -/
def sideSign (c : List (R × Bool)) : ℤ := (-1) ^ (c.filter fun p => p.2).length

omit [Ring R] in
@[simp] theorem sideSign_nil : sideSign ([] : List (R × Bool)) = 1 := rfl

omit [Ring R] in
theorem sideSign_concat (c : List (R × Bool)) (p : R × Bool) :
    sideSign (c ++ [p]) = sideSign c * if p.2 then -1 else 1 := by
  rcases p with ⟨g, _ | _⟩ <;> simp [sideSign, List.filter_append, pow_succ]

theorem sideWord_smul {𝕜 : Type*} [Monoid 𝕜] [DistribMulAction 𝕜 R] [IsScalarTower 𝕜 R R]
    [SMulCommClass 𝕜 R R] (z : 𝕜) (c : List (R × Bool)) (O : R) : sideWord c (z • O) = z • sideWord c O := by
  rw [sideWord_eq_prod, sideWord_eq_prod, mul_smul_comm, smul_mul_assoc]

/-- **The two sides of the commutators.** A nested commutator is the sum over the choices of a side for every letter,
with the sign `-1` for every letter on the right. -/
theorem nestedComm_eq_sum_sides {k : ℕ} (g : Fin k → R) (O : R) :
    nestedComm (List.ofFn g) O =
      ∑ s : Fin k → Bool, sideSign (List.ofFn fun j => (g j, s j)) • sideWord (List.ofFn fun j => (g j, s j)) O := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ∀ (s : Fin k → Bool) (b : Bool), (List.ofFn fun j : Fin (k + 1) => (g j, (Fin.snoc s b : Fin (k + 1) → Bool) j))
        = (List.ofFn fun j : Fin k => (g j.castSucc, s j)) ++ [(g (Fin.last k), b)] := by
      intro s b
      rw [List.ofFn_succ', List.concat_eq_append]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    rw [List.ofFn_succ', List.concat_eq_append, nestedComm_concat, ih (fun j => g j.castSucc),
      ← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.snocEquiv_apply, e, sideWord_concat, sideSign_concat, if_true, if_false, Bool.false_eq_true]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, mul_neg_one, neg_smul, mul_one, add_comm, ← sub_eq_add_neg]

end NestedComm

end GibbsDepth
