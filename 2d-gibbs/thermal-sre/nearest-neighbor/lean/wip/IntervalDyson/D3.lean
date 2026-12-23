import D2

noncomputable section
open Matrix Finset intervalIntegral MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

namespace GibbsDepth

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

end GibbsDepth
