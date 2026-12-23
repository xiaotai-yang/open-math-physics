import GibbsDepth.Propagator
import GibbsDepth.Quadrature
import LocalExpectations.DigitFlows
import LocalExpectations.LocalWords
import LocalExpectations.WordExpectation

/-!
# Word sums for time-ordered exponentials

A generator is given as a word sum at every time, uniformly in the input bits. This file shows that its
propagator is one plus a word sum. The sum is finite, the places and the coefficients do not depend on the
input, and the number of words is under control.

**Finite sums for the Dyson series.** `nest` replaces every integral from `0` to `t` in the Dyson series by
a quadrature rule on `[0, t]`. The rule has positive weights and is exact for polynomials of low degree. So
it is very accurate for functions with an entire extension.
* `Entire M f`: the function `f` has an entire extension that is bounded by `M` on the disk of radius two.
  This is preserved by sums, products, exponentials and evolutions.
* `norm_dyson_sub_nest_le`: the error of the nested sums. The generator only has to be close to a function
  with an entire extension.
* `exists_entire_prop`, `exists_entire_propInv`: propagators are close to entire functions of their final
  time.

**Word sums.**
* `NearWords.nest`: the nested sums of a word sum are word sums. A sum over `n` times costs a factor `N + 1`
  for each time in the weight that counts the words, and nothing in the weight of the coefficients.
* `NearWords.prop_sub_one`, `NearWords.propInv_sub_one`: the propagator and its inverse, minus one. The
  error is `propError`.
* `Letter.tr`, `NearWords.tr` and further rules for near words.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset GibbsDepth MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

section EntireExtensions

/-! ### Entire extensions -/

section Entire
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The function has an entire extension that is bounded by `M` on the disk of radius two. -/
def Entire (M : ℝ) (f : ℝ → E) : Prop :=
  ∃ F : ℂ → E, Differentiable ℂ F ∧ (∀ t : ℝ, F t = f t) ∧ ∀ z : ℂ, ‖z‖ ≤ 2 → ‖F z‖ ≤ M

namespace Entire
variable {M M' : ℝ} {f g : ℝ → E}

theorem const (c : E) : Entire ‖c‖ fun _ => c :=
    ⟨fun _ => c, differentiable_const c, fun _ => rfl, fun _ _ => le_rfl⟩

theorem mono (h : Entire M f) (hM : M ≤ M') : Entire M' f := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨F, h1, h2, fun z hz => (h3 z hz).trans hM⟩

theorem congr (h : Entire M f) (e : ∀ t, g t = f t) : Entire M g := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨F, h1, fun t => (h2 t).trans (e t).symm, h3⟩

theorem continuous (h : Entire M f) : Continuous f := by
  obtain ⟨F, h1, h2, -⟩ := h
  rw [← funext h2]
  exact h1.continuous.comp Complex.continuous_ofReal

theorem norm_le (h : Entire M f) {t : ℝ} (ht : |t| ≤ 2) : ‖f t‖ ≤ M := by
  obtain ⟨F, -, h2, h3⟩ := h
  rw [← h2 t]
  exact h3 _ (by rwa [Complex.norm_real, Real.norm_eq_abs])

theorem nonneg (h : Entire M f) : 0 ≤ M := (norm_nonneg _).trans (h.norm_le (t := 0) (by simp))

theorem add (h : Entire M f) (h' : Entire M' g) : Entire (M + M') fun t => f t + g t := by
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨G, h1', h2', h3'⟩ := h'
  exact ⟨fun z => F z + G z, h1.add h1', fun t => by simp only [h2, h2'], fun z hz =>
    (norm_add_le _ _).trans (add_le_add (h3 z hz) (h3' z hz))⟩

theorem smul (c : ℂ) (h : Entire M f) : Entire (‖c‖ * M) fun t => c • f t := by
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨fun z => c • F z, h1.const_smul c, fun t => by simp only [h2], fun z hz => ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h3 z hz) (norm_nonneg c)

theorem neg (h : Entire M f) : Entire M fun t => -f t := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨fun z => -F z, h1.neg, fun t => by simp only [h2], fun z hz => (norm_neg _).le.trans (h3 z hz)⟩

theorem sub (h : Entire M f) (h' : Entire M' g) : Entire (M + M') fun t => f t - g t :=
  (h.add h'.neg).congr fun _ => sub_eq_add_neg _ _

theorem sum {ι : Type*} (s : Finset ι) {M : ι → ℝ} {f : ι → ℝ → E} (h : ∀ i ∈ s, Entire (M i) (f i)) :
    Entire (∑ i ∈ s, M i) fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : E)
  | insert i s hi ih =>
    have h1 := (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using h1

/-- Multiplication with the variable. -/
theorem time_smul (h : Entire M f) : Entire (2 * M) fun t => (t : ℂ) • f t := by
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨fun z => z • F z, differentiable_id.smul h1, fun t => by simp only [h2], fun z hz => ?_⟩
  rw [norm_smul]
  exact mul_le_mul hz (h3 z hz) (norm_nonneg _) zero_le_two

theorem comp_mul (h : Entire M f) {a : ℝ} (ha : |a| ≤ 1) : Entire M fun t => f (t * a) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨fun z => F (z * a), h1.comp (differentiable_id.mul_const _), fun t => ?_, fun z hz => h3 _ ?_⟩
  · beta_reduce; rw [← Complex.ofReal_mul, h2]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖z‖ * |a| ≤ 2 * 1 := mul_le_mul hz ha (abs_nonneg a) zero_le_two
      _ = 2 := mul_one 2

theorem clm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] (φ : E →L[ℂ] E') (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)
    (h : Entire M f) : Entire M fun t => φ (f t) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact
    ⟨fun z => φ (F z), φ.differentiable.comp h1, fun t => by simp only [h2], fun z hz =>
      (hφ _).trans (h3 z hz)⟩

end Entire

namespace Entire
variable {n : Type*} [Fintype n] [DecidableEq n] {M M' : ℝ} {f g : ℝ → Matrix n n ℂ}

theorem mul (h : Entire M f) (h' : Entire M' g) : Entire (M * M') fun t => f t * g t := by
  have hM := h.nonneg
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨G, h1', h2', h3'⟩ := h'
  exact ⟨fun z => F z * G z, h1.mul h1', fun t => by simp only [h2, h2'], fun z hz =>
    (norm_mul_le _ _).trans (mul_le_mul (h3 z hz) (h3' z hz) (norm_nonneg _) hM)⟩

theorem exp (h : Entire M f) : Entire (Real.exp M) fun t => NormedSpace.exp (f t) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  have h4 : Differentiable ℂ (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) := fun x =>
    (NormedSpace.exp_analytic (𝕂 := ℂ) x).differentiableAt
  exact ⟨fun z => NormedSpace.exp (F z), h4.comp h1, fun t => by simp only [h2], fun z hz =>
    (Restoration.norm_exp_le_exp _).trans (Real.exp_le_exp.mpr (h3 z hz))⟩

theorem transpose (h : Entire M f) : Entire M fun t => (f t)ᵀ :=
  h.clm (LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv n n ℂ ℂ).toLinearMap)
    fun x => (GibbsDepth.norm_transpose x).le

/-- **Evolutions.** The time and the Hamiltonian may both depend on the variable. -/
theorem evo {K : ℝ → Matrix n n ℂ} {τ : ℝ → ℝ} {κ : ℝ} (hK : Entire κ fun s => (τ s : ℂ) • K s)
    (h : Entire M f) : Entire (Real.exp (2 * κ) * M) fun s => evo (K s) (τ s) (f s) := by
  have h1 := (hK.smul Complex.I).exp
  have h2 := (hK.smul (-Complex.I)).exp
  rw [norm_neg, Complex.norm_I, one_mul] at h2
  rw [Complex.norm_I, one_mul] at h1
  refine (((h1.mul h).mul h2).mono (le_of_eq ?_)).congr fun s => ?_
  · rw [mul_right_comm, ← Real.exp_add, ← two_mul]
  · rw [GibbsDepth.evo, smul_smul, smul_smul, neg_mul]

end Entire
end Entire

end EntireExtensions

section NestedSums

/-! ### Nested sums for time-ordered integrals -/

section Nest
variable {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ} (r : Quadrature.Rule N)

/-- **The nested sums** that replace the terms of the Dyson series. The integral from `0` to `t` is replaced
by the rule on the interval `[0, t]`. -/
def nest (A : ℝ → Matrix n n ℂ) : ℕ → ℝ → Matrix n n ℂ
  | 0, _ => 1
  | k + 1, t => ∑ i, ((t * r.p i : ℝ) : ℂ) • (nest A k (t * r.x i) * A (t * r.x i))

variable {r} {A G : ℝ → Matrix n n ℂ} {α δ M : ℝ}

theorem node_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin r.m) : t * r.x i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ht.1 (r.mem i).1, mul_le_one₀ ht.2 (r.mem i).1 (r.mem i).2⟩

theorem weight_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin r.m) : 0 ≤ t * r.p i :=
  mul_nonneg ht.1 (r.pos i)

/-- A weighted sum over the nodes is at most the largest value. -/
theorem norm_rule_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {f : Fin r.m → E} {B : ℝ} (hB : ∀ i, ‖f i‖ ≤ B) :
    ‖∑ i, ((t * r.p i : ℝ) : ℂ) • f i‖ ≤ B := by
  calc _ ≤ ∑ i, r.p i * B := norm_sum_le_of_le _ fun i _ => by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg ht i)]
        refine mul_le_mul ?_ (hB i) (norm_nonneg _) (r.pos i)
        exact mul_le_of_le_one_left (r.pos i) ht.2
    _ = B := by rw [← sum_mul, r.sum_eq, one_mul]

theorem continuous_nest (hA : Continuous A) (k : ℕ) : Continuous (nest r A k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    refine continuous_finset_sum _ fun i _ => ?_
    refine (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).smul ?_
    exact (ih.comp (continuous_id.mul continuous_const)).mul (hA.comp (continuous_id.mul continuous_const))

theorem norm_nest_le (hA : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖A s‖ ≤ α) (hα : 0 ≤ α) (k : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖nest r A k t‖ ≤ α ^ k := by
  induction k with
  | zero => intro t _; rw [nest, pow_zero]; exact norm_one_matrix_le
  | succ k ih =>
    intro t ht
    refine norm_rule_sum_le ht fun i => ?_
    rw [pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul (ih _ (node_mem ht i)) (hA _ (node_mem ht i)) (norm_nonneg _)
      (by positivity))

theorem Entire.nest (h : Entire M G) (k : ℕ) : Entire ((2 * M) ^ k) (nest r G k) := by
  have hM := h.nonneg
  induction k with
  | zero =>
    refine (Entire.const (1 : Matrix n n ℂ)).mono ?_
    rw [pow_zero]; exact norm_one_matrix_le
  | succ k ih =>
    have h1 : ∀ i ∈ (univ : Finset (Fin r.m)), Entire (r.p i * (2 * M) ^ (k + 1)) fun t =>
        ((t * r.p i : ℝ) : ℂ) • (LocalExpectations.nest r G k (t * r.x i) * G (t * r.x i)) := fun i _ => by
      have hx : |r.x i| ≤ 1 := by rw [abs_of_nonneg (r.mem i).1]; exact (r.mem i).2
      have h2 := (((ih.mul h).comp_mul hx).time_smul).smul (r.p i : ℂ)
      refine (h2.mono (le_of_eq ?_)).congr fun t => ?_
      · rw [Complex.norm_real, Real.norm_of_nonneg (r.pos i), pow_succ]; ring
      · rw [smul_smul, ← Complex.ofReal_mul, mul_comm (r.p i)]
    refine (Entire.sum univ h1).mono (le_of_eq ?_)
    rw [← sum_mul, r.sum_eq, one_mul]

/-- Two generators that are close have close nested sums. -/
theorem norm_nest_sub_le (hA : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖A s‖ ≤ α) (hG : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖G s‖ ≤ α)
    (hAG : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖A s - G s‖ ≤ δ) (hα : 1 ≤ α) (hδ : 0 ≤ δ) (k : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖nest r A k t - nest r G k t‖ ≤ k * α ^ k * δ := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  induction k with
  | zero => intro t _; simp [nest]
  | succ k ih =>
    intro t ht
    have e : nest r A (k + 1) t - nest r G (k + 1) t = ∑ i, ((t * r.p i : ℝ) : ℂ) •
        ((nest r A k (t * r.x i) - nest r G k (t * r.x i)) * A (t * r.x i) +
          nest r G k (t * r.x i) * (A (t * r.x i) - G (t * r.x i))) := by
      rw [nest, nest, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← smul_sub]
      congr 1
      noncomm_ring
    rw [e]
    refine norm_rule_sum_le ht fun i => ?_
    have hx := node_mem ht i
    calc _ ≤ k * α ^ k * δ * α + α ^ k * δ := (norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul (ih _ hx) (hA _ hx) (norm_nonneg _) (by positivity)))
          ((norm_mul_le _ _).trans (mul_le_mul (norm_nest_le hG hα0 k _ hx) (hAG _ hx) (norm_nonneg _)
            (by positivity))))
      _ ≤ k * α ^ k * δ * α + α ^ k * δ * α := by
          have h3 : α ^ k * δ ≤ α ^ k * δ * α := le_mul_of_one_le_right (by positivity) hα
          linarith
      _ = _ := by push_cast; ring

/-- **The error of the nested sums.** The generator `A` is close to a generator `G` with an entire extension.
-/
theorem norm_dyson_sub_nest_le (hAc : Continuous A) (hA : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖A s‖ ≤ α)
    (hG : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖G s‖ ≤ α) (hAG : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖A s - G s‖ ≤ δ)
    (hGe : Entire M G) (hα : 1 ≤ α) (hδ : 0 ≤ δ) (hM : 1 ≤ M) (k : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖dyson A k t - nest r A k t‖ ≤
      k * (2 * (k * α ^ k * δ) + 4 * (α ^ k * (2 * M) ^ k * (1 / 2) ^ N)) := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  induction k with
  | zero => intro t _; simp [nest, dyson]
  | succ k ih =>
    intro t ht
    -- the integral on the unit interval
    have hD : Continuous fun s => dyson A k s * A s := (continuous_dyson hAc k).mul hAc
    have hR : Continuous fun s => nest r A k s * A s := (continuous_nest hAc k).mul hAc
    have hS : Continuous fun s => nest r G k s * G s := ((hGe.nest k).mul hGe).continuous
    have hs : Continuous fun s : ℝ => t * s := continuous_const.mul continuous_id
    have e1 : dyson A (k + 1) t = (t : ℂ) • ∫ s in (0 : ℝ)..1, dyson A k (t * s) * A (t * s) := by
      have h1 := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (fun s => dyson A k s * A s) t
      rw [mul_zero, mul_one] at h1
      refine h1.symm.trans ?_
      ext i j; exact Complex.real_smul
    have e2 : nest r A (k + 1) t = (t : ℂ) • ∑ i, (r.p i : ℂ) • (nest r A k (t * r.x i) * A (t * r.x i)) := by
      rw [nest, smul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_smul, Complex.ofReal_mul]
    set η : ℝ := ((k : ℝ) + 1) * α ^ (k + 1) * δ with hη
    have hη0 : 0 ≤ η := by positivity
    -- the integrand and its entire approximation
    have h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖nest r A k s * A s - nest r G k s * G s‖ ≤ η := fun s hs => by
      have e : nest r A k s * A s - nest r G k s * G s =
          (nest r A k s - nest r G k s) * A s + nest r G k s * (A s - G s) := by noncomm_ring
      rw [e]
      calc _ ≤ k * α ^ k * δ * α + α ^ k * δ := (norm_add_le _ _).trans (add_le_add
            ((norm_mul_le _ _).trans (mul_le_mul (norm_nest_sub_le hA hG hAG hα hδ k _ hs) (hA _ hs)
              (norm_nonneg _) (by positivity)))
            ((norm_mul_le _ _).trans (mul_le_mul (norm_nest_le hG hα0 k _ hs) (hAG _ hs) (norm_nonneg _)
              (by positivity))))
        _ ≤ k * α ^ k * δ * α + α ^ k * δ * α := by
            have h3 : α ^ k * δ ≤ α ^ k * δ * α := le_mul_of_one_le_right (by positivity) hα
            linarith
        _ = η := by rw [hη]; ring
    have h3 : ‖(∫ s in (0 : ℝ)..1, nest r G k (t * s) * G (t * s)) -
        ∑ i, (r.p i : ℂ) • (nest r G k (t * r.x i) * G (t * r.x i))‖ ≤ 4 * ((2 * M) ^ k * M) * (1 / 2) ^ N :=
          by
      obtain ⟨F, f1, f2, f3⟩ := (((hGe.nest (r := r) k).mul hGe).comp_mul (a := t)
        (by rw [abs_of_nonneg ht.1]; exact ht.2))
      have h4 := r.norm_integral_sub_le f1 (a := 0) (M := (2 * M) ^ k * M) fun z hz => f3 z (by
        have h5 := norm_add_le (z - ((0 + 1 / 2 : ℝ) : ℂ)) ((0 + 1 / 2 : ℝ) : ℂ)
        rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at h5
        linarith)
      simp only [zero_add, f2] at h4
      simpa only [mul_comm t] using h4
    have h4 : ‖(∫ s in (0 : ℝ)..1, dyson A k (t * s) * A (t * s)) -
        ∑ i, (r.p i : ℂ) • (nest r A k (t * r.x i) * A (t * r.x i))‖ ≤
        k * (2 * (k * α ^ k * δ) + 4 * (α ^ k * (2 * M) ^ k * (1 / 2) ^ N)) * α + η +
          4 * ((2 * M) ^ k * M) * (1 / 2) ^ N + η := by
      have e : (∫ s in (0 : ℝ)..1, dyson A k (t * s) * A (t * s)) -
          ∑ i, (r.p i : ℂ) • (nest r A k (t * r.x i) * A (t * r.x i)) =
          (∫ s in (0 : ℝ)..1, (dyson A k (t * s) - nest r A k (t * s)) * A (t * s)) +
          (∫ s in (0 : ℝ)..1, (nest r A k (t * s) * A (t * s) - nest r G k (t * s) * G (t * s))) +
          ((∫ s in (0 : ℝ)..1, nest r G k (t * s) * G (t * s)) -
            ∑ i, (r.p i : ℂ) • (nest r G k (t * r.x i) * G (t * r.x i))) -
          ∑ i, (r.p i : ℂ) •
            (nest r A k (t * r.x i) * A (t * r.x i) - nest r G k (t * r.x i) * G (t * r.x i)) := by
        have i1 : IntervalIntegrable (fun s => dyson A k (t * s) * A (t * s)) volume 0 1 :=
          (hD.comp hs).intervalIntegrable 0 1
        have i2 : IntervalIntegrable (fun s => nest r A k (t * s) * A (t * s)) volume 0 1 :=
          (hR.comp hs).intervalIntegrable 0 1
        have i3 : IntervalIntegrable (fun s => nest r G k (t * s) * G (t * s)) volume 0 1 :=
          (hS.comp hs).intervalIntegrable 0 1
        have j1 : ∫ s in (0 : ℝ)..1, (dyson A k (t * s) - nest r A k (t * s)) * A (t * s) =
            (∫ s in (0 : ℝ)..1, dyson A k (t * s) * A (t * s)) - ∫ s in (0 : ℝ)..1, nest r A k (t * s) *
              A (t * s) := by
          refine Eq.trans ?_ (intervalIntegral.integral_sub i1 i2)
          exact intervalIntegral.integral_congr fun s _ => Matrix.sub_mul _ _ _
        have j2 : ∫ s in (0 : ℝ)..1, (nest r A k (t * s) * A (t * s) - nest r G k (t * s) * G (t * s)) =
            (∫ s in (0 : ℝ)..1, nest r A k (t * s) * A (t * s)) - ∫ s in (0 : ℝ)..1, nest r G k (t * s) *
              G (t * s) :=
          intervalIntegral.integral_sub i2 i3
        simp only [smul_sub, sum_sub_distrib]
        rw [j1, j2]
        abel
      rw [e]
      have b1 : ‖∫ s in (0 : ℝ)..1, (dyson A k (t * s) - nest r A k (t * s)) * A (t * s)‖ ≤
          k * (2 * (k * α ^ k * δ) + 4 * (α ^ k * (2 * M) ^ k * (1 / 2) ^ N)) * α := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := k * (2 * (k * α ^ k * δ) + 4 * (α ^ k * (2 * M) ^ k * (1 / 2) ^ N)) * α) fun s hs => ?_).trans
            ?_
        · rw [Set.uIoc_of_le zero_le_one] at hs
          have hx : t * s ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hs.1.le, mul_le_one₀ ht.2 hs.1.le hs.2⟩
          exact (norm_mul_le _ _).trans (mul_le_mul (ih _ hx) (hA _ hx) (norm_nonneg _) (by positivity))
        · rw [sub_zero, abs_one, mul_one]
      have b2 : ‖∫ s in (0 : ℝ)..1, (nest r A k (t * s) * A (t * s) - nest r G k (t * s) * G (t * s))‖ ≤ η :=
        by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) fun s hs => ?_).trans ?_
        · rw [Set.uIoc_of_le zero_le_one] at hs
          exact h2 _ ⟨mul_nonneg ht.1 hs.1.le, mul_le_one₀ ht.2 hs.1.le hs.2⟩
        · rw [sub_zero, abs_one, mul_one]
      have b3 : ‖∑ i, (r.p i : ℂ) • (nest r A k (t * r.x i) * A (t * r.x i) -
          nest r G k (t * r.x i) * G (t * r.x i))‖ ≤ η := by
        have := norm_rule_sum_le (r := r) (t := 1) ⟨zero_le_one, le_rfl⟩ fun i => h2 _ (node_mem ht i)
        simpa only [one_mul] using this
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add b1 b2)) h3)) b3)
    rw [e1, e2, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (h4.trans ?_)
    have hp : 1 ≤ α ^ (k + 1) := one_le_pow₀ hα
    have hq : (2 * M) ^ k * M ≤ (2 * M) ^ (k + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by positivity : 0 ≤ 2 * M) k]
    have hq2 : (2 * M) ^ k ≤ (2 * M) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ k)
    have hN : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
    have c1 : (2 * M) ^ k * M * (1 / 2) ^ N ≤ α ^ (k + 1) * (2 * M) ^ (k + 1) * (1 / 2) ^ N := by
      refine mul_le_mul_of_nonneg_right (hq.trans (le_mul_of_one_le_left (by positivity) hp)) hN
    have c2 : k * (α ^ (k + 1) * (2 * M) ^ k * (1 / 2) ^ N) ≤
        k * (α ^ (k + 1) * (2 * M) ^ (k + 1) * (1 / 2) ^ N) := by gcongr
    calc _ = 2 * (k * (k * α ^ (k + 1) * δ)) + 4 * (k * (α ^ (k + 1) * (2 * M) ^ k * (1 / 2) ^ N)) + 2 * η +
          4 * ((2 * M) ^ k * M * (1 / 2) ^ N) := by rw [pow_succ α]; ring
      _ ≤ 2 * (k * (k * α ^ (k + 1) * δ)) + 4 * (k * (α ^ (k + 1) * (2 * M) ^ (k + 1) * (1 / 2) ^ N)) + 2 *
        η +
          4 * (α ^ (k + 1) * (2 * M) ^ (k + 1) * (1 / 2) ^ N) := by linarith
      _ ≤ _ := by
          have c3 : (0 : ℝ) ≤ k * (α ^ (k + 1) * δ) := by positivity
          rw [hη]; push_cast; nlinarith

end Nest

end NestedSums

section PropagatorWords

/-! ### Transposed words -/

theorem supportedOn_transpose {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {Z : Finset V} {A : Op V q}
    (h : SupportedOn Z A) : SupportedOn Z Aᵀ := by
  obtain ⟨M, rfl⟩ := h.exists_embed
  have e : (embed Z M)ᵀ = embed Z Mᵀ := by
    ext i j
    rw [transpose_apply, embed_apply, embed_apply, transpose_apply]
    by_cases h' : AgreeOff Z i j
    · rw [if_pos h', if_pos h'.symm]
    · rw [if_neg h', if_neg fun h'' => h' h''.symm]
  rw [e]
  exact supportedOn_embed Z _

section Words
variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q ρ : ℕ}
  [NeZero q] {A Λ μ P P' M M' δ δ' : ℝ} {f g : 𝒳.Cfg → Op W q}

/-- The transposed letter. -/
def Letter.tr (a : Letter 𝒳 pos q ρ A) : Letter 𝒳 pos q ρ A where
  op x := (a.op x)ᵀ
  patch := a.patch
  diam := a.diam
  supp x := supportedOn_transpose (a.supp x)
  loc x x' h := by rw [a.loc x x' h]
  norm_le x := by rw [GibbsDepth.norm_transpose]; exact a.norm_le x
  digits u := (digitNorm_transpose (R := 𝒳.R) fun y => a.op (u, y)).le.trans (a.digits u)

theorem Letter.prod_tr (l : List (Letter 𝒳 pos q ρ A)) (x : 𝒳.Cfg) :
    Letter.prod (l.reverse.map Letter.tr) x = (Letter.prod l x)ᵀ := by
  induction l with
  | nil => simp [Letter.prod]
  | cons a l ih =>
    rw [List.reverse_cons, List.map_append, Letter.prod_append, ih]
    have h : Letter.prod (a :: l) x = a.op x * Letter.prod l x := by simp [Letter.prod]
    rw [h, transpose_mul]
    simp [Letter.prod, Letter.tr]

theorem Words.tr (h : Words 𝒳 pos ρ A Λ μ P M f) : Words 𝒳 pos ρ A Λ μ P M fun x => (f x)ᵀ := by
  obtain ⟨m, c, w, h1, h2, h3⟩ := h
  refine ⟨m, c, fun i => (w i).reverse.map Letter.tr, ?_, ?_, fun x => ?_⟩
  · simpa only [List.length_map, List.length_reverse] using h1
  · simpa only [List.length_map, List.length_reverse] using h2
  · beta_reduce
    rw [h3 x, transpose_sum]
    exact sum_congr rfl fun i _ => by rw [transpose_smul, Letter.prod_tr]

/-! ### More rules for near words -/

theorem NearWords.tr (h : NearWords 𝒳 pos ρ A Λ μ P M δ f) : NearWords 𝒳 pos ρ A Λ μ P M δ fun x => (f x)ᵀ :=
    by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨_, h1.tr, fun x => ?_⟩
  rw [← transpose_sub, GibbsDepth.norm_transpose]
  exact h2 x

theorem NearWords.congr (h : NearWords 𝒳 pos ρ A Λ μ P M δ f) (hf : ∀ x, g x = f x) :
    NearWords 𝒳 pos ρ A Λ μ P M δ g := by rwa [funext hf]

/-- A small change of the family. -/
theorem NearWords.trans (h : NearWords 𝒳 pos ρ A Λ μ P M δ f) (hf : ∀ x, ‖g x - f x‖ ≤ δ') :
    NearWords 𝒳 pos ρ A Λ μ P M (δ' + δ) g := by
  obtain ⟨g₀, h1, h2⟩ := h
  exact ⟨g₀, h1, fun x => (norm_sub_le_norm_sub_add_norm_sub _ (f x) _).trans (add_le_add (hf x) (h2 x))⟩

theorem NearWords.zero : NearWords 𝒳 pos ρ A Λ μ 0 0 0 (fun _ => (0 : Op W q)) := Words.zero.near

theorem NearWords.smul (c : ℂ) (h : NearWords 𝒳 pos ρ A Λ μ P M δ f) :
    NearWords 𝒳 pos ρ A Λ μ (‖c‖ * P) M (‖c‖ * δ) fun x => c • f x := by
  obtain ⟨g₀, h1, h2⟩ := h
  refine ⟨_, h1.smul c, fun x => ?_⟩
  rw [← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_left (h2 x) (norm_nonneg c)

theorem NearWords.neg (h : NearWords 𝒳 pos ρ A Λ μ P M δ f) : NearWords 𝒳 pos ρ A Λ μ P M δ fun x => -f x :=
  ((h.smul (-1)).mono (by simp) le_rfl (by simp)).congr fun x => by rw [neg_one_smul]

theorem NearWords.sum {ι : Type*} (s : Finset ι) {P M δ : ι → ℝ} {f : ι → 𝒳.Cfg → Op W q}
    (h : ∀ i ∈ s, NearWords 𝒳 pos ρ A Λ μ (P i) (M i) (δ i) (f i)) :
    NearWords 𝒳 pos ρ A Λ μ (∑ i ∈ s, P i) (∑ i ∈ s, M i) (∑ i ∈ s, δ i) fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using NearWords.zero
  | insert i s hi ih =>
    have h1 := (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using h1

variable {N : ℕ} (r : Quadrature.Rule N) {𝒜 ℬ : ℝ → 𝒳.Cfg → Op W q}

/-! ### Word sums for propagators -/

/-- The nested sums of a family of word sums. -/
theorem NearWords.nest (hΛ : 1 ≤ Λ) (hμ : 0 ≤ μ) (hP0 : 0 ≤ P) (hδ : 0 ≤ δ) (hP : P + δ ≤ 1 / 2)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, NearWords 𝒳 pos ρ A Λ μ P M δ (𝒜 s)) (k : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, NearWords 𝒳 pos ρ A Λ μ (P ^ k) ((r.m * M) ^ k) (k * δ)
      fun x => LocalExpectations.nest r (fun s => 𝒜 s x) k t := by
  have hP1 : P ≤ 1 := by linarith
  induction k with
  | zero =>
    intro t _
    simpa [LocalExpectations.nest] using (Words.one (𝒳 := 𝒳) (pos := pos) (q := q) (ρ := ρ) (A := A)).near
  | succ k ih =>
    intro t ht
    have h1 : ∀ i ∈ (univ : Finset (Fin r.m)),
      NearWords 𝒳 pos ρ A Λ μ (r.p i * P ^ (k + 1)) ((r.m * M) ^ k * M)
        (r.p i * ((k + 1) * δ)) fun x => ((t * r.p i : ℝ) : ℂ) •
          (LocalExpectations.nest r (fun s => 𝒜 s x) k (t * r.x i) * 𝒜 (t * r.x i) x) := fun i _ => by
      have hx := node_mem ht i
      have h2 := (ih _ hx).mul_of_norm_le hΛ hμ (h _ hx) (G := P + δ) fun x => (h _ hx).norm_le hΛ x
      have hc : ‖((t * r.p i : ℝ) : ℂ)‖ ≤ r.p i := by
        rw [Complex.norm_real, Real.norm_of_nonneg (weight_nonneg ht i)]
        exact mul_le_of_le_one_left (r.pos i) ht.2
      refine (h2.smul _).mono ?_ le_rfl ?_
      · rw [← pow_succ]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      · refine mul_le_mul hc ?_ (by positivity) (r.pos i)
        have h3 : P ^ k * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right (pow_le_one₀ hP0 hP1) hδ
        have h4 : (k : ℝ) * δ * (P + δ) ≤ k * δ * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
    refine (NearWords.sum univ h1).mono (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_)
    · rw [← sum_mul, r.sum_eq, one_mul]
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]; ring
    · rw [← sum_mul, r.sum_eq, one_mul]; push_cast; ring

/-- The error in `NearWords.prop_sub_one`. -/
def propError (K N : ℕ) (δ δ' Mₑ : ℝ) : ℝ :=
  K ^ 2 * δ + 2 * K ^ 3 * δ' + 4 * K ^ 2 * ((2 * Mₑ) ^ K * (1 / 2) ^ N) + 2 * (1 / 2) ^ K

/-- **Word sums for propagators.** Let the generator be a small word sum at every time, and let it be close to
a function with an entire extension. Then the propagator minus one is a small word sum. The number `K` is the
length at which the Dyson series is cut off, and `N` is the degree of the quadrature rule. -/
theorem NearWords.prop_sub_one (hΛ : 1 ≤ Λ) (hμ : 0 ≤ μ) (hP0 : 0 ≤ P) (hM0 : 0 ≤ M) (hδ : 0 ≤ δ)
    (hP : P + δ ≤ 1 / 2) (hM : (N + 1) * M ≤ 1 / 2)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, NearWords 𝒳 pos ρ A Λ μ P M δ (𝒜 s)) (hc : ∀ x, Continuous fun s => 𝒜 s x)
    {Mₑ : ℝ} (hMₑ : 1 ≤ Mₑ) (hB : ∀ x, Entire Mₑ fun s => ℬ s x) (hδ' : 0 ≤ δ')
    (hAB : ∀ x, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖𝒜 s x - ℬ s x‖ ≤ δ')
      (hB1 : ∀ x, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖ℬ s x‖ ≤ 1)
    (K : ℕ) : NearWords 𝒳 pos ρ A Λ μ (2 * P) (2 * ((N + 1) * M)) (propError K N δ δ' Mₑ)
      fun x => prop (fun s => 𝒜 s x) 1 - 1 := by
  obtain ⟨r⟩ := Quadrature.exists_rule N
  have hA1 : ∀ x, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖𝒜 s x‖ ≤ 1 / 2 := fun x s hs => ((h s hs).norm_le hΛ x).trans hP
  have h01 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm : (r.m : ℝ) * M ≤ (N + 1) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast r.card_le) hM0
  have hgeo : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 / 2 → ∑ k ∈ range (K - 1), t ^ (k + 1) ≤ 2 * t := fun {t} ht ht2 => by
    have h1 : ∑ k ∈ range (K - 1), t ^ k ≤ (1 - t)⁻¹ := by
      have h2 := (summable_geometric_of_lt_one ht (by linarith)).sum_le_tsum (range (K - 1))
        fun k _ => pow_nonneg ht k
      rwa [tsum_geometric_of_lt_one ht (by linarith)] at h2
    have h3 : (1 - t)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    calc _ = (∑ k ∈ range (K - 1), t ^ k) * t := by rw [sum_mul]; exact sum_congr rfl fun k _ => pow_succ _ _
      _ ≤ 2 * t := mul_le_mul_of_nonneg_right (h1.trans h3) ht
  -- the nested sums of positive order
  have hw := NearWords.sum (range (K - 1)) fun k _ => NearWords.nest r hΛ hμ hP0 hδ hP h (k + 1) 1 h01
  -- the error for one input
  have herr : ∀ x, ‖(prop (fun s => 𝒜 s x) 1 - 1) - ∑ k ∈ range (K - 1),
      LocalExpectations.nest r (fun s => 𝒜 s x) (k + 1) 1‖ ≤
        2 * K ^ 3 * δ' + 4 * K ^ 2 * ((2 * Mₑ) ^ K * (1 / 2) ^ N) + 2 * (1 / 2) ^ K := fun x => by
    have hs := (summable_dyson (hc x) 1)
    have hd : ∀ k, ‖dyson (fun s => 𝒜 s x) k 1‖ ≤ (1 / 2) ^ k := fun k => by
      -- only times in the unit interval matter
      have h1 : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖dyson (fun s => 𝒜 s x) k t‖ ≤ (1 / 2) ^ k := by
        intro k
        induction k with
        | zero => intro t _; rw [pow_zero]; exact norm_one_matrix_le
        | succ k ih =>
          intro t ht
          refine
            (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 / 2) ^ (k + 1)) fun s hs => ?_).trans
              ?_
          · rw [Set.uIoc_of_le ht.1] at hs
            have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
            rw [pow_succ]
            exact (norm_mul_le _ _).trans
              (mul_le_mul (ih s hs') (hA1 x s hs') (norm_nonneg _) (by positivity))
          · rw [sub_zero, abs_of_nonneg ht.1]
            exact mul_le_of_le_one_right (by positivity) ht.2
      exact h1 k 1 h01
    have e1 : prop (fun s => 𝒜 s x) 1 = ∑ k ∈ range K, dyson (fun s => 𝒜 s x) k 1 +
        ∑' k, dyson (fun s => 𝒜 s x) (k + K) 1 := (hs.sum_add_tsum_nat_add K).symm
    have htail : ‖∑' k, dyson (fun s => 𝒜 s x) (k + K) 1‖ ≤ 2 * (1 / 2) ^ K := by
      have h2 : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + K)) (2 * (1 / 2) ^ K) := by
        simpa only [pow_add] using hasSum_geometric_two.mul_right ((1 / 2 : ℝ) ^ K)
      exact tsum_of_norm_bounded h2 fun k => hd (k + K)
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      have h3 : ‖prop (fun s => 𝒜 s x) 1 - 1‖ ≤ 2 := by
        have h4 : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) 1 := by
          have := hasSum_geometric_two.mul_right (1 / 2 : ℝ)
          simpa only [pow_succ, mul_one_div_cancel (two_ne_zero' ℝ)] using this
        have h5 : prop (fun s => 𝒜 s x) 1 - 1 = ∑' k, dyson (fun s => 𝒜 s x) (k + 1) 1 := by
          rw [prop, hs.tsum_eq_zero_add]
          change (1 : Op W q) + _ - 1 = _
          rw [add_sub_cancel_left]
        rw [h5]
        exact (tsum_of_norm_bounded h4 fun k => hd (k + 1)).trans one_le_two
      simpa using h3
    · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have e2 : prop (fun s => 𝒜 s x) 1 - 1 - ∑ k ∈ range K',
        LocalExpectations.nest r (fun s => 𝒜 s x) (k + 1) 1 =
          ∑ k ∈ range K',
            (dyson (fun s => 𝒜 s x) (k + 1) 1 - LocalExpectations.nest r (fun s => 𝒜 s x) (k + 1) 1) +
            ∑' k, dyson (fun s => 𝒜 s x) (k + (K' + 1)) 1 := by
        rw [e1, sum_range_succ', sum_sub_distrib]
        change _ + (1 : Op W q) + _ - 1 - _ = _
        abel
      rw [e2]
      refine (norm_add_le _ _).trans (add_le_add ?_ htail)
      have hterm : ∀ k ∈ range K', ‖dyson (fun s => 𝒜 s x) (k + 1) 1 -
          LocalExpectations.nest r (fun s => 𝒜 s x) (k + 1) 1‖ ≤
          (K' + 1 : ℝ) * (2 * ((K' + 1 : ℝ) * δ') + 4 * ((2 * Mₑ) ^ (K' + 1) * (1 / 2) ^ N)) := fun k hk => by
        have hk' : k + 1 ≤ K' + 1 := by have := mem_range.mp hk; omega
        have hk2 : ((k + 1 : ℕ) : ℝ) ≤ K' + 1 := by exact_mod_cast hk'
        have h6 :=
          norm_dyson_sub_nest_le (r := r) (hc x) (α := 1) (fun s hs => (hA1 x s hs).trans (by norm_num))
          (hB1 x) (hAB x) (hB x) le_rfl hδ' hMₑ (k + 1) 1 h01
        rw [one_pow, mul_one, one_mul] at h6
        refine h6.trans (mul_le_mul hk2 (add_le_add ?_ ?_) (by positivity) (by positivity))
        · gcongr
        · have h7 : (2 * Mₑ) ^ (k + 1) ≤ (2 * Mₑ) ^ (K' + 1) := pow_le_pow_right₀ (by linarith) hk'
          gcongr
      refine (norm_sum_le_of_le _ hterm).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      have h8 : (K' : ℝ) ≤ K' + 1 := by linarith
      calc _ ≤ (K' + 1 : ℝ) * ((K' + 1 : ℝ) *
            (2 * ((K' + 1 : ℝ) * δ') + 4 * ((2 * Mₑ) ^ (K' + 1) * (1 / 2) ^ N))) :=
            mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = _ := by push_cast; ring
  refine (hw.trans herr).mono (hgeo hP0 (by linarith)) ?_ ?_
  · refine le_trans (sum_le_sum fun k _ => pow_le_pow_left₀ (by positivity) hm (k + 1))
      (hgeo (by positivity) hM)
  · rw [propError]
    have h9 : ∑ k ∈ range (K - 1), ((k + 1 : ℕ) : ℝ) * δ ≤ K ^ 2 * δ := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hδ
      calc ∑ k ∈ range (K - 1), ((k + 1 : ℕ) : ℝ) ≤ ∑ _k ∈ range (K - 1), (K : ℝ) :=
            sum_le_sum fun k hk => by have := mem_range.mp hk; exact_mod_cast (by omega : k + 1 ≤ K)
        _ = (K - 1 : ℕ) * K := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ K * K := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le K 1) (Nat.cast_nonneg K)
        _ = K ^ 2 := (sq _).symm
    linarith

/-- The same for the inverse propagator. -/
theorem NearWords.propInv_sub_one (hΛ : 1 ≤ Λ) (hμ : 0 ≤ μ) (hP0 : 0 ≤ P) (hM0 : 0 ≤ M) (hδ : 0 ≤ δ)
    (hP : P + δ ≤ 1 / 2) (hM : (N + 1) * M ≤ 1 / 2)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, NearWords 𝒳 pos ρ A Λ μ P M δ (𝒜 s)) (hc : ∀ x, Continuous fun s => 𝒜 s x)
    {Mₑ : ℝ} (hMₑ : 1 ≤ Mₑ) (hB : ∀ x, Entire Mₑ fun s => ℬ s x) (hδ' : 0 ≤ δ')
    (hAB : ∀ x, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖𝒜 s x - ℬ s x‖ ≤ δ')
      (hB1 : ∀ x, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖ℬ s x‖ ≤ 1)
    (K : ℕ) : NearWords 𝒳 pos ρ A Λ μ (2 * P) (2 * ((N + 1) * M)) (propError K N δ δ' Mₑ)
      fun x => propInv (fun s => 𝒜 s x) 1 - 1 := by
  have h1 :=
    NearWords.prop_sub_one (𝒜 := fun s x => -(𝒜 s x)ᵀ) (ℬ := fun s x => -(ℬ s x)ᵀ) hΛ hμ hP0 hM0 hδ hP hM
    (fun s hs => (h s hs).tr.neg) (fun x => (hc x).matrix_transpose.neg) hMₑ
      (fun x => (hB x).transpose.neg) hδ'
    (fun x s hs => by
      rw [neg_sub_neg, ← transpose_sub, GibbsDepth.norm_transpose, norm_sub_rev]; exact hAB x s hs)
    (fun x s hs => by rw [norm_neg, GibbsDepth.norm_transpose]; exact hB1 x s hs) K
  refine h1.tr.congr fun x => ?_
  rw [transpose_sub, transpose_one]
  rfl

end Words

end PropagatorWords

section FinalTime

/-! ### Propagators are nearly entire functions of their final time -/

section EntireProp
variable {n : Type*} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℂ} {α M : ℝ}

/-- The tail of the Dyson series. -/
theorem norm_prop_sub_sum_dyson_le (hA : Continuous A) (hα : 0 ≤ α) (h : ∀ s, ‖A s‖ ≤ α) (K : ℕ) {t : ℝ}
    (ht : |t| ≤ 1) : ‖prop A t - ∑ k ∈ range K, dyson A k t‖ ≤ α ^ K / K.factorial * Real.exp α := by
  have hs := summable_dyson hA t
  have e : prop A t - ∑ k ∈ range K, dyson A k t = ∑' k, dyson A (k + K) t := by
    rw [prop, ← hs.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have h0 : HasSum (fun k : ℕ => α ^ k / k.factorial) (Real.exp α) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp α
  have h1 := h0.mul_left (α ^ K / K.factorial)
  rw [e]
  refine tsum_of_norm_bounded h1 fun k =>
    (norm_dyson_le hA hα (T := |t|) (fun s _ => h s) (k + K) t le_rfl).trans ?_
  have h2 : (α * |t|) ^ (k + K) ≤ α ^ (k + K) :=
    pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hα ht) _
  have h3 : (K.factorial : ℝ) * k.factorial ≤ (k + K).factorial := by
    rw [mul_comm]; exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add k K)
  calc _ ≤ α ^ (k + K) / (K.factorial * k.factorial) := by gcongr
    _ = _ := by rw [pow_add]; field_simp

/-- **A propagator is close to an entire function of its final time**, if its generator is entire. -/
theorem exists_entire_prop (hA : Entire M A) (hα : 1 ≤ α) (h : ∀ s, ‖A s‖ ≤ α) (hM : 1 ≤ M) (K : ℕ) {η : ℝ}
    (hη : 0 < η) : ∃ g, Entire (K * (2 * M) ^ K) g ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖prop A s - g s‖ ≤ α ^ K / K.factorial * Real.exp α + η := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  -- the degree of the rule
  set B : ℝ := ∑ k ∈ range K, k * (4 * (α ^ k * (2 * M) ^ k)) with hB
  have hB0 : 0 ≤ B := sum_nonneg fun k _ => by positivity
  obtain ⟨N, hN⟩ :=
    exists_pow_lt_of_lt_one (show 0 < η / (B + 1) by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨r⟩ := Quadrature.exists_rule N
  refine ⟨fun s => ∑ k ∈ range K, nest r A k s, ?_, fun s hs => ?_⟩
  · refine (Entire.sum (range K) fun k _ => hA.nest (r := r) k).mono ?_
    calc ∑ k ∈ range K, (2 * M) ^ k ≤ ∑ _k ∈ range K, (2 * M) ^ K :=
          sum_le_sum fun k hk => pow_le_pow_right₀ (by linarith) (mem_range.mp hk).le
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  · have h1 : ‖∑ k ∈ range K, dyson A k s - ∑ k ∈ range K, nest r A k s‖ ≤ B * (1 / 2) ^ N := by
      rw [← sum_sub_distrib, hB, sum_mul]
      refine norm_sum_le_of_le _ fun k _ => ?_
      have h2 := norm_dyson_sub_nest_le (r := r) hA.continuous (fun s _ => h s) (fun s _ => h s)
        (fun s _ => (by rw [sub_self, norm_zero] : ‖A s - A s‖ ≤ 0)) hA hα le_rfl hM k s hs
      refine h2.trans (le_of_eq ?_)
      ring
    have h3 : B * (1 / 2) ^ N ≤ η := by
      have h4 : B * (1 / 2) ^ N ≤ (B + 1) * (η / (B + 1)) :=
        mul_le_mul (by linarith) hN.le (by positivity) (by positivity)
      rwa [mul_div_cancel₀ η (by positivity : B + 1 ≠ 0)] at h4
    have h5 :=
      norm_prop_sub_sum_dyson_le hA.continuous hα0 h K (t := s) (by rw [abs_of_nonneg hs.1]; exact hs.2)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h5 (h1.trans h3))

theorem exists_entire_propInv (hA : Entire M A) (hα : 1 ≤ α) (h : ∀ s, ‖A s‖ ≤ α) (hM : 1 ≤ M) (K : ℕ) {η : ℝ}
    (hη : 0 < η) : ∃ g, Entire (K * (2 * M) ^ K) g ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖propInv A s - g s‖ ≤ α ^ K / K.factorial * Real.exp α + η := by
  obtain ⟨g, h1, h2⟩ := exists_entire_prop (A := fun s => -(A s)ᵀ) hA.transpose.neg hα
    (fun s => by rw [norm_neg, GibbsDepth.norm_transpose]; exact h s) hM K hη
  refine ⟨fun s => (g s)ᵀ, h1.transpose, fun s hs => ?_⟩
  rw [propInv, ← transpose_sub, GibbsDepth.norm_transpose]
  exact h2 s hs

/-- The propagator up to the time `t` as a propagator up to the time one. -/
theorem prop_rescale (hA : Continuous A) (t : ℝ) : prop A t = prop (fun s => (t : ℂ) • A (t * s)) 1 := by
  have hc : Continuous fun s => (t : ℂ) • A (t * s) :=
    (hA.comp (continuous_const.mul continuous_id)).const_smul _
  have h1 : ∀ s, HasDerivAt (fun s => prop A (t * s)) (prop A (t * s) * ((t : ℂ) • A (t * s))) s := fun s =>
    by
    have h2 := (hasDerivAt_prop hA (t * s)).scomp s ((hasDerivAt_id' s).const_mul t)
    convert h2 using 1
    rw [Matrix.mul_smul, mul_one]
    ext i j; exact Complex.real_smul.symm
  have h3 := prop_unique hc h1 1
  rwa [mul_one, mul_zero, prop_zero, Matrix.one_mul] at h3

theorem propInv_rescale (hA : Continuous A) (t : ℝ) : propInv A t =
    propInv (fun s => (t : ℂ) • A (t * s)) 1 := by
  rw [propInv, prop_rescale hA.matrix_transpose.neg, propInv]
  congr 2
  funext s
  rw [transpose_smul, smul_neg]

end EntireProp

end FinalTime

end LocalExpectations
