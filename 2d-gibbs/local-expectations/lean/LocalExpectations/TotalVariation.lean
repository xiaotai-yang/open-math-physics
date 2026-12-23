import LocalExpectations.Machine
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.SubGaussian

/-!
# Laws of random results: probabilities, means and total variation

The result of a random computation has a law `p : PMF α`, that is a weight for every value, with sum one.

* `prob p A` is the probability of the event `A` (it is defined in Machine.lean).
* `expect p X` is the mean of a real function `X`. It is used for functions that are bounded on the support
  of `p`. `expect_map` and `expect_bind` compute it for a function of the result, and for two random steps.
  `emean p h` is the mean of a function with values in `[0, ∞]`.
* `tv p q` is the total variation distance, the largest difference of the probabilities of an event.
  - `tv_map_le`, `tv_bind_left_le`: a map, or a random map, does not increase it (data processing).
  - `tv_bind_le`: the errors of two random steps add up. `tv_prod_le`: so do the errors in a product.
  - `abs_expect_sub_le`: the means of a bounded function are close if the laws are close.
  - `tv_le_half_sum`: on a finite type half of the sum of the differences of the weights is a bound.
  - `tv_le_of_weights`: normalized weights are stable under relative errors of the weights.
* `prob_bind_ge`: a preparation that may fail, followed by a step that succeeds with some probability.

The namespace `TV` contains technical lemmas.
-/

noncomputable section
open scoped ENNReal

namespace LocalExpectations

variable {α β γ ι : Type*}

/-! ### Probabilities -/

section Prob
variable {p : PMF α} {A B : Set α}

namespace TV

theorem outer_le_one (p : PMF α) (A : Set α) : p.toOuterMeasure A ≤ 1 := by
  rw [p.toOuterMeasure_apply]
  exact (ENNReal.tsum_le_tsum fun a => Set.indicator_le_self' (fun _ _ => zero_le _) a).trans p.tsum_coe.le

theorem outer_ne_top (p : PMF α) (A : Set α) : p.toOuterMeasure A ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one p A)

theorem ofReal_prob (p : PMF α) (A : Set α) : ENNReal.ofReal (prob p A) = p.toOuterMeasure A :=
  ENNReal.ofReal_toReal (outer_ne_top p A)

end TV

open TV

theorem prob_nonneg (p : PMF α) (A : Set α) : 0 ≤ prob p A := ENNReal.toReal_nonneg

theorem prob_le_one (p : PMF α) (A : Set α) : prob p A ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top (outer_le_one p A)
  rwa [ENNReal.toReal_one] at this

/-- Only the values in the support matter. -/
theorem prob_mono (h : ∀ a ∈ p.support, a ∈ A → a ∈ B) : prob p A ≤ prob p B :=
  ENNReal.toReal_mono (outer_ne_top p B) (p.toOuterMeasure_mono fun a ha => h a ha.2 ha.1)

theorem prob_congr (h : ∀ a ∈ p.support, a ∈ A ↔ a ∈ B) : prob p A = prob p B :=
  le_antisymm (prob_mono fun a ha => (h a ha).mp) (prob_mono fun a ha => (h a ha).mpr)

theorem prob_union_le (p : PMF α) (A B : Set α) : prob p (A ∪ B) ≤ prob p A + prob p B := by
  rw [prob, prob, prob, ← ENNReal.toReal_add (outer_ne_top p A) (outer_ne_top p B)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨outer_ne_top p A, outer_ne_top p B⟩)
    (MeasureTheory.measure_union_le A B)

theorem prob_compl (p : PMF α) (A : Set α) : prob p Aᶜ = 1 - prob p A := by
  have h : p.toOuterMeasure A + p.toOuterMeasure Aᶜ = 1 := by
    rw [p.toOuterMeasure_apply, p.toOuterMeasure_apply, ← ENNReal.tsum_add, ← p.tsum_coe]
    exact tsum_congr fun a => congrFun (Set.indicator_self_add_compl A p) a
  have h1 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (outer_ne_top p A) (outer_ne_top p Aᶜ), ENNReal.toReal_one] at h1
  rw [prob, prob]
  linarith

theorem prob_map (p : PMF α) (f : α → β) (S : Set β) : prob (p.map f) S = prob p (f ⁻¹' S) := by
  rw [prob, PMF.toOuterMeasure_map_apply, prob]

theorem prob_pure_of_mem {a : α} (h : a ∈ A) : prob (PMF.pure a) A = 1 := by
  rw [prob, PMF.toOuterMeasure_pure_apply, if_pos h, ENNReal.toReal_one]

theorem prob_pure_of_notMem {a : α} (h : a ∉ A) : prob (PMF.pure a) A = 0 := by
  rw [prob, PMF.toOuterMeasure_pure_apply, if_neg h, ENNReal.toReal_zero]

end Prob

/-! ### Expectations -/

/-- The expectation of a function with values in `[0, ∞]`. -/
def emean (p : PMF α) (h : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * h a

/-- The expectation `E_p X` of a real function. It is used for functions that are bounded on the support. -/
def expect (p : PMF α) (X : α → ℝ) : ℝ := ∑' a, (p a).toReal * X a

namespace TV
section Emean
variable {p : PMF α} {h h' : α → ℝ≥0∞} {A : Set α}

theorem emean_mono (H : ∀ a ∈ p.support, h a ≤ h' a) : emean p h ≤ emean p h' :=
  ENNReal.tsum_le_tsum fun a => by
    by_cases ha : p a = 0
    · rw [ha, zero_mul, zero_mul]
    · exact mul_le_mul_right (H a ha) (p a)

theorem emean_congr (H : ∀ a ∈ p.support, h a = h' a) : emean p h = emean p h' :=
  le_antisymm (emean_mono fun a ha => (H a ha).le) (emean_mono fun a ha => (H a ha).ge)

theorem emean_const (p : PMF α) (c : ℝ≥0∞) : emean p (fun _ => c) = c := by
  rw [emean, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem emean_add (p : PMF α) (h h' : α → ℝ≥0∞) :
    emean p (fun a => h a + h' a) = emean p h + emean p h' := by
  rw [emean, emean, emean, ← ENNReal.tsum_add]
  exact tsum_congr fun a => mul_add _ _ _

theorem emean_mul_left (p : PMF α) (c : ℝ≥0∞) (h : α → ℝ≥0∞) :
    emean p (fun a => c * h a) = c * emean p h := by
  rw [emean, emean, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun a => by ring

theorem emean_bind (p : PMF α) (f : α → PMF β) (h : β → ℝ≥0∞) :
    emean (p.bind f) h = emean p fun a => emean (f a) h := by
  simp only [emean, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_congr fun b => by ring

theorem emean_pure (a : α) (h : α → ℝ≥0∞) : emean (PMF.pure a) h = h a := by
  rw [emean, tsum_eq_single a fun b hb => by rw [PMF.pure_apply_of_ne _ _ hb, zero_mul], PMF.pure_apply_self,
    one_mul]

theorem emean_map (p : PMF α) (f : α → β) (h : β → ℝ≥0∞) : emean (p.map f) h = emean p fun a => h (f a) := by
  rw [PMF.map, emean_bind]
  exact congrArg _ (funext fun a => emean_pure (f a) h)

theorem outer_bind (p : PMF α) (f : α → PMF β) (S : Set β) :
    (p.bind f).toOuterMeasure S = emean p fun a => (f a).toOuterMeasure S := p.toOuterMeasure_bind_apply f S

/-- Markov's inequality. -/
theorem outer_le_emean (H : ∀ a ∈ p.support, a ∈ A → 1 ≤ h a) : p.toOuterMeasure A ≤ emean p h := by
  rw [p.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ A
  · rw [Set.indicator_of_mem ha]
    by_cases h0 : p a = 0
    · rw [h0, zero_mul]
    · exact le_mul_of_one_le_right (zero_le _) (H a h0 ha)
  · rw [Set.indicator_of_notMem ha]
    exact zero_le _

end Emean
end TV

open TV

section Expect
variable {p : PMF α} {X Y : α → ℝ} {B : ℝ}

theorem expect_congr (h : ∀ a ∈ p.support, X a = Y a) : expect p X = expect p Y := tsum_congr fun a => by
  by_cases ha : p a = 0
  · rw [ha, ENNReal.toReal_zero, zero_mul, zero_mul]
  · rw [h a ha]

theorem TV.summable_toReal (p : PMF α) : Summable fun a => (p a).toReal :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

theorem TV.tsum_toReal (p : PMF α) : ∑' a, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

theorem TV.summable_expect (h : ∀ a ∈ p.support, |X a| ≤ B) : Summable fun a => (p a).toReal * X a := by
  refine Summable.of_norm_bounded ((summable_toReal p).mul_right B) fun a => ?_
  rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
  by_cases ha : p a = 0
  · rw [ha, ENNReal.toReal_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg

theorem expect_const (p : PMF α) (c : ℝ) : expect p (fun _ => c) = c := by
  rw [expect, tsum_mul_right, tsum_toReal, one_mul]

theorem expect_const_mul (p : PMF α) (c : ℝ) (X : α → ℝ) : expect p (fun a => c * X a) = c * expect p X := by
  rw [expect, expect, ← tsum_mul_left]
  exact tsum_congr fun a => by ring

theorem expect_add {B' : ℝ} (hX : ∀ a ∈ p.support, |X a| ≤ B) (hY : ∀ a ∈ p.support, |Y a| ≤ B') :
    expect p (fun a => X a + Y a) = expect p X + expect p Y := by
  rw [expect, expect, expect, ← (summable_expect hX).tsum_add (summable_expect hY)]
  exact tsum_congr fun a => mul_add _ _ _

theorem expect_mono {B' : ℝ} (hX : ∀ a ∈ p.support, |X a| ≤ B) (hY : ∀ a ∈ p.support, |Y a| ≤ B')
    (h : ∀ a ∈ p.support, X a ≤ Y a) : expect p X ≤ expect p Y :=
  (summable_expect hX).tsum_le_tsum (fun a => by
    by_cases ha : p a = 0
    · rw [ha, ENNReal.toReal_zero, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg) (summable_expect hY)

theorem abs_expect_le (h : ∀ a ∈ p.support, |X a| ≤ B) : |expect p X| ≤ B := by
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  have hB : 0 ≤ B := (abs_nonneg _).trans (h a₀ ha₀)
  have hc : ∀ c : ℝ, |c| ≤ B → ∀ a ∈ p.support, |(fun _ => c : α → ℝ) a| ≤ B := fun c hc a _ => hc
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := expect_mono (hc (-B) (by rw [abs_neg, abs_of_nonneg hB])) h fun a ha => (abs_le.mp (h a ha)).1
    rwa [expect_const] at this
  · have := expect_mono h (hc B (by rw [abs_of_nonneg hB])) fun a ha => (abs_le.mp (h a ha)).2
    rwa [expect_const] at this

/-- The expectation of a bounded function in terms of a nonnegative function. -/
theorem TV.expect_eq_emean (h : ∀ a ∈ p.support, |X a| ≤ B) :
    expect p X = (emean p fun a => ENNReal.ofReal (X a + B)).toReal - B := by
  have h1 : (emean p fun a => ENNReal.ofReal (X a + B)).toReal = expect p fun a => X a + B := by
    rw [emean, ENNReal.tsum_toReal_eq fun a => ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top]
    refine tsum_congr fun a => ?_
    rw [ENNReal.toReal_mul]
    by_cases ha : p a = 0
    · rw [ha, ENNReal.toReal_zero, zero_mul, zero_mul]
    · rw [ENNReal.toReal_ofReal (by linarith [(abs_le.mp (h a ha)).1])]
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  have hB : 0 ≤ B := (abs_nonneg _).trans (h a₀ ha₀)
  rw [h1, expect_add h (Y := fun _ => B) (B' := B) fun _ _ => by rw [abs_of_nonneg hB], expect_const,
    add_sub_cancel_right]

theorem TV.emean_ofReal (h : ∀ a ∈ p.support, |X a| ≤ B) :
    (emean p fun a => ENNReal.ofReal (X a + B)) = ENNReal.ofReal (expect p X + B) := by
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  have hB : 0 ≤ B := (abs_nonneg _).trans (h a₀ ha₀)
  have hfin : (emean p fun a => ENNReal.ofReal (X a + B)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * B)) ?_
    rw [← emean_const p (ENNReal.ofReal (2 * B))]
    exact emean_mono fun a ha => ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h a ha)).2])
  rw [expect_eq_emean h, sub_add_cancel, ENNReal.ofReal_toReal hfin]

/-- A finite sum, for a law with finite support. -/
theorem expect_eq_sum {S : Finset α} (h : ∀ a ∈ p.support, a ∈ S) (X : α → ℝ) :
    expect p X = ∑ a ∈ S, (p a).toReal * X a := tsum_eq_sum fun a ha => by
  have h1 : p a = 0 := by
    by_contra h1
    exact ha (h a h1)
  rw [h1, ENNReal.toReal_zero, zero_mul]

theorem expect_pure (a : α) (X : α → ℝ) : expect (PMF.pure a) X = X a := by
  rw [expect, tsum_eq_single a fun b hb => by rw [PMF.pure_apply_of_ne _ _ hb, ENNReal.toReal_zero, zero_mul],
    PMF.pure_apply_self, ENNReal.toReal_one, one_mul]

theorem expect_bind {f : α → PMF β} {X : β → ℝ} (h : ∀ a ∈ p.support, ∀ b ∈ (f a).support, |X b| ≤ B) :
    expect (p.bind f) X = expect p fun a => expect (f a) X := by
  have h1 : ∀ b ∈ (p.bind f).support, |X b| ≤ B := fun b hb => by
    obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hb
    exact h a ha b hb
  rw [expect_eq_emean h1, expect_eq_emean (B := B) fun a ha => abs_expect_le (h a ha), emean_bind,
    emean_congr fun a ha => emean_ofReal (h a ha)]

theorem expect_map {f : α → β} {X : β → ℝ} (h : ∀ a ∈ p.support, |X (f a)| ≤ B) :
    expect (p.map f) X = expect p fun a => X (f a) := by
  rw [PMF.map, expect_bind (B := B) fun a ha b hb => by
    rw [Function.comp_apply, PMF.mem_support_pure_iff] at hb
    rw [hb]
    exact h a ha]
  exact congrArg _ (funext fun a => expect_pure (f a) X)

theorem prob_bind (p : PMF α) (f : α → PMF β) (S : Set β) :
    prob (p.bind f) S = expect p fun a => prob (f a) S := by
  rw [prob, outer_bind, emean, ENNReal.tsum_toReal_eq fun a => ENNReal.mul_ne_top (p.apply_ne_top a)
    (outer_ne_top _ _)]
  exact tsum_congr fun a => ENNReal.toReal_mul

/-- A preparation `p` that succeeds up to the probability `δ`, followed by a step that succeeds with
probability at least `c` after every successful preparation. -/
theorem prob_bind_ge {f : α → PMF β} {S : Set β} {A : Set α} {c δ : ℝ} (hc : c ≤ 1)
    (h : ∀ a ∈ A, c ≤ prob (f a) S) (hA : prob p Aᶜ ≤ δ) : c - δ ≤ prob (p.bind f) S := by
  classical
  have h1 : ∀ a : α, prob (f a) Sᶜ ≤ (1 - c) + (if a ∈ Aᶜ then 1 else 0) := fun a => by
    by_cases ha : a ∈ A
    · rw [if_neg (Set.notMem_compl_iff.mpr ha), add_zero, prob_compl]
      linarith [h a ha]
    · rw [if_pos (Set.mem_compl ha)]
      linarith [prob_le_one (f a) Sᶜ]
  have h2 : (p.bind f).toOuterMeasure Sᶜ ≤ ENNReal.ofReal (1 - c) + p.toOuterMeasure Aᶜ := by
    rw [outer_bind, p.toOuterMeasure_apply, ← emean_const p (ENNReal.ofReal (1 - c)), emean, emean,
      ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ Aᶜ
    · rw [Set.indicator_of_mem ha]
      exact (mul_le_of_le_one_right (zero_le _) (outer_le_one _ _)).trans le_add_self
    · rw [Set.indicator_of_notMem ha, add_zero, ← ofReal_prob]
      have h3 := h1 a
      rw [if_neg ha, add_zero] at h3
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal h3) _
  rw [← ofReal_prob, ← ofReal_prob, ← ENNReal.ofReal_add (by linarith) (prob_nonneg _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (by linarith) (prob_nonneg _ _)), prob_compl] at h2
  linarith

end Expect

/-! ### The total variation distance -/

/-- **The total variation distance** of two laws, the largest difference of the probabilities of an event.
-/
def tv (p q : PMF α) : ℝ := ⨆ A : Set α, |prob p A - prob q A|

section Tv
variable {p q r : PMF α} {η ε : ℝ}

theorem TV.bddAbove_tv (p q : PMF α) : BddAbove (Set.range fun A : Set α => |prob p A - prob q A|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨A, rfl⟩
  exact abs_le.mpr ⟨by linarith [prob_nonneg p A, prob_le_one q A],
    by linarith [prob_nonneg q A, prob_le_one p A]⟩

theorem abs_prob_sub_le_tv (p q : PMF α) (A : Set α) : |prob p A - prob q A| ≤ tv p q :=
  le_ciSup (bddAbove_tv p q) A

theorem prob_le_add_tv (p q : PMF α) (A : Set α) : prob p A ≤ prob q A + tv p q := by
  linarith [(abs_le.mp (abs_prob_sub_le_tv p q A)).2]

/-- It is enough to bound the probabilities from one side, because of the complements. -/
theorem tv_le (h : ∀ A, prob p A ≤ prob q A + η) : tv p q ≤ η := ciSup_le fun A => by
  have h1 := h A
  have h2 := h Aᶜ
  rw [prob_compl, prob_compl] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tv_nonneg (p q : PMF α) : 0 ≤ tv p q := (abs_nonneg _).trans (abs_prob_sub_le_tv p q ∅)

theorem tv_le_one (p q : PMF α) : tv p q ≤ 1 := tv_le fun A => by
  linarith [prob_nonneg q A, prob_le_one p A]

theorem tv_self (p : PMF α) : tv p p = 0 := le_antisymm (tv_le fun _ => by rw [add_zero]) (tv_nonneg p p)

theorem tv_comm (p q : PMF α) : tv p q = tv q p := congrArg iSup (funext fun _ => abs_sub_comm _ _)

theorem tv_triangle (p q r : PMF α) : tv p r ≤ tv p q + tv q r := tv_le fun A => by
  linarith [prob_le_add_tv p q A, prob_le_add_tv q r A]

/-- The total variation distance is the total excess of the first law over the second. -/
theorem TV.tsum_sub_le (p q : PMF α) : ∑' a, (p a - q a) ≤ ENNReal.ofReal (tv p q) := by
  set D : Set α := {a | q a ≤ p a} with hD
  have h1 : p.toOuterMeasure D = q.toOuterMeasure D + ∑' a, (p a - q a) := by
    rw [p.toOuterMeasure_apply, q.toOuterMeasure_apply, ← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ D
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha, add_tsub_cancel_of_le ha]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha, zero_add,
        tsub_eq_zero_of_le (not_le.mp ha).le]
  have h2 : p.toOuterMeasure D ≤ q.toOuterMeasure D + ENNReal.ofReal (tv p q) := by
    rw [← ofReal_prob, ← ofReal_prob, ← ENNReal.ofReal_add (prob_nonneg _ _) (tv_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (prob_le_add_tv p q D)
  rw [h1] at h2
  exact (ENNReal.add_le_add_iff_left (outer_ne_top q D)).mp h2

/-- Means of functions with values between zero and one differ at most by the total variation distance. -/
theorem TV.emean_le_add_tv {h : α → ℝ≥0∞} (hh : ∀ a, h a ≤ 1) :
    emean p h ≤ emean q h + ENNReal.ofReal (tv p q) := by
  refine le_trans ?_ (add_le_add_right (tsum_sub_le p q) _)
  rw [emean, emean, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  calc p a * h a ≤ (q a + (p a - q a)) * h a := mul_le_mul_left le_add_tsub (h a)
    _ = q a * h a + (p a - q a) * h a := add_mul _ _ _
    _ ≤ q a * h a + (p a - q a) := add_le_add_right (mul_le_of_le_one_right (zero_le _) (hh a)) _

/-- **Data processing** for a random map. -/
theorem tv_bind_left_le (p q : PMF α) (f : α → PMF β) : tv (p.bind f) (q.bind f) ≤ tv p q := tv_le fun A => by
  have h := emean_le_add_tv (p := p) (q := q) (h := fun a => (f a).toOuterMeasure A) fun a => outer_le_one _ _
  rw [← outer_bind, ← outer_bind, ← ofReal_prob, ← ofReal_prob,
    ← ENNReal.ofReal_add (prob_nonneg _ _) (tv_nonneg _ _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (prob_nonneg _ _) (tv_nonneg _ _))).mp h

/-- **Data processing** for a map. -/
theorem tv_map_le (p q : PMF α) (f : α → β) : tv (p.map f) (q.map f) ≤ tv p q := tv_bind_left_le p q _

theorem tv_bind_right_le {f g : α → PMF β} (h : ∀ a ∈ p.support, tv (f a) (g a) ≤ η) :
    tv (p.bind f) (p.bind g) ≤ η := tv_le fun A => by
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  have hη : 0 ≤ η := (tv_nonneg _ _).trans (h a₀ ha₀)
  have h1 : emean p (fun a => (f a).toOuterMeasure A) ≤
      emean p (fun a => (g a).toOuterMeasure A) + ENNReal.ofReal η := by
    rw [← emean_const p (ENNReal.ofReal η), ← emean_add]
    refine emean_mono fun a ha => ?_
    rw [← ofReal_prob, ← ofReal_prob, ← ENNReal.ofReal_add (prob_nonneg _ _) hη]
    exact ENNReal.ofReal_le_ofReal ((prob_le_add_tv _ _ A).trans (add_le_add_right (h a ha) _))
  rw [← outer_bind, ← outer_bind, ← ofReal_prob, ← ofReal_prob,
    ← ENNReal.ofReal_add (prob_nonneg _ _) hη] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (prob_nonneg _ _) hη)).mp h1

/-- Two random steps, one after the other: the errors add up. -/
theorem tv_bind_le {f g : α → PMF β} (hp : tv p q ≤ ε) (h : ∀ a ∈ p.support, tv (f a) (g a) ≤ η) :
    tv (p.bind f) (q.bind g) ≤ ε + η := by
  refine (tv_triangle _ (p.bind g) _).trans ?_
  linarith [tv_bind_right_le h, tv_bind_left_le p q g]

theorem tv_map_right_le {f g : α → β} (h : prob p {a | f a ≠ g a} ≤ η) : tv (p.map f) (p.map g) ≤ η :=
  tv_le fun A => by
    rw [prob_map, prob_map]
    refine le_trans (prob_mono fun a _ ha => ?_) ((prob_union_le p (g ⁻¹' A) {a | f a ≠ g a}).trans
      (add_le_add_right h _))
    by_cases e : f a = g a
    · exact Or.inl (by rwa [Set.mem_preimage, ← e])
    · exact Or.inr e

/-- **Products of laws**: the errors add up. -/
theorem tv_prod_le (p q : PMF α) (p' q' : PMF β) :
    tv (p.bind fun a => p'.map (Prod.mk a)) (q.bind fun a => q'.map (Prod.mk a)) ≤ tv p q + tv p' q' :=
  tv_bind_le le_rfl fun a _ => tv_map_le p' q' (Prod.mk a)

theorem TV.abs_expect_sub_le_aux {X : α → ℝ} {B : ℝ} (hX : ∀ a, |X a| ≤ B) :
    |expect p X - expect q X| ≤ 2 * B * tv p q := by
  have key : ∀ p q : PMF α, expect p X ≤ expect q X + 2 * B * tv p q := fun p q => by
    obtain ⟨a₀, -⟩ := p.support_nonempty
    have hB : 0 ≤ B := (abs_nonneg _).trans (hX a₀)
    rcases hB.eq_or_lt with rfl | hB
    · have h0 : ∀ a, X a = 0 := fun a => abs_eq_zero.mp (le_antisymm (hX a) (abs_nonneg _))
      have h1 : ∀ p : PMF α, expect p X = 0 := fun p => by
        rw [expect_congr (Y := fun _ => 0) fun a _ => h0 a, expect_const]
      rw [h1, h1, mul_zero, zero_mul, add_zero]
    · have h2B : (0 : ℝ) < 2 * B := by linarith
      have hc : ENNReal.ofReal (2 * B) ≠ 0 := (ENNReal.ofReal_pos.mpr h2B).ne'
      have h1 := emean_le_add_tv (p := p) (q := q)
        (h := fun a => (ENNReal.ofReal (2 * B))⁻¹ * ENNReal.ofReal (X a + B)) fun a => by
          rw [← ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hX a)).2])) _
      rw [emean_mul_left, emean_mul_left, emean_ofReal fun a _ => hX a, emean_ofReal fun a _ => hX a] at h1
      have h2 := mul_le_mul_right h1 (ENNReal.ofReal (2 * B))
      rw [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hc ENNReal.ofReal_ne_top, one_mul,
        one_mul, ← ENNReal.ofReal_mul h2B.le, ← ENNReal.ofReal_add
          (by linarith [(abs_le.mp (abs_expect_le (p := q) fun a _ => hX a)).1])
          (mul_nonneg h2B.le (tv_nonneg _ _))] at h2
      have h3 := (ENNReal.ofReal_le_ofReal_iff (add_nonneg
        (by linarith [(abs_le.mp (abs_expect_le (p := q) fun a _ => hX a)).1])
          (mul_nonneg h2B.le (tv_nonneg _ _)))).mp h2
      linarith
  have h1 := key p q
  have h2 := key q p
  rw [tv_comm q p] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Means of a function that is bounded by `B` on the two supports differ at most by `2 B` times the
distance. -/
theorem abs_expect_sub_le {X : α → ℝ} {B : ℝ} (hp : ∀ a ∈ p.support, |X a| ≤ B)
    (hq : ∀ a ∈ q.support, |X a| ≤ B) :
    |expect p X - expect q X| ≤ 2 * B * tv p q := by
  classical
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp a₀ ha₀)
  have h := abs_expect_sub_le_aux (p := p) (q := q) (X := fun a => if |X a| ≤ B then X a else 0) (B := B)
    fun a => by
      change |if |X a| ≤ B then X a else 0| ≤ B
      by_cases ha : |X a| ≤ B
      · rw [if_pos ha]; exact ha
      · rw [if_neg ha, abs_zero]; exact hB
  rwa [expect_congr (Y := X) fun a ha => if_pos (hp a ha),
    expect_congr (Y := X) fun a ha => if_pos (hq a ha)] at h

/-- On a finite type the distance is at most half of the sum of the differences of the weights. -/
theorem tv_le_half_sum [Fintype α] (p q : PMF α) :
    tv p q ≤ (∑ a, |(p a).toReal - (q a).toReal|) / 2 := by
  have hs : ∀ p : PMF α, ∑ a, (p a).toReal = 1 := fun p => (tsum_fintype _).symm.trans (tsum_toReal p)
  have hA : ∀ (p : PMF α) (A : Set α), prob p A = ∑ a, A.indicator (fun a => (p a).toReal) a := fun p A => by
    rw [prob, p.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun a _ =>
      ne_top_of_le_ne_top (p.apply_ne_top a) (Set.indicator_le_self' (fun _ _ => zero_le _) a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ A
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha, ENNReal.toReal_zero]
  refine tv_le fun A => ?_
  have h1 : 2 * (prob p A - prob q A) = ∑ a, (2 * (A.indicator (fun a => (p a).toReal) a -
      A.indicator (fun a => (q a).toReal) a) - ((p a).toReal - (q a).toReal)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hs, hs,
      hA, hA]
    ring
  have h2 : 2 * (prob p A - prob q A) ≤ ∑ a, |(p a).toReal - (q a).toReal| := by
    rw [h1]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : a ∈ A
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
      linarith [le_abs_self ((p a).toReal - (q a).toReal)]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]
      linarith [neg_abs_le ((p a).toReal - (q a).toReal)]
  linarith

end Tv

theorem prob_eq_expect (p : PMF β) (S : Set β) : prob p S = expect p (S.indicator fun _ => 1) := by
  rw [prob, p.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun b =>
    ne_top_of_le_ne_top (p.apply_ne_top b) (Set.indicator_le_self' (fun _ _ => zero_le _) b)]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ S
  · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb, mul_one]
  · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, mul_zero, ENNReal.toReal_zero]

theorem TV.abs_indicator_le (S : Set β) (b : β) : |S.indicator (fun _ => (1 : ℝ)) b| ≤ 1 := by
  by_cases hb : b ∈ S
  · rw [Set.indicator_of_mem hb, abs_one]
  · rw [Set.indicator_of_notMem hb, abs_zero]; exact zero_le_one

/-- **Stability of normalized weights.** If the weights `x i` agree with the weights `y i` up to a relative
error `δ ≤ 1 / 2`, then the two laws are within `δ` in total variation. -/
theorem tv_le_of_weights [Fintype ι] {p q : PMF ι} {x y : ι → ℝ} {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hp : ∀ i, (p i).toReal = x i / ∑ j, x j) (hq : ∀ i, (q i).toReal = y i / ∑ j, y j) (hy : ∀ i, 0 ≤ y i)
    (h : ∀ i, |x i - y i| ≤ δ * y i) : tv p q ≤ δ := tv_le fun S => by
  classical
  have hs : ∀ p : PMF ι, ∑ i, (p i).toReal = 1 := fun p => (tsum_fintype _).symm.trans (tsum_toReal p)
  have hpr : ∀ (p : PMF ι) (w : ι → ℝ), (∀ i, (p i).toReal = w i / ∑ j, w j) →
      prob p S = (∑ i with i ∈ S, w i) / ∑ j, w j := fun p w hw => by
    rw [prob_eq_expect, Finset.sum_div, Finset.sum_filter]
    refine (tsum_fintype _).trans (Finset.sum_congr rfl fun i _ => ?_)
    by_cases hi : i ∈ S
    · rw [Set.indicator_of_mem hi, if_pos hi, mul_one, hw i]
    · rw [Set.indicator_of_notMem hi, if_neg hi, mul_zero]
  have hne : ∀ (p : PMF ι) (w : ι → ℝ), (∀ i, (p i).toReal = w i / ∑ j, w j) → ∑ j, w j ≠ 0 :=
      fun p w hw h0 => by
    have h2 := hs p
    rw [Finset.sum_congr rfl fun i _ => by rw [hw i, h0, div_zero]] at h2
    simp at h2
  have hY : 0 < ∑ j, y j := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hy i) (hne q y hq).symm
  -- the sums over the event and over its complement
  have hsplit : ∀ w : ι → ℝ, ∑ j, w j = ∑ i with i ∈ S, w i + ∑ i with i ∉ S, w i := fun w =>
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hb : ∀ T : Finset ι, (1 - δ) * ∑ i ∈ T, y i ≤ ∑ i ∈ T, x i ∧
      ∑ i ∈ T, x i ≤ (1 + δ) * ∑ i ∈ T, y i := fun T => by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ => by linarith [(abs_le.mp (h i)).1],
      Finset.sum_le_sum fun i _ => by linarith [(abs_le.mp (h i)).2]⟩
  rw [hpr p x hp, hpr q y hq]
  have h1 := hb (Finset.univ.filter fun i => i ∈ S)
  have h2 := hb (Finset.univ.filter fun i => i ∉ S)
  have hyS : 0 ≤ ∑ i with i ∈ S, y i := Finset.sum_nonneg fun i _ => hy i
  have hyS' : 0 ≤ ∑ i with i ∉ S, y i := Finset.sum_nonneg fun i _ => hy i
  rw [hsplit y] at hY ⊢
  rw [hsplit x]
  set A := ∑ i with i ∈ S, y i
  set A' := ∑ i with i ∉ S, y i
  set B := ∑ i with i ∈ S, x i
  set B' := ∑ i with i ∉ S, x i
  have hδ0 : 0 ≤ δ := by
    obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, y i ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsplit y]; exact hY.ne')
    have hi' : 0 < y i := lt_of_le_of_ne (hy i) hi.symm
    nlinarith [abs_nonneg (x i - y i), h i]
  have hX : 0 < B + B' := by nlinarith
  rw [div_add' _ _ _ hY.ne', div_le_div_iff₀ hX hY]
  have h3 : B * (A + A') - A * (B + B') = B * A' - A * B' := by ring
  have h4 : B * A' - A * B' ≤ 2 * δ * (A * A') := by nlinarith
  have h5 : 4 * (A * A') ≤ (A + A') * (A + A') := by nlinarith [sq_nonneg (A - A')]
  have h6 : (1 - δ) * (A + A') ≤ B + B' := by linarith
  have h7 : δ * ((A + A') * (A + A')) / 2 ≤ δ * (A + A') * (B + B') := by
    have h8 : (A + A') / 2 ≤ B + B' := by nlinarith
    have h9 := mul_le_mul_of_nonneg_left h8 (mul_nonneg hδ0 hY.le)
    linarith
  nlinarith

end LocalExpectations
