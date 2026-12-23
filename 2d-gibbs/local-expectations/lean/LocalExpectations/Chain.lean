import LocalExpectations.Labels
import LocalExpectations.Machine
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Logic.Function.DependsOn

/-!
# The classical chain on the labels (Section 3.3 and the first transition of Section 3.1)

**Conditional means.** For positive weights `π` on the words `I → 𝒜`, `condMean π B` is the orthogonal
projection in `L²(π)` onto the functions that do not depend on the coordinates in `B`. In Lean these are the
functions with `DependsOn g (B : Set I)ᶜ`.
* `mean_condMean`, `condMean_condMean`, `mean_condMean_mul`: it preserves the mean, it is idempotent and
  self-adjoint. `mean_sq_sub` is the theorem of Pythagoras.
* `condVar_le`: it minimizes the mean square distance. `condVar_mono`: the conditional variance grows with
  `B`. `condVar_eq_zero_iff`: it vanishes exactly for the functions that do not depend on the coordinates in
  `B`.

**The transition `P_cl`** chooses a coordinate uniformly and redraws it conditionally on the others.
* `isReversible_gibbsStep`, `gibbsStep_psd`, `gibbsStep_le_one`: it is stochastic and reversible, and
  `0 ≤ P_cl ≤ 1` on `L²(π)`.
* `chainForm_gibbsStep` is Eq. (14), `𝒟(f) = ⟨f, (1 - P_cl) f⟩_π`, and `half_mean_sq_gibbsStep` is the first
  identity of Eq. (15).

**Time averages.** `pathLaw K M z₀` is the law of a path with `M` steps from `z₀`, and `pathAvg g` is the
average of `g` along a path, with weight one half at the two ends.
* `tilted_le` is Eq. (20). `exp_moment_le` is the bound on the exponential moment that follows from it.
* `abs_tail_le`, `prob_abs_tail_le`: Eq. (21) for every reversible, positive semidefinite chain on a finite
  set.
* `prob_gibbs_path_le`: Eq. (21) for `P_cl`. The hypothesis is the conclusion (18) of Lemma 1.
-/

noncomputable section
open Finset

namespace LocalExpectations

theorem Chain.mean_add {Ω : Type*} [Fintype Ω] (π f g : Ω → ℝ) :
    (mean π fun z => f z + g z) = mean π f + mean π g := by
  simp only [mean, mul_add, sum_add_distrib]

/-! ### Conditional means -/

section Labels
variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] {π : (I → 𝒜) → ℝ}
  {B B' : Finset I} {f g h : (I → 𝒜) → ℝ} {y z : I → 𝒜} {i : I}

theorem mem_fiber : y ∈ fiber B z ↔ ∀ i, i ∉ B → y i = z i := by
  rw [fiber, mem_filter_univ]

theorem self_mem_fiber (B : Finset I) (z : I → 𝒜) : z ∈ fiber B z := mem_fiber.mpr fun _ _ => rfl

theorem mem_fiber_comm : y ∈ fiber B z ↔ z ∈ fiber B y := by
  rw [mem_fiber, mem_fiber]
  exact forall₂_congr fun _ _ => eq_comm

/-- Words that agree off `B` have the same fiber. -/
theorem fiber_eq (h : y ∈ fiber B z) : fiber B y = fiber B z := by
  ext x
  rw [mem_fiber, mem_fiber]
  exact forall₂_congr fun i hi => by rw [mem_fiber.mp h i hi]

/-- A function that does not depend on the coordinates in `B` is constant on the fibers. -/
theorem eq_of_mem_fiber (hg : DependsOn g (B : Set I)ᶜ) (h : y ∈ fiber B z) : g y = g z :=
  hg fun i hi => mem_fiber.mp h i (by simpa using hi)

theorem dependsOn_compl_iff : DependsOn g (B : Set I)ᶜ ↔ ∀ z, ∀ y ∈ fiber B z, g y = g z :=
  ⟨fun hg _ _ h => eq_of_mem_fiber hg h, fun hg x y h =>
    hg y x (mem_fiber.mpr fun i hi => h i (by simpa using hi))⟩

/-- The conditional mean does not depend on the coordinates in `B`. -/
theorem dependsOn_condMean (π : (I → 𝒜) → ℝ) (B : Finset I) (f : (I → 𝒜) → ℝ) :
    DependsOn (condMean π B f) (B : Set I)ᶜ := dependsOn_compl_iff.mpr fun z y h => by
  rw [condMean, condMean, fiber_eq h]

/-- The weight of a fiber. -/
theorem fiber_weight_pos (hπ : ∀ z, 0 < π z) (B : Finset I) (z : I → 𝒜) : 0 < ∑ y ∈ fiber B z, π y :=
  sum_pos (fun y _ => hπ y) ⟨z, self_mem_fiber B z⟩

/-- The conditional mean of a product with a function that does not depend on the coordinates in `B`. -/
theorem condMean_mul (hg : DependsOn g (B : Set I)ᶜ) (z : I → 𝒜) :
    condMean π B (fun y => g y * f y) z = g z * condMean π B f z := by
  rw [condMean, condMean, mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  rw [eq_of_mem_fiber hg hy]
  ring

theorem condMean_of_dependsOn (hπ : ∀ z, 0 < π z) (hg : DependsOn g (B : Set I)ᶜ) : condMean π B g = g := by
  funext z
  rw [condMean, div_eq_iff (fiber_weight_pos hπ B z).ne', mul_sum]
  exact sum_congr rfl fun y hy => by rw [eq_of_mem_fiber hg hy, mul_comm]

/-- **The tower rule.** The conditional mean preserves the expectation. -/
theorem mean_condMean (hπ : ∀ z, 0 < π z) (B : Finset I) (f : (I → 𝒜) → ℝ) :
    mean π (condMean π B f) = mean π f := by
  have h1 (z : I → 𝒜) : π z * condMean π B f z = ∑ y, if y ∈ fiber B z then
      π z * (π y * f y) / ∑ x ∈ fiber B y, π x else 0 := by
    rw [← sum_filter, condMean, mul_div_assoc', mul_sum, sum_div, filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun y hy => by rw [fiber_eq hy]
  rw [mean, sum_congr rfl fun z _ => h1 z, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have h2 (z : I → 𝒜) : (if y ∈ fiber B z then π z * (π y * f y) / ∑ x ∈ fiber B y, π x else 0) =
      if z ∈ fiber B y then π z * (π y * f y) / ∑ x ∈ fiber B y, π x else 0 := if_congr mem_fiber_comm rfl rfl
  rw [sum_congr rfl fun z _ => h2 z, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div, ← sum_mul,
    mul_div_assoc, mul_div_left_comm, div_self (fiber_weight_pos hπ B y).ne', mul_one]


/-- The conditional mean is the orthogonal projection: testing with a function that does not depend on the
coordinates in `B`. -/
theorem mean_mul_condMean (hπ : ∀ z, 0 < π z) (hg : DependsOn g (B : Set I)ᶜ) (f : (I → 𝒜) → ℝ) :
    (mean π fun z => g z * condMean π B f z) = mean π fun z => g z * f z := by
  rw [← mean_condMean hπ B fun z => g z * f z]
  exact congrArg _ (funext fun z => (condMean_mul hg z).symm)

/-- The conditional mean is idempotent. -/
theorem condMean_condMean (hπ : ∀ z, 0 < π z) (B : Finset I) (f : (I → 𝒜) → ℝ) :
    condMean π B (condMean π B f) = condMean π B f :=
  condMean_of_dependsOn hπ (dependsOn_condMean π B f)

/-- The conditional mean is self-adjoint. -/
theorem mean_condMean_mul (hπ : ∀ z, 0 < π z) (B : Finset I) (f g : (I → 𝒜) → ℝ) :
    (mean π fun z => condMean π B f z * g z) = mean π fun z => f z * condMean π B g z := by
  rw [← mean_mul_condMean hπ (dependsOn_condMean π B f) g]
  have h := mean_mul_condMean hπ (dependsOn_condMean π B g) f
  simp only [mul_comm] at h ⊢
  exact h

/-- **Pythagoras.** The mean square distance from `f` to a function that does not depend on the coordinates in
`B`. -/
theorem mean_sq_sub (hπ : ∀ z, 0 < π z) (hg : DependsOn g (B : Set I)ᶜ) (f : (I → 𝒜) → ℝ) :
    (mean π fun z => (f z - g z) ^ 2) = condVar π B f + mean π fun z => (condMean π B f z - g z) ^ 2 := by
  have h1 := mean_mul_condMean hπ hg f
  have h2 := mean_mul_condMean hπ (dependsOn_condMean π B f) f
  have e : ∀ z, (f z - g z) ^ 2 = ((f z - condMean π B f z) ^ 2 + (condMean π B f z - g z) ^ 2) +
      (2 * (condMean π B f z * f z - condMean π B f z * condMean π B f z) -
        2 * (g z * f z - g z * condMean π B f z)) := fun z => by ring
  rw [condVar, ← Chain.mean_add]
  simp only [mean, mul_add, sum_add_distrib] at h1 h2 ⊢
  simp only [e, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_left_comm _ (2 : ℝ), ← mul_sum]
  linarith

theorem condVar_nonneg (hπ : ∀ z, 0 < π z) (B : Finset I) (f : (I → 𝒜) → ℝ) : 0 ≤ condVar π B f :=
  sum_nonneg fun z _ => mul_nonneg (hπ z).le (sq_nonneg _)

/-- **The conditional mean minimizes the mean square distance** to the functions that do not depend on the
coordinates in `B`. -/
theorem condVar_le (hπ : ∀ z, 0 < π z) (hg : DependsOn g (B : Set I)ᶜ) (f : (I → 𝒜) → ℝ) :
    condVar π B f ≤ mean π fun z => (f z - g z) ^ 2 := by
  rw [mean_sq_sub hπ hg f]
  exact le_add_of_nonneg_right (sum_nonneg fun z _ => mul_nonneg (hπ z).le (sq_nonneg _))

/-- **The conditional variance is monotone** in the set of coordinates. -/
theorem condVar_mono (hπ : ∀ z, 0 < π z) (h : B ⊆ B') (f : (I → 𝒜) → ℝ) : condVar π B f ≤ condVar π B' f :=
  condVar_le hπ ((dependsOn_condMean π B' f).mono (Set.compl_subset_compl.mpr (by exact_mod_cast h))) f

/-- The conditional variance as a difference of two mean squares. -/
theorem condVar_eq (hπ : ∀ z, 0 < π z) (B : Finset I) (f : (I → 𝒜) → ℝ) :
    condVar π B f = (mean π fun z => f z ^ 2) - mean π fun z => condMean π B f z ^ 2 := by
  have h := mean_sq_sub hπ (g := fun _ => 0) (B := B) (fun _ _ _ => rfl) f
  simp only [sub_zero] at h
  rw [h, add_sub_cancel_right]

theorem condVar_le_mean_sq (hπ : ∀ z, 0 < π z) (B : Finset I) (f : (I → 𝒜) → ℝ) :
    condVar π B f ≤ mean π fun z => f z ^ 2 := by
  have h := condVar_le hπ (g := fun _ => 0) (B := B) (fun _ _ _ => rfl) f
  simpa only [sub_zero] using h

/-- The conditional variance vanishes exactly for the functions that do not depend on the coordinates in
`B`. -/
theorem condVar_eq_zero_iff (hπ : ∀ z, 0 < π z) : condVar π B f = 0 ↔ DependsOn f (B : Set I)ᶜ := by
  constructor
  · intro h
    have h1 := (sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hπ z).le (sq_nonneg _)).mp h
    have h2 : f = condMean π B f := funext fun z => by
      have h3 := (mul_eq_zero.mp (h1 z (mem_univ z))).resolve_left (hπ z).ne'
      linarith [pow_eq_zero_iff (two_ne_zero) |>.mp h3]
    rw [h2]
    exact dependsOn_condMean π B f
  · intro h
    rw [condVar, condMean_of_dependsOn hπ h]
    simp [mean]

/-! ### The update of one coordinate -/

/-- The words that differ from `z` at most at the coordinate `i`. -/
theorem fiber_singleton (i : I) (z : I → 𝒜) :
    fiber {i} z = univ.map ⟨Function.update z i, Function.update_injective z i⟩ := by
  ext y
  rw [mem_fiber, mem_map]
  constructor
  · intro h
    exact ⟨y i, mem_univ _, funext fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using (h j (by simpa using hj)).symm⟩
  · rintro ⟨a, -, rfl⟩ j hj
    simpa using Function.update_of_ne (by simpa using hj) a z

theorem sum_fiber_singleton (i : I) (z : I → 𝒜) (f : (I → 𝒜) → ℝ) :
    ∑ y ∈ fiber {i} z, f y = ∑ a, f (Function.update z i a) := by
  rw [fiber_singleton, sum_map]
  rfl

/-- The conditional mean over one coordinate is the mean for the probabilities `heatBath`. -/
theorem condMean_singleton (i : I) (f : (I → 𝒜) → ℝ) (z : I → 𝒜) :
    condMean π {i} f z = ∑ a, heatBath π i z a * f (Function.update z i a) := by
  rw [condMean, sum_fiber_singleton, sum_fiber_singleton, sum_div]
  exact sum_congr rfl fun a _ => by rw [heatBath, div_mul_eq_mul_div]

omit [Fintype I] [DecidableEq 𝒜] in
theorem heatBath_nonneg (hπ : ∀ z, 0 < π z) (i : I) (z : I → 𝒜) (a : 𝒜) : 0 ≤ heatBath π i z a :=
  div_nonneg (hπ _).le (sum_nonneg fun _ _ => (hπ _).le)

theorem sum_heatBath (hπ : ∀ z, 0 < π z) (i : I) (z : I → 𝒜) : ∑ a, heatBath π i z a = 1 := by
  have h := congrFun (condMean_of_dependsOn hπ (B := {i}) (g := fun _ => 1) fun _ _ _ => rfl) z
  simpa [condMean_singleton] using h

end Labels

/-! ### Reversible chains -/

section Chains
variable {Ω : Type*} [Fintype Ω]

/-- A kernel as an operator on functions, `(P f)(z) = ∑ y, P z y f(y)`. -/
def kernelOp (P : Ω → Ω → ℝ) (f : Ω → ℝ) (z : Ω) : ℝ := ∑ y, P z y * f y

/-- The form `𝓔(f) = E_π f² - ⟨f, P f⟩_π = ⟨f, (1 - P) f⟩_π`. -/
def chainForm (π : Ω → ℝ) (P : Ω → Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  (mean π fun z => f z ^ 2) - mean π fun z => f z * kernelOp P f z

/-- A stochastic kernel that is reversible for the weights `π`. -/
structure IsReversible (π : Ω → ℝ) (P : Ω → Ω → ℝ) : Prop where
  nonneg : ∀ z y, 0 ≤ P z y
  sum_one : ∀ z, ∑ y, P z y = 1
  balance : ∀ z y, π z * P z y = π y * P y z

variable {π : Ω → ℝ} {P : Ω → Ω → ℝ}

/-- A reversible chain preserves the weights `π`. -/
theorem IsReversible.invariant (h : IsReversible π P) (y : Ω) : ∑ z, π z * P z y = π y := by
  rw [sum_congr rfl fun z _ => h.balance z y, ← mul_sum, h.sum_one, mul_one]

/-- **Eq. (15), first identity**, for every reversible chain: `½ E (f(z') - f(z))² = 𝓔(f)` for `z ~ π`. -/
theorem IsReversible.half_mean_sq (h : IsReversible π P) (f : Ω → ℝ) :
    (∑ z, ∑ y, π z * P z y * (f y - f z) ^ 2) / 2 = chainForm π P f := by
  have h1 : ∑ z, ∑ y, π z * P z y * f z ^ 2 = mean π fun z => f z ^ 2 := sum_congr rfl fun z _ => by
    rw [← sum_mul, ← mul_sum, h.sum_one, mul_one]
  have h2 : ∑ z, ∑ y, π z * P z y * f y ^ 2 = mean π fun z => f z ^ 2 := by
    rw [sum_comm, ← h1]
    exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by rw [h.balance]
  have h3 : ∑ z, ∑ y, π z * P z y * (f z * f y) = mean π fun z => f z * kernelOp P f z :=
    sum_congr rfl fun z _ => by
      simp only [kernelOp, mul_sum]
      exact sum_congr rfl fun y _ => by ring
  have e : ∀ z y, π z * P z y * (f y - f z) ^ 2 = π z * P z y * f y ^ 2 + π z * P z y * f z ^ 2 -
      2 * (π z * P z y * (f z * f y)) := fun z y => by ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, h1, h2, h3, chainForm]
  ring

end Chains

/-! ### The transition `P_cl` -/

section GibbsStep
variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] {π : (I → 𝒜) → ℝ}

/-- The transition `P_cl` is the average of the conditional means over one coordinate. -/
theorem kernelOp_gibbsStep (π : (I → 𝒜) → ℝ) (f : (I → 𝒜) → ℝ) (z : I → 𝒜) :
    kernelOp (gibbsStep π) f z = (Fintype.card I : ℝ)⁻¹ * ∑ i, condMean π {i} f z := by
  simp only [kernelOp, gibbsStep, mul_assoc, ← mul_sum, sum_mul, condMean_singleton]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

theorem gibbsStep_nonneg (hπ : ∀ z, 0 < π z) (z y : I → 𝒜) : 0 ≤ gibbsStep π z y :=
  mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun a _ => by
    split_ifs
    exacts [heatBath_nonneg hπ i z a, le_rfl])

/-- `P_cl` is stochastic. -/
theorem sum_gibbsStep [Nonempty I] (hπ : ∀ z, 0 < π z) (z : I → 𝒜) : ∑ y, gibbsStep π z y = 1 := by
  have h := kernelOp_gibbsStep π (fun _ => 1) z
  simp only [kernelOp, mul_one, condMean_of_dependsOn hπ (g := fun _ : I → 𝒜 => (1 : ℝ)) fun _ _ _ => rfl,
    sum_const, card_univ, nsmul_eq_mul] at h
  rw [h, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The matrix elements of `P_cl` in `L²(π)`. -/
theorem mean_mul_kernelOp (π f g : (I → 𝒜) → ℝ) : (mean π fun z => f z * kernelOp (gibbsStep π) g z) =
    (Fintype.card I : ℝ)⁻¹ * ∑ i, mean π fun z => f z * condMean π {i} g z := by
  simp only [mean, kernelOp_gibbsStep]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_left_comm (f z), mul_left_comm (π z), mul_sum, mul_sum]

/-- Detailed balance for `P_cl`. -/
theorem gibbsStep_balance (π : (I → 𝒜) → ℝ) (z y : I → 𝒜) :
    π z * gibbsStep π z y = π y * gibbsStep π y z := by
  have h (i : I) (z y : I → 𝒜) : π z * (∑ a, if y = Function.update z i a then heatBath π i z a else 0) =
      if y ∈ fiber {i} z then π z * π y / ∑ x ∈ fiber {i} z, π x else 0 := by
    have h1 : (∑ a, if y = Function.update z i a then heatBath π i z a else 0) =
        ∑ x ∈ fiber {i} z, if y = x then π x / ∑ x ∈ fiber {i} z, π x else 0 := by
      rw [sum_fiber_singleton]
      exact sum_congr rfl fun a _ => by rw [heatBath, sum_fiber_singleton]
    rw [h1, sum_ite_eq]
    split_ifs
    · rw [mul_div_assoc]
    · rw [mul_zero]
  have h' (z y : I → 𝒜) : π z * gibbsStep π z y = (Fintype.card I : ℝ)⁻¹ *
      ∑ i, if y ∈ fiber {i} z then π z * π y / ∑ x ∈ fiber {i} z, π x else 0 := by
    rw [gibbsStep, mul_left_comm, mul_sum]
    exact congrArg _ (sum_congr rfl fun i _ => h i z y)
  rw [h', h']
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  by_cases hy : y ∈ fiber {i} z
  · rw [if_pos hy, if_pos (mem_fiber_comm.mp hy), fiber_eq hy, mul_comm (π z)]
  · rw [if_neg hy, if_neg fun h => hy (mem_fiber_comm.mp h)]

/-- **`P_cl` is a reversible transition.** -/
theorem isReversible_gibbsStep [Nonempty I] (hπ : ∀ z, 0 < π z) : IsReversible π (gibbsStep π) :=
  ⟨gibbsStep_nonneg hπ, sum_gibbsStep hπ, gibbsStep_balance π⟩

/-- `0 ≤ P_cl` on `L²(π)`. -/
theorem gibbsStep_psd (hπ : ∀ z, 0 < π z) (f : (I → 𝒜) → ℝ) :
    0 ≤ mean π fun z => f z * kernelOp (gibbsStep π) f z := by
  rw [mean_mul_kernelOp]
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ => ?_)
  have h := mean_mul_condMean hπ (dependsOn_condMean π {i} f) f
  simp only [mul_comm (condMean π {i} f _) (f _)] at h
  rw [← h]
  exact sum_nonneg fun z _ => mul_nonneg (hπ z).le (mul_self_nonneg _)

/-- **Eq. (14).** `𝒟(f) = ⟨f, (1 - P_cl) f⟩_π`. -/
theorem chainForm_gibbsStep [Nonempty I] (hπ : ∀ z, 0 < π z) (f : (I → 𝒜) → ℝ) :
    chainForm π (gibbsStep π) f = dirichlet π f := by
  have h (i : I) : condVar π {i} f =
      (mean π fun z => f z ^ 2) - mean π fun z => f z * condMean π {i} f z := by
    have h1 := mean_mul_condMean hπ (dependsOn_condMean π {i} f) f
    simp only [mul_comm (condMean π {i} f _) (f _)] at h1
    rw [condVar_eq hπ, ← h1]
    simp only [sq]
  have h0 : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [chainForm, dirichlet, mean_mul_kernelOp, sum_congr rfl fun i _ => h i, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

/-- `P_cl ≤ 1` on `L²(π)`. -/
theorem gibbsStep_le_one [Nonempty I] (hπ : ∀ z, 0 < π z) (f : (I → 𝒜) → ℝ) :
    (mean π fun z => f z * kernelOp (gibbsStep π) f z) ≤ mean π fun z => f z ^ 2 := by
  have h := chainForm_gibbsStep hπ f
  have h1 : 0 ≤ dirichlet π f := mul_nonneg (by positivity) (sum_nonneg fun i _ => condVar_nonneg hπ {i} f)
  rw [chainForm] at h
  linarith

/-- **Eq. (15), first identity.** For `z ~ π` and one step `z'` of `P_cl`, `½ E (f(z') - f(z))² = 𝒟(f)`. -/
theorem half_mean_sq_gibbsStep [Nonempty I] (hπ : ∀ z, 0 < π z) (f : (I → 𝒜) → ℝ) :
    (∑ z, ∑ y, π z * gibbsStep π z y * (f y - f z) ^ 2) / 2 = dirichlet π f := by
  rw [(isReversible_gibbsStep hπ).half_mean_sq, chainForm_gibbsStep hπ]

end GibbsStep

/-! ### Paths -/

section Path
variable {Ω : Type*} {M : ℕ}

/-- **The time average along a path** `ζ 0, …, ζ M`. Each step contributes half the weight at either end, so
the two ends of the path have weight one half, see `pathAvg_eq`. -/
def pathAvg (g : Ω → ℝ) (ζ : Fin (M + 1) → Ω) : ℝ :=
  (∑ j : Fin M, (g (ζ j.castSucc) + g (ζ j.succ)) / 2) / M

/-- **The law of the path** with `M` steps from `z`, for a chain with the transition laws `K`. -/
def pathLaw (K : Ω → PMF Ω) : (M : ℕ) → Ω → PMF (Fin (M + 1) → Ω)
  | 0, z => PMF.pure fun _ => z
  | M + 1, z => (K z).bind fun y => (pathLaw K M y).map fun ζ => Fin.cons z ζ

/-- The probability of the path `ζ` of the chain with the kernel `P` from `z`. -/
def pathWeight [DecidableEq Ω] (P : Ω → Ω → ℝ) (z : Ω) (ζ : Fin (M + 1) → Ω) : ℝ :=
  if ζ 0 = z then ∏ j : Fin M, P (ζ j.castSucc) (ζ j.succ) else 0

/-- The average in the form of the paper, with weight one half at the two ends. -/
theorem pathAvg_eq (g : Ω → ℝ) (hM : 1 ≤ M) (ζ : ℕ → Ω) : pathAvg g (fun j : Fin (M + 1) => ζ j) =
    (g (ζ 0) / 2 + ∑ j ∈ Ico 1 M, g (ζ j) + g (ζ M) / 2) / M := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have h1 : ∑ j : Fin (m + 1), (g (ζ j) + g (ζ (j + 1))) / 2 =
      ∑ j ∈ range (m + 1), (g (ζ j) + g (ζ (j + 1))) / 2 :=
    Fin.sum_univ_eq_sum_range (fun j => (g (ζ j) + g (ζ (j + 1))) / 2) (m + 1)
  have h2 : ∑ j ∈ range (m + 1), g (ζ j) = g (ζ 0) + ∑ j ∈ Ico 1 (m + 1), g (ζ j) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
  have h3 : ∑ j ∈ range (m + 1), g (ζ (j + 1)) = ∑ j ∈ Ico 1 (m + 1), g (ζ j) + g (ζ (m + 1)) := by
    rw [sum_range_succ, range_eq_Ico, sum_Ico_add' (fun j => g (ζ j)) 0 m 1, zero_add]
  rw [pathAvg]
  congr 1
  calc _ = ∑ j : Fin (m + 1), (g (ζ j) + g (ζ (j + 1))) / 2 := rfl
    _ = _ := by rw [h1, ← sum_div, sum_add_distrib, h2, h3]; ring

theorem pathAvg_neg (g : Ω → ℝ) (ζ : Fin (M + 1) → Ω) : pathAvg (fun z => -g z) ζ = -pathAvg g ζ := by
  rw [pathAvg, pathAvg, ← neg_div, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- The average of `g - μ` is the average of `g` minus `μ`. -/
theorem pathAvg_sub_const (g : Ω → ℝ) (μ : ℝ) (hM : 1 ≤ M) (ζ : Fin (M + 1) → Ω) :
    pathAvg (fun z => g z - μ) ζ = pathAvg g ζ - μ := by
  have hM : (M : ℝ) ≠ 0 := by positivity
  have e : ∀ j : Fin M, (g (ζ j.castSucc) - μ + (g (ζ j.succ) - μ)) / 2 =
      (g (ζ j.castSucc) + g (ζ j.succ)) / 2 - μ := fun j => by ring
  rw [pathAvg, pathAvg, sum_congr rfl fun j _ => e j, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hM]

variable [DecidableEq Ω]

theorem pathWeight_nonneg {P : Ω → Ω → ℝ} (hP : ∀ z y, 0 ≤ P z y) (z : Ω) (ζ : Fin (M + 1) → Ω) :
    0 ≤ pathWeight P z ζ := by
  rw [pathWeight]
  split_ifs
  exacts [prod_nonneg fun j _ => hP _ _, le_rfl]

/-- The first step of a path. -/
theorem pathWeight_cons [Fintype Ω] (P : Ω → Ω → ℝ) (z x : Ω) (ζ : Fin (M + 1) → Ω) :
    pathWeight P z (Fin.cons x ζ : Fin (M + 1 + 1) → Ω) =
      if x = z then ∑ y, P z y * pathWeight P y ζ else 0 := by
  rw [pathWeight, Fin.cons_zero]
  refine if_ctx_congr Iff.rfl (fun hx => ?_) fun _ => rfl
  subst hx
  simp only [pathWeight, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  rw [Fin.prod_univ_succ]
  rfl

/-- A sum over all paths with `M + 1` steps, one step at a time. -/
theorem sum_pathWeight_succ [Fintype Ω] (P : Ω → Ω → ℝ) (z : Ω) (F : (Fin (M + 1 + 1) → Ω) → ℝ) :
    ∑ ζ, pathWeight P z ζ * F ζ = ∑ y, P z y * ∑ ζ, pathWeight P y ζ * F (Fin.cons z ζ) := by
  rw [← (Fin.consEquiv fun _ : Fin (M + 1 + 1) => Ω).sum_comp, Fintype.sum_prod_type, sum_comm]
  have h (ζ : Fin (M + 1) → Ω) : ∑ x : Ω, pathWeight P z (Fin.cons x ζ : Fin (M + 1 + 1) → Ω) *
      F (Fin.cons x ζ) = ∑ y, P z y * (pathWeight P y ζ * F (Fin.cons z ζ)) := by
    simp only [pathWeight_cons, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, sum_mul, mul_assoc]
  refine (sum_congr rfl fun ζ _ => h ζ).trans ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => (mul_sum _ _ _).symm

theorem sum_pathWeight_zero [Fintype Ω] (P : Ω → Ω → ℝ) (z : Ω) (F : (Fin (0 + 1) → Ω) → ℝ) :
    ∑ ζ, pathWeight P z ζ * F ζ = F fun _ => z := by
  rw [sum_eq_single fun _ => z]
  · simp [pathWeight]
  · intro ζ _ hζ
    rw [pathWeight, if_neg fun h => hζ (funext fun j => ?_), zero_mul]
    rw [Subsingleton.elim (α := Fin 1) j 0]
    exact h
  · exact fun h => absurd (mem_univ _) h

/-- The weights of the paths sum to one. -/
theorem sum_pathWeight [Fintype Ω] {P : Ω → Ω → ℝ} (hP : ∀ z, ∑ y, P z y = 1) (M : ℕ) (z : Ω) :
    ∑ ζ : Fin (M + 1) → Ω, pathWeight P z ζ = 1 := by
  have h : ∑ ζ : Fin (M + 1) → Ω, pathWeight P z ζ * 1 = 1 := by
    induction M generalizing z with
    | zero => exact sum_pathWeight_zero P z fun _ => 1
    | succ M ih => rw [sum_pathWeight_succ P z fun _ => 1, sum_congr rfl fun y _ => by rw [ih y, mul_one], hP]
  simpa only [mul_one] using h

/-- **The law of the path** has the weights `pathWeight`. -/
theorem pathLaw_toReal [Fintype Ω] {P : Ω → Ω → ℝ} {K : Ω → PMF Ω} (hK : ∀ z y, (K z y).toReal = P z y)
    (M : ℕ) (z : Ω) (ζ : Fin (M + 1) → Ω) : (pathLaw K M z ζ).toReal = pathWeight P z ζ := by
  induction M generalizing z with
  | zero =>
    rw [pathLaw, PMF.pure_apply, pathWeight, univ_eq_empty, prod_empty]
    have h : (ζ = fun _ => z) ↔ ζ 0 = z :=
      ⟨fun h => congrFun h 0, fun h => funext fun j =>
        (congrArg ζ (Subsingleton.elim (α := Fin 1) j 0)).trans h⟩
    simp only [h]
    split_ifs <;> simp
  | succ M ih =>
    obtain ⟨x, ζ', rfl⟩ : ∃ x ζ', ζ = Fin.cons x ζ' := ⟨ζ 0, Fin.tail ζ, (Fin.cons_self_tail ζ).symm⟩
    have h1 (y : Ω) : ((pathLaw K M y).map fun ζ => (Fin.cons z ζ : Fin (M + 1 + 1) → Ω)) (Fin.cons x ζ') =
        if x = z then pathLaw K M y ζ' else 0 := by
      rw [PMF.map_apply, tsum_fintype]
      by_cases hx : x = z
      · subst hx
        simp [Fin.cons_right_injective _ |>.eq_iff]
      · rw [if_neg hx]
        exact sum_eq_zero fun ζ _ => if_neg fun h => hx (congrFun h 0)
    rw [pathLaw, PMF.bind_apply, tsum_fintype, pathWeight_cons, sum_congr rfl fun y _ => by rw [h1 y]]
    split_ifs
    · rw [ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
      exact sum_congr rfl fun y _ => by rw [ENNReal.toReal_mul, hK, ih]
    · simp

/-- Probabilities of sets of paths as sums of weights. -/
theorem prob_pathLaw [Fintype Ω] {P : Ω → Ω → ℝ} {K : Ω → PMF Ω} (hK : ∀ z y, (K z y).toReal = P z y) (M : ℕ)
    (z : Ω) (A : Set (Fin (M + 1) → Ω)) [DecidablePred (· ∈ A)] :
    prob (pathLaw K M z) A = ∑ ζ with ζ ∈ A, pathWeight P z ζ := by
  rw [prob, PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun ζ _ => ?_, sum_filter]
  · refine sum_congr rfl fun ζ _ => ?_
    rw [Set.indicator_apply]
    split_ifs
    exacts [pathLaw_toReal hK M z ζ, rfl]
  · rw [Set.indicator_apply]
    split_ifs
    exacts [PMF.apply_ne_top _ _, ENNReal.zero_ne_top]

end Path

/-! ### The exponential moment and the tail of a time average, Eqs. (20) and (21) -/

section Moment
variable {Ω : Type*} [Fintype Ω] {π : Ω → ℝ} {P : Ω → Ω → ℝ} {g : Ω → ℝ} {a A lam R : ℝ}

/-- A symmetric form between `0` and `R` bounds the norm of the operator by `R`. -/
theorem Chain.mean_sq_kernelOp_le (hR : 0 < R) (hs : ∀ z y, π z * P z y = π y * P y z)
    (h0 : ∀ h, 0 ≤ mean π fun z => h z * kernelOp P h z)
    (h1 : ∀ h, (mean π fun z => h z * kernelOp P h z) ≤ R * mean π fun z => h z ^ 2) (h : Ω → ℝ) :
    (mean π fun z => kernelOp P h z ^ 2) ≤ R ^ 2 * mean π fun z => h z ^ 2 := by
  set x := kernelOp P h with hx
  -- the form is symmetric
  have hsym : (mean π fun z => h z * kernelOp P x z) = mean π fun z => x z ^ 2 := by
    simp only [mean, kernelOp, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    calc ∑ z, π z * (h z * (P z y * x y)) = ∑ z, π y * (x y * (P y z * h z)) := sum_congr rfl fun z _ => by
          rw [show π z * (h z * (P z y * x y)) = π z * P z y * (h z * x y) by ring, hs z y]
          ring
      _ = π y * (x y * kernelOp P h y) := by rw [← mul_sum, ← mul_sum, kernelOp]
      _ = _ := by rw [← hx, sq]
  have h2 := h0 fun z => h z - R⁻¹ * x z
  have h3 : (mean π fun z => (h z - R⁻¹ * x z) * kernelOp P (fun z => h z - R⁻¹ * x z) z) =
      (mean π fun z => h z * x z) - 2 * R⁻¹ * (mean π fun z => x z ^ 2) +
        R⁻¹ ^ 2 * mean π fun z => x z * kernelOp P x z := by
    have e (z : Ω) : kernelOp P (fun z => h z - R⁻¹ * x z) z = x z - R⁻¹ * kernelOp P x z := by
      calc _ = ∑ y, (P z y * h y - R⁻¹ * (P z y * x y)) := sum_congr rfl fun y _ => by ring
        _ = _ := by rw [sum_sub_distrib, ← mul_sum]; rfl
    have e' (z : Ω) : π z * ((h z - R⁻¹ * x z) * (x z - R⁻¹ * kernelOp P x z)) =
        π z * (h z * x z) - R⁻¹ * (π z * x z ^ 2) - R⁻¹ * (π z * (h z * kernelOp P x z)) +
          R⁻¹ ^ 2 * (π z * (x z * kernelOp P x z)) := by ring
    simp only [mean, e, e', sum_add_distrib, sum_sub_distrib, ← mul_sum] at hsym ⊢
    rw [hsym]
    ring
  rw [h3] at h2
  have h4 := h1 x
  have h5 := h1 h
  have h6 : R⁻¹ ^ 2 * (mean π fun z => x z * kernelOp P x z) ≤ R⁻¹ * mean π fun z => x z ^ 2 := by
    calc _ ≤ R⁻¹ ^ 2 * (R * mean π fun z => x z ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by field_simp
  have h7 : R⁻¹ * (mean π fun z => x z ^ 2) ≤ mean π fun z => h z * x z := by linarith
  rw [inv_mul_le_iff₀ hR] at h7
  calc _ ≤ R * mean π fun z => h z * x z := h7
    _ ≤ R * (R * mean π fun z => h z ^ 2) := mul_le_mul_of_nonneg_left h5 hR.le
    _ = _ := by ring

/-- **Eq. (20).** The tilted transition `D P D` with `D = diag (e^{λ g / 2})` satisfies
`⟨h, D P D h⟩ ≤ e^{λ a + 8 A λ²} ⟨h, h⟩` in `L²(π)`. -/
theorem tilted_le (hπ : ∀ z, 0 < π z) (hP : IsReversible π P) (hA : 0 ≤ A) (hlam : 0 ≤ lam)
    (hg : ∀ f, (mean π fun z => f z ^ 2) = 1 →
      |mean π fun z => f z ^ 2 * g z| ≤ a + √(32 * A * chainForm π P f)) (h : Ω → ℝ) :
    (mean π fun z => Real.exp (lam * g z / 2) * h z *
        kernelOp P (fun z => Real.exp (lam * g z / 2) * h z) z) ≤
      Real.exp (lam * a + 8 * A * lam ^ 2) * mean π fun z => h z ^ 2 := by
  set f : Ω → ℝ := fun z => Real.exp (lam * g z / 2) * h z with hf
  set n := mean π fun z => f z ^ 2 with hn
  have hn0 : 0 ≤ n := sum_nonneg fun z _ => mul_nonneg (hπ z).le (sq_nonneg _)
  have hh : ∀ z, h z ^ 2 = f z ^ 2 * Real.exp (-(lam * g z)) := fun z => by
    rw [hf]
    simp only [mul_pow, ← Real.exp_nat_mul]
    have e : ((2 : ℕ) : ℝ) * (lam * g z / 2) + -(lam * g z) = 0 := by push_cast; ring
    rw [mul_right_comm, ← Real.exp_add, e, Real.exp_zero, one_mul]
  rcases hn0.eq_or_lt with h0 | h0
  · -- the zero function
    have hz : ∀ z, f z = 0 := fun z => by
      have h1 := (sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hπ z).le (sq_nonneg (f z))).mp
        (hn ▸ h0.symm)
      exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp (h1 z (mem_univ z))).resolve_left (hπ z).ne')
    have h1 : (mean π fun z => f z * kernelOp P f z) = 0 :=
      sum_eq_zero fun z _ => by simp only [hz, zero_mul, mul_zero]
    rw [h1]
    exact mul_nonneg (Real.exp_pos _).le (sum_nonneg fun z _ => mul_nonneg (hπ z).le (sq_nonneg _))
  -- the function of norm one
  set c := (√n)⁻¹ with hc
  have hc2 : c ^ 2 * n = 1 := by rw [hc, inv_pow, Real.sq_sqrt hn0, inv_mul_cancel₀ h0.ne']
  have hc0 : 0 < c ^ 2 := by positivity
  set f' : Ω → ℝ := fun z => c * f z with hf'
  have hf1 : (mean π fun z => f' z ^ 2) = 1 := by
    rw [← hc2, hn]
    simp only [mean, mul_sum]
    exact sum_congr rfl fun z _ => by rw [hf']; ring
  have hform : (mean π fun z => f' z * kernelOp P f' z) = c ^ 2 * mean π fun z => f z * kernelOp P f z := by
    simp only [mean, kernelOp, mul_sum]
    exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by rw [hf']; ring
  set v := chainForm π P f' with hv
  have hv' : (mean π fun z => f' z * kernelOp P f' z) = 1 - v := by rw [hv, chainForm, hf1]; ring
  have hv0 : 0 ≤ v := by
    rw [hv, ← hP.half_mean_sq]
    exact div_nonneg (sum_nonneg fun z _ => sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hπ z).le (hP.nonneg z y)) (sq_nonneg _)) zero_le_two
  -- Jensen's inequality for the law `π f'²`
  have hJ : Real.exp (-(lam * mean π fun z => f' z ^ 2 * g z)) ≤ c ^ 2 * mean π fun z => h z ^ 2 := by
    have h1 := convexOn_exp.map_sum_le (t := univ) (w := fun z => π z * f' z ^ 2) (p := fun z => -(lam * g z))
      (fun z _ => mul_nonneg (hπ z).le (sq_nonneg _)) hf1 fun z _ => Set.mem_univ _
    refine le_trans (le_of_eq (congrArg _ ?_)) (h1.trans (le_of_eq ?_))
    · rw [mean, mul_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun z _ => by rw [smul_eq_mul]; ring
    · rw [mean, mul_sum]
      exact sum_congr rfl fun z _ => by rw [smul_eq_mul, hh z, hf']; ring
  have hsq : lam * √(32 * A * v) ≤ v + 8 * A * lam ^ 2 := by
    have h1 : √(32 * A * v) = 2 * (√(8 * A) * √v) := by
      rw [← Real.sqrt_mul (by positivity), show 32 * A * v = 2 ^ 2 * (8 * A * v) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    have h2 := Real.sq_sqrt hv0
    have h3 := Real.sq_sqrt (show 0 ≤ 8 * A by positivity)
    rw [h1]
    nlinarith [sq_nonneg (√v - lam * √(8 * A))]
  have h1 := (abs_le.mp (hg f' hf1)).2
  have key : c ^ 2 * (mean π fun z => f z * kernelOp P f z) ≤
      c ^ 2 * (Real.exp (lam * a + 8 * A * lam ^ 2) * mean π fun z => h z ^ 2) := by
    rw [← hform, hv']
    calc 1 - v ≤ Real.exp (-v) := Real.one_sub_le_exp_neg v
      _ ≤ Real.exp (lam * a + 8 * A * lam ^ 2) * Real.exp (-(lam * mean π fun z => f' z ^ 2 * g z)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h1 hlam])
      _ ≤ Real.exp (lam * a + 8 * A * lam ^ 2) * (c ^ 2 * mean π fun z => h z ^ 2) :=
        mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hc0

/-- **The exponential moment of the time average.** Multiplying the weights `e^{λ g / 2}` along the path gives
powers of the tilted transition, and Eq. (20) bounds its norm. -/
theorem exp_moment_le [DecidableEq Ω] (hπ : ∀ z, 0 < π z) (hπ1 : ∑ z, π z = 1) (hP : IsReversible π P)
    (hpsd : ∀ f, 0 ≤ mean π fun z => f z * kernelOp P f z) (hA : 0 ≤ A) (hlam : 0 ≤ lam)
    (hg : ∀ f, (mean π fun z => f z ^ 2) = 1 →
      |mean π fun z => f z ^ 2 * g z| ≤ a + √(32 * A * chainForm π P f)) (M : ℕ) (z₀ : Ω) :
    ∑ ζ : Fin (M + 1) → Ω, pathWeight P z₀ ζ * Real.exp (lam * (M * pathAvg g ζ)) ≤
      (√(π z₀))⁻¹ * Real.exp (lam * a + 8 * A * lam ^ 2) ^ M := by
  set R := Real.exp (lam * a + 8 * A * lam ^ 2) with hR
  let D : Ω → ℝ := fun z => Real.exp (lam * g z / 2)
  let Q : Ω → Ω → ℝ := fun z y => D z * P z y * D y
  have hQ (h : Ω → ℝ) (z : Ω) : kernelOp Q h z = D z * kernelOp P (fun y => D y * h y) z := by
    simp only [kernelOp, Q, mul_sum, mul_assoc]
  -- the expectation as a power of the tilted transition
  have h1 (M : ℕ) (z : Ω) : ∑ ζ : Fin (M + 1) → Ω, pathWeight P z ζ * Real.exp (lam * (M * pathAvg g ζ)) =
      (kernelOp Q)^[M] (fun _ => 1) z := by
    have e (M : ℕ) (ζ : Fin (M + 1) → Ω) : (M : ℝ) * pathAvg g ζ =
        ∑ j : Fin M, (g (ζ j.castSucc) + g (ζ j.succ)) / 2 := by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      · rw [pathAvg, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')]
    induction M generalizing z with
    | zero => rw [sum_pathWeight_zero]; simp
    | succ M ih =>
      rw [sum_pathWeight_succ, Function.iterate_succ_apply', kernelOp]
      refine sum_congr rfl fun y _ => ?_
      rw [← ih y, mul_sum, mul_sum]
      refine sum_congr rfl fun ζ _ => ?_
      by_cases hy : ζ 0 = y
      · have e2 : Real.exp (lam * (((M + 1 : ℕ) : ℝ) * pathAvg g (Fin.cons z ζ : Fin (M + 1 + 1) → Ω))) =
            D z * D y * Real.exp (lam * (M * pathAvg g ζ)) := by
          rw [e, e, Fin.sum_univ_succ, ← Real.exp_add, ← Real.exp_add]
          congr 1
          change lam * ((g z + g (ζ 0)) / 2 + ∑ j : Fin M, (g (ζ j.castSucc) + g (ζ j.succ)) / 2) = _
          rw [hy]
          ring
        rw [e2]
        ring
      · rw [pathWeight, if_neg hy]
        ring
  -- its norm
  have hbal : ∀ z y, π z * Q z y = π y * Q y z := fun z y => by
    calc π z * Q z y = D z * D y * (π z * P z y) := by simp only [Q]; ring
      _ = _ := by rw [hP.balance]; simp only [Q]; ring
  have hform (h : Ω → ℝ) : (mean π fun z => h z * kernelOp Q h z) =
      mean π fun z => D z * h z * kernelOp P (fun y => D y * h y) z :=
    congrArg _ (funext fun z => by rw [hQ]; ring)
  have h2 := Chain.mean_sq_kernelOp_le (Real.exp_pos (lam * a + 8 * A * lam ^ 2)) hbal
    (fun h => by rw [hform]; exact hpsd fun y => D y * h y)
    fun h => by rw [hform]; exact tilted_le hπ hP hA hlam hg h
  rw [← hR] at h2
  have h3 (M : ℕ) : (mean π fun z => (kernelOp Q)^[M] (fun _ => 1) z ^ 2) ≤ (R ^ M) ^ 2 := by
    induction M with
    | zero => simp [mean, hπ1]
    | succ M ih =>
      rw [Function.iterate_succ_apply']
      calc _ ≤ R ^ 2 * mean π fun z => (kernelOp Q)^[M] (fun _ => 1) z ^ 2 := h2 _
        _ ≤ R ^ 2 * (R ^ M) ^ 2 := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ = _ := by ring
  rw [h1]
  have h4 : π z₀ * (kernelOp Q)^[M] (fun _ => 1) z₀ ^ 2 ≤ (R ^ M) ^ 2 :=
    (single_le_sum (f := fun z => π z * (kernelOp Q)^[M] (fun _ => 1) z ^ 2)
      (fun z _ => mul_nonneg (hπ z).le (sq_nonneg _)) (mem_univ z₀)).trans (h3 M)
  rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr (hπ z₀)), mul_comm]
  refine le_of_sq_le_sq ?_ (pow_nonneg (Real.exp_pos _).le M)
  rwa [mul_pow, Real.sq_sqrt (hπ z₀).le]

/-- **Eq. (21), one side.** -/
theorem tail_le [DecidableEq Ω] (hπ : ∀ z, 0 < π z) (hπ1 : ∑ z, π z = 1) (hP : IsReversible π P)
    (hpsd : ∀ f, 0 ≤ mean π fun z => f z * kernelOp P f z) (hA : 0 < A)
    (hg : ∀ f, (mean π fun z => f z ^ 2) = 1 →
      |mean π fun z => f z ^ 2 * g z| ≤ a + √(32 * A * chainForm π P f))
    (M : ℕ) (z₀ : Ω) {u : ℝ} (hu : 0 ≤ u) :
    ∑ ζ : Fin (M + 1) → Ω with a + u ≤ pathAvg g ζ, pathWeight P z₀ ζ ≤
      (√(π z₀))⁻¹ * Real.exp (-(M * u ^ 2) / (32 * A)) := by
  set lam := u / (16 * A) with hlam
  have hl0 : 0 ≤ lam := by positivity
  have h1 := exp_moment_le hπ hπ1 hP hpsd hA.le hl0 hg M z₀
  have h2 (ζ : Fin (M + 1) → Ω) (hζ : a + u ≤ pathAvg g ζ) : pathWeight P z₀ ζ ≤
      Real.exp (-(lam * (M * (a + u)))) * (pathWeight P z₀ ζ * Real.exp (lam * (M * pathAvg g ζ))) := by
    rw [mul_left_comm, ← Real.exp_add]
    refine le_mul_of_one_le_right (pathWeight_nonneg hP.nonneg z₀ ζ) (Real.one_le_exp ?_)
    have : lam * (M * (a + u)) ≤ lam * (M * pathAvg g ζ) := by gcongr
    linarith
  calc _ ≤ ∑ ζ : Fin (M + 1) → Ω with a + u ≤ pathAvg g ζ, Real.exp (-(lam * (M * (a + u)))) *
        (pathWeight P z₀ ζ * Real.exp (lam * (M * pathAvg g ζ))) :=
        sum_le_sum fun ζ hζ => h2 ζ (mem_filter.mp hζ).2
    _ ≤ ∑ ζ : Fin (M + 1) → Ω, Real.exp (-(lam * (M * (a + u)))) *
        (pathWeight P z₀ ζ * Real.exp (lam * (M * pathAvg g ζ))) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ζ _ _ => mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (pathWeight_nonneg hP.nonneg z₀ ζ) (Real.exp_pos _).le)
    _ ≤ Real.exp (-(lam * (M * (a + u)))) * ((√(π z₀))⁻¹ * Real.exp (lam * a + 8 * A * lam ^ 2) ^ M) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
        congr 2
        rw [hlam]
        field_simp
        ring

/-- **Eq. (21), the tail of a time average.** Let `P` be a reversible, positive semidefinite transition for
the weights `π > 0`, and let the mean of `g` with the weights `π f²` be at most `a + √(32 A 𝓔(f))` in modulus
for all `f` of norm one. Then the time average of `g` along `M` steps from `z₀` is at least `a + u` in modulus
with probability at most `2 π(z₀)^(-1/2) e^{-M u² / (32 A)}`. -/
theorem abs_tail_le [DecidableEq Ω] (hπ : ∀ z, 0 < π z) (hπ1 : ∑ z, π z = 1) (hP : IsReversible π P)
    (hpsd : ∀ f, 0 ≤ mean π fun z => f z * kernelOp P f z) (hA : 0 < A)
    (hg : ∀ f, (mean π fun z => f z ^ 2) = 1 →
      |mean π fun z => f z ^ 2 * g z| ≤ a + √(32 * A * chainForm π P f))
    (M : ℕ) (z₀ : Ω) {u : ℝ} (hu : 0 ≤ u) :
    ∑ ζ : Fin (M + 1) → Ω with a + u ≤ |pathAvg g ζ|, pathWeight P z₀ ζ ≤
      2 * (√(π z₀))⁻¹ * Real.exp (-(M * u ^ 2) / (32 * A)) := by
  have h1 := tail_le hπ hπ1 hP hpsd hA hg M z₀ hu
  have h2 := tail_le (g := fun z => -g z) hπ hπ1 hP hpsd hA (fun f hf => by
    have e : (mean π fun z => f z ^ 2 * -g z) = -mean π fun z => f z ^ 2 * g z := by
      simp only [mean, mul_neg, sum_neg_distrib]
    rw [e, abs_neg]
    exact hg f hf) M z₀ hu
  simp only [pathAvg_neg] at h2
  have h3 : (univ.filter fun ζ : Fin (M + 1) → Ω => a + u ≤ |pathAvg g ζ|) ⊆
      (univ.filter fun ζ => a + u ≤ pathAvg g ζ) ∪ univ.filter fun ζ => a + u ≤ -pathAvg g ζ := fun ζ hζ => by
    rw [mem_union, mem_filter_univ, mem_filter_univ]
    exact le_abs.mp (mem_filter.mp hζ).2
  have h4 := sum_le_sum_of_subset_of_nonneg h3 fun ζ _ _ => pathWeight_nonneg hP.nonneg z₀ ζ
  have h5 := sum_union_inter (s₁ := univ.filter fun ζ : Fin (M + 1) → Ω => a + u ≤ pathAvg g ζ)
    (s₂ := univ.filter fun ζ => a + u ≤ -pathAvg g ζ) (f := pathWeight P z₀)
  have h6 : 0 ≤ ∑ ζ ∈ (univ.filter fun ζ : Fin (M + 1) → Ω => a + u ≤ pathAvg g ζ) ∩
      univ.filter fun ζ => a + u ≤ -pathAvg g ζ, pathWeight P z₀ ζ :=
    sum_nonneg fun ζ _ => pathWeight_nonneg hP.nonneg z₀ ζ
  linarith

/-- **Eq. (21)** for the law of the path. -/
theorem prob_abs_tail_le {K : Ω → PMF Ω} (hK : ∀ z y, (K z y).toReal = P z y) (hπ : ∀ z, 0 < π z)
    (hπ1 : ∑ z, π z = 1) (hP : IsReversible π P)
    (hpsd : ∀ f, 0 ≤ mean π fun z => f z * kernelOp P f z) (hA : 0 < A)
    (hg : ∀ f, (mean π fun z => f z ^ 2) = 1 →
      |mean π fun z => f z ^ 2 * g z| ≤ a + √(32 * A * chainForm π P f))
    (M : ℕ) (z₀ : Ω) {u : ℝ} (hu : 0 ≤ u) :
    prob (pathLaw K M z₀) {ζ | a + u ≤ |pathAvg g ζ|} ≤
      2 * (√(π z₀))⁻¹ * Real.exp (-(M * u ^ 2) / (32 * A)) := by
  classical
  rw [prob_pathLaw hK]
  exact abs_tail_le hπ hπ1 hP hpsd hA hg M z₀ hu

end Moment

/-! ### The chain of the paper -/

section GibbsChain
variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] {π : (I → 𝒜) → ℝ}

/-- The conditional law of the letter at the coordinate `i`, given the other coordinates of `z`. -/
def heatBathLaw (hπ : ∀ z, 0 < π z) (i : I) (z : I → 𝒜) : PMF 𝒜 :=
  PMF.ofFintype (fun a => ENNReal.ofReal (heatBath π i z a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => heatBath_nonneg hπ i z a, sum_heatBath hπ,
      ENNReal.ofReal_one])

/-- **One step of `P_cl`** as a random choice: a uniform coordinate, and then a new letter with the
conditional law. -/
def gibbsLaw [Nonempty I] (hπ : ∀ z, 0 < π z) (z : I → 𝒜) : PMF (I → 𝒜) :=
  (PMF.uniformOfFintype I).bind fun i => (heatBathLaw hπ i z).map (Function.update z i)

theorem gibbsLaw_toReal [Nonempty I] (hπ : ∀ z, 0 < π z) (z y : I → 𝒜) :
    (gibbsLaw hπ z y).toReal = gibbsStep π z y := by
  have h (i : I) : ((heatBathLaw hπ i z).map (Function.update z i) y).toReal =
      ∑ a, if y = Function.update z i a then heatBath π i z a else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ => ?_]
    · refine sum_congr rfl fun a _ => ?_
      split_ifs
      · rw [heatBathLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal (heatBath_nonneg hπ i z a)]
      · rfl
    · split_ifs
      exacts [PMF.apply_ne_top _ _, ENNReal.zero_ne_top]
  rw [gibbsLaw, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun i _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), gibbsStep, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul, h, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- **Eq. (21)** for the chain `P_cl` of the paper, from the conclusion of Lemma 1. The path has `M` steps and
starts at any label `z₀`. (For `M = 0` the average is zero by convention, and the bound is trivial.) -/
theorem prob_gibbs_path_le [Nonempty I] (hπ : ∀ z, 0 < π z) (hπ1 : ∑ z, π z = 1) {g : (I → 𝒜) → ℝ} {a A : ℝ}
    (hA : 0 < A) (hg : ∀ f, (mean π fun z => f z ^ 2) = 1 →
      |mean π fun z => f z ^ 2 * g z| ≤ a + √(32 * A * dirichlet π f))
    (M : ℕ) (z₀ : I → 𝒜) {u : ℝ} (hu : 0 ≤ u) :
    prob (pathLaw (gibbsLaw hπ) M z₀) {ζ | a + u ≤ |pathAvg g ζ|} ≤
      2 * (√(π z₀))⁻¹ * Real.exp (-(M * u ^ 2) / (32 * A)) :=
  prob_abs_tail_le (gibbsLaw_toReal hπ) hπ hπ1 (isReversible_gibbsStep hπ) (gibbsStep_psd hπ) hA
    (fun f hf => by rw [chainForm_gibbsStep hπ]; exact hg f hf) M z₀ hu

end GibbsChain
end LocalExpectations
