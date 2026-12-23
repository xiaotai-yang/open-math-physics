import GibbsDepth.ChainBlocks

/-!
# Truncated propagators and their blocks

For a polynomial generator `D(s) = ∑ s ^ n D n` the solutions of `U' = U D(s)` and of the inverse equation
are power series. Their coefficients are given by a recursion in the total degree. The interaction picture of
a step uses the truncations of both series at a total degree `N`.

* `propPart D i`, `invPart D i`: the coefficients of the propagator and of its inverse. `truncProp D N τ`,
  `truncInv D N τ`: the truncated series.
* `remPart D N i`: the coefficients of the remainder `R = U D - U'` (`hasDerivAt_truncProp`).
* `defectPart D N i`: the coefficients of the defect `Q = 1 - U Ũ` (`truncProp_mul_truncInv`).
* `sum_propPart_mul_invPart`: the two series are inverse to each other in every degree. `propPart_congr`,
  `invPart_congr`: the coefficients of degree `i` depend only on the degrees below `i` of the generator.
* `norm_propPart_le`, `propPart_weight_le`: the weights. For norms or scales `α n` of the generator the
  coefficient of order `i` has the weight `propPart α i ≤ ρ ^ (-i) exp (∑ α n ρ ^ (n + 1) / (n + 1))`.
  `geometric_weights`: explicit bounds for all four objects if `α n ≤ W η ^ (-n)`.
* **Skew-adjoint generators** (`D nᴴ = -D n`): `invPart_eq_star`, `truncInv_eq_star`: the inverse is the
  adjoint. `tsum_propPart_mul_star`: the exact propagator is unitary. `norm_truncProp_le`,
  `norm_truncInv_le`: the truncations have norm at most `1 + ε` with the tail `ε = propTail D N τ`,
  `norm_defect_le`: the defect has norm at most `2 ε + ε ^ 2`, `norm_prod_truncProp_le`,
  `norm_prod_truncInv_le`: products. `summable_propPart`: the weights of a generator with finitely many
  coefficients are summable.
* `hasBlock_propPart`, `hasBlock_truncProp`, `hasBlock_remPart`: exact blocks of `U_i`, `Ũ_i`, `U(τ)`,
  `Ũ(τ)`, `R_i` and `Q_i` from blocks of the coefficients of the generator. The scale is any number that
  bounds the weight, and the cost is polynomial. They are chain sums, with the remaining degree as the state
  (`twoPart`, `chainSum_part`).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase Blocks

universe u

/-! ### Definitions -/

section Defs
variable {A : Type*} [Ring A] [Algebra ℝ A] (D : ℕ → A)

/-- **The coefficients of the propagator.** For `D(s) = ∑ s ^ n D n` the solution of `U' = U D(s)`, `U 0 =
1`, is `∑ s ^ i propPart D i`. -/
def propPart : ℕ → A
  | 0 => 1
  | s + 1 => ((s + 1 : ℕ) : ℝ)⁻¹ • ∑ n : Fin (s + 1), propPart (s - n) * D n

/-- The coefficients of the inverse propagator, the solution of `U' = -D(s) U`, `U 0 = 1`. -/
def invPart : ℕ → A
  | 0 => 1
  | s + 1 => -(((s + 1 : ℕ) : ℝ)⁻¹ • ∑ n : Fin (s + 1), D n * invPart (s - n))

/-- The propagator, truncated at the total degree `N`. -/
def truncProp (N : ℕ) (τ : ℝ) : A := ∑ i ∈ range (N + 1), τ ^ i • propPart D i

/-- The inverse propagator, truncated at the total degree `N`. -/
def truncInv (N : ℕ) (τ : ℝ) : A := ∑ i ∈ range (N + 1), τ ^ i • invPart D i

/-- The coefficients of the remainder `R = U D - U'` of the truncated propagator `U`. They vanish for `i <
N`. -/
def remPart (N i : ℕ) : A := if i < N then 0 else ∑ j ∈ range (N + 1), propPart D j * D (i - j)

/-- The coefficients of the defect `Q = 1 - U Ũ` of the two truncated propagators. They vanish for `i ≤ N`
and for `2 N < i`. -/
def defectPart (N i : ℕ) : A :=
  if i ≤ N then 0 else -∑ j ∈ range (N + 1), if i ≤ N + j then propPart D j * invPart D (i - j) else 0

end Defs

/-! ### Algebra -/

section Algebra
variable {A : Type*} [Ring A] [Algebra ℝ A] (D : ℕ → A)

@[simp] theorem propPart_zero : propPart D 0 = 1 := by rw [propPart]

@[simp] theorem invPart_zero : invPart D 0 = 1 := by rw [invPart]

theorem propPart_succ (s : ℕ) :
    propPart D (s + 1) = ((s + 1 : ℕ) : ℝ)⁻¹ • ∑ n ∈ range (s + 1), propPart D (s - n) * D n := by
  rw [propPart, ← Fin.sum_univ_eq_sum_range (fun n => propPart D (s - n) * D n)]

theorem invPart_succ (s : ℕ) :
    invPart D (s + 1) = -(((s + 1 : ℕ) : ℝ)⁻¹ • ∑ n ∈ range (s + 1), D n * invPart D (s - n)) := by
  rw [invPart, ← Fin.sum_univ_eq_sum_range (fun n => D n * invPart D (s - n))]

/-- **The recursion** `(s + 1) U_{s+1} = ∑_{j + n = s} U_j D_n`. -/
theorem smul_propPart_succ (s : ℕ) :
    ((s + 1 : ℕ) : ℝ) • propPart D (s + 1) = ∑ x ∈ antidiagonal s, propPart D x.1 * D x.2 := by
  rw [propPart_succ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => propPart D i * D j),
    ← sum_range_reflect]
  refine sum_congr rfl fun n hn => ?_
  have := mem_range.mp hn
  rw [show s + 1 - 1 - n = s - n by omega, show s - (s - n) = n by omega]

/-- **The recursion** `(s + 1) Ũ_{s+1} = -∑_{n + l = s} D_n Ũ_l`. -/
theorem smul_invPart_succ (s : ℕ) :
    ((s + 1 : ℕ) : ℝ) • invPart D (s + 1) = -∑ x ∈ antidiagonal s, D x.1 * invPart D x.2 := by
  rw [invPart_succ, smul_neg, smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => D i * invPart D j)]

theorem invPart_succ' (s : ℕ) :
    invPart D (s + 1) = ((s + 1 : ℕ) : ℝ)⁻¹ • ∑ n ∈ range (s + 1), -D n * invPart D (s - n) := by
  rw [invPart_succ, ← smul_neg, ← sum_neg_distrib]
  simp only [neg_mul]

variable {D} in
/-- The coefficient of degree `i` depends only on the generator in the degrees below `i`. -/
theorem propPart_congr {D' : ℕ → A} {i : ℕ} (h : ∀ n < i, D n = D' n) : propPart D i = propPart D' i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | i
    · rw [propPart_zero, propPart_zero]
    · rw [propPart_succ, propPart_succ]
      congr 1
      refine sum_congr rfl fun n hn => ?_
      have := mem_range.mp hn
      rw [ih (i - n) (by omega) fun m hm => h m (by omega), h n this]

variable {D} in
theorem invPart_congr {D' : ℕ → A} {i : ℕ} (h : ∀ n < i, D n = D' n) : invPart D i = invPart D' i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | i
    · rw [invPart_zero, invPart_zero]
    · rw [invPart_succ, invPart_succ]
      congr 2
      refine sum_congr rfl fun n hn => ?_
      have := mem_range.mp hn
      rw [ih (i - n) (by omega) fun m hm => h m (by omega), h n this]

/-- **The two series are inverse to each other**, in every degree. -/
theorem sum_propPart_mul_invPart (i : ℕ) :
    ∑ x ∈ antidiagonal i, propPart D x.1 * invPart D x.2 = if i = 0 then 1 else 0 := by
  rcases i with _ | i
  · simp
  rw [if_neg (Nat.succ_ne_zero i)]
  -- the coefficients of two products of three power series
  have h1 : ∑ x ∈ antidiagonal i, (∑ y ∈ antidiagonal x.1, propPart D y.1 * D y.2) * invPart D x.2 =
      ∑ x ∈ antidiagonal i, propPart D x.1 * ∑ y ∈ antidiagonal x.2, D y.1 * invPart D y.2 := by
    have := congrArg (PowerSeries.coeff i)
      (mul_assoc (PowerSeries.mk (propPart D)) (PowerSeries.mk D) (PowerSeries.mk (invPart D)))
    simpa only [PowerSeries.coeff_mul, PowerSeries.coeff_mk] using this
  have h2 : ((i + 1 : ℕ) : ℝ) • ∑ x ∈ antidiagonal (i + 1), propPart D x.1 * invPart D x.2 = 0 := by
    have h3 : ((i + 1 : ℕ) : ℝ) • ∑ x ∈ antidiagonal (i + 1), propPart D x.1 * invPart D x.2 =
        ∑ x ∈ antidiagonal (i + 1), ((x.1 : ℝ) • propPart D x.1) * invPart D x.2 +
          ∑ x ∈ antidiagonal (i + 1), propPart D x.1 * ((x.2 : ℝ) • invPart D x.2) := by
      rw [smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← add_smul, ← Nat.cast_add, mem_antidiagonal.mp hx]
    rw [h3, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, zero_smul, zero_mul, mul_zero, zero_add, smul_propPart_succ, smul_invPart_succ,
        mul_neg,
      sum_neg_distrib, h1, add_neg_cancel]
  have h4 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← one_smul ℝ (∑ x ∈ antidiagonal (i + 1), propPart D x.1 * invPart D x.2), ← inv_mul_cancel₀ h4,
    ← smul_smul, h2, smul_zero]

/-- Double sums, ordered by the sum of the indices. -/
theorem sum_range_sum_range {E : Type*} [AddCommMonoid E] (N M : ℕ) (F : ℕ → ℕ → E) :
    ∑ j ∈ range (N + 1), ∑ n ∈ range (M + 1), F j n =
      ∑ i ∈ range (N + M + 1), ∑ j ∈ range (N + 1), if j ≤ i ∧ i ≤ M + j then F j (i - j) else 0 := by
  rw [sum_comm (s := range (N + M + 1))]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  refine sum_of_injOn (fun n => j + n) (fun n _ n' _ h => Nat.add_left_cancel h) (fun n hn => ?_)
      (fun i _ hi => ?_)
    fun n hn => ?_
  · have := mem_range.mp hn
    exact mem_coe.mpr (mem_range.mpr (by dsimp only; omega))
  · refine if_neg fun h => hi ⟨i - j, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩
  · have := mem_range.mp hn
    dsimp only
    rw [if_pos (by omega), Nat.add_sub_cancel_left]

/-- **The defect of the truncated inverse**: `U(τ) Ũ(τ) = 1 - ∑ τ ^ i Q_i`. -/
theorem truncProp_mul_truncInv (N : ℕ) (τ : ℝ) :
    truncProp D N τ * truncInv D N τ = 1 - ∑ i ∈ range (2 * N + 1), τ ^ i • defectPart D N i := by
  rw [truncProp, truncInv, sum_mul]
  have h1 : ∑ j ∈ range (N + 1), τ ^ j • propPart D j * ∑ l ∈ range (N + 1), τ ^ l • invPart D l =
      ∑ j ∈ range (N + 1), ∑ l ∈ range (N + 1), τ ^ (j + l) • (propPart D j * invPart D l) := by
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [smul_mul_smul_comm, pow_add]
  rw [h1, sum_range_sum_range, eq_sub_iff_add_eq, two_mul, ← sum_add_distrib, sum_range_succ', sum_eq_zero,
      zero_add]
  · rw [defectPart, if_pos (Nat.zero_le N), smul_zero, add_zero, sum_range_succ', sum_eq_zero, zero_add]
    · simp
    · intro j _
      rw [if_neg (by omega)]
  · intro i hi
    have hi' := mem_range.mp hi
    rw [defectPart]
    by_cases hN : i + 1 ≤ N
    · rw [if_pos hN, smul_zero, add_zero]
      have h2 := sum_propPart_mul_invPart D (i + 1)
      rw [if_neg (Nat.succ_ne_zero i), Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => propPart D a * invPart D b)]
        at h2
      rw [← sum_subset (s₁ := range (i + 1 + 1)) (range_subset_range.mpr (by omega)) fun j _ hj => if_neg
          fun h => ?_]
      · rw [← smul_zero (τ ^ (i + 1)), ← h2, smul_sum]
        refine sum_congr rfl fun j hj => ?_
        have := mem_range.mp hj
        rw [if_pos (by omega), show j + (i + 1 - j) = i + 1 by omega]
      · exact hj (mem_range.mpr (by omega))
    · rw [if_neg hN, smul_neg, smul_sum, ← sub_eq_add_neg, sub_eq_zero]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      by_cases h3 : i + 1 ≤ N + j
      · rw [if_pos ⟨by omega, h3⟩, if_pos h3, show j + (i + 1 - j) = i + 1 by omega]
      · rw [if_neg fun h => h3 h.2, if_neg h3, smul_zero]

end Algebra

/-! ### The differential equation and the weights -/

section Analysis
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (D : ℕ → A)

/-- **The equation of the truncated propagator**: `U' = U D(τ) - ∑ τ ^ i R_i`, for a generator with the
degrees up to `M`. -/
theorem hasDerivAt_truncProp {M : ℕ} (hD : ∀ n, M < n → D n = 0) (N : ℕ) (τ : ℝ) :
    HasDerivAt (truncProp D N) (truncProp D N τ * ∑ n ∈ range (M + 1), τ ^ n • D n -
      ∑ i ∈ range (N + M + 1), τ ^ i • remPart D N i) τ := by
  have h1 : HasDerivAt (truncProp D N) (∑ i ∈ range (N + 1), ((i : ℝ) * τ ^ (i - 1)) • propPart D i) τ := by
    have := HasDerivAt.fun_sum (u := range (N + 1)) (A := fun i τ => τ ^ i • propPart D i)
      (A' := fun i => ((i : ℝ) * τ ^ (i - 1)) • propPart D i) (x := τ)
      fun i _ => (hasDerivAt_pow i τ).smul_const (propPart D i)
    exact this
  refine h1.congr_deriv ?_
  have h2 : truncProp D N τ * ∑ n ∈ range (M + 1), τ ^ n • D n =
      ∑ j ∈ range (N + 1), ∑ n ∈ range (M + 1), τ ^ (j + n) • (propPart D j * D n) := by
    rw [truncProp, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [smul_mul_smul_comm, pow_add]
  rw [h2, sum_range_sum_range, eq_sub_iff_add_eq, sum_range_succ', Nat.cast_zero, zero_mul, zero_smul,
      add_zero]
  have h3 : ∑ i ∈ range N, (((i + 1 : ℕ) : ℝ) * τ ^ (i + 1 - 1)) • propPart D (i + 1) =
      ∑ i ∈ range (N + M + 1), if i < N then τ ^ i • ∑ x ∈ antidiagonal i, propPart D x.1 * D x.2 else 0 := by
    rw [← sum_filter]
    have h4 : (range (N + M + 1)).filter (· < N) = range N := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [h4]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_cancel, mul_comm, ← smul_smul, smul_propPart_succ]
  rw [h3, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [remPart]
  have h5 (j : ℕ) (hj : j ≤ i) :
      (if j ≤ i ∧ i ≤ M + j then τ ^ (j + (i - j)) • (propPart D j * D (i - j)) else 0) =
      τ ^ i • (propPart D j * D (i - j)) := by
    rw [show j + (i - j) = i by omega]
    split_ifs with h6
    · rfl
    · rw [hD (i - j) (by omega), mul_zero, smul_zero]
  by_cases hi : i < N
  · rw [if_pos hi, if_pos hi, smul_zero, add_zero,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => propPart D a * D b), smul_sum]
    rw [← sum_subset (s₁ := range (i + 1)) (range_subset_range.mpr (by omega)) fun j _ hj => if_neg fun h =>
      hj (mem_range.mpr (by omega))]
    exact sum_congr rfl fun j hj => (h5 j (Nat.lt_succ_iff.mp (mem_range.mp hj))).symm
  · rw [if_neg hi, if_neg hi, zero_add, smul_sum]
    refine sum_congr rfl fun j hj => (h5 j ?_).symm
    have := mem_range.mp hj
    omega

variable {D} {α : ℕ → ℝ}

theorem propPart_nonneg (hα : ∀ n, 0 ≤ α n) (i : ℕ) : 0 ≤ propPart α i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | i
    · rw [propPart_zero]; exact zero_le_one
    · rw [propPart_succ, smul_eq_mul]
      exact mul_nonneg (by positivity) (sum_nonneg fun n _ => mul_nonneg (ih _ (by omega)) (hα n))

theorem norm_propPart_le (h1 : ‖(1 : A)‖ ≤ 1) (hα : ∀ n, ‖D n‖ ≤ α n) (i : ℕ) : ‖propPart D i‖ ≤ propPart α
    i := by
  have hα0 (n : ℕ) : 0 ≤ α n := (norm_nonneg _).trans (hα n)
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | i
    · rwa [propPart_zero, propPart_zero]
    · rw [propPart_succ, propPart_succ, norm_smul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)) (by positivity)
      exact (norm_mul_le _ _).trans
          (mul_le_mul (ih _ (by omega)) (hα n) (norm_nonneg _) (propPart_nonneg hα0 _))

theorem norm_invPart_le (h1 : ‖(1 : A)‖ ≤ 1) (hα : ∀ n, ‖D n‖ ≤ α n) (i : ℕ) : ‖invPart D i‖ ≤ propPart α i :=
    by
  have hα0 (n : ℕ) : 0 ≤ α n := (norm_nonneg _).trans (hα n)
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | i
    · rwa [invPart_zero, propPart_zero]
    · rw [invPart_succ, propPart_succ, norm_neg, norm_smul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)) (by positivity)
      rw [mul_comm (propPart α (i - n))]
      exact (norm_mul_le _ _).trans (mul_le_mul (hα n) (ih _ (by omega)) (norm_nonneg _) (hα0 n))

/-- **The weights of the coefficients.** The sum of the weights is bounded by the exponential of the integral
of the generator. -/
theorem truncProp_weight_le (hα : ∀ n, 0 ≤ α n) (N : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    truncProp α N ρ ≤ Real.exp (∑ n ∈ range (N + 1), α n * (ρ ^ (n + 1) / (n + 1))) := by
  -- the generator is cut at the degree `N`
  set β : ℕ → ℝ := fun n => if n ≤ N then α n else 0 with hβ
  have hβ0 (n : ℕ) : 0 ≤ β n := by
    simp only [hβ]
    split_ifs
    exacts [hα n, le_rfl]
  have h1 : truncProp α N = truncProp β N := by
    funext τ
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [propPart_congr fun n hn => (if_pos (by omega) : β n = α n).symm]
  have h2 (x : ℝ) : ∑ n ∈ range (N + 1), α n * (x ^ (n + 1) / (n + 1)) =
      ∑ n ∈ range (N + 1), β n * (x ^ (n + 1) / (n + 1)) := sum_congr rfl fun n hn => by
    simp only [hβ]
    rw [if_pos (Nat.lt_succ_iff.mp (mem_range.mp hn))]
  rw [h1, h2]
  set a : ℝ → ℝ := fun x => ∑ n ∈ range (N + 1), β n * (x ^ (n + 1) / (n + 1)) with ha
  have h3 (x : ℝ) : HasDerivAt a (∑ n ∈ range (N + 1), x ^ n • β n) x := by
    have := HasDerivAt.fun_sum (u := range (N + 1)) (A := fun n x => β n * (x ^ (n + 1) / (n + 1)))
      (A' := fun n => x ^ n • β n) (x := x) fun n _ => by
        refine (((hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)).const_mul (β n)).congr_deriv ?_
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        dsimp only
        rw [Nat.add_sub_cancel, smul_eq_mul]
        push_cast
        field_simp
    exact this
  have h4 (x : ℝ) := hasDerivAt_truncProp β (M := N) (fun n hn => if_neg (by omega)) N x
  -- the quotient decreases
  have h5 (x : ℝ) : HasDerivAt (fun x => truncProp β N x * Real.exp (-a x))
      (-(∑ i ∈ range (N + N + 1), x ^ i • remPart β N i) * Real.exp (-a x)) x := by
    refine ((h4 x).mul (h3 x).neg.exp).congr_deriv ?_
    rw [Pi.neg_apply]
    ring
  have h6 : AntitoneOn (fun x => truncProp β N x * Real.exp (-a x)) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun x _ => (h5 x).continuousAt.continuousWithinAt)
      (fun x _ => (h5 x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(h5 x).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sum_nonneg fun i _ => ?_)) (Real.exp_pos _).le
    refine mul_nonneg (pow_nonneg (le_of_lt hx) i) ?_
    rw [remPart]
    split_ifs
    · exact le_rfl
    · exact sum_nonneg fun j _ => mul_nonneg (propPart_nonneg hβ0 _) (hβ0 _)
  have h7 := h6 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hρ) hρ
  have h8 : truncProp β N 0 = 1 := by
    rw [truncProp, sum_range_succ', sum_eq_zero fun i _ => by rw [zero_pow (Nat.succ_ne_zero i), zero_smul],
        zero_add,
      pow_zero, one_smul, propPart_zero]
  have h9 : a 0 = 0 := sum_eq_zero fun n _ => by rw [zero_pow (Nat.succ_ne_zero n), zero_div, mul_zero]
  simp only [h8, h9, neg_zero, Real.exp_zero, mul_one] at h7
  rwa [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul] at h7

theorem propPart_weight_le (hα : ∀ n, 0 ≤ α n) (i : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ ^ i * propPart α i ≤ Real.exp (∑ n ∈ range (i + 1), α n * (ρ ^ (n + 1) / (n + 1))) := by
  refine le_trans ?_ (truncProp_weight_le hα i hρ)
  exact single_le_sum (f := fun j => ρ ^ j • propPart α j)
    (fun j _ => mul_nonneg (pow_nonneg hρ j) (propPart_nonneg hα j)) (mem_range.mpr (Nat.lt_succ_self i))

/-- The weights of the defect. -/
def defectWeight (α : ℕ → ℝ) (N i : ℕ) : ℝ :=
  if i ≤ N then 0 else ∑ j ∈ range (N + 1), if i ≤ N + j then propPart α j * propPart α (i - j) else 0

/-- The integral of a geometric generator. -/
theorem sum_geometric_le {W η τ : ℝ} (hW : 0 ≤ W) (hη : 0 < η) (hα : ∀ n, α n ≤ W * η⁻¹ ^ n) (hτ : 0 ≤ τ)
    (h : τ ≤ η / 2) (N : ℕ) : ∑ n ∈ range (N + 1), α n * (τ ^ (n + 1) / (n + 1)) ≤ 2 * W * τ := by
  have h1 (n : ℕ) : α n * (τ ^ (n + 1) / (n + 1)) ≤ W * τ * (1 / 2 : ℝ) ^ n := by
    have h2 : τ ^ (n + 1) / (n + 1) ≤ τ ^ (n + 1) := div_le_self (by positivity)
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h3 : η⁻¹ * τ ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ hη]
      linarith
    calc α n * (τ ^ (n + 1) / (n + 1)) ≤ W * η⁻¹ ^ n * τ ^ (n + 1) :=
          mul_le_mul (hα n) h2 (by positivity) (by positivity)
      _ = W * τ * (η⁻¹ * τ) ^ n := by rw [mul_pow, pow_succ]; ring
      _ ≤ W * τ * (1 / 2) ^ n := by gcongr
  refine (sum_le_sum fun n _ => h1 n).trans ?_
  rw [← mul_sum]
  have h4 : ∑ n ∈ range (N + 1), (1 / 2 : ℝ) ^ n ≤ 2 := by
    have := hasSum_geometric_two
    exact (sum_le_hasSum _ (fun n _ => by positivity) this)
  calc W * τ * ∑ n ∈ range (N + 1), (1 / 2 : ℝ) ^ n ≤ W * τ * 2 := mul_le_mul_of_nonneg_left h4
         (by positivity)
    _ = _ := by ring

/-- **The weights for a geometric generator.** If the coefficients of the generator have the weights
`α n ≤ W η ^ (-n)`, then the coefficient of order `i` has the weight at most `(2 / η) ^ i exp (W η)`, and the
truncated propagator at a time `τ ≤ η / 2` has the weight at most `exp (2 W τ)`. -/
theorem geometric_weights (hα0 : ∀ n, 0 ≤ α n) {W η : ℝ} (hW : 0 ≤ W) (hη : 0 < η)
    (hα : ∀ n, α n ≤ W * η⁻¹ ^ n) :
    (∀ i, propPart α i ≤ (2 / η) ^ i * Real.exp (W * η)) ∧
    (∀ N τ, 0 ≤ τ → τ ≤ η / 2 → truncProp α N τ ≤ Real.exp (2 * W * τ)) ∧
    (∀ N i, remPart α N i ≤ (2 / η) ^ i * (W * Real.exp (W * η))) ∧
    ∀ N i, defectWeight α N i ≤ (2 / η) ^ i * Real.exp (2 * (W * η)) := by
  have hρ : 0 < η / 2 := by positivity
  have hinv (i : ℕ) : (2 / η) ^ i * (η / 2) ^ i = 1 := by
    rw [← mul_pow, div_mul_div_comm, mul_comm η 2, div_self (by positivity), one_pow]
  have h2W : 2 * W * (η / 2) = W * η := by ring
  have hS (N : ℕ) : truncProp α N (η / 2) ≤ Real.exp (W * η) := by
    refine (truncProp_weight_le hα0 N hρ.le).trans (Real.exp_le_exp.mpr ?_)
    rw [← h2W]
    exact sum_geometric_le hW hη hα hρ.le le_rfl N
  have hu (i : ℕ) : (η / 2) ^ i * propPart α i ≤ Real.exp (W * η) := by
    refine (propPart_weight_le hα0 i hρ.le).trans (Real.exp_le_exp.mpr ?_)
    rw [← h2W]
    exact sum_geometric_le hW hη hα hρ.le le_rfl i
  -- it is enough to bound the product with a power of `η / 2`
  have hfin {i : ℕ} {x y : ℝ} (h : (η / 2) ^ i * x ≤ y) : x ≤ (2 / η) ^ i * y := by
    calc x = (2 / η) ^ i * ((η / 2) ^ i * x) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  refine ⟨fun i => hfin (hu i), fun N τ hτ h => ?_, fun N i => hfin ?_, fun N i => hfin ?_⟩
  · exact (truncProp_weight_le hα0 N hτ).trans (Real.exp_le_exp.mpr (sum_geometric_le hW hη hα hτ h N))
  · rw [remPart]
    split_ifs with hi
    · rw [mul_zero]; positivity
    calc (η / 2) ^ i * ∑ j ∈ range (N + 1), propPart α j * α (i - j)
        ≤ ∑ j ∈ range (N + 1), (η / 2) ^ j * propPart α j * W := by
          rw [mul_sum]
          refine sum_le_sum fun j hj => ?_
          have hj' := mem_range.mp hj
          have h1 : (η / 2) ^ (i - j) * α (i - j) ≤ W := by
            calc (η / 2) ^ (i - j) * α (i - j) ≤ (η / 2) ^ (i - j) * (W * η⁻¹ ^ (i - j)) :=
                  mul_le_mul_of_nonneg_left (hα _) (by positivity)
              _ = W * (1 / 2) ^ (i - j) := by
                  rw [mul_left_comm, ← mul_pow]
                  congr 2
                  field_simp
              _ ≤ W * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) hW
              _ = W := mul_one W
          calc (η / 2) ^ i * (propPart α j * α (i - j))
              = (η / 2) ^ j * propPart α j * ((η / 2) ^ (i - j) * α (i - j)) := by
                rw [show i = j + (i - j) by omega, pow_add, Nat.add_sub_cancel_left]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) (propPart_nonneg hα0 j))
      _ = truncProp α N (η / 2) * W := by rw [truncProp, sum_mul]; rfl
      _ ≤ Real.exp (W * η) * W := mul_le_mul_of_nonneg_right (hS N) hW
      _ = _ := mul_comm _ _
  · rw [defectWeight]
    split_ifs with hi
    · rw [mul_zero]; positivity
    calc (η / 2) ^ i * ∑ j ∈ range (N + 1), (if i ≤ N + j then propPart α j * propPart α (i - j) else 0)
        ≤ ∑ j ∈ range (N + 1), (η / 2) ^ j * propPart α j * Real.exp (W * η) := by
          rw [mul_sum]
          refine sum_le_sum fun j hj => ?_
          have hj' := mem_range.mp hj
          have h0 : 0 ≤ (η / 2) ^ j * propPart α j := mul_nonneg (by positivity) (propPart_nonneg hα0 j)
          split_ifs
          · calc (η / 2) ^ i * (propPart α j * propPart α (i - j))
                = (η / 2) ^ j * propPart α j * ((η / 2) ^ (i - j) * propPart α (i - j)) := by
                  rw [show i = j + (i - j) by omega, pow_add, Nat.add_sub_cancel_left]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (hu _) h0
          · rw [mul_zero]
            exact mul_nonneg h0 (Real.exp_pos _).le
      _ = truncProp α N (η / 2) * Real.exp (W * η) := by rw [truncProp, sum_mul]; rfl
      _ ≤ Real.exp (W * η) * Real.exp (W * η) := mul_le_mul_of_nonneg_right (hS N) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Analysis

/-! ### Blocks -/

section TwoSided
variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- The common form of both recursions, with letters on both sides of a middle operator. -/
def twoPart (𝕜 : Type*) {A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] (L R : ℕ → A) : ℕ → A → A
  | 0, M => M
  | s + 1, M => ((s + 1 : ℕ) : 𝕜)⁻¹ • ∑ n : Fin (s + 1), twoPart 𝕜 L R (s - n) (L n * M * R n)

theorem twoPart_zero (L R : ℕ → A) (M : A) : twoPart 𝕜 L R 0 M = M := by rw [twoPart]

theorem twoPart_succ (L R : ℕ → A) (s : ℕ) (M : A) : twoPart 𝕜 L R (s + 1) M =
    ((s + 1 : ℕ) : 𝕜)⁻¹ • ∑ n ∈ range (s + 1), twoPart 𝕜 L R (s - n) (L n * M * R n) := by
  rw [twoPart, ← Fin.sum_univ_eq_sum_range (fun n => twoPart 𝕜 L R (s - n) (L n * M * R n))]

/-- The transitions: the state is the remaining degree, with the last letter. -/
def partStep (𝕜 : Type*) [Field 𝕜] {i : ℕ} : Fin (i + 1) × Option (Fin (i + 1)) → Fin (i + 1) × Option
    (Fin (i + 1)) → 𝕜
  | (s, _), (s', none) => if (s : ℕ) = 0 ∧ (s' : ℕ) = 0 then 1 else 0
  | (s, _), (s', some n) => if (s : ℕ) = s' + n + 1 then ((s : ℕ) : 𝕜)⁻¹ else 0

/-- The letters of the chain. -/
def partLetter {i : ℕ} (L : ℕ → A) : Fin (i + 1) × Option (Fin (i + 1)) → A
  | (_, none) => 1
  | (_, some n) => L n

theorem chainSum_part {i : ℕ} (L R : ℕ → A) (T : ℕ) (s : Fin (i + 1)) (o : Option (Fin (i + 1)))
    (hs : (s : ℕ) ≤ T)
    (M : A) : chainSum (T := T) (fun _ => partLetter (i := i) L) (fun _ => partLetter (i := i) R) M
      (fun _ => partStep 𝕜 (i := i)) (s, o) = twoPart 𝕜 L R s M := by
  induction T generalizing s o M with
  | zero =>
    rw [chainSum_zero, show (s : ℕ) = 0 by omega, twoPart_zero]
  | succ T ih =>
    rw [chainSum_succ, Fintype.sum_prod_type_right, Fintype.sum_option]
    obtain ⟨s, hs'⟩ := s
    rcases s with _ | s
    · -- nothing remains
      have h0 : ∑ n : Fin (i + 1), ∑ s' : Fin (i + 1), partStep 𝕜 (⟨0, hs'⟩, o) (s', some n) •
          chainSum (T := T) (fun _ => partLetter (i := i) L) (fun _ => partLetter (i := i) R)
            (partLetter L (s', some n) * M * partLetter R (s', some n)) (fun _ => partStep 𝕜 (i := i))
                (s', some n) = 0 :=
        sum_eq_zero fun n _ => sum_eq_zero fun s' _ => by
          simp only [partStep]
          rw [if_neg (by omega), zero_smul]
      rw [h0, add_zero, sum_eq_single (⟨0, hs'⟩ : Fin (i + 1))]
      · rw [ih _ _ (Nat.zero_le _)]
        simp [partStep, partLetter, twoPart_zero]
      · intro s' _ hs''
        simp only [partStep]
        rw [if_neg fun h => hs'' (Fin.ext h.2), zero_smul]
      · exact fun h => absurd (mem_univ _) h
    · have h0 : ∑ s' : Fin (i + 1), partStep 𝕜 (⟨s + 1, hs'⟩, o) (s', none) •
          chainSum (T := T) (fun _ => partLetter (i := i) L) (fun _ => partLetter (i := i) R)
            (partLetter L (s', none) * M * partLetter R (s', none)) (fun _ => partStep 𝕜 (i := i))
                (s', none) = 0 :=
        sum_eq_zero fun s' _ => by
          simp only [partStep]
          rw [if_neg (by omega), zero_smul]
      have h1 (n : Fin (i + 1)) : ∑ s' : Fin (i + 1), partStep 𝕜 (⟨s + 1, hs'⟩, o) (s', some n) •
          chainSum (T := T) (fun _ => partLetter (i := i) L) (fun _ => partLetter (i := i) R)
            (partLetter L (s', some n) * M * partLetter R (s', some n)) (fun _ => partStep 𝕜 (i := i))
                (s', some n) =
          if (n : ℕ) < s + 1 then ((s + 1 : ℕ) : 𝕜)⁻¹ • twoPart 𝕜 L R (s - n) (L n * M * R n) else 0 := by
        split_ifs with hn
        · rw [sum_eq_single (⟨s - n, by omega⟩ : Fin (i + 1))]
          · rw [ih _ _ (by dsimp only at hs ⊢; omega)]
            simp only [partStep, partLetter]
            rw [if_pos (by omega)]
          · intro s' _ hs''
            simp only [partStep]
            rw [if_neg fun h => hs'' (Fin.ext (by dsimp only at h ⊢; omega)), zero_smul]
          · exact fun h => absurd (mem_univ _) h
        · refine sum_eq_zero fun s' _ => ?_
          simp only [partStep]
          rw [if_neg (by omega), zero_smul]
      rw [h0, zero_add, sum_congr rfl fun n _ => h1 n, twoPart_succ, smul_sum,
        Fin.sum_univ_eq_sum_range (fun n => if n < s + 1 then
          ((s + 1 : ℕ) : 𝕜)⁻¹ • twoPart 𝕜 L R (s - n) (L n * M * R n) else 0), ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext n
      simp only [mem_filter, mem_range]
      omega

/-- The weights: real numbers commute. -/
theorem twoPart_real (α β : ℕ → ℝ) (s : ℕ) (M : ℝ) :
    twoPart ℝ α β s M = propPart (fun n => α n * β n) s * M := by
  induction s using Nat.strong_induction_on generalizing M with
  | _ s ih =>
    rcases s with _ | s
    · rw [twoPart_zero, propPart_zero, one_mul]
    · rw [twoPart_succ, propPart_succ, smul_eq_mul, smul_eq_mul, mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun n _ => ?_
      rw [ih _ (by omega)]
      ring

variable [Algebra ℝ A] [Algebra ℂ A] [IsScalarTower ℝ ℂ A]

theorem inv_natCast_smul (s : ℕ) (X : A) : ((s : ℕ) : ℂ)⁻¹ • X = ((s : ℕ) : ℝ)⁻¹ • X := by
  have h := smul_assoc ((s : ℝ)⁻¹) (1 : ℂ) X
  rw [one_smul, Complex.real_smul, mul_one] at h
  rw [← h]
  congr 1
  push_cast
  rfl

theorem twoPart_left (D : ℕ → A) (s : ℕ) (M : A) : twoPart ℂ D (fun _ => 1) s M = propPart D s * M := by
  induction s using Nat.strong_induction_on generalizing M with
  | _ s ih =>
    rcases s with _ | s
    · rw [twoPart_zero, propPart_zero, one_mul]
    · rw [twoPart_succ, propPart_succ, inv_natCast_smul, smul_mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun n _ => ?_
      rw [ih _ (by omega), mul_one, mul_assoc]

theorem twoPart_right (D : ℕ → A) (s : ℕ) (M : A) :
    twoPart ℂ (fun _ => 1) (fun n => -D n) s M = M * invPart D s := by
  induction s using Nat.strong_induction_on generalizing M with
  | _ s ih =>
    rcases s with _ | s
    · rw [twoPart_zero, invPart_zero, mul_one]
    · rw [twoPart_succ, invPart_succ', inv_natCast_smul, mul_smul_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun n _ => ?_
      rw [ih _ (by omega), one_mul, mul_assoc]

end TwoSided

section PartBlocks

theorem card_partState_le {i x : ℕ} (hx : i + 1 ≤ x) : (i + 1) * (i + 1 + 1) ≤ 2 * x ^ 2 := by nlinarith

theorem indexSize_partState_le (i : ℕ) : indexSize ((i + 1) * (i + 1 + 1)) ≤ 3 * indexSize i := by
  refine Nat.clog_le_of_le_pow ?_
  have h1 := indexSize_spec i
  rw [pow_mul' 2 3]
  refine le_trans ?_ (Nat.pow_le_pow_left h1 3)
  nlinarith [sq_nonneg i]

/-- **Blocks of the degree parts**, for letters on both sides. The scale is any number that bounds the
weight. -/
theorem hasBlock_twoPart (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V : Type u} [Fintype V]
    [DecidableEq V]
    {d w : ℕ} {L R : ℕ → Op V q} {M : Op V q} {βL βR : ℕ → ℝ} {βM : ℝ}, (∀ n, HasBlock d w (βL n) (L n)) →
    (∀ n, HasBlock d w (βR n) (R n)) → HasBlock d w βM M → ∀ (i : ℕ) (α : ℝ), 0 < α →
    propPart (fun n => βL n * βR n) i * βM ≤ α →
    HasBlock (C * (Fintype.card V + i + d + w + 1) ^ K) (w + C * (i + 1) * indexSize i) α
        (twoPart ℂ L R i M) := by
  obtain ⟨C, K, key⟩ := hasBlock_chainSum.{u, 0} q hq
  refine ⟨C * (3 ^ K + 3), 2 * K, fun {V} _ _ {d w} L R M βL βR βM hL hR hM i α hα h => ?_⟩
  have hletter {U : ℕ → Op V q} {β : ℕ → ℝ} (hU : ∀ n, HasBlock d w (β n) (U n))
      (x : Fin (i + 1) × Option (Fin (i + 1))) : HasBlock d w (partLetter β x) (partLetter U x) := by
    obtain ⟨s, _ | n⟩ := x
    · exact HasBlock.one.mono (Nat.zero_le _) (Nat.zero_le _)
    · exact hU n
  have hnorm (y x : Fin (i + 1) × Option (Fin (i + 1))) : ‖partStep ℂ y x‖ = partStep ℝ y x := by
    obtain ⟨s, o⟩ := y
    obtain ⟨s', _ | n⟩ := x
    · simp only [partStep]
      split_ifs
      · exact norm_one
      · exact norm_zero
    · simp only [partStep]
      split_ifs
      · rw [norm_inv, Complex.norm_natCast]
      · exact norm_zero
  have h1 := chainSum_part (𝕜 := ℂ) L R i (Fin.last i) none le_rfl M
  have h2 := chainSum_part (𝕜 := ℝ) βL βR i (Fin.last i) none le_rfl βM
  have h3 := key (T := i) (fun _ => hletter hL) (fun _ => hletter hR) hM (fun _ => partStep ℂ)
      (Fin.last i, none) α hα (by
    simp only [hnorm]
    rw [h2, twoPart_real]
    exact h)
  rw [h1] at h3
  have hcard : Fintype.card (Fin (i + 1) × Option (Fin (i + 1))) = (i + 1) * (i + 1 + 1) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  rw [hcard] at h3
  set x := Fintype.card V + i + d + w + 1 with hx
  refine h3.mono ?_ ?_
  · have h4 := card_partState_le (i := i) (x := x) (by omega)
    have h5 : x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) x
    calc C * (Fintype.card V + (i + 1) * (i + 1 + 1) + i + d + w + 1) ^ K
        ≤ C * (3 * x ^ 2) ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = C * 3 ^ K * x ^ (2 * K) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · have h4 := indexSize_partState_le i
    calc w + C * (i + 1) * indexSize ((i + 1) * (i + 1 + 1)) ≤ w + C * (i + 1) * (3 * indexSize i) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ h4) _
      _ = w + C * 3 * (i + 1) * indexSize i := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.le_add_left _ _)))) _

theorem propPart_pos {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) (i : ℕ) : 0 < propPart α i := by
  induction i with
  | zero => rw [propPart_zero]; exact zero_lt_one
  | succ i ih =>
    rw [propPart_succ, smul_eq_mul]
    refine mul_pos (by positivity) (lt_of_lt_of_le (mul_pos ih (hα 0)) ?_)
    exact single_le_sum (f := fun n => propPart α (i - n) * α n)
      (fun n _ => mul_nonneg (propPart_nonneg (fun n => (hα n).le) _) (hα n).le)
          (mem_range.mpr (Nat.succ_pos i))

/-- **Blocks of the coefficients of the propagator and of its inverse.** The scale is any number that bounds
the weight `propPart α i`, where `α n` is the scale of the coefficient `D n` of the generator. -/
theorem hasBlock_propPart (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V : Type u} [Fintype V]
    [DecidableEq V]
    {D : ℕ → Op V q} {α : ℕ → ℝ} {T : ℕ}, (∀ n, HasBlock T T (α n) (D n)) → ∀ (i : ℕ) (β : ℝ), propPart α i ≤
        β →
    HasBlock (C * (Fintype.card V + i + T + 1) ^ K) (C * (Fintype.card V + i + T + 1) ^ K) β (propPart D i) ∧
    HasBlock (C * (Fintype.card V + i + T + 1) ^ K) (C * (Fintype.card V + i + T + 1) ^ K) β (invPart D i) :=
        by
  obtain ⟨C, K, key⟩ := hasBlock_twoPart.{u} q hq
  refine ⟨(C + 1) * 2 ^ (K + 2), K + 2, fun {V} _ _ {D α T} hD i β hβ => ?_⟩
  have hβ0 : 0 < β := (propPart_pos (fun n => (hD n).pos) i).trans_le hβ
  have h1 (n : ℕ) : HasBlock (T + 1) T 1 (1 : Op V q) := HasBlock.one.mono (Nat.zero_le _) (Nat.zero_le _)
  have h2 (n : ℕ) : HasBlock (T + 1) T (α n) (D n) := (hD n).mono (Nat.le_succ _) le_rfl
  have h3 (n : ℕ) : HasBlock (T + 1) T (α n) (-D n) := by
    have := (hD n).smul (c := -1) (by norm_num)
    rwa [norm_neg, norm_one, one_mul, neg_one_smul] at this
  have h4 := key h2 h1 (h1 0) i β hβ0 (by simpa using hβ)
  have h5 := key h1 h3 (h1 0) i β hβ0 (by simpa using hβ)
  rw [twoPart_left, mul_one] at h4
  rw [twoPart_right, one_mul] at h5
  set x := Fintype.card V + i + T + 1 with hx
  have hx1 : 1 ≤ x := by omega
  have h6 : C * (Fintype.card V + i + (T + 1) + T + 1) ^ K ≤ (C + 1) * 2 ^ (K + 2) * x ^ (K + 2) := by
    calc C * (Fintype.card V + i + (T + 1) + T + 1) ^ K ≤ C * (2 * x) ^ K :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ (C + 1) * (2 * x) ^ (K + 2) :=
          Nat.mul_le_mul (Nat.le_succ C) (Nat.pow_le_pow_right (by omega) (by omega))
      _ = _ := by rw [mul_pow, mul_assoc]
  have h7 : T + C * (i + 1) * indexSize i ≤ (C + 1) * 2 ^ (K + 2) * x ^ (K + 2) := by
    have h8 : indexSize i ≤ x := (indexSize_le i).trans (by omega)
    have h9 : x ^ 2 ≤ x ^ (K + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h10 : 1 ≤ 2 ^ (K + 2) := Nat.one_le_two_pow
    calc T + C * (i + 1) * indexSize i ≤ x ^ 2 + C * x * x := by
          refine Nat.add_le_add ?_ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) h8)
          nlinarith
      _ = (C + 1) * 1 * x ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h10) h9
  exact ⟨h4.mono h6 h7, h5.mono h6 h7⟩

/-- Sums of a few blocks with polynomial cost, where all costs are measured by one number `x`. -/
theorem HasBlock.sum_fin_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) (C₁ K₁ : ℕ) : ∃ C K : ℕ, ∀ {V : Type u}
    [Fintype V]
    [DecidableEq V] {n x : ℕ} {β : Fin n → ℝ} {B : Fin n → Op V q} {c : Fin n → ℂ} {α : ℝ}, Fintype.card V +
        n + 1 ≤ x →
    (∀ i, HasBlock (C₁ * x ^ K₁) (C₁ * x ^ K₁) (β i) (B i)) → 0 < α → ∑ i, ‖c i‖ * β i ≤ α →
    HasBlock (C * x ^ K) (C * x ^ K) α (∑ i, c i • B i) := by
  obtain ⟨C, K, key⟩ := HasBlock.sum_poly.{u, 0} q hq
  refine ⟨C * (C₁ + 1) ^ K, (K₁ + 1) * K, fun {V} _ _ {n x β B c α} hx h hα hc => ?_⟩
  have h1 := key V (Fin n) (fun _ => C₁ * x ^ K₁) β B c α h hα hc
  have h2 : C * (Fintype.card V + Fintype.card (Fin n) + ∑ _i : Fin n, C₁ * x ^ K₁ + 1) ^ K ≤
      C * (C₁ + 1) ^ K * x ^ ((K₁ + 1) * K) := by
    rw [mul_assoc, pow_mul, ← mul_pow]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h3 : 1 ≤ x ^ K₁ := Nat.one_le_pow _ _ (by omega)
    have h4 : n * (C₁ * x ^ K₁) ≤ C₁ * x ^ (K₁ + 1) := by
      rw [pow_succ]
      calc n * (C₁ * x ^ K₁) ≤ x * (C₁ * x ^ K₁) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have h5 : Fintype.card V + n + 1 ≤ x ^ (K₁ + 1) := hx.trans (Nat.le_self_pow (Nat.succ_ne_zero _) x)
    rw [add_mul, one_mul]
    omega
  exact h1.mono h2 h2

/-- **Blocks of the truncated propagators** `U(τ)` and `Ũ(τ)`. -/
theorem hasBlock_truncProp (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V : Type u} [Fintype V]
    [DecidableEq V]
    {D : ℕ → Op V q} {α : ℕ → ℝ} {T : ℕ}, (∀ n, HasBlock T T (α n) (D n)) → ∀ (N : ℕ) (τ β : ℝ),
    truncProp α N |τ| ≤ β →
    HasBlock (C * (Fintype.card V + N + T + 2) ^ K) (C * (Fintype.card V + N + T + 2) ^ K) β
        (truncProp D N τ) ∧
    HasBlock (C * (Fintype.card V + N + T + 2) ^ K) (C * (Fintype.card V + N + T + 2) ^ K) β
        (truncInv D N τ) := by
  obtain ⟨C₁, K₁, h1⟩ := hasBlock_propPart.{u} q hq
  obtain ⟨C, K, h2⟩ := HasBlock.sum_fin_poly.{u} q hq C₁ K₁
  refine ⟨C, K, fun {V} _ _ {D α T} hD N τ β hβ => ?_⟩
  set x := Fintype.card V + N + T + 2 with hx
  have h3 (i : Fin (N + 1)) := h1 hD i (propPart α i) le_rfl
  have hle (i : Fin (N + 1)) : C₁ * (Fintype.card V + (i : ℕ) + T + 1) ^ K₁ ≤ C₁ * x ^ K₁ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have h4 : ∑ i : Fin (N + 1), ‖((τ : ℂ) ^ (i : ℕ))‖ * propPart α i ≤ β := by
    refine le_trans (le_of_eq ?_) hβ
    rw [truncProp, ← Fin.sum_univ_eq_sum_range (fun i => |τ| ^ i • propPart α i)]
    refine sum_congr rfl fun i _ => ?_
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, smul_eq_mul]
  have hβ0 : 0 < β := by
    refine lt_of_lt_of_le ?_ hβ
    rw [truncProp, sum_range_succ']
    refine add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => mul_nonneg (by positivity)
      (propPart_nonneg (fun n => (hD n).pos.le) _)) ?_
    rw [pow_zero, one_smul, propPart_zero]
    exact zero_lt_one
  have h5 (F : ℕ → Op V q) : ∑ i : Fin (N + 1), ((τ : ℂ) ^ (i : ℕ)) • F i = ∑ i ∈ range (N + 1), τ ^ i • F
      i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => τ ^ i • F i)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_pow]
    exact Complex.coe_smul _ _
  have h6 := h2 (x := x) (c := fun i : Fin (N + 1) => (τ : ℂ) ^ (i : ℕ)) (by omega)
    (fun i => ((h3 i).1.mono (hle i) (hle i))) hβ0 h4
  have h7 := h2 (x := x) (c := fun i : Fin (N + 1) => (τ : ℂ) ^ (i : ℕ)) (by omega)
    (fun i => ((h3 i).2.mono (hle i) (hle i))) hβ0 h4
  rw [h5] at h6 h7
  exact ⟨h6, h7⟩

/-- **Blocks of the remainder and of the defect** in single degrees. -/
theorem hasBlock_remPart (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V : Type u} [Fintype V]
    [DecidableEq V]
    {D : ℕ → Op V q} {α : ℕ → ℝ} {T : ℕ}, (∀ n, HasBlock T T (α n) (D n)) → ∀ (N i : ℕ) (β : ℝ), 0 < β →
    (remPart α N i ≤ β →
      HasBlock (C * (Fintype.card V + N + T + 2) ^ K) (C * (Fintype.card V + N + T + 2) ^ K) β
          (remPart D N i)) ∧
    (defectWeight α N i ≤ β →
      HasBlock (C * (Fintype.card V + N + T + 2) ^ K) (C * (Fintype.card V + N + T + 2) ^ K) β
          (defectPart D N i)) := by
  obtain ⟨C₁, K₁, h1⟩ := hasBlock_propPart.{u} q hq
  obtain ⟨C, K, h2⟩ := HasBlock.sum_fin_poly.{u} q hq (2 * C₁ + 1) (K₁ + 1)
  refine ⟨C + synthDepth q 1 + 1, K, fun {V} _ _ {D α T} hD N i β hβ => ?_⟩
  set x := Fintype.card V + N + T + 2 with hx
  have hx1 : 1 ≤ x ^ K := Nat.one_le_pow _ _ (by omega)
  have hxK : x ^ K₁ ≤ x ^ (K₁ + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  have hxT : T ≤ x ^ (K₁ + 1) := (show T ≤ x by omega).trans (Nat.le_self_pow (Nat.succ_ne_zero _) x)
  have hxC : C₁ * x ^ K₁ ≤ C₁ * x ^ (K₁ + 1) := Nat.mul_le_mul_left _ hxK
  have hle (j : ℕ) (hj : j ≤ N) : C₁ * (Fintype.card V + j + T + 1) ^ K₁ ≤ C₁ * x ^ K₁ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hC : C * x ^ K ≤ (C + synthDepth q 1 + 1) * x ^ K := Nat.mul_le_mul_right _ (by omega)
  have hz : HasBlock ((C + synthDepth q 1 + 1) * x ^ K) ((C + synthDepth q 1 + 1) * x ^ K) β (0 : Op V q) :=
      by
    refine (HasBlock.zero hq hβ).mono ?_ ?_
    · calc synthDepth q 1 ≤ (C + synthDepth q 1 + 1) * 1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ hx1
    · calc 1 ≤ (C + synthDepth q 1 + 1) * 1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ hx1
  constructor
  · intro hw
    by_cases hi : i < N
    · rw [remPart, if_pos hi]
      exact hz
    rw [remPart, if_neg hi] at hw ⊢
    have h3 (j : Fin (N + 1)) : HasBlock ((2 * C₁ + 1) * x ^ (K₁ + 1)) ((2 * C₁ + 1) * x ^ (K₁ + 1))
        (propPart α j * α (i - j)) (propPart D j * D (i - j)) := by
      have h4 := (h1 hD j (propPart α j) le_rfl).1.mul (hD (i - j))
      have h5 := hle j (Nat.lt_succ_iff.mp j.2)
      exact h4.mono (by rw [add_mul, one_mul, mul_assoc]; omega) (by rw [add_mul, one_mul, mul_assoc]; omega)
    have h6 := h2 (x := x) (c := fun _ : Fin (N + 1) => 1) (by omega) h3 hβ (by
      simp only [norm_one, one_mul]
      rwa [Fin.sum_univ_eq_sum_range (fun j => propPart α j * α (i - j))])
    simp only [one_smul] at h6
    rw [Fin.sum_univ_eq_sum_range (fun j => propPart D j * D (i - j))] at h6
    exact h6.mono hC hC
  · intro hw
    by_cases hi : i ≤ N
    · rw [defectPart, if_pos hi]
      exact hz
    rw [defectPart, if_neg hi]
    have h3 (j : Fin (N + 1)) : HasBlock ((2 * C₁ + 1) * x ^ (K₁ + 1)) ((2 * C₁ + 1) * x ^ (K₁ + 1))
        (if i ≤ N + j then propPart α j * propPart α (i - j) else 1)
        (if i ≤ N + j then propPart D j * invPart D (i - j) else 1) := by
      split_ifs with h
      · have h4 := (h1 hD j (propPart α j) le_rfl).1.mul (h1 hD (i - j) (propPart α (i - j)) le_rfl).2
        have h5 := hle j (Nat.lt_succ_iff.mp j.2)
        have h6 := hle (i - j) (by omega)
        exact h4.mono (by rw [add_mul, one_mul, mul_assoc]; omega)
            (by rw [add_mul, one_mul, mul_assoc]; omega)
      · exact HasBlock.one.mono (Nat.zero_le _) (Nat.zero_le _)
    have h6 := h2 (x := x) (c := fun j : Fin (N + 1) => if i ≤ N + j then -1 else 0) (by omega) h3 hβ (by
      refine le_trans (le_of_eq ?_) hw
      rw [defectWeight, if_neg hi, ← Fin.sum_univ_eq_sum_range (fun j => if i ≤ N + j then
        propPart α j * propPart α (i - j) else 0)]
      refine sum_congr rfl fun j _ => ?_
      dsimp only
      split_ifs
      · rw [norm_neg, norm_one, one_mul]
      · rw [norm_zero, zero_mul])
    have h7 : ∑ j : Fin (N + 1), (if i ≤ N + j then (-1 : ℂ) else 0) •
        (if i ≤ N + j then propPart D j * invPart D (i - j) else (1 : Op V q)) =
        -∑ j ∈ range (N + 1), if i ≤ N + j then propPart D j * invPart D (i - j) else 0 := by
      rw [← sum_neg_distrib, ← Fin.sum_univ_eq_sum_range (fun j => -(if i ≤ N + j then
        propPart D j * invPart D (i - j) else 0))]
      refine sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [neg_one_smul]
      · rw [zero_smul, neg_zero]
    rw [h7] at h6
    exact h6.mono hC hC

end PartBlocks

/-! ### Skew-adjoint generators -/

section Skew
variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A]
    {D : ℕ → A}

omit [CStarRing A] in
/-- **For a skew-adjoint generator the inverse is the adjoint**, in every degree. -/
theorem invPart_eq_star (hD : ∀ n, star (D n) = -D n) (i : ℕ) : invPart D i = star (propPart D i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | i
    · rw [invPart_zero, propPart_zero, star_one]
    · rw [invPart_succ, propPart_succ, star_smul, star_trivial, star_sum, ← smul_neg, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun n hn => ?_
      rw [StarMul.star_mul, hD, ← ih _ (by have := mem_range.mp hn; omega), neg_mul]

omit [CStarRing A] in
theorem sum_propPart_mul_star (hD : ∀ n, star (D n) = -D n) (m : ℕ) :
    ∑ x ∈ antidiagonal m, propPart D x.1 * star (propPart D x.2) = if m = 0 then 1 else 0 := by
  rw [← sum_propPart_mul_invPart D m]
  exact sum_congr rfl fun x _ => by rw [invPart_eq_star hD]

omit [CStarRing A] in
theorem truncInv_eq_star (hD : ∀ n, star (D n) = -D n) (N : ℕ) (τ : ℝ) :
    truncInv D N τ = star (truncProp D N τ) := by
  rw [truncInv, truncProp, star_sum]
  exact sum_congr rfl fun i _ => by rw [star_smul, star_trivial, invPart_eq_star hD]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem norm_one_le_of_cstar : ‖(1 : A)‖ ≤ 1 := by
  have h := CStarRing.norm_self_mul_star (x := (1 : A))
  rw [star_one, mul_one] at h
  rcases eq_or_ne ‖(1 : A)‖ 0 with h0 | h0
  · rw [h0]; exact zero_le_one
  · have := mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
    exact this.le

omit [StarModule ℝ A] in
/-- The weights of a generator with finitely many coefficients are summable. -/
theorem summable_propPart {M : ℕ} (hD : ∀ n, M < n → D n = 0) (τ : ℝ) :
    Summable fun i => |τ| ^ i * ‖propPart D i‖ := by
  have hα : ∀ n, 0 ≤ ‖D n‖ := fun n => norm_nonneg _
  refine summable_of_sum_range_le (c := Real.exp (∑ n ∈ range (M + 1), ‖D n‖ * (|τ| ^ (n + 1) / (n + 1))))
    (fun i => mul_nonneg (pow_nonneg (abs_nonneg τ) i) (norm_nonneg _)) fun N => ?_
  have h1 : ∑ i ∈ range N, |τ| ^ i * ‖propPart D i‖ ≤ truncProp (fun n => ‖D n‖) N |τ| := by
    rw [truncProp, sum_range_succ]
    refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_) ?_
    · rw [smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (norm_propPart_le norm_one_le_of_cstar (fun n => le_rfl) i)
        (pow_nonneg (abs_nonneg τ) i)
    · exact mul_nonneg (pow_nonneg (abs_nonneg τ) N) (propPart_nonneg hα N)
  refine h1.trans ((truncProp_weight_le hα N (abs_nonneg τ)).trans (Real.exp_le_exp.mpr ?_))
  have h2 (n : ℕ) : 0 ≤ ‖D n‖ * (|τ| ^ (n + 1) / (n + 1)) := by positivity
  calc ∑ n ∈ range (N + 1), ‖D n‖ * (|τ| ^ (n + 1) / (n + 1))
      = ∑ n ∈ range (N + 1), if n ≤ M then ‖D n‖ * (|τ| ^ (n + 1) / (n + 1)) else 0 :=
        sum_congr rfl fun n _ => by
          split_ifs with h
          · rfl
          · rw [hD n (by omega), norm_zero, zero_mul]
    _ ≤ ∑ n ∈ range (N + M + 1), if n ≤ M then ‖D n‖ * (|τ| ^ (n + 1) / (n + 1)) else 0 :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun n _ _ => by
          split_ifs; exacts [h2 n, le_rfl]
    _ = ∑ n ∈ range (M + 1), ‖D n‖ * (|τ| ^ (n + 1) / (n + 1)) := by
        rw [← sum_filter]
        congr 1
        ext n
        simp only [mem_filter, mem_range]
        omega

/-- The weight of the coefficients beyond the truncation. -/
def propTail (D : ℕ → A) (N : ℕ) (τ : ℝ) : ℝ := ∑' i, if N < i then |τ| ^ i * ‖propPart D i‖ else 0

omit [StarRing A] [CStarRing A] [StarModule ℝ A] in
theorem propTail_nonneg (N : ℕ) (τ : ℝ) : 0 ≤ propTail D N τ :=
  tsum_nonneg fun i => by split_ifs; exacts [by positivity, le_rfl]

variable [CompleteSpace A]

/-- **The exact propagator is unitary.** -/
theorem tsum_propPart_mul_star (hD : ∀ n, star (D n) = -D n) {τ : ℝ}
    (hs : Summable fun i => |τ| ^ i * ‖propPart D i‖) :
    (∑' i, τ ^ i • propPart D i) * star (∑' i, τ ^ i • propPart D i) = 1 := by
  have hn (i : ℕ) : ‖τ ^ i • propPart D i‖ = |τ| ^ i * ‖propPart D i‖ := by
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
  have h1 : Summable fun i => ‖τ ^ i • propPart D i‖ := hs.congr fun i => (hn i).symm
  have h2 : Summable fun i => ‖τ ^ i • star (propPart D i)‖ := hs.congr fun i => by
    rw [norm_smul, norm_star, norm_pow, Real.norm_eq_abs]
  have h3 : star (∑' i, τ ^ i • propPart D i) = ∑' i, τ ^ i • star (propPart D i) := by
    rw [tsum_star]
    exact tsum_congr fun i => by rw [star_smul, star_trivial]
  rw [h3, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2]
  have h4 (m : ℕ) : ∑ x ∈ antidiagonal m, τ ^ x.1 • propPart D x.1 * τ ^ x.2 • star (propPart D x.2) =
      if m = 0 then 1 else 0 := by
    have h5 : ∑ x ∈ antidiagonal m, τ ^ x.1 • propPart D x.1 * τ ^ x.2 • star (propPart D x.2) =
        τ ^ m • ∑ x ∈ antidiagonal m, propPart D x.1 * star (propPart D x.2) := by
      rw [smul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [smul_mul_smul_comm, ← pow_add, mem_antidiagonal.mp hx]
    rw [h5, sum_propPart_mul_star hD]
    split_ifs with h
    · rw [h, pow_zero, one_smul]
    · rw [smul_zero]
  simp only [h4]
  rw [tsum_ite_eq]

theorem norm_tsum_propPart_le (hD : ∀ n, star (D n) = -D n) {τ : ℝ}
    (hs : Summable fun i => |τ| ^ i * ‖propPart D i‖) : ‖∑' i, τ ^ i • propPart D i‖ ≤ 1 := by
  have h := CStarRing.norm_self_mul_star (x := ∑' i, τ ^ i • propPart D i)
  rw [tsum_propPart_mul_star hD hs] at h
  have h1 := norm_one_le_of_cstar (A := A)
  rw [h] at h1
  nlinarith [norm_nonneg (∑' i, τ ^ i • propPart D i)]

/-- The tail of the series beyond the truncation. -/
def tailSum (D : ℕ → A) (N : ℕ) (τ : ℝ) : A := ∑' i, if N < i then τ ^ i • propPart D i else 0

omit [StarRing A] [CStarRing A] [StarModule ℝ A] in
theorem summable_smul_propPart {τ : ℝ} (hs : Summable fun i => |τ| ^ i * ‖propPart D i‖) :
    Summable fun i => τ ^ i • propPart D i :=
  Summable.of_norm (hs.congr fun i => by rw [norm_smul, norm_pow, Real.norm_eq_abs])

omit [StarRing A] [CStarRing A] [StarModule ℝ A] in
/-- The truncated propagator is the exact one minus its tail. -/
theorem truncProp_eq_sub {τ : ℝ} (hs : Summable fun i => |τ| ^ i * ‖propPart D i‖) (N : ℕ) :
    truncProp D N τ = (∑' i, τ ^ i • propPart D i) - tailSum D N τ := by
  have h1 := summable_smul_propPart hs
  have hg : Summable fun i => if N < i then τ ^ i • propPart D i else (0 : A) :=
    Summable.of_norm_bounded hs fun i => by
      split_ifs
      · rw [norm_smul, norm_pow, Real.norm_eq_abs]
      · rw [norm_zero]; positivity
  rw [tailSum, ← h1.sum_add_tsum_nat_add (N + 1), ← hg.sum_add_tsum_nat_add (N + 1), truncProp,
    sum_eq_zero fun i hi => if_neg (by have := mem_range.mp hi; omega), zero_add]
  have h2 : (fun i => if N < i + (N + 1) then τ ^ (i + (N + 1)) • propPart D (i + (N + 1)) else (0 : A)) =
      fun i => τ ^ (i + (N + 1)) • propPart D (i + (N + 1)) := funext fun i => if_pos (by omega)
  rw [h2, add_sub_cancel_right]

omit [StarRing A] [CStarRing A] [StarModule ℝ A] [CompleteSpace A] in
theorem norm_tailSum_le {τ : ℝ} (hs : Summable fun i => |τ| ^ i * ‖propPart D i‖) (N : ℕ) :
    ‖tailSum D N τ‖ ≤ propTail D N τ := by
  have hb : Summable fun i => if N < i then |τ| ^ i * ‖propPart D i‖ else 0 :=
    Summable.of_nonneg_of_le (fun i => by split_ifs; exacts [by positivity, le_rfl]) (fun i => by
      split_ifs; exacts [le_rfl, by positivity]) hs
  refine tsum_of_norm_bounded hb.hasSum fun i => ?_
  split_ifs
  · rw [norm_smul, norm_pow, Real.norm_eq_abs]
  · rw [norm_zero]

/-- **The truncated propagator is nearly a contraction.** -/
theorem norm_truncProp_le (hD : ∀ n, star (D n) = -D n) {τ : ℝ}
    (hs : Summable fun i => |τ| ^ i * ‖propPart D i‖)
    (N : ℕ) : ‖truncProp D N τ‖ ≤ 1 + propTail D N τ := by
  rw [truncProp_eq_sub hs N]
  exact (norm_sub_le _ _).trans (add_le_add (norm_tsum_propPart_le hD hs) (norm_tailSum_le hs N))

theorem norm_truncInv_le (hD : ∀ n, star (D n) = -D n) {τ : ℝ}
    (hs : Summable fun i => |τ| ^ i * ‖propPart D i‖)
    (N : ℕ) : ‖truncInv D N τ‖ ≤ 1 + propTail D N τ := by
  rw [truncInv_eq_star hD, norm_star]
  exact norm_truncProp_le hD hs N

/-- **The defect of the truncated inverse is small.** -/
theorem norm_defect_le (hD : ∀ n, star (D n) = -D n) {τ : ℝ} (hs : Summable fun i => |τ| ^ i * ‖propPart D i‖)
    (N : ℕ) : ‖∑ i ∈ range (2 * N + 1), τ ^ i • defectPart D N i‖ ≤ 2 * propTail D N τ + propTail D N τ ^ 2 :=
        by
  have h1 := truncProp_mul_truncInv D N τ
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq] at h1
  rw [h1, truncInv_eq_star hD, truncProp_eq_sub hs N]
  set U := ∑' i, τ ^ i • propPart D i with hU
  set R := tailSum D N τ with hR
  have hUU := tsum_propPart_mul_star hD hs
  rw [← hU] at hUU
  have e : 1 - (U - R) * star (U - R) = U * star R + R * star U - R * star R := by
    rw [star_sub, mul_sub, sub_mul, sub_mul, hUU]
    abel
  rw [e]
  have hUn := norm_tsum_propPart_le hD hs
  rw [← hU] at hUn
  have hRn := norm_tailSum_le hs N
  rw [← hR] at hRn
  have hε := propTail_nonneg (D := D) N τ
  calc ‖U * star R + R * star U - R * star R‖ ≤ ‖U‖ * ‖R‖ + ‖R‖ * ‖U‖ + ‖R‖ * ‖R‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · exact (norm_mul_le _ _).trans (by rw [norm_star])
        · exact (norm_mul_le _ _).trans (by rw [norm_star])
        · exact (norm_mul_le _ _).trans (by rw [norm_star])
    _ ≤ 1 * propTail D N τ + propTail D N τ * 1 + propTail D N τ * propTail D N τ := by gcongr
    _ = _ := by ring

/-- **Products of truncated propagators.** -/
theorem norm_prod_truncProp_le {ι : Type*} {l : List ι} {D : ι → ℕ → A}
    (hD : ∀ t ∈ l, ∀ n, star (D t n) = -D t n)
    {τ : ℝ} (hs : ∀ t ∈ l, Summable fun i => |τ| ^ i * ‖propPart (D t) i‖) (N : ℕ) {ε : ℝ}
    (hε : ∀ t ∈ l, propTail (D t) N τ ≤ ε) :
    ‖(l.map fun t => truncProp (D t) N τ).prod‖ ≤ (1 + ε) ^ l.length := by
  induction l with
  | nil => simpa using norm_one_le_of_cstar (A := A)
  | cons t l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_truncProp_le (hD t (by simp)) (hs t (by simp)) N).trans
      (by linarith [hε t (by simp)])) (ih (fun t ht => hD t (by simp [ht])) (fun t ht => hs t (by simp [ht]))
        fun t ht => hε t (by simp [ht])) (norm_nonneg _) ?_)
    linarith [propTail_nonneg (D := D t) N τ, hε t (by simp)]

theorem norm_prod_truncInv_le {ι : Type*} {l : List ι} {D : ι → ℕ → A}
    (hD : ∀ t ∈ l, ∀ n, star (D t n) = -D t n)
    {τ : ℝ} (hs : ∀ t ∈ l, Summable fun i => |τ| ^ i * ‖propPart (D t) i‖) (N : ℕ) {ε : ℝ}
    (hε : ∀ t ∈ l, propTail (D t) N τ ≤ ε) :
    ‖(l.map fun t => truncInv (D t) N τ).prod‖ ≤ (1 + ε) ^ l.length := by
  induction l with
  | nil => simpa using norm_one_le_of_cstar (A := A)
  | cons t l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_truncInv_le (hD t (by simp)) (hs t (by simp)) N).trans
      (by linarith [hε t (by simp)])) (ih (fun t ht => hD t (by simp [ht])) (fun t ht => hs t (by simp [ht]))
        fun t ht => hε t (by simp [ht])) (norm_nonneg _) ?_)
    linarith [propTail_nonneg (D := D t) N τ, hε t (by simp)]

end Skew

end GibbsDepth
