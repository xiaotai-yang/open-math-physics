import GibbsDepth.BlockGates
import GibbsDepth.BlockRegisters
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Finite contractions for unitary factors (Lemma 36, Section 19.3)

To recognize a prepared state, the preparation is undone and the input letters are tested. For this the
unitary factors `e^{-i A}` are replaced by contractions `T` that have exact blocks, and whose defects
`1 - T T†` and `1 - T† T` have exact blocks at a small scale (an ordinary norm bound on the defect would not
do).

**The construction**, Eqs. (508)-(510). The generator is symmetrized, and the time is cut into pieces of scale
at most `1/4`. For one piece `B = τ A`, let `P` be the Taylor polynomial of degree `m` of `e^{i B}`, and let
`T₁ = (3/2) P - (1/2) P P† P` be its triple angle (`HasBlock.tripleAngle`), which has a block at scale one.
All of them are polynomials in `A`, so they commute. In `1 - P P†` the degrees up to `m` cancel
(`InverseBlocks.coeff_defectP_of_le`), so it has a block at scale `2^{-m}`, and the exact identity
`1 - T₁ T₁† = (3/4) d² + (1/4) d³` with `d = 1 - P P†` (`InverseBlocks.one_sub_tripleP`) gives a block at
scale `4^{-m}`.
For a product of contractions both defects are telescoped (`InverseBlocks.one_sub_pre_mul`,
`InverseBlocks.one_sub_pre_conj_mul`, `InverseBlocks.prod_poly`).

**Main results.** The costs are polynomial, and the constants depend only on `q`.
* `exp_contraction_poly`: one factor `e^{i t A}`, with the accuracy `δ`.
* `contraction_poly`: a product of `f` factors `e^{i t_j A_j}`, the last sentence of Lemma 36.
* `exists_finite_contraction`: **Lemma 36** in the form of the paper, for `e^{-i A}` with the accuracy
  `e^{-N}`.

Lemma 34 (an invertible approximation of `1 + B` whose inverse also has an exact block) is not formalized
here.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

universe u

namespace InverseBlocks

section Taylor
open Polynomial

/-! ### The Taylor polynomial of `e^{i τ x}` -/

/-- The coefficients of the Taylor polynomial of `e^{i τ x}`. -/
def tc (τ : ℝ) (j : ℕ) : ℂ := (j.factorial : ℂ)⁻¹ * (Complex.I * τ) ^ j

/-- The Taylor polynomial of degree `m` of `e^{i τ x}`. -/
def taylor (τ : ℝ) (m : ℕ) : ℂ[X] := ∑ j ∈ range (m + 1), C (tc τ j) * X ^ j

/-- The polynomial with conjugate coefficients. -/
def conjP (r : ℂ[X]) : ℂ[X] := r.map (starRingEnd ℂ)

/-- The defect `1 - p p̄` of the Taylor polynomial `p`. -/
def defectP (τ : ℝ) (m : ℕ) : ℂ[X] := 1 - taylor τ m * taylor (-τ) m

theorem star_tc (τ : ℝ) (j : ℕ) : starRingEnd ℂ (tc τ j) = tc (-τ) j := by
  simp only [tc, map_mul, map_pow, map_inv₀, map_natCast, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg]
  ring

theorem norm_tc_le (τ : ℝ) (j : ℕ) : ‖tc τ j‖ ≤ |τ| ^ j := by
  have h1 : ‖((j.factorial : ℂ))⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr j.factorial_ne_zero)
  rw [tc, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) h1

theorem conjP_taylor (τ : ℝ) (m : ℕ) : conjP (taylor τ m) = taylor (-τ) m := by
  simp only [conjP, taylor, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, star_tc]

theorem coeff_taylor (τ : ℝ) (m l : ℕ) : (taylor τ m).coeff l = if l < m + 1 then tc τ l else 0 := by
  rw [taylor, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  exact if_congr mem_range rfl rfl

theorem norm_coeff_taylor_le (τ : ℝ) (m l : ℕ) : ‖(taylor τ m).coeff l‖ ≤ |τ| ^ l := by
  rw [coeff_taylor]
  split_ifs
  · exact norm_tc_le τ l
  · rw [norm_zero]; positivity

theorem natDegree_taylor_le (τ : ℝ) (m : ℕ) : (taylor τ m).natDegree ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hj))

theorem natDegree_defectP_le (τ : ℝ) (m : ℕ) : (defectP τ m).natDegree ≤ 2 * m := by
  refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_one]; omega) ?_)
  refine (natDegree_mul_le).trans ?_
  have := natDegree_taylor_le τ m
  have := natDegree_taylor_le (-τ) m
  omega

/-- The Cauchy product of the two exponential series, `e^{x} e^{-x} = 1`. -/
theorem sum_antidiagonal_tc (τ : ℝ) (l : ℕ) :
    ∑ x ∈ antidiagonal l, tc τ x.1 * tc (-τ) x.2 = if l = 0 then 1 else 0 := by
  set a : ℂ := Complex.I * τ
  set b : ℂ := Complex.I * ((-τ : ℝ) : ℂ)
  have hab : a + b = 0 := by simp only [a, b, Complex.ofReal_neg]; ring
  have key : ∀ x ∈ antidiagonal l, tc τ x.1 * tc (-τ) x.2 =
      (l.factorial : ℂ)⁻¹ * (l.choose x.1 • (a ^ x.1 * b ^ x.2)) := by
    intro x hx
    have hx' := mem_antidiagonal.mp hx
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := l) (k := x.1) (by omega)
    rw [show l - x.1 = x.2 by omega] at h1
    have h2 : (l.factorial : ℂ) = (l.choose x.1 : ℂ) * x.1.factorial * x.2.factorial := by
      exact_mod_cast h1.symm
    have h3 : (x.1.factorial : ℂ) ≠ 0 := by exact_mod_cast x.1.factorial_ne_zero
    have h4 : (x.2.factorial : ℂ) ≠ 0 := by exact_mod_cast x.2.factorial_ne_zero
    have h5 : (l.choose x.1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [tc, tc, nsmul_eq_mul, h2]
    field_simp
    rfl
  rw [sum_congr rfl key, ← mul_sum, ← (Commute.all a b).add_pow' l, hab]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · rw [zero_pow hl.ne', mul_zero, if_neg hl.ne']

theorem coeff_defectP_of_le (τ : ℝ) {m l : ℕ} (hl : l ≤ m) : (defectP τ m).coeff l = 0 := by
  rw [defectP, coeff_sub, coeff_one, coeff_mul]
  have e : ∑ x ∈ antidiagonal l, (taylor τ m).coeff x.1 * (taylor (-τ) m).coeff x.2 =
      ∑ x ∈ antidiagonal l, tc τ x.1 * tc (-τ) x.2 := by
    refine sum_congr rfl fun x hx => ?_
    have hx' := mem_antidiagonal.mp hx
    rw [coeff_taylor, coeff_taylor, if_pos (by omega), if_pos (by omega)]
  rw [e, sum_antidiagonal_tc, sub_self]

theorem norm_coeff_defectP_le (τ : ℝ) {m l : ℕ} (hl : m < l) :
    ‖(defectP τ m).coeff l‖ ≤ (l + 1) * |τ| ^ l := by
  rw [defectP, coeff_sub, coeff_one, if_neg (by omega), zero_sub, norm_neg, coeff_mul]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ x ∈ antidiagonal l, ‖(taylor τ m).coeff x.1 * (taylor (-τ) m).coeff x.2‖ ≤ |τ| ^ l := by
    intro x hx
    have hx' := mem_antidiagonal.mp hx
    rw [norm_mul, ← hx', pow_add]
    have h1 := norm_coeff_taylor_le τ m x.1
    have h2 := norm_coeff_taylor_le (-τ) m x.2
    rw [abs_neg] at h2
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  refine (sum_le_sum h).trans (le_of_eq ?_)
  rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast
  ring

/-! ### The triple angle as a polynomial -/

/-- The polynomial `(3/2) p - (1/2) p p̄ p` of the triple angle, Eq. (508). -/
def tripleP (τ : ℝ) (m : ℕ) : ℂ[X] :=
  3 * C (1 / 2 : ℂ) * taylor τ m - C (1 / 2 : ℂ) * (taylor τ m * taylor (-τ) m * taylor τ m)

theorem conjP_tripleP (τ : ℝ) (m : ℕ) : conjP (tripleP τ m) =
    3 * C (1 / 2 : ℂ) * taylor (-τ) m - C (1 / 2 : ℂ) * (taylor (-τ) m * taylor τ m * taylor (-τ) m) := by
  have h := conjP_taylor τ m
  have h' : conjP (taylor (-τ) m) = taylor τ m := by rw [conjP_taylor, neg_neg]
  have hc : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  simp only [conjP] at h h' ⊢
  simp only [tripleP, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_C, h, h',
    hc]

/-- **The defect of the triple angle, Eq. (510).** `1 - t t̄ = (3/4) d² + (1/4) d³` for the defect
`d = 1 - p p̄` of the Taylor polynomial. -/
theorem one_sub_tripleP (τ : ℝ) (m : ℕ) : 1 - tripleP τ m * conjP (tripleP τ m) =
    C (3 / 4 : ℂ) * defectP τ m ^ 2 + C (1 / 4 : ℂ) * defectP τ m ^ 3 := by
  rw [conjP_tripleP, tripleP, defectP]
  set p := taylor τ m
  set r := taylor (-τ) m
  set h := C (1 / 2 : ℂ)
  have hh : 2 * h = 1 := by
    rw [show (2 : ℂ[X]) = C 2 from rfl, ← C_mul]
    norm_num
  have h3 : C (3 / 4 : ℂ) = 3 * h ^ 2 := by
    rw [show (3 : ℂ[X]) = C 3 from rfl, ← C_pow, ← C_mul]
    norm_num
  have h4 : C (1 / 4 : ℂ) = h ^ 2 := by
    rw [← C_pow]
    norm_num
  rw [h3, h4]
  linear_combination (-(2 * h + 1)) * hh

/-! ### Matrices -/

section Matrices
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem aeval_taylor (A : Matrix n n ℂ) (τ : ℝ) (m : ℕ) :
    aeval A (taylor τ m) = ∑ j ∈ range (m + 1), tc τ j • A ^ j := by
  simp only [taylor, map_sum, map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]

/-- The adjoint of a polynomial of a Hermitian matrix. -/
theorem conjTranspose_aeval {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℂ[X]) :
    (aeval A r)ᴴ = aeval A (conjP r) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range' (n := r.natDegree + 1), conjTranspose_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [conjTranspose_smul, conjTranspose_pow, hA.eq, conjP, coeff_map]
    rfl
  · rw [conjP, natDegree_map_eq_of_injective (RingHom.injective _)]
    omega

/-- The Taylor polynomial approximates the exponential. -/
theorem norm_aeval_taylor_sub_exp_le {A : Matrix n n ℂ} {τ : ℝ} (hA : |τ| * ‖A‖ ≤ 1 / 4) (m : ℕ) :
    ‖aeval A (taylor τ m) - NormedSpace.exp ((Complex.I * τ) • A)‖ ≤ 2 * (1 / 4) ^ (m + 1) := by
  have hB : ‖(Complex.I * τ) • A‖ ≤ 1 / 4 := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hA
  have h := Blocks.norm_exp_sub_taylor_le hB (m + 1)
  have e : ∑ i ∈ range (m + 1), ((i.factorial : ℂ)⁻¹) • ((Complex.I * τ) • A) ^ i =
      aeval A (taylor τ m) := by
    rw [aeval_taylor]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_pow, smul_smul, tc]
  rwa [e] at h

/-- **The triple angle is close to the unitary.** If `‖P - U‖ ≤ ε` and `‖P‖ ≤ 2`, then
`(3/2) P - (1/2) P P† P` is within `5 ε` of `U`. -/
theorem norm_tripleAngle_sub_le {P U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) {ε : ℝ}
    (hP : ‖P‖ ≤ 2) (hε : ‖P - U‖ ≤ ε) :
    ‖((3 : ℂ) • (((2 : ℝ) : ℂ)⁻¹ • P) - (4 : ℂ) • ((((2 : ℝ) : ℂ)⁻¹ • P) * (((2 : ℝ) : ℂ)⁻¹ • P)ᴴ *
        (((2 : ℝ) : ℂ)⁻¹ • P))) - U‖ ≤ 5 * ε := by
  have hUU := Unitary.mem_iff.mp hU
  rw [star_eq_conjTranspose] at hUU
  have hU1 : ‖U‖ ≤ 1 := norm_isometry_le hUU.1
  have hUh : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hPh : ‖Pᴴ‖ ≤ 2 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hεh : ‖Pᴴ - Uᴴ‖ ≤ ε := by rwa [← conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hstar : star (((2 : ℝ) : ℂ)⁻¹) = ((2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have e1 : (3 : ℂ) • (((2 : ℝ) : ℂ)⁻¹ • P) - (4 : ℂ) • ((((2 : ℝ) : ℂ)⁻¹ • P) * (((2 : ℝ) : ℂ)⁻¹ • P)ᴴ *
      (((2 : ℝ) : ℂ)⁻¹ • P)) - U = (3 / 2 : ℂ) • (P - U) - (1 / 2 : ℂ) • (P * Pᴴ * P - U * Uᴴ * U) := by
    rw [conjTranspose_smul, hstar, hUU.2, Matrix.one_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
    have e2 : (4 : ℂ) * (((2 : ℝ) : ℂ)⁻¹ * (((2 : ℝ) : ℂ)⁻¹ * ((2 : ℝ) : ℂ)⁻¹)) = 1 / 2 := by
      push_cast; norm_num
    have e3 : (3 : ℂ) * ((2 : ℝ) : ℂ)⁻¹ = 3 / 2 := by push_cast; norm_num
    rw [e2, e3]
    have e4 : U = (3 / 2 : ℂ) • U - (1 / 2 : ℂ) • U := by
      rw [← sub_smul]; norm_num
    conv_lhs => rw [e4]
    abel
  have e5 : P * Pᴴ * P - U * Uᴴ * U = (P - U) * Pᴴ * P + U * (Pᴴ - Uᴴ) * P + U * Uᴴ * (P - U) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have h1 : ‖P * Pᴴ * P - U * Uᴴ * U‖ ≤ 7 * ε := by
    rw [e5]
    have t1 : ‖(P - U) * Pᴴ * P‖ ≤ ε * 2 * 2 :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hε hPh (norm_nonneg _) hε0))
        hP (norm_nonneg _) (by positivity))
    have t2 : ‖U * (Pᴴ - Uᴴ) * P‖ ≤ 1 * ε * 2 :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hU1 hεh (norm_nonneg _)
        zero_le_one)) hP (norm_nonneg _) (by positivity))
    have t3 : ‖U * Uᴴ * (P - U)‖ ≤ 1 * 1 * ε :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hU1 hUh (norm_nonneg _)
        zero_le_one)) hε (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have n1 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  have n2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [n1, n2]
  nlinarith

/-- The triple angle of the Taylor polynomial is the polynomial `tripleP` of the matrix. -/
theorem aeval_tripleP {A : Matrix n n ℂ} (hA : A.IsHermitian) (τ : ℝ) (m : ℕ) :
    aeval A (tripleP τ m) = (3 : ℂ) • (((2 : ℝ) : ℂ)⁻¹ • aeval A (taylor τ m)) - (4 : ℂ) •
      ((((2 : ℝ) : ℂ)⁻¹ • aeval A (taylor τ m)) * (((2 : ℝ) : ℂ)⁻¹ • aeval A (taylor τ m))ᴴ *
        (((2 : ℝ) : ℂ)⁻¹ • aeval A (taylor τ m))) := by
  have e3 : (3 : ℂ[X]) * C (1 / 2 : ℂ) = C (3 / 2 : ℂ) := by
    rw [show (3 : ℂ[X]) = C 3 from rfl, ← C_mul]
    norm_num
  have hstar : star (((2 : ℝ) : ℂ)⁻¹) = ((2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hPh : aeval A (taylor (-τ) m) = (aeval A (taylor τ m))ᴴ := by
    rw [conjTranspose_aeval hA, conjP_taylor]
  rw [tripleP, e3, map_sub, map_mul, map_mul, map_mul, map_mul, aeval_C, aeval_C,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hPh, conjTranspose_smul, hstar]
  simp only [smul_mul_assoc, one_mul, Matrix.mul_smul, smul_smul]
  congr 2
  push_cast; norm_num

end Matrices

/-! ### One piece -/

/-- The cost of one piece. `S₁` is the cost of the Taylor polynomial and `S₃` that of its defect. -/
def pieceCost (q C₁ K₁ v T m : ℕ) : ℕ :=
  (3 * (C₁ * (v + T + (m + 1) + 1) ^ K₁) + 2 * (2 * (C₁ * (v + T + (m + 1) + 1) ^ K₁) ^ 2 + 1) + 1) +
    (C₁ * (v + T + (m + 1) + 1) ^ K₁ + 2) +
    (sumDepth q 2 (v + 3 * (C₁ * (v + T + (2 * m + 1) + 1) ^ K₁))
      (5 * (C₁ * (v + T + (2 * m + 1) + 1) ^ K₁)) + 1) + (3 * (C₁ * (v + T + (2 * m + 1) + 1) ^ K₁) + 3)

/-- The scale of the defect polynomial. -/
theorem sum_norm_coeff_defectP_le {α τ : ℝ} (hα : 0 ≤ α) (hτ : α * |τ| ≤ 1 / 4) (m : ℕ) :
    ∑ i ∈ range (2 * m + 1), ‖(defectP τ m).coeff i‖ * α ^ i ≤ (1 / 2) ^ m := by
  have h1 : ∀ i ∈ range (2 * m + 1), ‖(defectP τ m).coeff i‖ * α ^ i ≤
      if m < i then (1 / 2 : ℝ) ^ i else 0 := by
    intro i _
    split_ifs with hi
    · have h2 := norm_coeff_defectP_le τ hi
      have h3 : ((i : ℝ) + 1) ≤ 2 ^ i := by exact_mod_cast Nat.lt_two_pow_self
      have h4 : (α * |τ|) ^ i ≤ (1 / 4) ^ i := pow_le_pow_left₀ (by positivity) hτ i
      calc ‖(defectP τ m).coeff i‖ * α ^ i ≤ ((i + 1) * |τ| ^ i) * α ^ i :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (i + 1) * (α * |τ|) ^ i := by rw [mul_pow]; ring
        _ ≤ 2 ^ i * (1 / 4) ^ i := mul_le_mul h3 h4 (by positivity) (by positivity)
        _ = (1 / 2) ^ i := by rw [← mul_pow]; norm_num
    · rw [coeff_defectP_of_le τ (not_lt.mp hi), norm_zero, zero_mul]
  refine (sum_le_sum h1).trans ?_
  rw [← sum_filter]
  have e : filter (fun i => m < i) (range (2 * m + 1)) = Ico (m + 1) (2 * m + 1) := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [e]
  refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (le_of_eq ?_)
  rw [pow_succ]
  norm_num

section Piece
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- **One piece of the contraction, Eqs. (508) and (510).** For a Hermitian `A` with a block at scale `α`
and a time `τ` with `α |τ| ≤ 1/4`, the triple angle `T₁` of the Taylor polynomial of degree `m` of
`e^{i τ A}` has a block at scale one, it is within `10 (1/4)^{m+1}` of `e^{i τ A}`, and both defects
`1 - T₁ T₁†` and `1 - T₁† T₁` have blocks at scale `(1/4)^m`. The argument `key` is the polynomial cost of
power sums of `A`, `HasBlock.powerSum_poly`. -/
theorem piece (hq : 2 ≤ q) {C₁ K₁ T : ℕ} {α : ℝ} {A : Op V q} (hA : A.IsHermitian) (hAα : ‖A‖ ≤ α)
    (key : ∀ (n : ℕ) (c : ℕ → ℂ) (β : ℝ), 0 < β → ∑ i ∈ range n, ‖c i‖ * α ^ i ≤ β →
      HasBlock (C₁ * (Fintype.card V + T + n + 1) ^ K₁) (C₁ * (Fintype.card V + T + n + 1) ^ K₁) β
        (∑ i ∈ range n, c i • A ^ i))
    {τ : ℝ} (hτ : α * |τ| ≤ 1 / 4) (m : ℕ) :
    HasBlock (pieceCost q C₁ K₁ (Fintype.card V) T m) (pieceCost q C₁ K₁ (Fintype.card V) T m) 1
        (aeval A (tripleP τ m)) ∧
      ‖aeval A (tripleP τ m) - NormedSpace.exp ((Complex.I * τ) • A)‖ ≤ 10 * (1 / 4) ^ (m + 1) ∧
      HasBlock (pieceCost q C₁ K₁ (Fintype.card V) T m) (pieceCost q C₁ K₁ (Fintype.card V) T m)
        ((1 / 4) ^ m) (1 - aeval A (tripleP τ m) * (aeval A (tripleP τ m))ᴴ) ∧
      HasBlock (pieceCost q C₁ K₁ (Fintype.card V) T m) (pieceCost q C₁ K₁ (Fintype.card V) T m)
        ((1 / 4) ^ m) (1 - (aeval A (tripleP τ m))ᴴ * aeval A (tripleP τ m)) := by
  have hα : 0 ≤ α := (norm_nonneg _).trans hAα
  set S₁ := C₁ * (Fintype.card V + T + (m + 1) + 1) ^ K₁ with hS₁
  set S₃ := C₁ * (Fintype.card V + T + (2 * m + 1) + 1) ^ K₁ with hS₃
  have hcost : pieceCost q C₁ K₁ (Fintype.card V) T m =
      (3 * S₁ + 2 * (2 * S₁ ^ 2 + 1) + 1) + (S₁ + 2) +
        (sumDepth q 2 (Fintype.card V + 3 * S₃) (5 * S₃) + 1) + (3 * S₃ + 3) := rfl
  -- the Taylor polynomial
  have hP : HasBlock S₁ S₁ 2 (aeval A (taylor τ m)) := by
    rw [aeval_taylor]
    refine key (m + 1) (tc τ) 2 two_pos ?_
    have h1 : ∀ i ∈ range (m + 1), ‖tc τ i‖ * α ^ i ≤ (1 / 2) ^ i := by
      intro i _
      calc ‖tc τ i‖ * α ^ i ≤ |τ| ^ i * α ^ i := mul_le_mul_of_nonneg_right (norm_tc_le τ i) (by positivity)
        _ = (α * |τ|) ^ i := by rw [mul_pow, mul_comm]
        _ ≤ (1 / 4) ^ i := pow_le_pow_left₀ (by positivity) hτ i
        _ ≤ (1 / 2) ^ i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
    exact (sum_le_sum h1).trans (sum_geometric_two_le _)
  have hT₁ := hP.tripleAngle hq
  rw [← aeval_tripleP hA] at hT₁
  -- the defect polynomial
  have hE : HasBlock S₃ S₃ ((1 / 2) ^ m) (aeval A (defectP τ m)) := by
    rw [aeval_eq_sum_range' (n := 2 * m + 1) (by have := natDegree_defectP_le τ m; omega)]
    exact key (2 * m + 1) _ _ (by positivity) (sum_norm_coeff_defectP_le hα hτ m)
  set E := aeval A (defectP τ m) with hEdef
  have hdef : 1 - aeval A (tripleP τ m) * (aeval A (tripleP τ m))ᴴ =
      ((3 / 4 : ℝ) : ℂ) • (E * E) + ((1 / 4 : ℝ) : ℂ) • (E * E * E) := by
    have e1 : 1 - aeval A (tripleP τ m) * aeval A (conjP (tripleP τ m)) =
        aeval A (1 - tripleP τ m * conjP (tripleP τ m)) := by
      rw [map_sub, map_one, map_mul]
    rw [conjTranspose_aeval hA, e1, one_sub_tripleP, map_add, map_mul, map_mul, aeval_C, aeval_C,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_pow, map_pow, smul_mul_assoc,
      smul_mul_assoc, one_mul, one_mul, pow_two, pow_three, ← Matrix.mul_assoc]
    push_cast
    rfl
  have hdef' : 1 - (aeval A (tripleP τ m))ᴴ * aeval A (tripleP τ m) =
      1 - aeval A (tripleP τ m) * (aeval A (tripleP τ m))ᴴ := by
    rw [conjTranspose_aeval hA, ← map_mul, ← map_mul, mul_comm]
  have hD : HasBlock (sumDepth q 2 (Fintype.card V + 3 * S₃) (5 * S₃) + 1) (3 * S₃ + 3) ((1 / 4) ^ m)
      (1 - aeval A (tripleP τ m) * (aeval A (tripleP τ m))ᴴ) := by
    rw [hdef]
    have h2 := ((hE.mul hE).smul_pos (by norm_num : (0 : ℝ) < 3 / 4)).add hq
      (((hE.mul hE).mul hE).smul_pos (by norm_num : (0 : ℝ) < 1 / 4))
    have e1 : max (S₃ + S₃) (S₃ + S₃ + S₃) = 3 * S₃ := by omega
    have e2 : S₃ + S₃ + (S₃ + S₃ + S₃) = 5 * S₃ := by omega
    rw [e1, e2] at h2
    refine (h2.mono_scale hq ?_).mono le_rfl (by omega)
    have hs : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
    have hs1 : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have e3 : ((1 : ℝ) / 4) ^ m = (1 / 2) ^ m * (1 / 2) ^ m := by rw [← mul_pow]; norm_num
    rw [e3]
    nlinarith [mul_nonneg hs hs, mul_nonneg (mul_nonneg hs hs) (sub_nonneg.mpr hs1)]
  refine ⟨hT₁.mono (by omega) (by omega), ?_, hD.mono (by omega) (by omega),
    by rw [hdef']; exact hD.mono (by omega) (by omega)⟩
  -- the approximation
  have hU := exp_I_smul_mem_unitary hA τ
  have hτA : |τ| * ‖A‖ ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hAα (abs_nonneg τ)
    linarith [mul_comm α |τ|]
  have hPU := norm_aeval_taylor_sub_exp_le hτA m
  rw [aeval_tripleP hA]
  refine (norm_tripleAngle_sub_le hU hP.norm_le hPU).trans (le_of_eq ?_)
  ring

end Piece

end Taylor

/-! ### Products of contractions -/

section Product
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- The product of the first `k` factors. -/
def pre (f : ℕ → Op V q) (k : ℕ) : Op V q := ((List.range k).map f).prod

/-- The product of the factors `k + 1, ..., r - 1`. -/
def suf (f : ℕ → Op V q) (k r : ℕ) : Op V q := ((List.range' (k + 1) (r - (k + 1))).map f).prod

theorem pre_succ (f : ℕ → Op V q) (k : ℕ) : pre f (k + 1) = pre f k * f k := by
  rw [pre, pre, List.range_succ, List.map_append, List.prod_append]
  simp

theorem suf_succ (f : ℕ → Op V q) {k r : ℕ} (hk : k < r) : suf f k (r + 1) = suf f k r * f r := by
  rw [suf, suf, show r + 1 - (k + 1) = (r - (k + 1)) + 1 by omega, List.range'_concat, List.map_append,
    List.prod_append, show k + 1 + 1 * (r - (k + 1)) = r by omega]
  simp

theorem suf_self (f : ℕ → Op V q) (r : ℕ) : suf f r (r + 1) = 1 := by
  simp [suf]

/-- **The defect of a product**, telescoped from the left. -/
theorem one_sub_pre_mul (f : ℕ → Op V q) (r : ℕ) :
    1 - pre f r * (pre f r)ᴴ = ∑ k ∈ range r, pre f k * (1 - f k * (f k)ᴴ) * (pre f k)ᴴ := by
  induction r with
  | zero => simp [pre]
  | succ r ih =>
    rw [sum_range_succ, ← ih, pre_succ, conjTranspose_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel

/-- **The other defect of a product**, telescoped from the right. -/
theorem one_sub_pre_conj_mul (f : ℕ → Op V q) (r : ℕ) :
    1 - (pre f r)ᴴ * pre f r = ∑ k ∈ range r, (suf f k r)ᴴ * (1 - (f k)ᴴ * f k) * suf f k r := by
  induction r with
  | zero => simp [pre]
  | succ r ih =>
    rw [sum_range_succ, suf_self]
    have e : ∑ k ∈ range r, (suf f k (r + 1))ᴴ * (1 - (f k)ᴴ * f k) * suf f k (r + 1) =
        (f r)ᴴ * (∑ k ∈ range r, (suf f k r)ᴴ * (1 - (f k)ᴴ * f k) * suf f k r) * f r := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun k hk => ?_
      rw [suf_succ f (mem_range.mp hk), conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e, ← ih, pre_succ, conjTranspose_mul]
    simp only [conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel

/-- The errors of the factors add up. -/
theorem norm_pre_sub_le {f U : ℕ → Op V q} {ε : ℕ → ℝ} {r : ℕ} (hf : ∀ k < r, ‖f k‖ ≤ 1)
    (hU : ∀ k < r, ‖U k‖ ≤ 1) (hε : ∀ k < r, ‖f k - U k‖ ≤ ε k) :
    ‖pre U r‖ ≤ 1 ∧ ‖pre f r - pre U r‖ ≤ ∑ k ∈ range r, ε k := by
  induction r with
  | zero =>
    refine ⟨?_, by simp [pre]⟩
    simp only [pre, List.range_zero, List.map_nil, List.prod_nil]
    exact norm_isometry_le (by simp)
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (fun k hk => hf k (by omega)) (fun k hk => hU k (by omega))
      fun k hk => hε k (by omega)
    have h3 := hf r (by omega)
    have h4 := hU r (by omega)
    have h5 := hε r (by omega)
    rw [pre_succ, pre_succ, sum_range_succ]
    refine ⟨(norm_mul_le _ _).trans (mul_le_one₀ h1 (norm_nonneg _) h4), ?_⟩
    have e : pre f r * f r - pre U r * U r = (pre f r - pre U r) * f r + pre U r * (f r - U r) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_))
    · exact (mul_le_mul h2 h3 (norm_nonneg _) ((norm_nonneg _).trans h2)).trans (le_of_eq (mul_one _))
    · exact (mul_le_mul h1 h5 (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

/-- Blocks of a product of factors with blocks at scale one. -/
theorem hasBlock_list_prod_one {S : ℕ} {f : ℕ → Op V q} {l : List ℕ} (h : ∀ k ∈ l, HasBlock S S 1 (f k)) :
    HasBlock (l.length * S) (l.length * S) 1 (l.map f).prod := by
  have h1 := HasBlock.list_prod (l := l) (D := fun _ => S) (W := fun _ => S) (β := fun _ => 1) (B := f) h
  simpa using h1

/-- A cost bound in the form of the polynomial statements. -/
theorem cost_le {C₂ K₂ X D : ℕ} (hX : 1 ≤ X) (h : D ≤ X ^ 2 ∨ D ≤ C₂ * (3 * X ^ 3) ^ K₂) :
    D ≤ (C₂ * 3 ^ K₂ + 1) * X ^ (3 * K₂ + 2) := by
  have h1 : X ^ 2 ≤ X ^ (3 * K₂ + 2) := Nat.pow_le_pow_right hX (by omega)
  have h2 : X ^ (3 * K₂) ≤ X ^ (3 * K₂ + 2) := Nat.pow_le_pow_right hX (by omega)
  rcases h with h | h
  · exact h.trans (h1.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · refine h.trans ?_
    rw [mul_pow, ← pow_mul, ← mul_assoc]
    exact (Nat.mul_le_mul_left _ h2).trans (Nat.mul_le_mul_right _ (by omega))

end Product

/-- **Products of contractions whose defects have blocks.** If `r` factors have blocks at scale one, both of
their defects have blocks at scale `s`, and they are within `ε k` of contractions `U k`, then the product has
a block at scale one, both defects of the product have blocks at scale `r s` (Section 19.3, the end of the
proof of Lemma 36), and the product is within `∑ ε k` of the product of the `U k`. The constants depend only
on `q`. -/
theorem prod_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (S r : ℕ) (s : ℝ) (f U : ℕ → Op V q) (ε : ℕ → ℝ), 0 < s → 0 < r →
    (∀ k < r, HasBlock S S 1 (f k) ∧ HasBlock S S s (1 - f k * (f k)ᴴ) ∧
      HasBlock S S s (1 - (f k)ᴴ * f k) ∧ ‖U k‖ ≤ 1 ∧ ‖f k - U k‖ ≤ ε k) →
    HasBlock (C * (Fintype.card V + r + S + 1) ^ K) (C * (Fintype.card V + r + S + 1) ^ K) 1 (pre f r) ∧
    HasBlock (C * (Fintype.card V + r + S + 1) ^ K) (C * (Fintype.card V + r + S + 1) ^ K) (r * s)
      (1 - pre f r * (pre f r)ᴴ) ∧
    HasBlock (C * (Fintype.card V + r + S + 1) ^ K) (C * (Fintype.card V + r + S + 1) ^ K) (r * s)
      (1 - (pre f r)ᴴ * pre f r) ∧
    ‖pre f r - pre U r‖ ≤ ∑ k ∈ range r, ε k := by
  obtain ⟨C₂, K₂, hsum⟩ := HasBlock.sum_poly.{u, 0} q hq
  refine ⟨C₂ * 3 ^ K₂ + 1, 3 * K₂ + 2, fun V _ _ S r s f U ε hs hr h => ?_⟩
  set X := Fintype.card V + r + S + 1 with hX
  have hX1 : 1 ≤ X := by omega
  -- blocks of the partial products
  have hpre : ∀ k ≤ r, HasBlock (k * S) (k * S) 1 (pre f k) := fun k hk => by
    have h1 := hasBlock_list_prod_one (S := S) (f := f) (l := List.range k)
      fun i hi => (h i (by have := List.mem_range.mp hi; omega)).1
    rwa [List.length_range] at h1
  have hsuf : ∀ k < r, HasBlock (r * S) (r * S) 1 (suf f k r) := fun k hk => by
    have h1 := hasBlock_list_prod_one (S := S) (f := f) (l := List.range' (k + 1) (r - (k + 1)))
      fun i hi => (h i (by rw [List.mem_range'_1] at hi; omega)).1
    rw [List.length_range'] at h1
    exact h1.mono (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
  -- the cost of the sums
  have hcard : Fintype.card V + Fintype.card (Fin r) + ∑ _i : Fin r, (2 * r + 1) * S + 1 ≤ 3 * X ^ 3 := by
    rw [Fintype.card_fin, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h1 : r * ((2 * r + 1) * S) ≤ 2 * X ^ 3 := by
      have h2 : r ≤ X := by omega
      have h3 : 2 * r + 1 ≤ 2 * X := by omega
      have h4 : S ≤ X := by omega
      calc r * ((2 * r + 1) * S) ≤ X * ((2 * X) * X) :=
            Nat.mul_le_mul h2 (Nat.mul_le_mul h3 h4)
        _ = 2 * X ^ 3 := by ring
    have h5 : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
    omega
  have hsum' : ∀ (B : ℕ → Op V q), (∀ k < r, HasBlock ((2 * r + 1) * S) ((2 * r + 1) * S) s (B k)) →
      HasBlock ((C₂ * 3 ^ K₂ + 1) * X ^ (3 * K₂ + 2)) ((C₂ * 3 ^ K₂ + 1) * X ^ (3 * K₂ + 2)) (r * s)
        (∑ k ∈ range r, B k) := fun B hB => by
    have h1 := hsum V (Fin r) (fun _ => (2 * r + 1) * S) (fun _ => s) (fun i => B i) (fun _ => 1) (r * s)
      (fun i => hB i i.2) (by positivity) (by simp)
    simp only [one_smul] at h1
    rw [← Fin.sum_univ_eq_sum_range B]
    have h2 := cost_le (C₂ := C₂) (K₂ := K₂) hX1
      (Or.inr (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_left hcard K₂)))
    exact h1.mono h2 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := cost_le (C₂ := C₂) (K₂ := K₂) (D := r * S) hX1 (Or.inl (by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)))
    exact (hpre r le_rfl).mono h1 h1
  · rw [one_sub_pre_mul]
    refine hsum' _ fun k hk => ?_
    have h1 := ((hpre k hk.le).mul (h k hk).2.1).mul (hpre k hk.le).conjTranspose
    rw [one_mul, mul_one] at h1
    have h2 : k * S + S + k * S ≤ (2 * r + 1) * S := by nlinarith
    exact h1.mono h2 h2
  · rw [one_sub_pre_conj_mul]
    refine hsum' _ fun k hk => ?_
    have h1 := ((hsuf k hk).conjTranspose.mul (h k hk).2.2.1).mul (hsuf k hk)
    rw [one_mul, mul_one] at h1
    have h2 : r * S + S + r * S = (2 * r + 1) * S := by ring
    rw [h2] at h1
    exact h1
  · exact (norm_pre_sub_le (fun k hk => (h k hk).1.norm_le) (fun k hk => (h k hk).2.2.2.1)
      fun k hk => (h k hk).2.2.2.2).2

/-- The cost of the symmetrized generator. -/
def symCost (q v T : ℕ) : ℕ := sumDepth q 2 (v + T) (T + T) + T + 2

/-- The cost of the contraction for one exponential, before the final bound. -/
def expCost (q C₁ K₁ C₄ K₄ v T r m : ℕ) : ℕ :=
  C₄ * (v + r + pieceCost q C₁ K₁ v (symCost q v T) m + 1) ^ K₄ + 1

theorem polyBound_expCost (q C₁ K₁ C₄ K₄ : ℕ) :
    Blocks.PolyBound (fun p : ℕ × ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2.1 + p.2.2.2)
      (fun p => expCost q C₁ K₁ C₄ K₄ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  set s := fun p : ℕ × ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2.1 + p.2.2.2
  have hv : Blocks.PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
  have hT : Blocks.PolyBound s fun p => p.2.1 := .of_le fun p => by simp only [s]; omega
  have hr : Blocks.PolyBound s fun p => p.2.2.1 := .of_le fun p => by simp only [s]; omega
  have hm : Blocks.PolyBound s fun p => p.2.2.2 := .of_le fun p => by simp only [s]; omega
  have hsum : ∀ {f g : ℕ × ℕ × ℕ × ℕ → ℕ}, Blocks.PolyBound s f → Blocks.PolyBound s g →
      Blocks.PolyBound s fun p => sumDepth q 2 (f p) (g p) := fun hf hg =>
    (Blocks.PolyBound.const _).add (hg.mul ((hf.add (.const 1)).mul (.const _)))
  have hS₀ : Blocks.PolyBound s fun p => symCost q p.1 p.2.1 :=
    ((hsum (hv.add hT) (hT.add hT)).add hT).add (.const 2)
  have hS₁ : Blocks.PolyBound s fun p => C₁ * (p.1 + symCost q p.1 p.2.1 + (p.2.2.2 + 1) + 1) ^ K₁ :=
    (Blocks.PolyBound.const _).mul ((((hv.add hS₀).add (hm.add (.const 1))).add (.const 1)).pow _)
  have hS₃ : Blocks.PolyBound s fun p =>
      C₁ * (p.1 + symCost q p.1 p.2.1 + (2 * p.2.2.2 + 1) + 1) ^ K₁ :=
    (Blocks.PolyBound.const _).mul
      ((((hv.add hS₀).add (((Blocks.PolyBound.const 2).mul hm).add (.const 1))).add (.const 1)).pow _)
  have hpc : Blocks.PolyBound s fun p => pieceCost q C₁ K₁ p.1 (symCost q p.1 p.2.1) p.2.2.2 := by
    have h1 := ((((Blocks.PolyBound.const 3).mul hS₁).add ((Blocks.PolyBound.const 2).mul
      (((Blocks.PolyBound.const 2).mul (hS₁.pow 2)).add (.const 1)))).add (.const 1)).add (hS₁.add (.const 2))
    have h2 := (hsum (hv.add ((Blocks.PolyBound.const 3).mul hS₃)) ((Blocks.PolyBound.const 5).mul hS₃)).add
      (.const 1)
    exact (h1.add h2).add (((Blocks.PolyBound.const 3).mul hS₃).add (.const 3))
  exact ((Blocks.PolyBound.const _).mul ((((hv.add hr).add hpc).add (.const 1)).pow _)).add (.const 1)

section Exp
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- **Symmetrization of the generator.** A Hermitian operator with a block up to the error `η` is within `η`
of a Hermitian operator with a block at the same scale. -/
theorem exists_symmetrized (hq : 2 ≤ q) {T : ℕ} {η α : ℝ} {A : Op V q} (hA : A.IsHermitian)
    (h : NearBlock T η α A) : ∃ B : Op V q, B.IsHermitian ∧
      HasBlock (symCost q (Fintype.card V) T) (symCost q (Fintype.card V) T) α B ∧ ‖B - A‖ ≤ η := by
  obtain ⟨B₀, hB₀, hd⟩ := h
  have hc : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  refine ⟨((1 / 2 : ℝ) : ℂ) • (B₀ + B₀ᴴ), ?_, ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, hc, add_comm]
  · have h1 := (hB₀.add hq hB₀.conjTranspose).smul_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [max_self, show (1 / 2 : ℝ) * (α + α) = α by ring] at h1
    exact h1.mono (by unfold symCost; omega) (by unfold symCost; omega)
  · have e : ((1 / 2 : ℝ) : ℂ) • (B₀ + B₀ᴴ) - A = ((1 / 2 : ℝ) : ℂ) • ((B₀ - A) + (B₀ - A)ᴴ) := by
      rw [conjTranspose_sub, hA.eq]
      have e1 : B₀ - A + (B₀ᴴ - A) = (B₀ + B₀ᴴ) - (2 : ℂ) • A := by rw [two_smul]; abel
      rw [e1, smul_sub, smul_smul, show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by norm_num, one_smul]
    rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 := (norm_add_le (B₀ - A) (B₀ - A)ᴴ).trans (add_le_add hd
      ((Matrix.l2_opNorm_conjTranspose _).trans_le hd))
    linarith

theorem norm_le_one_of_mem_unitary {U : Op V q} (hU : U ∈ unitary (Op V q)) : ‖U‖ ≤ 1 := by
  have h := (Unitary.mem_iff.mp hU).1
  rw [star_eq_conjTranspose] at h
  exact norm_isometry_le h

theorem pre_const (X : Op V q) (r : ℕ) : pre (fun _ => X) r = X ^ r := by
  rw [pre, List.map_const', List.length_range, List.prod_replicate]

end Exp


/-- The cost of a product with the parameter `Y ≥ 1`. -/
theorem cost_ceil_le {C₀ K₀ C₅ K₅ v f : ℕ} {Y Y₀ : ℝ} (hY₀ : 1 ≤ Y₀) (hY : Y₀ ≤ Y) (hv : (v : ℝ) ≤ Y)
    (hf : (f : ℝ) ≤ Y) :
    C₅ * (v + f + ⌈(C₀ : ℝ) * Y₀ ^ K₀⌉₊ + 1) ^ K₅ ≤
      ⌈((C₅ * (C₀ + 4) ^ K₅ : ℕ) : ℝ) * Y ^ (max K₀ 1 * K₅)⌉₊ := by
  have hY1 : 1 ≤ Y := hY₀.trans hY
  have h1 : (⌈(C₀ : ℝ) * Y₀ ^ K₀⌉₊ : ℝ) ≤ C₀ * Y ^ max K₀ 1 + 1 := by
    have h2 := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ C₀ * Y₀ ^ K₀ by positivity)).le
    have h3 : Y₀ ^ K₀ ≤ Y ^ max K₀ 1 :=
      (pow_le_pow_left₀ (by linarith) hY K₀).trans (pow_le_pow_right₀ hY1 (le_max_left _ _))
    have h4 : (C₀ : ℝ) * Y₀ ^ K₀ ≤ C₀ * Y ^ max K₀ 1 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    linarith
  have h5 : Y ≤ Y ^ max K₀ 1 := le_self_pow₀ hY1 (by omega)
  have h6 : (1 : ℝ) ≤ Y ^ max K₀ 1 := one_le_pow₀ hY1
  have h7 : ((v + f + ⌈(C₀ : ℝ) * Y₀ ^ K₀⌉₊ + 1 : ℕ) : ℝ) ≤ (C₀ + 4) * Y ^ max K₀ 1 := by
    push_cast
    nlinarith
  have h8 : ((C₅ * (v + f + ⌈(C₀ : ℝ) * Y₀ ^ K₀⌉₊ + 1) ^ K₅ : ℕ) : ℝ) ≤
      ((C₅ * (C₀ + 4) ^ K₅ : ℕ) : ℝ) * Y ^ (max K₀ 1 * K₅) := by
    push_cast
    rw [pow_mul, mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ K₅) (Nat.cast_nonneg _)
    exact_mod_cast h7
  exact_mod_cast h8.trans (Nat.le_ceil _)


end InverseBlocks

open InverseBlocks

/-- **Lemma 36 for one exponential.** Let `A` be Hermitian, with a block at scale `α` and cost `T` up to the
error `η`. For every time `t` and every accuracy `δ ∈ (0, 1]` there is a contraction `T'` with an exact block
at scale one such that `‖T' - e^{i t A}‖ ≤ δ + |t| η`, and both defects `1 - T' T'†` and `1 - T'† T'` have
exact blocks at scale `δ`. The cost is polynomial in `1 + α |t|`, in `T + |V| + 1` and in `1 + log (1 / δ)`,
and the constants depend only on `q`. -/
theorem exp_contraction_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) [Fintype V]
    [DecidableEq V] (T : ℕ) (α η : ℝ) (A : Op V q), A.IsHermitian → NearBlock T η α A →
    ∀ t δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ T' : Op V q,
      HasBlock ⌈C * ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊
        ⌈C * ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊ 1 T' ∧
      ‖T' - NormedSpace.exp ((Complex.I * t) • A)‖ ≤ δ + |t| * η ∧
      HasBlock ⌈C * ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊
        ⌈C * ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊ δ (1 - T' * T'ᴴ) ∧
      HasBlock ⌈C * ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊
        ⌈C * ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊ δ (1 - T'ᴴ * T') := by
  obtain ⟨C₁, K₁, hP⟩ := HasBlock.powerSum_poly.{u} q hq
  obtain ⟨C₄, K₄, hprod⟩ := prod_poly.{u} q hq
  obtain ⟨C', K', hCK⟩ := polyBound_expCost q C₁ K₁ C₄ K₄
  refine ⟨C' * 140 ^ K', K', fun V _ _ T α η A hA h t δ hδ hδ1 => ?_⟩
  obtain ⟨B, hBh, hB, hBA⟩ := exists_symmetrized hq hA h
  have hα : 0 ≤ α := hB.pos.le
  set a := α * |t| with ha
  have ha0 : 0 ≤ a := mul_nonneg hα (abs_nonneg t)
  set r := ⌈4 * a⌉₊ + 1 with hr
  set τ := t / r with hτdef
  set m := ⌈Real.log (22 * (r : ℝ) / δ)⌉₊ with hm
  have hr0 : (0 : ℝ) < r := by positivity
  have hτ : α * |τ| ≤ 1 / 4 := by
    rw [hτdef, abs_div, abs_of_pos hr0, ← mul_div_assoc, div_le_iff₀ hr0]
    have : 4 * a ≤ r := by rw [hr]; push_cast; linarith [Nat.le_ceil (4 * a)]
    linarith
  obtain ⟨hT₁, hT₁U, hD₁, hD₁'⟩ := piece hq hBh hB.norm_le (hP V _ α B hB) hτ m
  set T₁ := Polynomial.aeval B (tripleP τ m)
  set Sp := pieceCost q C₁ K₁ (Fintype.card V) (symCost q (Fintype.card V) T) m
  set U := NormedSpace.exp ((Complex.I * τ) • B)
  have hU := norm_le_one_of_mem_unitary (exp_I_smul_mem_unitary hBh τ)
  obtain ⟨hF, hFD, hFD', hFU⟩ := hprod V Sp r ((1 / 4) ^ m) (fun _ => T₁) (fun _ => U)
    (fun _ => 10 * (1 / 4) ^ (m + 1)) (by positivity) (by omega) fun _ _ => ⟨hT₁, hD₁, hD₁', hU, hT₁U⟩
  -- the scale and the error
  have htaylor := Blocks.taylor_bound hr0 hδ
  rw [← hm] at htaylor
  have hscale : (r : ℝ) * (1 / 4) ^ m ≤ δ := by
    have : (0 : ℝ) ≤ (r : ℝ) * (1 / 4) ^ m := by positivity
    linarith
  have hpow : pre (fun _ => U) r = NormedSpace.exp ((Complex.I * t) • B) := by
    rw [pre_const, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 2
    have : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    rw [hτdef, Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp
  -- the cost
  have hcost := hCK (Fintype.card V, T, r, m)
  have hM : (1 : ℝ) ≤ T + Fintype.card V + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) T, Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have hpar := Blocks.parameter_bound ha0 hδ hδ1 hM
  rw [← hr, ← hm] at hpar
  set Pm := (1 + a) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ)) with hPm
  have hb : ((expCost q C₁ K₁ C₄ K₄ (Fintype.card V) T r m : ℕ) : ℝ) ≤
      ((C' * 140 ^ K' : ℕ) : ℝ) * Pm ^ K' := by
    have h1 : ((expCost q C₁ K₁ C₄ K₄ (Fintype.card V) T r m : ℕ) : ℝ) ≤
        (C' : ℝ) * ((Fintype.card V + T + r + m : ℕ) + 1 : ℝ) ^ K' := by exact_mod_cast hcost
    refine h1.trans ?_
    push_cast
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ K') (Nat.cast_nonneg C')
    linarith
  have hN := hb.trans (Nat.le_ceil _)
  have hN' : expCost q C₁ K₁ C₄ K₄ (Fintype.card V) T r m ≤
      ⌈((C' * 140 ^ K' : ℕ) : ℝ) * Pm ^ K'⌉₊ := by exact_mod_cast hN
  have hle : C₄ * (Fintype.card V + r + Sp + 1) ^ K₄ ≤ ⌈((C' * 140 ^ K' : ℕ) : ℝ) * Pm ^ K'⌉₊ :=
    (Nat.le_succ _).trans hN'
  refine ⟨pre (fun _ => T₁) r, hF.mono hle hle, ?_, (hFD.mono_scale hq hscale).mono hN' hN',
    (hFD'.mono_scale hq hscale).mono hN' hN'⟩
  -- the error
  rw [hpow] at hFU
  have h2 : ∑ k ∈ range r, (10 : ℝ) * (1 / 4) ^ (m + 1) ≤ δ := by
    rw [sum_const, card_range, nsmul_eq_mul]
    have : (r : ℝ) * (10 * (1 / 4) ^ (m + 1)) = (10 / 4) * (r * (1 / 4) ^ m) := by ring
    rw [this]
    have h3 : (0 : ℝ) ≤ r * (1 / 4) ^ m := by positivity
    linarith
  have h4 := BlockRegisters.norm_exp_sub_exp_le hBh hA t
  calc ‖pre (fun _ => T₁) r - NormedSpace.exp ((Complex.I * t) • A)‖
      ≤ ‖pre (fun _ => T₁) r - NormedSpace.exp ((Complex.I * t) • B)‖ +
        ‖NormedSpace.exp ((Complex.I * t) • B) - NormedSpace.exp ((Complex.I * t) • A)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ + |t| * η := add_le_add (hFU.trans h2) (h4.trans (mul_le_mul_of_nonneg_left hBA (abs_nonneg t)))

/-- **Lemma 36 (A contraction with an explicit small defect), Section 19.3.** Let `A j` for `j < f` be
Hermitian, each with a block at scale `α` and cost `T` up to the error `η`, and let `|t j| ≤ t₀`. For every
accuracy `δ ∈ (0, 1]` there is a contraction `T'` with an exact block at scale one that is within
`δ + η ∑ |t j|` of the product of the unitaries `e^{i t j A j}`, and both defects `1 - T' T'†` and
`1 - T'† T'` have exact blocks at scale `δ`. The cost is polynomial in `1 + α t₀`, in the number `f` of
factors, in `T + |V| + 1` and in `1 + log (1 / δ)`, with constants that depend only on `q`. -/
theorem contraction_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) [Fintype V]
    [DecidableEq V] (T : ℕ) (α η t₀ δ : ℝ) (f : ℕ) (A : ℕ → Op V q) (t : ℕ → ℝ), 0 < f →
    (∀ j < f, (A j).IsHermitian ∧ NearBlock T η α (A j) ∧ |t j| ≤ t₀) → 0 < δ → δ ≤ 1 →
    ∃ T' : Op V q,
      HasBlock ⌈C * ((1 + α * t₀) * f * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊
        ⌈C * ((1 + α * t₀) * f * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊ 1 T' ∧
      ‖T' - ((List.range f).map fun j => NormedSpace.exp ((Complex.I * t j) • A j)).prod‖ ≤
        δ + (∑ j ∈ range f, |t j|) * η ∧
      HasBlock ⌈C * ((1 + α * t₀) * f * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊
        ⌈C * ((1 + α * t₀) * f * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊ δ
        (1 - T' * T'ᴴ) ∧
      HasBlock ⌈C * ((1 + α * t₀) * f * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊
        ⌈C * ((1 + α * t₀) * f * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊ δ
        (1 - T'ᴴ * T') := by
  obtain ⟨C₀, K₀, hexp⟩ := exp_contraction_poly.{u} q hq
  obtain ⟨C₅, K₅, hprod⟩ := prod_poly.{u} q hq
  refine ⟨C₅ * (C₀ + 4) ^ K₅, max K₀ 1 * K₅, fun V _ _ T α η t₀ δ f A t hf h hδ hδ1 => ?_⟩
  have hα : 0 ≤ α := by
    obtain ⟨B, hB, -⟩ := (h 0 hf).2.1
    exact hB.pos.le
  have ht₀ : 0 ≤ t₀ := (abs_nonneg _).trans (h 0 hf).2.2
  have hf1 : (1 : ℝ) ≤ f := by exact_mod_cast hf
  set δ' := δ / f with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 := (div_le_self hδ.le hf1).trans hδ1
  set L := Real.log (1 / δ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  set Y₀ := (1 + α * t₀) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ')) with hY₀
  set Y := (1 + α * t₀) * f * (T + Fintype.card V + 1) * (1 + L) with hY
  -- the accuracy of the factors
  have hlog : 1 + Real.log (1 / δ') ≤ f * (1 + L) := by
    have e : Real.log (1 / δ') = Real.log f + L := by
      rw [hδ', one_div_div, Real.log_div (by positivity) hδ.ne', hL, one_div, Real.log_inv]
      ring
    rw [e]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < f by linarith)
    nlinarith
  have hM : (1 : ℝ) ≤ T + Fintype.card V + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) T, Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have hlog0 : 0 ≤ Real.log (1 / δ') := Real.log_nonneg (by rw [le_div_iff₀ hδ'0]; linarith)
  have hY₀1 : 1 ≤ Y₀ := by
    have h1 : (1 : ℝ) ≤ 1 + α * t₀ := by nlinarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Y₀ := mul_le_mul (mul_le_mul h1 hM zero_le_one (by linarith)) (by linarith) zero_le_one
          (by positivity)
  have hY₀Y : Y₀ ≤ Y := by
    rw [hY₀, hY]
    have h1 : 0 ≤ (1 + α * t₀) * (T + Fintype.card V + 1) := by positivity
    calc (1 + α * t₀) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ'))
        ≤ (1 + α * t₀) * (T + Fintype.card V + 1) * (f * (1 + L)) := mul_le_mul_of_nonneg_left hlog h1
      _ = _ := by ring
  -- the factors
  have key : ∀ j : ℕ, ∃ T' : Op V q, j < f →
      HasBlock ⌈(C₀ : ℝ) * Y₀ ^ K₀⌉₊ ⌈(C₀ : ℝ) * Y₀ ^ K₀⌉₊ 1 T' ∧
      HasBlock ⌈(C₀ : ℝ) * Y₀ ^ K₀⌉₊ ⌈(C₀ : ℝ) * Y₀ ^ K₀⌉₊ δ' (1 - T' * T'ᴴ) ∧
      HasBlock ⌈(C₀ : ℝ) * Y₀ ^ K₀⌉₊ ⌈(C₀ : ℝ) * Y₀ ^ K₀⌉₊ δ' (1 - T'ᴴ * T') ∧
      ‖NormedSpace.exp ((Complex.I * t j) • A j)‖ ≤ 1 ∧
      ‖T' - NormedSpace.exp ((Complex.I * t j) • A j)‖ ≤ δ' + |t j| * η := by
    intro j
    by_cases hj : j < f
    · obtain ⟨hA, hN, ht⟩ := h j hj
      obtain ⟨T', h1, h2, h3, h4⟩ := hexp V T α η (A j) hA hN (t j) δ' hδ'0 hδ'1
      have hle : ⌈(C₀ : ℝ) * ((1 + α * |t j|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ'))) ^ K₀⌉₊ ≤
          ⌈(C₀ : ℝ) * Y₀ ^ K₀⌉₊ := by
        refine Nat.ceil_mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ K₀)
          (Nat.cast_nonneg _))
        rw [hY₀]
        have h5 : 1 + α * |t j| ≤ 1 + α * t₀ := by nlinarith
        have h6 : 0 ≤ (T + Fintype.card V + 1 : ℝ) * (1 + Real.log (1 / δ')) := by positivity
        nlinarith
      exact ⟨T', fun _ => ⟨h1.mono hle hle, h3.mono hle hle, h4.mono hle hle,
        norm_le_one_of_mem_unitary (exp_I_smul_mem_unitary hA _), h2⟩⟩
    · exact ⟨1, fun h' => absurd h' hj⟩
  choose F hF using key
  obtain ⟨g1, g2, g3, g4⟩ := hprod V ⌈(C₀ : ℝ) * Y₀ ^ K₀⌉₊ f δ' F
    (fun j => NormedSpace.exp ((Complex.I * t j) • A j)) (fun j => δ' + |t j| * η) hδ'0 hf
    fun k hk => hF k hk
  have hYf : (f : ℝ) * (T + Fintype.card V + 1) ≤ Y := by
    rw [hY]
    have h1 : (1 : ℝ) ≤ 1 + α * t₀ := by nlinarith
    have h2 : (0 : ℝ) ≤ f * (T + Fintype.card V + 1) := by positivity
    calc (f : ℝ) * (T + Fintype.card V + 1) = 1 * f * (T + Fintype.card V + 1) * 1 := by ring
      _ ≤ (1 + α * t₀) * f * (T + Fintype.card V + 1) * (1 + L) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
            (by positivity)) (by linarith) zero_le_one (by positivity)
  have hcost := cost_ceil_le (C₀ := C₀) (K₀ := K₀) (C₅ := C₅) (K₅ := K₅) (v := Fintype.card V) (f := f)
    hY₀1 hY₀Y (by nlinarith [Nat.cast_nonneg (α := ℝ) T]) (by nlinarith [Nat.cast_nonneg (α := ℝ) T])
  have hfδ : (f : ℝ) * δ' = δ := by rw [hδ']; field_simp
  rw [hfδ] at g2 g3
  refine ⟨pre F f, g1.mono hcost hcost, ?_, g2.mono hcost hcost, g3.mono hcost hcost⟩
  refine g4.trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hfδ, sum_mul]

/-- **Lemma 36 in the form of the paper.** Let `A` be Hermitian, with a block at scale `α` and cost `T` up to
the error `η`. For every `N` there is a contraction `T'` with an exact block at scale one and
`‖T' - e^{-i A}‖ ≤ e^{-N} + η`, Eq. (507), such that both defects `1 - T' T'†` and `1 - T'† T'` have exact
blocks at scale `e^{-N}`. The cost is polynomial in `1 + α`, in `T + |V| + 1` and in `N + 1`, with constants
that depend only on `q`. -/
theorem exists_finite_contraction (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) [Fintype V]
    [DecidableEq V] (T : ℕ) (α η : ℝ) (A : Op V q), A.IsHermitian → NearBlock T η α A → ∀ N : ℕ,
    ∃ T' : Op V q,
      HasBlock ⌈C * ((1 + α) * (T + Fintype.card V + 1) * (N + 1)) ^ K⌉₊
        ⌈C * ((1 + α) * (T + Fintype.card V + 1) * (N + 1)) ^ K⌉₊ 1 T' ∧
      ‖T' - NormedSpace.exp (-(Complex.I • A))‖ ≤ Real.exp (-N) + η ∧
      HasBlock ⌈C * ((1 + α) * (T + Fintype.card V + 1) * (N + 1)) ^ K⌉₊
        ⌈C * ((1 + α) * (T + Fintype.card V + 1) * (N + 1)) ^ K⌉₊ (Real.exp (-N)) (1 - T' * T'ᴴ) ∧
      HasBlock ⌈C * ((1 + α) * (T + Fintype.card V + 1) * (N + 1)) ^ K⌉₊
        ⌈C * ((1 + α) * (T + Fintype.card V + 1) * (N + 1)) ^ K⌉₊ (Real.exp (-N)) (1 - T'ᴴ * T') := by
  obtain ⟨C, K, h⟩ := exp_contraction_poly.{u} q hq
  refine ⟨C, K, fun V _ _ T α η A hA hN N => ?_⟩
  have hδ : 0 < Real.exp (-N) := Real.exp_pos _
  have hδ1 : Real.exp (-N) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
  obtain ⟨T', h1, h2, h3, h4⟩ := h V T α η A hA hN (-1) (Real.exp (-N)) hδ hδ1
  have e1 : Real.log (1 / Real.exp (-N)) = N := by rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  have e2 : (Complex.I * ((-1 : ℝ) : ℂ)) • A = -(Complex.I • A) := by
    rw [Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one, neg_smul]
  have e3 : (1 + α * |(-1 : ℝ)|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / Real.exp (-N))) =
      (1 + α) * (T + Fintype.card V + 1) * (N + 1) := by
    rw [e1, abs_neg, abs_one, mul_one, add_comm (1 : ℝ) N]
  rw [e3] at h1 h3 h4
  rw [e2, abs_neg, abs_one, one_mul] at h2
  exact ⟨T', h1, h2, h3, h4⟩

end GibbsDepth
