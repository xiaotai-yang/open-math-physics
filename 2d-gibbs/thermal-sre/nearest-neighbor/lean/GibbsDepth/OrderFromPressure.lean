import GibbsDepth.OrderCriterion
import GibbsDepth.LinkedOperations
import GibbsDepth.Registers
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# Relative order from a comparison of pressures (Sections 15.1, 16.3 and 16.4)

A cut separates the outside copies `o` from the inside `ι`. An inside amplitude `M` and the boundary
product `G` on `o × ι` give the weight `Q(M) = Tr_in[(1 ⊗ M† M) G G†] / Tr M† M` on the outside, Eq. (364).
This file turns a comparison of two pressures into a comparison of such weights in relative order. It
contains no geometry.

A density `ζ` on the outside gives the inside test `N(ζ) = Tr_out[(ζ ⊗ 1) G G†]`, and
`Tr Q(M) ζ = Tr M† M N(ζ) / Tr M† M`. For a regular amplitude `M = c U e^{-K/2} E` this is the ratio of the
partition functions of `K - B(K, N(ζ))` and `K`, up to a small relative error. Hence the sign of
`Tr Q(M) (Z₁ - Z₂)` is a comparison of the pressures of `K - B₁ - log z₁` and `K - B₂ - log z₂`, and the
order criterion applies. The index `1` stands for the plus sign of the paper, and `2` for the minus sign.

## Definitions

* `outsideWeight G M` is `Q(M)`, and `insideTest G ζ` is `N(ζ)`, Eqs. (364) and (368).
* `testLog G K ζ = log (S N(ζ) S)` with `S = e^{-K/2}`, and
  `pressureCorrection G K ζ = log (S N(ζ) S) + K`, Eq. (269).
* `RegularFor G K ε M`: the amplitude `M` is `c U e^{-K/2} E` with `E` close to one, also after the
  similarity by `G`.
* `twoSided eo ei G₁ G₂` is a product of boundary products on the two sides of a corridor. `onStrips`,
  `stripMarginal` and `PosProductSum` are products on the two inside strips, the reduction to these
  strips, and positive combinations of products. `StripsLE` is the premise (394).

## Results

* `exists_boundaryTest`, `testLog_eq`: the tests `N(ζ)` are boundary tests in the sense of Section 12.3.
  So Proposition 9 and Lemma 18 apply to `pressureCorrection`: `norm_pressureCorrection_sub_le`,
  `norm_pressureCorrection_commutator_le` and `norm_pressureCorrection_le`.
* `abs_log_outsideWeight_sub_le`: Eqs. (270) and (369), with the error `12 ε`.
* `pressure_le_of_weight_le`, `weight_le_of_pressure_le`, `pressure_sub_smul_one`: Eq. (393).
* `OrderFromPressure.of_normalized_tests`: it suffices to consider normalized tests with bounded
  logarithms of their weights, Eq. (370).
* `order_of_replacements`, `order_of_replacements_of_bounded`: the disk, Section 16.3. A comparison of
  pressures for a compact family of replacements gives a positive combination of their weights.
  `order_of_family_of_bounded` is the version for an arbitrary family. It needs neither compactness nor
  continuity, so it is not necessary to show that the cone of the replacements is closed.
* `ptrace2_onStrips`: Eq. (394). `order_of_products`, `order_of_products_of_bounded`: the corridor,
  Section 16.4. The weight is close to a positive combination of products on the two outside strips.
* `trace_exp_le_of_stripsLE`, `trace_exp_mul_insideTest`, `pressure_le_of_stripsLE`: Eqs. (395) and (396)
  for Hamiltonians with separate fields. `posProductSum_onArms` is the statement on their marginal, and
  `order_of_fields` combines them with the order criterion.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

open PolarLog Reg LinkedOperations

variable {o ι : Type*} [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]

/-! ### Weights, tests and corrections -/

/-- The normalized weight `Q(M)` of an inside amplitude `M` on the outside copies, Eq. (364). -/
def outsideWeight (G : Matrix (o × ι) (o × ι) ℂ) (M : Matrix ι ι ℂ) : Matrix o o ℂ :=
  (trace (Mᴴ * M))⁻¹ • matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ (Mᴴ * M)) * (G * Gᴴ))

/-- The inside test `N(ζ) = Tr_out[(ζ ⊗ 1) G G†]` of a density `ζ` on the outside copies, Eq. (368). -/
def insideTest (G : Matrix (o × ι) (o × ι) ℂ) (ζ : Matrix o o ℂ) : Matrix ι ι ℂ :=
  matPtrace1 ((ζ ⊗ₖ (1 : Matrix ι ι ℂ)) * (G * Gᴴ))

/-- The logarithm `J(K, ζ) = log (S N(ζ) S)` with `S = e^{-K/2}`. -/
def testLog (G : Matrix (o × ι) (o × ι) ℂ) (K : Matrix ι ι ℂ) (ζ : Matrix o o ℂ) : Matrix ι ι ℂ :=
  cfc Real.log (gibbsRoot K * insideTest G ζ * gibbsRoot K)

/-- The pressure correction `B(K, N(ζ)) = log (S N(ζ) S) + K`, Eq. (269). -/
def pressureCorrection (G : Matrix (o × ι) (o × ι) ℂ) (K : Matrix ι ι ℂ) (ζ : Matrix o o ℂ) :
    Matrix ι ι ℂ := testLog G K ζ + K

/-- The amplitude `M` is `ε`-regular for `K`: it is `c U e^{-K/2} E` with a unitary `U` and a factor `E`
that is close to the identity, also after the similarity with the boundary product `G`, Eq. (249). -/
def RegularFor (G : Matrix (o × ι) (o × ι) ℂ) (K : Matrix ι ι ℂ) (ε : ℝ) (M : Matrix ι ι ℂ) : Prop :=
  ∃ (c : ℂ) (U E : Matrix ι ι ℂ), c ≠ 0 ∧ U ∈ unitary (Matrix ι ι ℂ) ∧
    M = c • (U * gibbsRoot K * E) ∧ ‖G⁻¹ * ((1 : Matrix o o ℂ) ⊗ₖ (E - 1)) * G‖ ≤ ε ∧ ‖E - 1‖ ≤ ε

theorem RegularFor.mono {G : Matrix (o × ι) (o × ι) ℂ} {K M : Matrix ι ι ℂ} {ε ε' : ℝ}
    (h : RegularFor G K ε M) (hε : ε ≤ ε') : RegularFor G K ε' M := by
  obtain ⟨c, U, E, hc, hU, hM, h1, h2⟩ := h
  exact ⟨c, U, E, hc, hU, hM, h1.trans hε, h2.trans hε⟩

/-- The root `e^{-K/2}` is regular without error. It gives the weights (371). -/
theorem regularFor_gibbsRoot (G : Matrix (o × ι) (o × ι) ℂ) (K : Matrix ι ι ℂ) :
    RegularFor G K 0 (gibbsRoot K) :=
  ⟨1, 1, 1, one_ne_zero, one_mem _, by rw [one_smul, Matrix.one_mul, Matrix.mul_one],
    by rw [sub_self, kronecker_zero, Matrix.mul_zero, Matrix.zero_mul, norm_zero],
    by rw [sub_self, norm_zero]⟩

namespace OrderFromPressure

/-! ### Partial traces -/

omit [DecidableEq o] in
theorem trace_ptrace2_mul (X : Matrix (o × ι) (o × ι) ℂ) (A : Matrix o o ℂ) :
    trace (matPtrace2 X * A) = trace (X * (A ⊗ₖ (1 : Matrix ι ι ℂ))) := (trace_mul_matKron_left X A).symm

omit [DecidableEq ι] in
theorem trace_ptrace1_mul (X : Matrix (o × ι) (o × ι) ℂ) (B : Matrix ι ι ℂ) :
    trace (matPtrace1 X * B) = trace (X * ((1 : Matrix o o ℂ) ⊗ₖ B)) := (trace_mul_matKron_right X B).symm

/-- The outside weight and the inside test are dual to each other. -/
theorem trace_ptrace_mul_insideTest (G : Matrix (o × ι) (o × ι) ℂ) (X : Matrix ι ι ℂ) (ζ : Matrix o o ℂ) :
    trace (matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ X) * (G * Gᴴ)) * ζ) = trace (X * insideTest G ζ) := by
  have h := (out_inn_commute ζ X).eq
  rw [trace_ptrace2_mul, trace_mul_comm X, insideTest, trace_ptrace1_mul, trace_mul_comm,
    ← Matrix.mul_assoc, h, Matrix.mul_assoc, trace_mul_comm]

/-- **Eq. (369).** -/
theorem trace_outsideWeight_mul (G : Matrix (o × ι) (o × ι) ℂ) (M : Matrix ι ι ℂ) (ζ : Matrix o o ℂ) :
    trace (outsideWeight G M * ζ) = (trace (Mᴴ * M))⁻¹ * trace (Mᴴ * M * insideTest G ζ) := by
  rw [outsideWeight, Matrix.smul_mul, trace_smul, trace_ptrace_mul_insideTest, smul_eq_mul]

omit [DecidableEq ι] in
/-- The weight does not depend on the normalization of the amplitude. -/
theorem outsideWeight_smul (G : Matrix (o × ι) (o × ι) ℂ) {c : ℂ} (hc : c ≠ 0) (M : Matrix ι ι ℂ) :
    outsideWeight G (c • M) = outsideWeight G M := by
  have h : star c * c ≠ 0 := mul_ne_zero (star_ne_zero.mpr hc) hc
  have h1 : (c • M)ᴴ * (c • M) = (star c * c) • (Mᴴ * M) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2 : ∀ X : Matrix (o × ι) (o × ι) ℂ, matPtrace2 ((star c * c) • X) = (star c * c) • matPtrace2 X :=
    fun X => by ext i j; simp only [matPtrace2, Matrix.smul_apply, smul_eq_mul, mul_sum]
  rw [outsideWeight, outsideWeight, h1, kronecker_smul, Matrix.smul_mul, h2, trace_smul, smul_eq_mul,
    smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ h, one_mul]

/-! ### The Kraus matrices of the test -/

/-- The Kraus matrices `A e_k ⊗ 1` of the map `X ↦ Tr_out[(A A† ⊗ 1) X]`. -/
def rowKr (ι : Type*) [DecidableEq ι] (A : Matrix o o ℂ) (k : o) : Matrix (o × ι) ι ℂ :=
  fun p y => if p.2 = y then A p.1 k else 0

omit [Fintype o] [DecidableEq o] [Fintype ι] in
theorem rowKr_eq (A : Matrix o o ℂ) (k : o) :
    rowKr ι A k = (colKr ι A k).submatrix (Equiv.prodComm o ι) (Equiv.refl ι) := rfl

omit [DecidableEq o] in
theorem unitalMap_rowKr (A : Matrix o o ℂ) (X : Matrix (o × ι) (o × ι) ℂ) :
    unitalMap (rowKr ι A) X = matPtrace1 (((A * Aᴴ) ⊗ₖ (1 : Matrix ι ι ℂ)) * X) := by
  have h := unitalMap_colKr (o := ι) A (X.submatrix (Equiv.prodComm ι o) (Equiv.prodComm ι o))
  have h1 : unitalMap (rowKr ι A) X =
      unitalMap (colKr ι A) (X.submatrix (Equiv.prodComm ι o) (Equiv.prodComm ι o)) := by
    simp only [unitalMap, rowKr_eq]
    refine sum_congr rfl fun k _ => ?_
    have e : X = (X.submatrix (Equiv.prodComm ι o) (Equiv.prodComm ι o)).submatrix
        (Equiv.prodComm o ι) (Equiv.prodComm o ι) := rfl
    conv_lhs => rw [e]
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
    rfl
  rw [h1, h]
  ext i j
  simp only [matPtrace2, matPtrace1]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, ← (Equiv.prodComm o ι).sum_comp]
  refine sum_congr rfl fun p _ => ?_
  change (1 : Matrix ι ι ℂ) i p.2 * (A * Aᴴ) k p.1 * X p (k, j) =
    (A * Aᴴ) k p.1 * (1 : Matrix ι ι ℂ) i p.2 * X p (k, j)
  rw [mul_comm ((1 : Matrix ι ι ℂ) i p.2)]

theorem sum_rowKr {A : Matrix o o ℂ} (h : trace (A * Aᴴ) = 1) :
    ∑ k, (rowKr ι A k)ᴴ * rowKr ι A k = 1 := by
  rw [← sum_colKr (o := ι) h]
  refine sum_congr rfl fun k _ => ?_
  rw [rowKr_eq, conjTranspose_submatrix, submatrix_mul_equiv]
  rfl

/-- Operators on the inside are unchanged by the partial trace over the outside. -/
theorem unchanged_inn (A : Matrix o o ℂ) (C : Matrix ι ι ℂ) :
    Unchanged (rowKr ι A) ((1 : Matrix o o ℂ) ⊗ₖ C) C := by
  have key : ∀ (C : Matrix ι ι ℂ) k, ((1 : Matrix o o ℂ) ⊗ₖ C) * rowKr ι A k = rowKr ι A k * C := by
    intro C k
    have h := congrArg (fun Y => Y.submatrix (Equiv.prodComm o ι) (Equiv.refl ι)) (out_mul_colKr A C k)
    have e : (1 : Matrix o o ℂ) ⊗ₖ C =
        (C ⊗ₖ (1 : Matrix o o ℂ)).submatrix (Equiv.prodComm o ι) (Equiv.prodComm o ι) := by
      ext p q
      exact mul_comm _ _
    rw [rowKr_eq, e, submatrix_mul_equiv]
    exact h
  exact ⟨key C, fun k => by rw [inn_adj]; exact key Cᴴ k⟩

/-! ### Square root and logarithm of the test -/

theorem exists_factor {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    ∃ A : Matrix n n ℂ, A * Aᴴ = P :=
  ⟨hermFn hP.1 Real.sqrt, by rw [(hermFn_isHermitian hP.1 _).eq]; exact hermFn_sqrt_sq hP⟩

theorem posDef_mul_adj {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℂ} (hG : IsUnit G) :
    (G * Gᴴ).PosDef :=
  (posSemidef_self_mul_conjTranspose G).posDef_iff_isUnit.mpr (hG.mul (isUnit_adj hG))

end OrderFromPressure

open OrderFromPressure

variable {G : Matrix (o × ι) (o × ι) ℂ} {ζ : Matrix o o ℂ} {K M : Matrix ι ι ℂ} {ε Λ : ℝ}

omit [DecidableEq o] in
/-- The logarithm of a test is unique, so `testLog` is the matrix `J` of Proposition 9 for every square root
`R` of the test. -/
theorem testLog_eq {J R Ri : Matrix ι ι ℂ} (h : LogTest J K R Ri) (hR : R * R = insideTest G ζ) :
    testLog G K ζ = J := by
  rw [testLog, ← hR, ← h.rel, (posSemidef_exp h.hermJ).1.cfc_eq]
  have h1 := hermFn_log_exp h.hermJ
  rwa [hermFn_congr _ (posSemidef_exp h.hermJ).1 (hermFn_exp_eq_normedExp h.hermJ).symm] at h1

/-- The test of a density `ζ = A A†` is a boundary test in the sense of Section 12.3, with the Kraus matrices
`rowKr ι A`. All results on such tests apply to its root `R` and to `testLog G K ζ`. -/
theorem exists_boundaryTest (hG : IsUnit G) (hζ : IsDensity ζ) :
    ∃ (A : Matrix o o ℂ) (R : Matrix ι ι ℂ), ∑ k, (rowKr ι A k)ᴴ * rowKr ι A k = 1 ∧ R.PosDef ∧
      R * R = insideTest G ζ ∧ (∀ P, Commute P (insideTest G ζ) → Commute P R) ∧
      BoundaryTest (rowKr ι A) G G⁻¹ R R⁻¹ ∧
      ∀ K : Matrix ι ι ℂ, K.IsHermitian → LogTest (testLog G K ζ) K R R⁻¹ := by
  obtain ⟨A, hA⟩ := exists_factor hζ.psd
  have h1 : ∑ k, (rowKr ι A k)ᴴ * rowKr ι A k = 1 := sum_rowKr (by rw [hA, hζ.tr])
  have h2 : unitalMap (rowKr ι A) (G * Gᴴ) = insideTest G ζ := by rw [unitalMap_rowKr, hA]; rfl
  have hN : (insideTest G ζ).PosDef := h2 ▸ unitalMap_posDef h1 (posDef_mul_adj hG)
  have hRR : hermFn hN.1 Real.sqrt * hermFn hN.1 Real.sqrt = insideTest G ζ := hermFn_sqrt_sq hN.posSemidef
  have hR : (hermFn hN.1 Real.sqrt).PosDef :=
    hermFn_posDef hN.1 fun i => Real.sqrt_pos.mpr (hN.eigenvalues_pos i)
  refine ⟨A, hermFn hN.1 Real.sqrt, h1, hR, hRR, fun P hP => commute_hermFn hN.1 hP _,
    ⟨unit_mul_inv hG, by rw [hRR, h2], hR.1, unit_mul_inv hR.isUnit⟩, fun K hK => ?_⟩
  obtain ⟨J, hJ⟩ := exists_logTest hK hR
  rwa [testLog_eq hJ hRR]

theorem OrderFromPressure.cost_le {A : Matrix o o ℂ} {R : Matrix ι ι ℂ}
    (hB : BoundaryTest (rowKr ι A) G G⁻¹ R R⁻¹) (h1 : ∑ k, (rowKr ι A k)ᴴ * rowKr ι A k = 1)
    (nG : ‖G‖ ≤ Real.exp Λ) (nGi : ‖G⁻¹‖ ≤ Real.exp Λ) : ‖R‖ * ‖R⁻¹‖ ≤ Real.exp (2 * Λ) := by
  obtain ⟨n1, n2⟩ := root_norm_le hB h1
  calc ‖R‖ * ‖R⁻¹‖ ≤ Real.exp Λ * Real.exp Λ :=
        mul_le_mul (n1.trans nG) (n2.trans nGi) (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * Λ) := by rw [← Real.exp_add, two_mul]

theorem insideTest_posDef (hG : IsUnit G) (hζ : IsDensity ζ) : (insideTest G ζ).PosDef := by
  obtain ⟨A, R, -, hR, hRR, -, -⟩ := exists_boundaryTest hG hζ
  have h : insideTest G ζ = R * Rᴴ := by rw [hR.1.eq, hRR]
  rw [h]
  exact posDef_mul_adj hR.isUnit

theorem pressureCorrection_isHermitian (hG : IsUnit G) (hζ : IsDensity ζ) (hK : K.IsHermitian) :
    (pressureCorrection G K ζ).IsHermitian := by
  obtain ⟨A, R, -, -, -, -, -, h⟩ := exists_boundaryTest hG hζ
  exact (h K hK).hermJ.add hK

/-- **Eq. (271).** The correction is bounded by the logarithmic cost of the boundary product. -/
theorem norm_pressureCorrection_le (hG : IsUnit G) (hζ : IsDensity ζ) (hK : K.IsHermitian) (hΛ : 0 ≤ Λ)
    (nG : ‖G‖ ≤ Real.exp Λ) (nGi : ‖G⁻¹‖ ≤ Real.exp Λ) : ‖pressureCorrection G K ζ‖ ≤ 2 * Λ := by
  obtain ⟨A, R, h1, -, -, -, hB, h⟩ := exists_boundaryTest hG hζ
  obtain ⟨n1, n2⟩ := root_norm_le hB h1
  have h2 := (h K hK).norm_correction_le (Real.one_le_exp hΛ) (n1.trans nG) (n2.trans nGi)
  rwa [Real.log_exp] at h2

/-- **Proposition 9 for the tests of Section 15.1.** If the similarity with `G` barely moves the evolved
difference of two inside Hamiltonians for times up to `T`, their corrections nearly agree. The bound is the
same for all densities `ζ` on the outside copies. -/
theorem norm_pressureCorrection_sub_le (hG : IsUnit G) (hζ : IsDensity ζ) {K₁ K₂ : Matrix ι ι ℂ}
    (h₁ : K₁.IsHermitian) (h₂ : K₂.IsHermitian) {T : ℝ} (hT : 1 ≤ T) (hΛ : 0 ≤ Λ)
    (hTΛ : 4 * Λ ≤ Real.cosh T) (hε : 0 ≤ ε) (hεT : ε * T ≤ 1 / 2) (nG : ‖G‖ ≤ Real.exp Λ)
    (nGi : ‖G⁻¹‖ ≤ Real.exp Λ)
    (local_ : ∀ s, |s| ≤ T → ‖G⁻¹ * ((1 : Matrix o o ℂ) ⊗ₖ evo K₂ s (K₁ - K₂)) * G -
      (1 : Matrix o o ℂ) ⊗ₖ evo K₂ s (K₁ - K₂)‖ ≤ ε) :
    ‖pressureCorrection G K₁ ζ - pressureCorrection G K₂ ζ‖ ≤
      slopeBound * (4 * (ε * T) + 2 * Λ / Real.cosh T + Real.exp (-T)) := by
  obtain ⟨A, R, h1, -, -, -, hB, h⟩ := exists_boundaryTest hG hζ
  have he : ∀ s, evo ((1 : Matrix o o ℂ) ⊗ₖ K₂) s ((1 : Matrix o o ℂ) ⊗ₖ K₁ - (1 : Matrix o o ℂ) ⊗ₖ K₂) =
      (1 : Matrix o o ℂ) ⊗ₖ evo K₂ s (K₁ - K₂) := fun s => by
    rw [← inn_sub]
    change ex (Complex.I * s) _ * _ * ex (-(Complex.I * s)) _ = _
    rw [ex_inn, ex_inn, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    rfl
  refine hB.pressure_move (h K₁ h₁) (h K₂ h₂) (isHermitian_inn h₁) (isHermitian_inn h₂)
    (unchanged_inn A K₁).1 (unchanged_inn A K₂).1 hT (by linarith) (by linarith) hε hεT
    (cost_le hB h1 nG nGi) fun s hs => ?_
  rw [he]
  exact local_ s hs

/-- An inside operator that commutes with `G` and `G†` commutes with the inside tests. -/
theorem commute_insideTest (hζ : IsDensity ζ) {P : Matrix ι ι ℂ} (h1 : Commute ((1 : Matrix o o ℂ) ⊗ₖ P) G)
    (h2 : Commute ((1 : Matrix o o ℂ) ⊗ₖ P) Gᴴ) : Commute P (insideTest G ζ) := by
  obtain ⟨A, hA⟩ := exists_factor hζ.psd
  have h : insideTest G ζ = unitalMap (rowKr ι A) (G * Gᴴ) := by rw [unitalMap_rowKr, hA]; rfl
  have h3 := h1.mul_right h2
  have h4 : ∀ k, P * (rowKr ι A k)ᴴ = (rowKr ι A k)ᴴ * ((1 : Matrix o o ℂ) ⊗ₖ P) := fun k => by
    have := congrArg conjTranspose ((unchanged_inn A Pᴴ).1 k)
    rwa [conjTranspose_mul, conjTranspose_mul, inn_adj, conjTranspose_conjTranspose, eq_comm] at this
  rw [h, Commute, SemiconjBy, unitalMap, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  calc P * ((rowKr ι A k)ᴴ * (G * Gᴴ) * rowKr ι A k)
      = (P * (rowKr ι A k)ᴴ) * (G * Gᴴ) * rowKr ι A k := by simp only [Matrix.mul_assoc]
    _ = (rowKr ι A k)ᴴ * (((1 : Matrix o o ℂ) ⊗ₖ P) * (G * Gᴴ)) * rowKr ι A k := by
        rw [h4]; simp only [Matrix.mul_assoc]
    _ = (rowKr ι A k)ᴴ * (G * Gᴴ) * (((1 : Matrix o o ℂ) ⊗ₖ P) * rowKr ι A k) := by
        rw [h3.eq]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [(unchanged_inn A P).1]; simp only [Matrix.mul_assoc]

/-- **Lemma 18 for the tests of Section 15.1.** If `P` commutes with the test, and the similarity with `G`
barely moves the evolution of `P` and `P†` for times up to `T`, then the correction nearly commutes with `P`.
This is used to replace the correction by an operator supported near the cut. -/
theorem norm_pressureCorrection_commutator_le (hG : IsUnit G) (hζ : IsDensity ζ) (hK : K.IsHermitian)
    {P : Matrix ι ι ℂ} (hP : Commute P (insideTest G ζ)) (hP1 : ‖P‖ ≤ 1) {T δ : ℝ} (hT : 1 ≤ T) (hΛ : 0 ≤ Λ)
    (hTΛ : 4 * Λ ≤ Real.cosh T) (hδ : 0 < δ) (hδ2 : δ ≤ 2) (nG : ‖G‖ ≤ Real.exp Λ)
    (nGi : ‖G⁻¹‖ ≤ Real.exp Λ)
    (h1 : ∀ t, |t| ≤ T → ‖G⁻¹ * ((1 : Matrix o o ℂ) ⊗ₖ evo K t P) * G -
      (1 : Matrix o o ℂ) ⊗ₖ evo K t P‖ ≤ δ / 2)
    (h2 : ∀ t, |t| ≤ T → ‖G⁻¹ * ((1 : Matrix o o ℂ) ⊗ₖ evo K t Pᴴ) * G -
      (1 : Matrix o o ℂ) ⊗ₖ evo K t Pᴴ‖ ≤ δ / 2) :
    ‖pressureCorrection G K ζ * P - P * pressureCorrection G K ζ‖ ≤
      polarConst * (δ + 2 * Λ / Real.cosh T + Real.exp (-T)) := by
  obtain ⟨A, R, hs, -, -, hc, hB, hL⟩ := exists_boundaryTest hG hζ
  have hJ := hL K hK
  have t := hB.polarTest hJ.hermJ hK (by rw [hJ.rel, hB.root]) (hc P hP).eq hP1 hT
    (by linarith : 0 ≤ 2 * Λ) hδ2 (cost_le hB hs nG nGi) (O := fun t => (1 : Matrix o o ℂ) ⊗ₖ evo K t P)
    (fun t _ => unchanged_inn A _) (fun t _ => (norm_inn_le _).trans ((norm_evo hK t P).le.trans hP1)) h1
    fun t ht => by rw [inn_adj, ← evo_conjTranspose hK t]; exact h2 t ht
  have hk : 0 ≤ 4 * Real.exp (2 * Λ) * ‖K‖ / δ := by positivity
  refine (polar_log_local t hδ (by linarith) (L₀ := 1 + 4 * Real.exp (2 * Λ) * ‖K‖ / δ) (by linarith) ?_).2
  have h3 := Real.add_one_le_exp (1 + 4 * Real.exp (2 * Λ) * ‖K‖ / δ)
  calc 4 * Real.exp (2 * Λ) * ‖K‖ = δ * (4 * Real.exp (2 * Λ) * ‖K‖ / δ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hδ.le

/-! ### Traces of the weights -/

/-- An `ε`-regular amplitude is invertible if `ε < 1`. -/
theorem RegularFor.isUnit (h : RegularFor G K ε M) (hε : ε < 1) : IsUnit M := by
  obtain ⟨c, U, E, hc, hU, rfl, -, hE⟩ := h
  have h1 := (near_unitary (one_mem (unitary (Matrix ι ι ℂ))) hε hE).2.1
  have h2 := ((isUnit_of_unitary hU).mul (isUnit_gibbsRoot K)).mul h1
  exact h2.smul (Units.mk0 c hc)

namespace OrderFromPressure

theorem posDef_gram {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : IsUnit M) :
    (Mᴴ * M).PosDef :=
  (posSemidef_conjTranspose_mul_self M).posDef_iff_isUnit.mpr ((isUnit_adj hM).mul hM)

theorem trace_mul_pos {n : Type*} [Fintype n] [DecidableEq n] {S Z : Matrix n n ℂ} (hS : S.PosDef)
    (hZ : Z.PosSemidef) (h0 : Z ≠ 0) : 0 < (trace (S * Z)).re := by
  obtain ⟨h1, h2⟩ := OrderCriterion.trace_mul_posDef hS hZ
  exact h1.lt_of_ne fun h => h0 (h2 h.symm)

theorem ne_zero_of_density {n : Type*} [Fintype n] {ζ : Matrix n n ℂ} (hζ : IsDensity ζ) : ζ ≠ 0 := by
  rintro rfl
  have h := hζ.tr
  rw [trace_zero] at h
  exact zero_ne_one h

theorem ne_zero_of_posDef {n : Type*} [Fintype n] [Nonempty n] {N : Matrix n n ℂ} (hN : N.PosDef) :
    N ≠ 0 := by
  rintro rfl
  have h := hN.trace_pos
  rw [trace_zero] at h
  exact lt_irrefl _ h

theorem trace_eq_re {n : Type*} [Fintype n] {S : Matrix n n ℂ} (hS : S.PosSemidef) :
    trace S = ((trace S).re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hS.trace_nonneg).2.symm

/-- Eq. (369) for the real parts. -/
theorem re_trace_outsideWeight_mul (G : Matrix (o × ι) (o × ι) ℂ) (M : Matrix ι ι ℂ) (ζ : Matrix o o ℂ) :
    (trace (outsideWeight G M * ζ)).re =
      (trace (Mᴴ * M * insideTest G ζ)).re / (trace (Mᴴ * M)).re := by
  rw [trace_outsideWeight_mul, trace_eq_re (posSemidef_conjTranspose_mul_self M), ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]

/-- The outside weight as a partial trace against a density. -/
theorem outsideWeight_eq [Nonempty ι] (hM : IsUnit M) : ∃ A : Matrix ι ι ℂ, trace (A * Aᴴ) = 1 ∧
    outsideWeight G M = unitalMap (colKr o A) (G * Gᴴ) := by
  set t := (trace (Mᴴ * M)).re with ht
  have ht0 : 0 < t := (Complex.lt_def.mp (posDef_gram hM).trace_pos).1
  have h1 : ((√t : ℝ) : ℂ)⁻¹ * ((√t : ℝ) : ℂ)⁻¹ = (trace (Mᴴ * M))⁻¹ := by
    rw [trace_eq_re (posSemidef_conjTranspose_mul_self M), ← ht, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt ht0.le]
  have h2 : (((√t : ℝ) : ℂ)⁻¹ • Mᴴ) * (((√t : ℝ) : ℂ)⁻¹ • Mᴴ)ᴴ = (trace (Mᴴ * M))⁻¹ • (Mᴴ * M) := by
    rw [conjTranspose_smul, conjTranspose_conjTranspose, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1]
  refine ⟨((√t : ℝ) : ℂ)⁻¹ • Mᴴ, ?_, ?_⟩
  · rw [h2, trace_smul, smul_eq_mul, inv_mul_cancel₀ (posDef_gram hM).trace_pos.ne']
  · rw [unitalMap_colKr, h2, kronecker_smul, Matrix.smul_mul, outsideWeight]
    ext i j
    simp only [matPtrace2, Matrix.smul_apply, smul_eq_mul, mul_sum]

theorem outsideWeight_posDef [Nonempty ι] (hG : IsUnit G) (hM : IsUnit M) : (outsideWeight G M).PosDef := by
  obtain ⟨A, hA, h⟩ := outsideWeight_eq (G := G) hM
  rw [h]
  exact unitalMap_posDef (sum_colKr hA) (posDef_mul_adj hG)

/-- All expectations of the weights are between `e^{-2Λ}` and `e^{2Λ}`, Section 15.1. -/
theorem outsideWeight_bounds [Nonempty ι] (hG : IsUnit G) (hM : IsUnit M) (hζ : IsDensity ζ)
    (nG : ‖G‖ ≤ Real.exp Λ) (nGi : ‖G⁻¹‖ ≤ Real.exp Λ) :
    Real.exp (-(2 * Λ)) ≤ (trace (outsideWeight G M * ζ)).re ∧
      (trace (outsideWeight G M * ζ)).re ≤ Real.exp (2 * Λ) := by
  obtain ⟨A, R, h1, hR, hRR, -, hB, -⟩ := exists_boundaryTest hG hζ
  obtain ⟨n1, n2⟩ := root_norm_le hB h1
  have hP := posSemidef_conjTranspose_mul_self M
  have ht : 0 < (trace (Mᴴ * M)).re := (Complex.lt_def.mp (posDef_gram hM).trace_pos).1
  have hsq : ∀ {a : ℝ}, 0 ≤ a → a ≤ Real.exp Λ → a * a ≤ Real.exp (2 * Λ) := fun h0 h => by
    rw [two_mul, Real.exp_add]; exact mul_le_mul h h h0 (Real.exp_pos _).le
  rw [re_trace_outsideWeight_mul, ← hRR]
  constructor
  · -- `Tr M†M = Tr (R M†M R) (R⁻¹ R⁻¹)`
    have hPR : (R * (Mᴴ * M) * R).PosSemidef := by
      have := hP.mul_mul_conjTranspose_same R
      rwa [hR.1.eq] at this
    have e : trace (Mᴴ * M) = trace ((R⁻¹ * R⁻¹) * (R * (Mᴴ * M) * R)) := by
      calc trace (Mᴴ * M) = trace ((R⁻¹ * R) * (Mᴴ * M) * (R * R⁻¹)) := by
            rw [hB.inv', hB.invR, Matrix.one_mul, Matrix.mul_one]
        _ = trace (R⁻¹ * (R * (Mᴴ * M) * R) * R⁻¹) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc R⁻¹ R⁻¹]
    have e2 : trace (Mᴴ * M * (R * R)) = trace (R * (Mᴴ * M) * R) := by
      rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    have h3 : (trace (Mᴴ * M)).re ≤ Real.exp (2 * Λ) * (trace (R * (Mᴴ * M) * R)).re := by
      refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
      rw [e]
      refine (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_
      rw [trNorm_of_posSemidef hPR]
      exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (hsq (norm_nonneg _) (n2.trans nGi)))
        (Complex.nonneg_iff.mp hPR.trace_nonneg).1
    rw [e2, le_div_iff₀ ht, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact h3
  · rw [div_le_iff₀ ht]
    refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [trace_mul_comm]
    refine (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_
    rw [trNorm_of_posSemidef hP]
    exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (hsq (norm_nonneg _) (n1.trans nG))) ht.le

theorem pressure_of_isEmpty [IsEmpty ι] (K : Matrix ι ι ℂ) : pressure K = 0 := by
  simp [pressure, trace]

omit [DecidableEq ι] in
theorem outsideWeight_of_isEmpty [IsEmpty ι] (G : Matrix (o × ι) (o × ι) ℂ) (M : Matrix ι ι ℂ) :
    outsideWeight G M = 0 := by
  have h : trace (Mᴴ * M) = 0 := by simp [trace]
  rw [outsideWeight, h, _root_.inv_zero, zero_smul]

/-- The trivial test `N = 1`. -/
theorem logTest_one (hK : K.IsHermitian) : LogTest (-K) K 1 1 where
  hermJ := hK.neg
  hermK := hK
  hermR := conjTranspose_one
  inv := Matrix.mul_one 1
  rel := by
    have h := ex_add (-(1 / 2)) (-(1 / 2)) K
    rw [show (-(1 / 2) + -(1 / 2) : ℂ) = -1 by norm_num, ex, neg_smul, one_smul] at h
    rw [Matrix.mul_one, Matrix.mul_one]
    exact h

end OrderFromPressure

/-- **Eq. (270) for the normalized weights.** For a regular amplitude the expectation of `Q(M)` in a density
`ζ` is the ratio of the partition functions of `K - B(K, N(ζ))` and `K`. -/
theorem abs_log_outsideWeight_sub_le (hG : IsUnit G) (hK : K.IsHermitian) (hM : RegularFor G K ε M)
    (hε : ε ≤ 1 / 6) (hζ : IsDensity ζ) :
    |Real.log (trace (outsideWeight G M * ζ)).re -
      (pressure (K - pressureCorrection G K ζ) - pressure K)| ≤ 12 * ε := by
  have hMu := hM.isUnit (by linarith)
  obtain ⟨c, U, E, hc, hU, hMe, hE1, hE2⟩ := hM
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hE2
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [outsideWeight_of_isEmpty, Matrix.zero_mul, trace_zero, Complex.zero_re, Real.log_zero,
      pressure_of_isEmpty, pressure_of_isEmpty, sub_self, sub_self, abs_zero]
    linarith
  obtain ⟨A, R, -, hR, hRR, -, hB, hL⟩ := exists_boundaryTest hG hζ
  have hLu : IsUnit (U * gibbsRoot K * E) := by
    have h := hMu.smul (Units.mk0 c hc)⁻¹
    rw [hMe] at h
    have e : (Units.mk0 c hc)⁻¹ • (c • (U * gibbsRoot K * E)) = U * gibbsRoot K * E := by
      rw [Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ hc, one_smul]
    rwa [e] at h
  have h1 : ‖R⁻¹ * E * R - 1‖ ≤ ε := by
    have e : R⁻¹ * E * R - 1 = R⁻¹ * (E - 1) * R := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hB.inv']
    rw [e]
    exact (hB.norm_conj_le (unchanged_inn A (E - 1))).1.trans hE1
  have h2 : ‖(1 : Matrix ι ι ℂ) * E * 1 - 1‖ ≤ ε := by rwa [Matrix.one_mul, Matrix.mul_one]
  have k1 := (hL K hK).log_trace_amplitude hU hε h1
  have k2 := (logTest_one hK).log_trace_amplitude hU hε h2
  rw [Matrix.mul_one, Matrix.mul_one] at k2
  rw [hRR] at k1
  have p1 : pressure (K - pressureCorrection G K ζ) =
      Real.log (trace (NormedSpace.exp (testLog G K ζ))).re := by
    have e : -(K - pressureCorrection G K ζ) = testLog G K ζ := by rw [pressureCorrection]; abel
    rw [pressure, e]
  have p2 : pressure K = Real.log (trace (NormedSpace.exp (-K))).re := rfl
  have hN := insideTest_posDef hG hζ
  have q1 := trace_mul_pos (posDef_gram hLu) hN.posSemidef (ne_zero_of_posDef hN)
  have q2 : 0 < (trace ((U * gibbsRoot K * E)ᴴ * (U * gibbsRoot K * E))).re :=
    (Complex.lt_def.mp (posDef_gram hLu).trace_pos).1
  rw [hMe, outsideWeight_smul G hc, re_trace_outsideWeight_mul, Real.log_div q1.ne' q2.ne', p1, p2]
  rw [abs_le] at k1 k2 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-! ### From weights to pressures and back -/

/-- A scalar shifts the pressure. In this form Eq. (393) enters the comparisons of pressures. -/
theorem pressure_sub_smul_one [Nonempty ι] (hK : K.IsHermitian) (t : ℝ) :
    pressure (K - (t : ℂ) • (1 : Matrix ι ι ℂ)) = pressure K + t := by
  have h1 : -(K - (t : ℂ) • (1 : Matrix ι ι ℂ)) = -K + (t : ℂ) • (1 : Matrix ι ι ℂ) := by abel
  have h2 : NormedSpace.exp ((t : ℂ) • (1 : Matrix ι ι ℂ)) = (Real.exp t : ℂ) • (1 : Matrix ι ι ℂ) := by
    have h := NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Matrix ι ι ℂ) (t : ℂ)
    rw [← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ← Complex.ofReal_exp] at h
    exact h.symm
  have h3 : 0 < (trace (NormedSpace.exp (-K))).re := (Complex.lt_def.mp (posSemidef_exp hK.neg).trace_pos).1
  rw [pressure, h1, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), h2, Matrix.mul_smul,
    Matrix.mul_one, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    Real.log_mul (Real.exp_pos t).ne' h3.ne', Real.log_exp, pressure, add_comm]

/-- The version of Eq. (270) for a matrix `B` near the correction. -/
theorem abs_log_outsideWeight_sub_le' (hG : IsUnit G) (hK : K.IsHermitian) (hM : RegularFor G K ε M)
    (hε : ε ≤ 1 / 6) (hζ : IsDensity ζ) {B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    (hBε : ‖pressureCorrection G K ζ - B‖ ≤ ε) :
    |Real.log (trace (outsideWeight G M * ζ)).re - (pressure (K - B) - pressure K)| ≤ 13 * ε := by
  have h1 := abs_log_outsideWeight_sub_le hG hK hM hε hζ
  have h2 := abs_pressure_sub_le (hK.sub (pressureCorrection_isHermitian hG hζ hK)) (hK.sub hB)
  have h3 : K - pressureCorrection G K ζ - (K - B) = -(pressureCorrection G K ζ - B) := by abel
  rw [h3, norm_neg] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

section Compare
variable {ζ₁ ζ₂ : Matrix o o ℂ} {B₁ B₂ : Matrix ι ι ℂ} {t₁ t₂ η : ℝ}

/-- **From weights to pressures**, Eq. (393). The normalization `pressure K` of the amplitude cancels. -/
theorem pressure_le_of_weight_le [Nonempty ι] (hG : IsUnit G) (hK : K.IsHermitian) (hM : RegularFor G K ε M)
    (hε : ε ≤ 1 / 6) (h₁ : IsDensity ζ₁) (h₂ : IsDensity ζ₂) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    (hε₁ : ‖pressureCorrection G K ζ₁ - B₁‖ ≤ ε) (hε₂ : ‖pressureCorrection G K ζ₂ - B₂‖ ≤ ε)
    (h : Real.exp t₂ * (trace (outsideWeight G M * ζ₂)).re ≤
      Real.exp t₁ * (trace (outsideWeight G M * ζ₁)).re) :
    pressure (K - B₂) + t₂ - 26 * ε ≤ pressure (K - B₁) + t₁ := by
  have hQ := outsideWeight_posDef hG (hM.isUnit (by linarith))
  have p1 := trace_mul_pos hQ h₁.psd (ne_zero_of_density h₁)
  have p2 := trace_mul_pos hQ h₂.psd (ne_zero_of_density h₂)
  have k1 := abs_le.mp (abs_log_outsideWeight_sub_le' hG hK hM hε h₁ hB₁ hε₁)
  have k2 := abs_le.mp (abs_log_outsideWeight_sub_le' hG hK hM hε h₂ hB₂ hε₂)
  have h3 := Real.log_le_log (mul_pos (Real.exp_pos t₂) p2) h
  rw [Real.log_mul (Real.exp_pos _).ne' p2.ne', Real.log_mul (Real.exp_pos _).ne' p1.ne', Real.log_exp,
    Real.log_exp] at h3
  linarith [k1.1, k1.2, k2.1, k2.2]

/-- **From pressures to weights.** This is the converse direction, used for the original amplitude. -/
theorem weight_le_of_pressure_le [Nonempty ι] (hG : IsUnit G) (hK : K.IsHermitian) (hM : RegularFor G K ε M)
    (hε : ε ≤ 1 / 6) (h₁ : IsDensity ζ₁) (h₂ : IsDensity ζ₂) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    (hε₁ : ‖pressureCorrection G K ζ₁ - B₁‖ ≤ ε) (hε₂ : ‖pressureCorrection G K ζ₂ - B₂‖ ≤ ε)
    (h : pressure (K - B₂) + t₂ - η ≤ pressure (K - B₁) + t₁) :
    Real.exp (-(η + 26 * ε)) * (Real.exp t₂ * (trace (outsideWeight G M * ζ₂)).re) ≤
      Real.exp t₁ * (trace (outsideWeight G M * ζ₁)).re := by
  have hQ := outsideWeight_posDef hG (hM.isUnit (by linarith))
  have p1 := trace_mul_pos hQ h₁.psd (ne_zero_of_density h₁)
  have p2 := trace_mul_pos hQ h₂.psd (ne_zero_of_density h₂)
  have k1 := abs_le.mp (abs_log_outsideWeight_sub_le' hG hK hM hε h₁ hB₁ hε₁)
  have k2 := abs_le.mp (abs_log_outsideWeight_sub_le' hG hK hM hε h₂ hB₂ hε₂)
  rw [← Real.exp_log p1, ← Real.exp_log p2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  linarith [k1.1, k1.2, k2.1, k2.2]

end Compare

namespace OrderFromPressure

/-! ### Reduction to normalized tests -/

/-- All densities have comparable positive expectations in `S`. -/
def Comparable (S : Matrix o o ℂ) (Λ : ℝ) : Prop := ∀ ζ ζ' : Matrix o o ℂ, IsDensity ζ → IsDensity ζ' →
  0 < (trace (S * ζ)).re ∧ (trace (S * ζ)).re ≤ Real.exp (4 * Λ) * (trace (S * ζ')).re

/-- The Hermitian matrices whose expectations in all densities are between `e^{-2Λ}` and `e^{2Λ}`. -/
def window (o : Type*) [Fintype o] (Λ : ℝ) : Set (Matrix o o ℂ) :=
  {S | S.IsHermitian ∧ ∀ ζ : Matrix o o ℂ, IsDensity ζ →
    Real.exp (-(2 * Λ)) ≤ (trace (S * ζ)).re ∧ (trace (S * ζ)).re ≤ Real.exp (2 * Λ)}

omit [DecidableEq o] in
theorem quad_of_window {S : Matrix o o ℂ} (h : S ∈ window o Λ) (v : o → ℂ) :
    Real.exp (-(2 * Λ)) * vnorm v ^ 2 ≤ quad S v ∧ quad S v ≤ Real.exp (2 * Λ) * vnorm v ^ 2 := by
  have e : ∀ w : o → ℂ, (trace (S * ket w)).re = quad S w := fun w => by
    rw [ket, mul_vecMulVec, trace_vecMulVec, dotProduct_comm, quad]
  by_cases hv : v = 0
  · subst hv
    simp [quad, vnorm_zero]
  have h0 : vnorm v ≠ 0 := fun h1 => hv (vnorm_eq_zero.mp h1)
  set w : o → ℂ := ((vnorm v)⁻¹ : ℂ) • v with hw
  have h1 : vnorm w = 1 := by
    rw [hw, vnorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (vnorm_nonneg v), inv_mul_cancel₀ h0]
  have h2 : v = (vnorm v : ℂ) • w := by
    rw [hw, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0), one_smul]
  have h3 : quad S v = vnorm v ^ 2 * quad S w := by
    rw [← e, ← e]
    conv_lhs => rw [h2]
    rw [ket_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (vnorm_nonneg v)]
  obtain ⟨h4, h5⟩ := h.2 _ (IsDensity.ket h1)
  rw [e] at h4 h5
  rw [h3]
  constructor <;> nlinarith [sq_nonneg (vnorm v)]

omit [DecidableEq o] in
theorem isClosed_window : IsClosed (window o Λ) := by
  have h : window o Λ = {S | Sᴴ = S} ∩ ⋂ (ζ : Matrix o o ℂ) (_ : IsDensity ζ),
      {S | Real.exp (-(2 * Λ)) ≤ (trace (S * ζ)).re ∧ (trace (S * ζ)).re ≤ Real.exp (2 * Λ)} := by
    ext S
    simp only [window, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  have h1 : ∀ ζ : Matrix o o ℂ, Continuous fun S : Matrix o o ℂ => (trace (S * ζ)).re := fun ζ =>
    Complex.continuous_re.comp (continuous_id.mul continuous_const).matrix_trace
  rw [h]
  exact (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun ζ => isClosed_iInter fun _ =>
      (isClosed_le continuous_const (h1 ζ)).inter (isClosed_le (h1 ζ) continuous_const))

theorem isCompact_window : IsCompact (window o Λ) := by
  haveI : ProperSpace (Matrix o o ℂ) := FiniteDimensional.proper ℂ _
  refine (isCompact_closedBall (0 : Matrix o o ℂ) (Real.exp (2 * Λ))).of_isClosed_subset isClosed_window
    fun S hS => mem_closedBall_zero_iff.mpr (norm_le_of_quad hS.1 (Real.exp_pos _).le fun v => ?_)
  obtain ⟨h1, h2⟩ := quad_of_window hS v
  have h3 : 0 ≤ Real.exp (-(2 * Λ)) * vnorm v ^ 2 := by positivity
  rw [abs_of_nonneg (h3.trans h1)]
  exact h2

theorem posDef_of_window {S : Matrix o o ℂ} (h : S ∈ window o Λ) : S.PosDef := by
  refine h.1.posDef_iff_eigenvalues_pos.mpr fun i => ?_
  have h1 := (quad_of_window h (eigvec h.1 i)).1
  rw [quad_eigvec, vnorm_eigvec, one_pow, mul_one] at h1
  exact (Real.exp_pos _).trans_le h1

omit [DecidableEq o] in
theorem comparable_of_window {S : Matrix o o ℂ} (h : S ∈ window o Λ) : Comparable S Λ := by
  intro ζ ζ' hζ hζ'
  obtain ⟨a1, a2⟩ := h.2 ζ hζ
  obtain ⟨b1, b2⟩ := h.2 ζ' hζ'
  refine ⟨(Real.exp_pos _).trans_le a1, a2.trans ?_⟩
  calc Real.exp (2 * Λ) = Real.exp (4 * Λ) * Real.exp (-(2 * Λ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b1 (Real.exp_pos _).le

/-- All weights of invertible amplitudes lie in one compact set. -/
theorem outsideWeight_mem_window [Nonempty ι] (hG : IsUnit G) (hM : IsUnit M) (nG : ‖G‖ ≤ Real.exp Λ)
    (nGi : ‖G⁻¹‖ ≤ Real.exp Λ) : outsideWeight G M ∈ window o Λ :=
  ⟨(outsideWeight_posDef hG hM).1, fun _ hζ => outsideWeight_bounds hG hM hζ nG nGi⟩

omit [DecidableEq o] in
/-- A nonzero positive matrix is a multiple of a density. -/
theorem exists_density {Z : Matrix o o ℂ} (hZ : Z.PosSemidef) (h0 : Z ≠ 0) :
    ∃ (z : ℝ) (ζ : Matrix o o ℂ), 0 < z ∧ IsDensity ζ ∧ Z = (z : ℂ) • ζ := by
  have h1 := trace_eq_re hZ
  have h2 : (trace Z).re ≠ 0 := fun h => h0 (hZ.trace_eq_zero_iff.mp (by rw [h1, h, Complex.ofReal_zero]))
  have h3 : 0 < (trace Z).re := (Complex.nonneg_iff.mp hZ.trace_nonneg).1.lt_of_ne h2.symm
  have h4 : ((trace Z).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2
  refine ⟨(trace Z).re, ((trace Z).re : ℂ)⁻¹ • Z, h3, ⟨?_, ?_⟩, ?_⟩
  · rw [← Complex.ofReal_inv]
    exact posSemidef_smul_nonneg hZ (inv_nonneg.mpr h3.le)
  · rw [trace_smul, smul_eq_mul, h1, Complex.ofReal_re, inv_mul_cancel₀ h4]
  · rw [smul_smul, mul_inv_cancel₀ h4, one_smul]

omit [DecidableEq o] in
/-- **Eqs. (368)-(370).** In the order criterion it suffices to test normalized matrices `ζ₁`, `ζ₂` with the
weights `e^{t₁}`, `e^{t₂}`, where `|t₁|, |t₂| ≤ 2Λ`. A larger ratio of the two traces implies the conclusion,
and a smaller one violates the premise. -/
theorem of_normalized_tests {𝒮 : Set (Matrix o o ℂ)} {Q : Matrix o o ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hQ : Comparable Q Λ) (hS : ∃ S ∈ 𝒮, Comparable S Λ)
    (h : ∀ ζ₁ ζ₂ : Matrix o o ℂ, IsDensity ζ₁ → IsDensity ζ₂ → ∀ t₁ t₂ : ℝ, |t₁| ≤ 2 * Λ → |t₂| ≤ 2 * Λ →
      (∀ S ∈ 𝒮, Real.exp t₂ * (trace (S * ζ₂)).re ≤ Real.exp t₁ * (trace (S * ζ₁)).re) →
      Real.exp (-δ) * (Real.exp t₂ * (trace (Q * ζ₂)).re) ≤ Real.exp t₁ * (trace (Q * ζ₁)).re)
    {Z₁ Z₂ : Matrix o o ℂ} (hZ₁ : Z₁.PosSemidef) (hZ₂ : Z₂.PosSemidef) (h₁ : Z₁ ≠ 0) (h₂ : Z₂ ≠ 0)
    (hZ : ∀ S ∈ 𝒮, 0 ≤ (trace (S * (Z₁ - Z₂))).re) :
    Real.exp (-δ) * (trace (Q * Z₂)).re ≤ (trace (Q * Z₁)).re := by
  obtain ⟨z₁, ζ₁, hz₁, hζ₁, rfl⟩ := exists_density hZ₁ h₁
  obtain ⟨z₂, ζ₂, hz₂, hζ₂, rfl⟩ := exists_density hZ₂ h₂
  have e : ∀ (S ζ : Matrix o o ℂ) (z : ℝ), (trace (S * ((z : ℂ) • ζ))).re = z * (trace (S * ζ)).re :=
    fun S ζ z => by rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hZ' : ∀ S ∈ 𝒮, z₂ * (trace (S * ζ₂)).re ≤ z₁ * (trace (S * ζ₁)).re := fun S hS => by
    have h3 := hZ S hS
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re, e, e] at h3
    linarith
  rw [e, e]
  have hexp : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨q2, q3⟩ := hQ ζ₂ ζ₁ hζ₂ hζ₁
  -- the ratio of the traces is not too small
  have r1 : z₂ ≤ z₁ * Real.exp (4 * Λ) := by
    obtain ⟨S, hS, hc⟩ := hS
    obtain ⟨s1, s2⟩ := hc ζ₁ ζ₂ hζ₁ hζ₂
    have s3 := (hc ζ₂ ζ₂ hζ₂ hζ₂).1
    have s4 := (hZ' S hS).trans (mul_le_mul_of_nonneg_left s2 hz₁.le)
    rw [← mul_assoc] at s4
    exact le_of_mul_le_mul_right s4 s3
  rcases le_or_gt z₁ (z₂ * Real.exp (4 * Λ)) with r2 | r2
  · -- the main case
    set s : ℝ := (Real.log z₁ + Real.log z₂) / 2 with hs
    set t : ℝ := (Real.log z₁ - Real.log z₂) / 2 with ht
    have e1 : z₁ = Real.exp s * Real.exp t := by
      rw [← Real.exp_add, hs, ht, ← add_div, add_add_sub_cancel, add_self_div_two, Real.exp_log hz₁]
    have e2 : z₂ = Real.exp s * Real.exp (-t) := by
      rw [← Real.exp_add, hs, ht, ← sub_eq_add_neg, ← sub_div, add_sub_sub_cancel, add_self_div_two,
        Real.exp_log hz₂]
    have l1 := Real.log_le_log hz₁ r2
    have l2 := Real.log_le_log hz₂ r1
    rw [Real.log_mul hz₂.ne' (Real.exp_pos _).ne', Real.log_exp] at l1
    rw [Real.log_mul hz₁.ne' (Real.exp_pos _).ne', Real.log_exp] at l2
    have b1 : |t| ≤ 2 * Λ := abs_le.mpr ⟨by rw [ht]; linarith, by rw [ht]; linarith⟩
    have hs0 := Real.exp_pos s
    have key := h ζ₁ ζ₂ hζ₁ hζ₂ t (-t) b1 (by rwa [abs_neg]) fun S hS => by
      have h3 := hZ' S hS
      rw [e1, e2, mul_assoc, mul_assoc] at h3
      exact le_of_mul_le_mul_left h3 hs0
    rw [e1, e2]
    calc _ = Real.exp s * (Real.exp (-δ) * (Real.exp (-t) * (trace (Q * ζ₂)).re)) := by ring
      _ ≤ Real.exp s * (Real.exp t * (trace (Q * ζ₁)).re) := mul_le_mul_of_nonneg_left key hs0.le
      _ = _ := by ring
  · -- the ratio is so large that the conclusion is automatic
    have q1 := (hQ ζ₁ ζ₁ hζ₁ hζ₁).1
    calc Real.exp (-δ) * (z₂ * (trace (Q * ζ₂)).re) ≤ 1 * (z₂ * (trace (Q * ζ₂)).re) :=
          mul_le_mul_of_nonneg_right hexp (mul_nonneg hz₂.le q2.le)
      _ ≤ z₂ * (Real.exp (4 * Λ) * (trace (Q * ζ₁)).re) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left q3 hz₂.le
      _ = z₂ * Real.exp (4 * Λ) * (trace (Q * ζ₁)).re := by ring
      _ ≤ z₁ * (trace (Q * ζ₁)).re := mul_le_mul_of_nonneg_right r2.le q1.le

omit [DecidableEq ι] in
theorem continuous_outsideWeight {Ξ : Type*} [TopologicalSpace Ξ] {M : Ξ → Matrix ι ι ℂ} (hM : Continuous M)
    (h0 : ∀ ξ, trace ((M ξ)ᴴ * M ξ) ≠ 0) : Continuous fun ξ => outsideWeight G (M ξ) := by
  have h1 : Continuous fun ξ => (M ξ)ᴴ * M ξ := hM.matrix_conjTranspose.mul hM
  refine (h1.matrix_trace.inv₀ h0).smul (continuous_matrix fun i j => ?_)
  simp only [matPtrace2, Matrix.mul_apply (M := (1 : Matrix o o ℂ) ⊗ₖ _), kroneckerMap_apply]
  refine continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun p _ => ?_
  exact (continuous_const.mul (h1.matrix_elem k p.2)).mul continuous_const

theorem nonneg_of_cost [Nonempty o] [Nonempty ι] (hG : IsUnit G) (nG : ‖G‖ ≤ Real.exp Λ)
    (nGi : ‖G⁻¹‖ ≤ Real.exp Λ) : 0 ≤ Λ := by
  have h1 : (1 : ℝ) ≤ Real.exp (2 * Λ) := by
    calc (1 : ℝ) = ‖G * G⁻¹‖ := by rw [unit_mul_inv hG, CStarRing.norm_one]
      _ ≤ ‖G‖ * ‖G⁻¹‖ := norm_mul_le _ _
      _ ≤ Real.exp Λ * Real.exp Λ := mul_le_mul nG nGi (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * Λ) := by rw [← Real.exp_add, two_mul]
  linarith [Real.one_le_exp_iff.mp h1]

/-- A logarithmic bound for the cost of a boundary product exists. -/
theorem exists_cost {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n ℂ) :
    ∃ Λ : ℝ, ‖G‖ ≤ Real.exp Λ ∧ ‖G⁻¹‖ ≤ Real.exp Λ := by
  have h := Real.add_one_le_exp (‖G‖ + ‖G⁻¹‖)
  exact ⟨‖G‖ + ‖G⁻¹‖, by linarith [norm_nonneg G⁻¹], by linarith [norm_nonneg G]⟩

/-- The normalized identity is a density. -/
theorem isDensity_uniform (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    IsDensity (((Fintype.card n : ℝ)⁻¹ : ℂ) • (1 : Matrix n n ℂ)) := by
  have h : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨?_, ?_⟩
  · rw [← Complex.ofReal_inv]
    exact posSemidef_smul_nonneg PosSemidef.one (inv_nonneg.mpr h.le)
  · rw [trace_smul, trace_one, smul_eq_mul, Complex.ofReal_natCast, inv_mul_cancel₀]
    exact_mod_cast h.ne'

section Empty
variable {Ξ : Type*} {M₀ : Matrix ι ι ℂ} {M : Ξ → Matrix ι ι ℂ}

omit [DecidableEq ι] in
/-- Without outside there is nothing to show. -/
theorem replacements_of_isEmpty_left [IsEmpty o] (r r' : ℂ) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (ξ : Fin n → Ξ), (∀ j, 0 ≤ a j) ∧
      (∑ j, (a j : ℂ) • outsideWeight G (M (ξ j)) - r • outsideWeight G M₀).PosSemidef ∧
      (r' • outsideWeight G M₀ - ∑ j, (a j : ℂ) • outsideWeight G (M (ξ j))).PosSemidef := by
  have h0 : ∀ X : Matrix o o ℂ, X.PosSemidef := fun X => by
    rw [show X = 0 from Subsingleton.elim _ _]; exact .zero
  exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, h0 _, h0 _⟩

omit [DecidableEq ι] in
/-- Without inside all weights vanish. -/
theorem replacements_of_isEmpty_right [IsEmpty ι] (r r' : ℂ) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (ξ : Fin n → Ξ), (∀ j, 0 ≤ a j) ∧
      (∑ j, (a j : ℂ) • outsideWeight G (M (ξ j)) - r • outsideWeight G M₀).PosSemidef ∧
      (r' • outsideWeight G M₀ - ∑ j, (a j : ℂ) • outsideWeight G (M (ξ j))).PosSemidef := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_, ?_⟩ <;>
  · rw [outsideWeight_of_isEmpty, smul_zero, univ_eq_empty, sum_empty, sub_zero]
    exact .zero

end Empty

end OrderFromPressure

/-! ### The disk: comparison with a family of replacements -/

section Disk
variable {Ξ : Type*} [Nonempty Ξ] {K₀ M₀ : Matrix ι ι ℂ} {K M : Ξ → Matrix ι ι ℂ}
  {Bc : Matrix o o ℂ → Matrix ι ι ℂ} {c₀ : ℝ}

/-- The common part of the two versions for the disk. The set `𝒮` is a compact set of generators. -/
theorem OrderFromPressure.order_of_compact [Nonempty o] [Nonempty ι] (hG : IsUnit G) (nG : ‖G‖ ≤ Real.exp Λ)
    (nGi : ‖G⁻¹‖ ≤ Real.exp Λ) (hε : ε ≤ 1 / 6) (hK₀ : K₀.IsHermitian) (hK : ∀ ξ, (K ξ).IsHermitian)
    (hM₀ : RegularFor G K₀ ε M₀) (hM : ∀ ξ, RegularFor G (K ξ) ε (M ξ))
    (hBc : ∀ ζ, IsDensity ζ → (Bc ζ).IsHermitian)
    (hB₀ : ∀ ζ, IsDensity ζ → ‖pressureCorrection G K₀ ζ - Bc ζ‖ ≤ ε)
    (hB : ∀ ζ, IsDensity ζ → ∀ ξ, ‖pressureCorrection G (K ξ) ζ - Bc ζ‖ ≤ ε)
    (hcomp : ∀ ζ₁ ζ₂, IsDensity ζ₁ → IsDensity ζ₂ → ∀ t₁ t₂ : ℝ, |t₁| ≤ 2 * Λ → |t₂| ≤ 2 * Λ →
      (∀ ξ, pressure (K ξ - Bc ζ₂) + t₂ - 26 * ε ≤ pressure (K ξ - Bc ζ₁) + t₁) →
      pressure (K₀ - Bc ζ₂) + t₂ - 26 * ε - c₀ ≤ pressure (K₀ - Bc ζ₁) + t₁)
    {𝒮 : Set (Matrix o o ℂ)} (hcpt : IsCompact 𝒮) (hwin : 𝒮 ⊆ window o Λ)
    (hsub : ∀ ξ, outsideWeight G (M ξ) ∈ 𝒮) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (S : Fin n → Matrix o o ℂ), (∀ j, 0 ≤ a j) ∧ (∀ j, S j ∈ 𝒮) ∧
      (∑ j, (a j : ℂ) • S j - ((1 - (c₀ + 52 * ε) : ℝ) : ℂ) • outsideWeight G M₀).PosSemidef ∧
      (((1 + (c₀ + 52 * ε) : ℝ) : ℂ) • outsideWeight G M₀ - ∑ j, (a j : ℂ) • S j).PosSemidef := by
  have hε0 : 0 ≤ ε := by obtain ⟨c, U, E, -, -, -, -, h⟩ := hM₀; exact (norm_nonneg _).trans h
  have hΛ := nonneg_of_cost hG nG nGi
  have hu₀ := hM₀.isUnit (by linarith)
  have hQ := outsideWeight_mem_window hG hu₀ nG nGi
  -- the error is nonnegative
  have hδ : 0 ≤ c₀ + 52 * ε := by
    have hζ := isDensity_uniform o
    have h3 := hcomp _ _ hζ hζ 0 0 (by rw [abs_zero]; linarith) (by rw [abs_zero]; linarith)
      fun ξ => by linarith
    linarith
  -- one comparison of normalized tests
  have key : ∀ ζ₁ ζ₂ : Matrix o o ℂ, IsDensity ζ₁ → IsDensity ζ₂ → ∀ t₁ t₂ : ℝ, |t₁| ≤ 2 * Λ → |t₂| ≤ 2 * Λ →
      (∀ S ∈ 𝒮, Real.exp t₂ * (trace (S * ζ₂)).re ≤ Real.exp t₁ * (trace (S * ζ₁)).re) →
      Real.exp (-(c₀ + 52 * ε)) * (Real.exp t₂ * (trace (outsideWeight G M₀ * ζ₂)).re) ≤
        Real.exp t₁ * (trace (outsideWeight G M₀ * ζ₁)).re := by
    intro ζ₁ ζ₂ h₁ h₂ t₁ t₂ ht₁ ht₂ ht
    have h3 := hcomp ζ₁ ζ₂ h₁ h₂ t₁ t₂ ht₁ ht₂ fun ξ => pressure_le_of_weight_le hG (hK ξ) (hM ξ) hε h₁ h₂
      (hBc _ h₁) (hBc _ h₂) (hB _ h₁ ξ) (hB _ h₂ ξ) (ht _ (hsub ξ))
    have h4 := weight_le_of_pressure_le (η := 26 * ε + c₀) (t₁ := t₁) (t₂ := t₂) hG hK₀ hM₀ hε h₁ h₂
      (hBc _ h₁) (hBc _ h₂) (hB₀ _ h₁) (hB₀ _ h₂) (by linarith)
    have e : -(26 * ε + c₀ + 26 * ε) = -(c₀ + 52 * ε) := by ring
    rwa [e] at h4
  have hne : 𝒮.Nonempty := ⟨_, hsub (Classical.arbitrary Ξ)⟩
  have hpd : ∀ S ∈ 𝒮, S.PosDef := fun S hS => posDef_of_window (hwin hS)
  obtain ⟨S₀, hS₀, hmin⟩ := hcpt.exists_isMinOn hne
    (Complex.continuous_re.comp continuous_id.matrix_trace).continuousOn
  exact order_criterion_of_posDef hcpt hne hpd (Complex.lt_def.mp (hpd S₀ hS₀).trace_pos).1
    (fun S hS => hmin hS) (posDef_of_window hQ) hδ fun Z₁ Z₂ hZ₁ hZ₂ hn₁ hn₂ hZ =>
      of_normalized_tests hδ (comparable_of_window hQ)
        ⟨_, hne.some_mem, comparable_of_window (hwin hne.some_mem)⟩ key hZ₁ hZ₂ hn₁ hn₂ hZ

/-- **Sections 15.1 and 16.3: relative order from a comparison of pressures**, with the restriction (370). The
amplitude `M₀` has the Hamiltonian `K₀`, and its replacements `M ξ` have the Hamiltonians `K ξ`. All have
nearly the same pressure correction `Bc ζ` for the test of a density `ζ`. Suppose that a comparison of the
pressures of `K - Bc ζ₁ - t₁` and `K - Bc ζ₂ - t₂` for all replacements implies the same comparison for `K₀`
with the additional error `c₀`. Then a positive combination of the weights of the replacements agrees with the
weight of `M₀` in relative order.

It suffices to have the implication for `|t₁|, |t₂| ≤ 2Λ`, where `e^Λ` bounds the norms of `G` and `G⁻¹`, and
for the error `26 ε` in the premise. -/
theorem order_of_replacements_of_bounded [TopologicalSpace Ξ] [CompactSpace Ξ] (hG : IsUnit G)
    (nG : ‖G‖ ≤ Real.exp Λ) (nGi : ‖G⁻¹‖ ≤ Real.exp Λ) (hε : ε ≤ 1 / 6) (hK₀ : K₀.IsHermitian)
    (hK : ∀ ξ, (K ξ).IsHermitian) (hMc : Continuous M) (hM₀ : RegularFor G K₀ ε M₀)
    (hM : ∀ ξ, RegularFor G (K ξ) ε (M ξ)) (hBc : ∀ ζ, IsDensity ζ → (Bc ζ).IsHermitian)
    (hB₀ : ∀ ζ, IsDensity ζ → ‖pressureCorrection G K₀ ζ - Bc ζ‖ ≤ ε)
    (hB : ∀ ζ, IsDensity ζ → ∀ ξ, ‖pressureCorrection G (K ξ) ζ - Bc ζ‖ ≤ ε)
    (hcomp : ∀ ζ₁ ζ₂, IsDensity ζ₁ → IsDensity ζ₂ → ∀ t₁ t₂ : ℝ, |t₁| ≤ 2 * Λ → |t₂| ≤ 2 * Λ →
      (∀ ξ, pressure (K ξ - Bc ζ₂) + t₂ - 26 * ε ≤ pressure (K ξ - Bc ζ₁) + t₁) →
      pressure (K₀ - Bc ζ₂) + t₂ - 26 * ε - c₀ ≤ pressure (K₀ - Bc ζ₁) + t₁) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (ξ : Fin n → Ξ), (∀ j, 0 ≤ a j) ∧
      (∑ j, (a j : ℂ) • outsideWeight G (M (ξ j)) -
        ((1 - (c₀ + 52 * ε) : ℝ) : ℂ) • outsideWeight G M₀).PosSemidef ∧
      (((1 + (c₀ + 52 * ε) : ℝ) : ℂ) • outsideWeight G M₀ -
        ∑ j, (a j : ℂ) • outsideWeight G (M (ξ j))).PosSemidef := by
  rcases isEmpty_or_nonempty o with ho | ho
  · exact replacements_of_isEmpty_left _ _
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact replacements_of_isEmpty_right _ _
  have hu : ∀ ξ, IsUnit (M ξ) := fun ξ => (hM ξ).isUnit (by linarith)
  obtain ⟨n, a, S, ha, hS, h1, h2⟩ := order_of_compact hG nG nGi hε hK₀ hK hM₀ hM hBc hB₀ hB hcomp
    (isCompact_range (continuous_outsideWeight hMc fun ξ => (posDef_gram (hu ξ)).trace_pos.ne'))
    (by rintro _ ⟨ξ, rfl⟩; exact outsideWeight_mem_window hG (hu ξ) nG nGi) fun ξ => ⟨ξ, rfl⟩
  choose ξ hξ using hS
  simp only [← hξ] at h1 h2
  exact ⟨n, a, ξ, ha, h1, h2⟩

/-- **The version for an arbitrary family of replacements**, without continuity and compactness. The cone
need not be closed, but all weights lie in one compact set. This costs an arbitrarily small additional
error `η`. -/
theorem order_of_family_of_bounded (hG : IsUnit G) (nG : ‖G‖ ≤ Real.exp Λ) (nGi : ‖G⁻¹‖ ≤ Real.exp Λ)
    (hε : ε ≤ 1 / 6) (hK₀ : K₀.IsHermitian) (hK : ∀ ξ, (K ξ).IsHermitian) (hM₀ : RegularFor G K₀ ε M₀)
    (hM : ∀ ξ, RegularFor G (K ξ) ε (M ξ)) (hBc : ∀ ζ, IsDensity ζ → (Bc ζ).IsHermitian)
    (hB₀ : ∀ ζ, IsDensity ζ → ‖pressureCorrection G K₀ ζ - Bc ζ‖ ≤ ε)
    (hB : ∀ ζ, IsDensity ζ → ∀ ξ, ‖pressureCorrection G (K ξ) ζ - Bc ζ‖ ≤ ε)
    (hcomp : ∀ ζ₁ ζ₂, IsDensity ζ₁ → IsDensity ζ₂ → ∀ t₁ t₂ : ℝ, |t₁| ≤ 2 * Λ → |t₂| ≤ 2 * Λ →
      (∀ ξ, pressure (K ξ - Bc ζ₂) + t₂ - 26 * ε ≤ pressure (K ξ - Bc ζ₁) + t₁) →
      pressure (K₀ - Bc ζ₂) + t₂ - 26 * ε - c₀ ≤ pressure (K₀ - Bc ζ₁) + t₁) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (ξ : Fin n → Ξ), (∀ j, 0 ≤ a j) ∧
      (∑ j, (a j : ℂ) • outsideWeight G (M (ξ j)) -
        ((1 - (c₀ + 52 * ε + η) : ℝ) : ℂ) • outsideWeight G M₀).PosSemidef ∧
      (((1 + (c₀ + 52 * ε + η) : ℝ) : ℂ) • outsideWeight G M₀ -
        ∑ j, (a j : ℂ) • outsideWeight G (M (ξ j))).PosSemidef := by
  rcases isEmpty_or_nonempty o with ho | ho
  · exact replacements_of_isEmpty_left _ _
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact replacements_of_isEmpty_right _ _
  have hu : ∀ ξ, IsUnit (M ξ) := fun ξ => (hM ξ).isUnit (by linarith)
  have hQ := outsideWeight_mem_window hG (hM₀.isUnit (by linarith)) nG nGi
  have hW : Set.range (fun ξ => outsideWeight G (M ξ)) ⊆ window o Λ := by
    rintro _ ⟨ξ, rfl⟩; exact outsideWeight_mem_window hG (hu ξ) nG nGi
  have hW' := closure_minimal hW isClosed_window
  obtain ⟨n, a, S, ha, hS, h1, h2⟩ := order_of_compact hG nG nGi hε hK₀ hK hM₀ hM hBc hB₀ hB hcomp
    (isCompact_window.of_isClosed_subset isClosed_closure hW') hW' fun ξ => subset_closure ⟨ξ, rfl⟩
  -- approximate the generators by weights of the family
  have hs : 0 ≤ ∑ j, a j := sum_nonneg fun j _ => ha j
  set θ : ℝ := η * Real.exp (-(2 * Λ)) / (1 + ∑ j, a j) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθs : (∑ j, a j) * θ ≤ η * Real.exp (-(2 * Λ)) := by
    rw [hθ, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hη (Real.exp_pos (-(2 * Λ)))]
  have hex : ∀ j, ∃ ξ, ‖outsideWeight G (M ξ) - S j‖ ≤ θ := fun j => by
    obtain ⟨_, ⟨ξ, rfl⟩, h3⟩ := Metric.mem_closure_iff.mp (hS j) θ hθ0
    exact ⟨ξ, by rw [← dist_eq_norm, dist_comm]; exact h3.le⟩
  choose ξ hξ using hex
  set D : Matrix o o ℂ := ∑ j, (a j : ℂ) • (outsideWeight G (M (ξ j)) - S j) with hD
  have hDn : ‖D‖ ≤ η * Real.exp (-(2 * Λ)) := by
    refine (norm_sum_le _ _).trans (le_trans ?_ hθs)
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ha j)]
    exact mul_le_mul_of_nonneg_left (hξ j) (ha j)
  have hDh : D.IsHermitian := by
    rw [IsHermitian, hD, conjTranspose_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_smul, conjTranspose_sub, (hW ⟨ξ j, rfl⟩).1.eq, (hW' (hS j)).1.eq, Complex.star_def,
      Complex.conj_ofReal]
  have hηQ : ((η : ℂ) • outsideWeight G M₀).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, hQ.1.eq, Complex.star_def, Complex.conj_ofReal]
  have hbd : ∀ v, |quad D v| ≤ quad ((η : ℂ) • outsideWeight G M₀) v := fun v => by
    rw [quad_real_smul]
    refine (abs_quad_le D v).trans ((mul_le_mul_of_nonneg_right hDn (sq_nonneg _)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (quad_of_window hQ v).1 hη.le
  have p1 : ((η : ℂ) • outsideWeight G M₀ + D).PosSemidef := posSemidef_of_quad (hηQ.add hDh) fun v => by
    rw [quad_add]; linarith [neg_abs_le (quad D v), hbd v]
  have p2 : ((η : ℂ) • outsideWeight G M₀ - D).PosSemidef := posSemidef_of_quad (hηQ.sub hDh) fun v => by
    rw [quad_sub]; linarith [le_abs_self (quad D v), hbd v]
  have e : ∑ j, (a j : ℂ) • outsideWeight G (M (ξ j)) = ∑ j, (a j : ℂ) • S j + D := by
    rw [hD, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [← smul_add, add_sub_cancel]
  refine ⟨n, a, ξ, ha, ?_, ?_⟩
  · convert h1.add p1 using 1
    rw [e]
    push_cast
    module
  · convert h2.add p2 using 1
    rw [e]
    push_cast
    module

/-- **Sections 15.1 and 16.3: relative order from a comparison of pressures.** The hypothesis `hcomp` has the
form of Proposition 13: a comparison with the error `η₀` for all replacements implies the comparison for the
original Hamiltonian with the error `η₀ + c₀`. -/
theorem order_of_replacements [TopologicalSpace Ξ] [CompactSpace Ξ] (hG : IsUnit G) (hε : ε ≤ 1 / 6)
    (hK₀ : K₀.IsHermitian) (hK : ∀ ξ, (K ξ).IsHermitian) (hMc : Continuous M) (hM₀ : RegularFor G K₀ ε M₀)
    (hM : ∀ ξ, RegularFor G (K ξ) ε (M ξ)) (hBc : ∀ ζ, IsDensity ζ → (Bc ζ).IsHermitian)
    (hB₀ : ∀ ζ, IsDensity ζ → ‖pressureCorrection G K₀ ζ - Bc ζ‖ ≤ ε)
    (hB : ∀ ζ, IsDensity ζ → ∀ ξ, ‖pressureCorrection G (K ξ) ζ - Bc ζ‖ ≤ ε)
    (hcomp : ∀ ζ₁ ζ₂, IsDensity ζ₁ → IsDensity ζ₂ → ∀ t₁ t₂ η₀ : ℝ, 0 ≤ η₀ →
      (∀ ξ, pressure (K ξ - Bc ζ₂) + t₂ - η₀ ≤ pressure (K ξ - Bc ζ₁) + t₁) →
      pressure (K₀ - Bc ζ₂) + t₂ - η₀ - c₀ ≤ pressure (K₀ - Bc ζ₁) + t₁) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (ξ : Fin n → Ξ), (∀ j, 0 ≤ a j) ∧
      (∑ j, (a j : ℂ) • outsideWeight G (M (ξ j)) -
        ((1 - (c₀ + 52 * ε) : ℝ) : ℂ) • outsideWeight G M₀).PosSemidef ∧
      (((1 + (c₀ + 52 * ε) : ℝ) : ℂ) • outsideWeight G M₀ -
        ∑ j, (a j : ℂ) • outsideWeight G (M (ξ j))).PosSemidef := by
  obtain ⟨Λ, nG, nGi⟩ := exists_cost G
  have hε0 : 0 ≤ ε := by obtain ⟨c, U, E, -, -, -, -, h⟩ := hM₀; exact (norm_nonneg _).trans h
  exact order_of_replacements_of_bounded hG nG nGi hε hK₀ hK hMc hM₀ hM hBc hB₀ hB
    fun ζ₁ ζ₂ h₁ h₂ t₁ t₂ _ _ h => hcomp ζ₁ ζ₂ h₁ h₂ t₁ t₂ (26 * ε) (by linarith) h

end Disk

/-! ### The corridor: products on two sides -/

section Corridor
variable {o₁ o₂ ι₁ ι₂ κ : Type*} [Fintype o₁] [DecidableEq o₁] [Fintype o₂] [DecidableEq o₂] [Fintype ι₁]
  [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]

/-- The sites on the two sides of a corridor, regrouped side by side. The outside `o` consists of the two
strips `o₁`, `o₂`, and the inside `ι` of the two adjacent strips `ι₁`, `ι₂` and the rest `κ`. -/
def OrderFromPressure.regroup (eo : o ≃ o₁ × o₂) (ei : ι ≃ (ι₁ × ι₂) × κ) :
    o × ι ≃ ((o₁ × ι₁) × (o₂ × ι₂)) × κ where
  toFun p := ((((eo p.1).1, (ei p.2).1.1), ((eo p.1).2, (ei p.2).1.2)), (ei p.2).2)
  invFun q := (eo.symm (q.1.1.1, q.1.2.1), ei.symm ((q.1.1.2, q.1.2.2), q.2))
  left_inv p := by simp
  right_inv q := by simp

/-- The product of a boundary product `G₁` on one side of a corridor and `G₂` on the other side. It acts as
the identity on the rest `κ` of the inside. -/
def twoSided (eo : o ≃ o₁ × o₂) (ei : ι ≃ (ι₁ × ι₂) × κ) (G₁ : Matrix (o₁ × ι₁) (o₁ × ι₁) ℂ)
    (G₂ : Matrix (o₂ × ι₂) (o₂ × ι₂) ℂ) : Matrix (o × ι) (o × ι) ℂ :=
  ((G₁ ⊗ₖ G₂) ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix (regroup eo ei) (regroup eo ei)

omit [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι] [Fintype o₁] [DecidableEq o₁] [Fintype o₂]
  [DecidableEq o₂] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] in
theorem twoSided_apply (eo : o ≃ o₁ × o₂) (ei : ι ≃ (ι₁ × ι₂) × κ) (G₁ : Matrix (o₁ × ι₁) (o₁ × ι₁) ℂ)
    (G₂ : Matrix (o₂ × ι₂) (o₂ × ι₂) ℂ) (x y : o) (i j : ι) : twoSided eo ei G₁ G₂ (x, i) (y, j) =
      G₁ ((eo x).1, (ei i).1.1) ((eo y).1, (ei j).1.1) * G₂ ((eo x).2, (ei i).1.2) ((eo y).2, (ei j).1.2) *
        (1 : Matrix κ κ ℂ) (ei i).2 (ei j).2 := rfl

/-- The operator `P₁ ⊗ P₂` on the two inside strips. -/
def onStrips (ei : ι ≃ (ι₁ × ι₂) × κ) (P₁ : Matrix ι₁ ι₁ ℂ) (P₂ : Matrix ι₂ ι₂ ℂ) : Matrix ι ι ℂ :=
  ((P₁ ⊗ₖ P₂) ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix ei ei

/-- The reduction of an inside operator to the two strips. -/
def stripMarginal (ei : ι ≃ (ι₁ × ι₂) × κ) (X : Matrix ι ι ℂ) : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  matPtrace2 (X.submatrix ei.symm ei.symm)

omit [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] in
/-- For literal products of index types `onStrips` is `(P₁ ⊗ P₂) ⊗ 1`. -/
theorem onStrips_refl (P₁ : Matrix ι₁ ι₁ ℂ) (P₂ : Matrix ι₂ ι₂ ℂ) :
    onStrips (Equiv.refl ((ι₁ × ι₂) × κ)) P₁ P₂ = (P₁ ⊗ₖ P₂) ⊗ₖ (1 : Matrix κ κ ℂ) := by
  rw [onStrips, Equiv.coe_refl, submatrix_id_id]

omit [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [DecidableEq κ] in
/-- For literal products of index types `stripMarginal` is the partial trace over the last factor. -/
theorem stripMarginal_refl (X : Matrix ((ι₁ × ι₂) × κ) ((ι₁ × ι₂) × κ) ℂ) :
    stripMarginal (Equiv.refl ((ι₁ × ι₂) × κ)) X = matPtrace2 X := by
  rw [stripMarginal, Equiv.refl_symm, Equiv.coe_refl, submatrix_id_id]

/-- A finite positive combination of products of positive matrices. -/
def PosProductSum (X : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℝ) (P₁ : Fin n → Matrix ι₁ ι₁ ℂ) (P₂ : Fin n → Matrix ι₂ ι₂ ℂ), (∀ j, 0 ≤ a j) ∧
    (∀ j, (P₁ j).PosSemidef) ∧ (∀ j, (P₂ j).PosSemidef) ∧ X = ∑ j, (a j : ℂ) • (P₁ j ⊗ₖ P₂ j)

/-- **The premise (394).** On all positive products on the two inside strips the test `e^{t₂} N(ζ₂)` is at
most the test `e^{t₁} N(ζ₁)`. -/
def StripsLE (G : Matrix (o × ι) (o × ι) ℂ) (ei : ι ≃ (ι₁ × ι₂) × κ) (ζ₁ ζ₂ : Matrix o o ℂ) (t₁ t₂ : ℝ) :
    Prop :=
  ∀ (P₁ : Matrix ι₁ ι₁ ℂ) (P₂ : Matrix ι₂ ι₂ ℂ), P₁.PosSemidef → P₂.PosSemidef →
    Real.exp t₂ * (trace (insideTest G ζ₂ * onStrips ei P₁ P₂)).re ≤
      Real.exp t₁ * (trace (insideTest G ζ₁ * onStrips ei P₁ P₂)).re

variable {eo : o ≃ o₁ × o₂} {ei : ι ≃ (ι₁ × ι₂) × κ} {A₁ B₁ G₁ : Matrix (o₁ × ι₁) (o₁ × ι₁) ℂ}
  {A₂ B₂ G₂ : Matrix (o₂ × ι₂) (o₂ × ι₂) ℂ}

namespace OrderFromPressure

omit [DecidableEq o] [DecidableEq ι] [DecidableEq o₁] [DecidableEq o₂] [DecidableEq ι₁] [DecidableEq ι₂] in
theorem twoSided_mul : twoSided eo ei A₁ A₂ * twoSided eo ei B₁ B₂ = twoSided eo ei (A₁ * B₁) (A₂ * B₂) := by
  rw [twoSided, twoSided, twoSided, submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul]

omit [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι] [Fintype o₁] [DecidableEq o₁] [Fintype o₂]
  [DecidableEq o₂] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] in
theorem twoSided_adj : (twoSided eo ei A₁ A₂)ᴴ = twoSided eo ei A₁ᴴ A₂ᴴ := by
  rw [twoSided, twoSided, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_one]

omit [Fintype o] [Fintype ι] [Fintype o₁] [Fintype o₂] [Fintype ι₁] [Fintype ι₂] [Fintype κ] in
theorem twoSided_one : twoSided eo ei (1 : Matrix (o₁ × ι₁) (o₁ × ι₁) ℂ) (1 : Matrix (o₂ × ι₂) (o₂ × ι₂) ℂ) =
    1 := by
  rw [twoSided, one_kronecker_one, one_kronecker_one, submatrix_one_equiv]

theorem isUnit_twoSided (h₁ : IsUnit G₁) (h₂ : IsUnit G₂) : IsUnit (twoSided eo ei G₁ G₂) :=
  isUnit_of_mul (B := twoSided eo ei G₁⁻¹ G₂⁻¹) (by
    rw [twoSided_mul, unit_mul_inv h₁, unit_mul_inv h₂, twoSided_one])

omit [Fintype o] [Fintype ι] [DecidableEq ι] [Fintype o₁] [Fintype o₂] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] in
theorem one_kron_onStrips (P₁ : Matrix ι₁ ι₁ ℂ) (P₂ : Matrix ι₂ ι₂ ℂ) :
    (1 : Matrix o o ℂ) ⊗ₖ onStrips ei P₁ P₂ =
      twoSided eo ei ((1 : Matrix o₁ o₁ ℂ) ⊗ₖ P₁) ((1 : Matrix o₂ o₂ ℂ) ⊗ₖ P₂) := by
  have h : (1 : Matrix o o ℂ) = ((1 : Matrix o₁ o₁ ℂ) ⊗ₖ (1 : Matrix o₂ o₂ ℂ)).submatrix eo eo := by
    rw [one_kronecker_one, submatrix_one_equiv]
  ext p q
  rw [h]
  simp only [twoSided, onStrips, kroneckerMap_apply, submatrix_apply, regroup, Equiv.coe_fn_mk]
  ring

omit [Fintype o] [DecidableEq o] [DecidableEq ι] [Fintype o₁] [DecidableEq o₁] [Fintype o₂]
  [DecidableEq o₂] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- The partial trace over the inside of a product of two sides. -/
theorem ptrace2_twoSided (A₁ : Matrix (o₁ × ι₁) (o₁ × ι₁) ℂ) (A₂ : Matrix (o₂ × ι₂) (o₂ × ι₂) ℂ) :
    matPtrace2 (twoSided eo ei A₁ A₂) =
      (Fintype.card κ : ℂ) • (matPtrace2 A₁ ⊗ₖ matPtrace2 A₂).submatrix eo eo := by
  ext x y
  simp only [matPtrace2, twoSided, submatrix_apply, kroneckerMap_apply, regroup, Equiv.coe_fn_mk,
    Matrix.smul_apply, Matrix.one_apply_eq, mul_one, smul_eq_mul]
  rw [ei.sum_comp fun q : (ι₁ × ι₂) × κ => A₁ ((eo x).1, q.1.1) ((eo y).1, q.1.1) *
    A₂ ((eo x).2, q.1.2) ((eo y).2, q.1.2), Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum, Fintype.sum_prod_type, sum_mul_sum]

end OrderFromPressure

omit [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- **Eq. (394).** Contracting `G G†` with a positive product on the two inside strips leaves a product of
positive matrices on the two outside strips. -/
theorem ptrace2_onStrips (P₁ : Matrix ι₁ ι₁ ℂ) (P₂ : Matrix ι₂ ι₂ ℂ) :
    matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ onStrips ei P₁ P₂) *
      (twoSided eo ei G₁ G₂ * (twoSided eo ei G₁ G₂)ᴴ)) =
    (Fintype.card κ : ℂ) • (matPtrace2 (((1 : Matrix o₁ o₁ ℂ) ⊗ₖ P₁) * (G₁ * G₁ᴴ)) ⊗ₖ
      matPtrace2 (((1 : Matrix o₂ o₂ ℂ) ⊗ₖ P₂) * (G₂ * G₂ᴴ))).submatrix eo eo := by
  rw [one_kron_onStrips (eo := eo), twoSided_adj, twoSided_mul, twoSided_mul, ptrace2_twoSided]

namespace OrderFromPressure

theorem trace_submatrix_mul {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n) (A B : Matrix n n ℂ) :
    trace (A.submatrix e e * B.submatrix e e) = trace (A * B) := by
  rw [submatrix_mul_equiv]
  exact e.sum_comp fun i => (A * B) i i

theorem posDef_submatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    {A : Matrix n n ℂ} (hA : A.PosDef) : (A.submatrix e e).PosDef :=
  (hA.posSemidef.submatrix e).posDef_iff_isUnit.mpr ((isUnit_submatrix_equiv e e).mpr hA.isUnit)

/-- All densities have the same expectation in the normalized identity, which is a product. -/
theorem exists_comparable_product [Nonempty o₁] [Nonempty o₂] (hΛ : 0 ≤ Λ) :
    ∃ S ∈ OrderCriterion.productDensities o₁ o₂, Comparable S Λ := by
  have d₁ := isDensity_uniform o₁
  have d₂ := isDensity_uniform o₂
  refine ⟨_, ⟨(_, _), ⟨⟨d₁.psd, d₁.tr⟩, ⟨d₂.psd, d₂.tr⟩⟩, rfl⟩, fun ζ ζ' h h' => ?_⟩
  have hc : (0 : ℝ) < (Fintype.card o₁ : ℝ)⁻¹ * (Fintype.card o₂ : ℝ)⁻¹ := mul_pos
    (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  have e : ∀ ζ : Matrix (o₁ × o₂) (o₁ × o₂) ℂ, IsDensity ζ →
      (trace (((((Fintype.card o₁ : ℝ)⁻¹ : ℂ) • (1 : Matrix o₁ o₁ ℂ)) ⊗ₖ
        (((Fintype.card o₂ : ℝ)⁻¹ : ℂ) • (1 : Matrix o₂ o₂ ℂ))) * ζ)).re =
      (Fintype.card o₁ : ℝ)⁻¹ * (Fintype.card o₂ : ℝ)⁻¹ := fun ζ h => by
    rw [smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul, Matrix.smul_mul, Matrix.one_mul,
      trace_smul, h.tr, smul_eq_mul, mul_one, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  beta_reduce
  rw [e ζ h, e ζ' h']
  exact ⟨hc, le_mul_of_one_le_left hc.le (Real.one_le_exp (by linarith))⟩

/-- The contraction of `G G†` with a positive operator is positive. -/
theorem ptrace2_posSemidef (G : Matrix (o × ι) (o × ι) ℂ) {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    (matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ P) * (G * Gᴴ))).PosSemidef := by
  obtain ⟨A, hA⟩ := exists_factor hP
  rw [← hA, ← unitalMap_colKr, unitalMap]
  exact posSemidef_sum _ fun k _ => (posSemidef_self_mul_conjTranspose G).conjTranspose_mul_mul_same _

omit [DecidableEq ι₁] [DecidableEq ι₂] in
/-- The pairing of the inside test with positive products on the inside strips. -/
theorem trace_insideTest_onStrips (P₁ : Matrix ι₁ ι₁ ℂ) (P₂ : Matrix ι₂ ι₂ ℂ) (ζ : Matrix o o ℂ) :
    trace (insideTest (twoSided eo ei G₁ G₂) ζ * onStrips ei P₁ P₂) = (Fintype.card κ : ℂ) *
      trace ((matPtrace2 (((1 : Matrix o₁ o₁ ℂ) ⊗ₖ P₁) * (G₁ * G₁ᴴ)) ⊗ₖ
        matPtrace2 (((1 : Matrix o₂ o₂ ℂ) ⊗ₖ P₂) * (G₂ * G₂ᴴ))).submatrix eo eo * ζ) := by
  rw [trace_mul_comm, ← trace_ptrace_mul_insideTest, ptrace2_onStrips, Matrix.smul_mul, trace_smul,
    smul_eq_mul]

/-- A comparison on all products of two densities on the outside strips implies the premise (394). -/
theorem stripsLE_of_products {ζ₁ ζ₂ : Matrix o o ℂ} {t₁ t₂ : ℝ}
    (h : ∀ (P₁ : Matrix o₁ o₁ ℂ) (P₂ : Matrix o₂ o₂ ℂ), IsDensity P₁ → IsDensity P₂ →
      Real.exp t₂ * (trace ((P₁ ⊗ₖ P₂).submatrix eo eo * ζ₂)).re ≤
        Real.exp t₁ * (trace ((P₁ ⊗ₖ P₂).submatrix eo eo * ζ₁)).re) :
    StripsLE (twoSided eo ei G₁ G₂) ei ζ₁ ζ₂ t₁ t₂ := by
  intro P₁ P₂ hP₁ hP₂
  rw [trace_insideTest_onStrips, trace_insideTest_onStrips]
  have hX₁ := ptrace2_posSemidef (o := o₁) G₁ hP₁
  have hX₂ := ptrace2_posSemidef (o := o₂) G₂ hP₂
  set X₁ := matPtrace2 (((1 : Matrix o₁ o₁ ℂ) ⊗ₖ P₁) * (G₁ * G₁ᴴ))
  set X₂ := matPtrace2 (((1 : Matrix o₂ o₂ ℂ) ⊗ₖ P₂) * (G₂ * G₂ᴴ))
  by_cases h1 : X₁ = 0
  · simp [h1]
  by_cases h2 : X₂ = 0
  · simp [h2]
  obtain ⟨x₁, T₁, hx₁, hT₁, e₁⟩ := exists_density hX₁ h1
  obtain ⟨x₂, T₂, hx₂, hT₂, e₂⟩ := exists_density hX₂ h2
  have e : ∀ ζ : Matrix o o ℂ, ((Fintype.card κ : ℂ) * trace ((X₁ ⊗ₖ X₂).submatrix eo eo * ζ)).re =
      (Fintype.card κ * (x₁ * x₂)) * (trace ((T₁ ⊗ₖ T₂).submatrix eo eo * ζ)).re := fun ζ => by
    have h3 : (X₁ ⊗ₖ X₂).submatrix eo eo = ((x₁ * x₂ : ℝ) : ℂ) • (T₁ ⊗ₖ T₂).submatrix eo eo := by
      rw [e₁, e₂, smul_kronecker, kronecker_smul, smul_smul, ← Complex.ofReal_mul]
      rfl
    rw [h3, Matrix.smul_mul, trace_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rw [e, e]
  have h4 := mul_le_mul_of_nonneg_left (h T₁ T₂ hT₁ hT₂)
    (mul_nonneg (Nat.cast_nonneg (Fintype.card κ)) (mul_pos hx₁ hx₂).le : (0 : ℝ) ≤ _)
  linarith

end OrderFromPressure

variable {Bc : Matrix o o ℂ → Matrix ι ι ℂ} {c₀ : ℝ}

omit [DecidableEq o₁] [DecidableEq o₂] [DecidableEq ι] in
/-- Without inside all weights vanish. -/
theorem OrderFromPressure.products_of_isEmpty [IsEmpty ι] (r r' : ℂ) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (P₁ : Fin n → Matrix o₁ o₁ ℂ) (P₂ : Fin n → Matrix o₂ o₂ ℂ),
      (∀ j, 0 ≤ a j) ∧ (∀ j, IsDensity (P₁ j)) ∧ (∀ j, IsDensity (P₂ j)) ∧
      (∑ j, (a j : ℂ) • (P₁ j ⊗ₖ P₂ j).submatrix eo eo - r • outsideWeight G M).PosSemidef ∧
      (r' • outsideWeight G M - ∑ j, (a j : ℂ) • (P₁ j ⊗ₖ P₂ j).submatrix eo eo).PosSemidef := by
  refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_,
    ?_⟩ <;>
  · rw [outsideWeight_of_isEmpty, smul_zero, univ_eq_empty, sum_empty, sub_zero]
    exact .zero

/-- **Section 16.4: a separable approximation from a comparison of pressures**, with the restriction (370).
The boundary product `G` is a product of invertible matrices on the two sides of the corridor. Suppose that
the premise (394) for two densities `ζ₁`, `ζ₂` and the weights `e^{t₁}`, `e^{t₂}` implies the comparison of
the pressures of `K - Bc ζ₁ - t₁` and `K - Bc ζ₂ - t₂` with the error `c₀`. Then a positive combination of
products on the two outside strips agrees with the weight of the amplitude in relative order. -/
theorem order_of_products_of_bounded (hGe : G = twoSided eo ei G₁ G₂) (h₁ : IsUnit G₁) (h₂ : IsUnit G₂)
    (nG : ‖G‖ ≤ Real.exp Λ) (nGi : ‖G⁻¹‖ ≤ Real.exp Λ) (hε : ε ≤ 1 / 6) (hK : K.IsHermitian)
    (hM : RegularFor G K ε M) (hBc : ∀ ζ, IsDensity ζ → (Bc ζ).IsHermitian)
    (hB : ∀ ζ, IsDensity ζ → ‖pressureCorrection G K ζ - Bc ζ‖ ≤ ε)
    (hcomp : ∀ ζ₁ ζ₂, IsDensity ζ₁ → IsDensity ζ₂ → ∀ t₁ t₂ : ℝ, |t₁| ≤ 2 * Λ → |t₂| ≤ 2 * Λ →
      StripsLE G ei ζ₁ ζ₂ t₁ t₂ → pressure (K - Bc ζ₂) + t₂ - c₀ ≤ pressure (K - Bc ζ₁) + t₁) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (P₁ : Fin n → Matrix o₁ o₁ ℂ) (P₂ : Fin n → Matrix o₂ o₂ ℂ),
      (∀ j, 0 ≤ a j) ∧ (∀ j, IsDensity (P₁ j)) ∧ (∀ j, IsDensity (P₂ j)) ∧
      (∑ j, (a j : ℂ) • (P₁ j ⊗ₖ P₂ j).submatrix eo eo -
        ((1 - (c₀ + 26 * ε) : ℝ) : ℂ) • outsideWeight G M).PosSemidef ∧
      (((1 + (c₀ + 26 * ε) : ℝ) : ℂ) • outsideWeight G M -
        ∑ j, (a j : ℂ) • (P₁ j ⊗ₖ P₂ j).submatrix eo eo).PosSemidef := by
  rcases isEmpty_or_nonempty o with ho | ho
  · have h0 : ∀ X : Matrix o o ℂ, X.PosSemidef := fun X => by
      rw [show X = 0 from Subsingleton.elim _ _]; exact .zero
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      h0 _, h0 _⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact products_of_isEmpty _ _
  have hG : IsUnit G := hGe ▸ isUnit_twoSided h₁ h₂
  have hε0 : 0 ≤ ε := by obtain ⟨c, U, E, -, -, -, -, h⟩ := hM; exact (norm_nonneg _).trans h
  have hΛ := nonneg_of_cost hG nG nGi
  have hu := hM.isUnit (by linarith)
  obtain ⟨x⟩ := ho
  haveI : Nonempty o₁ := ⟨(eo x).1⟩
  haveI : Nonempty o₂ := ⟨(eo x).2⟩
  have hδ : 0 ≤ c₀ + 26 * ε := by
    haveI : Nonempty o := ⟨x⟩
    have hζ := isDensity_uniform o
    have h3 := hcomp _ _ hζ hζ 0 0 (by rw [abs_zero]; linarith) (by rw [abs_zero]; linarith)
      fun P₁ P₂ _ _ => le_rfl
    linarith
  -- everything is moved to `o₁ × o₂`
  set Q' := (outsideWeight G M).submatrix eo.symm eo.symm with hQ'
  have hback : ∀ X : Matrix (o₁ × o₂) (o₁ × o₂) ℂ, (X.submatrix eo eo).submatrix eo.symm eo.symm = X :=
    fun X => by ext i j; simp
  have htr : ∀ (S : Matrix o o ℂ) (ζ : Matrix (o₁ × o₂) (o₁ × o₂) ℂ),
      trace (S.submatrix eo.symm eo.symm * ζ) = trace (S * ζ.submatrix eo eo) := fun S ζ => by
    rw [← trace_submatrix_mul eo.symm S, hback]
  have hcQ : Comparable Q' Λ := fun ζ ζ' h h' => by
    rw [hQ', htr, htr]
    exact comparable_of_window (outsideWeight_mem_window hG hu nG nGi) _ _ (h.submatrix eo) (h'.submatrix eo)
  have key : ∀ ζ₁ ζ₂ : Matrix (o₁ × o₂) (o₁ × o₂) ℂ, IsDensity ζ₁ → IsDensity ζ₂ → ∀ t₁ t₂ : ℝ,
      |t₁| ≤ 2 * Λ → |t₂| ≤ 2 * Λ →
      (∀ S ∈ OrderCriterion.productDensities o₁ o₂,
        Real.exp t₂ * (trace (S * ζ₂)).re ≤ Real.exp t₁ * (trace (S * ζ₁)).re) →
      Real.exp (-(c₀ + 26 * ε)) * (Real.exp t₂ * (trace (Q' * ζ₂)).re) ≤
        Real.exp t₁ * (trace (Q' * ζ₁)).re := by
    intro ζ₁ ζ₂ hζ₁ hζ₂ t₁ t₂ ht₁ ht₂ ht
    have d₁ := hζ₁.submatrix eo
    have d₂ := hζ₂.submatrix eo
    have h3 := hcomp _ _ d₁ d₂ t₁ t₂ ht₁ ht₂ (by
      rw [hGe]
      refine stripsLE_of_products fun P₁ P₂ hP₁ hP₂ => ?_
      rw [trace_submatrix_mul, trace_submatrix_mul]
      exact ht _ ⟨(P₁, P₂), ⟨⟨hP₁.psd, hP₁.tr⟩, ⟨hP₂.psd, hP₂.tr⟩⟩, rfl⟩)
    rw [hQ', htr, htr]
    exact weight_le_of_pressure_le hG hK hM (by linarith) d₁ d₂ (hBc _ d₁) (hBc _ d₂) (hB _ d₁) (hB _ d₂) h3
  obtain ⟨n, a, P₁, P₂, ha, hP₁, hP₂, r1, r2⟩ := order_criterion_product
    (posDef_submatrix eo.symm (outsideWeight_posDef hG hu)) hδ
    fun Z₁ Z₂ hZ₁ hZ₂ hn₁ hn₂ hZ => of_normalized_tests hδ hcQ (exists_comparable_product hΛ) key hZ₁ hZ₂
      hn₁ hn₂ (by
      rintro _ ⟨⟨P₁, P₂⟩, ⟨hP₁, hP₂⟩, rfl⟩
      exact hZ P₁ P₂ hP₁.1 hP₁.2 hP₂.1 hP₂.2)
  have hf : ∀ c : ℂ, (c • Q').submatrix eo eo = c • outsideWeight G M := fun c => by
    ext i j; simp [hQ']
  have hs : (∑ j, (a j : ℂ) • (P₁ j ⊗ₖ P₂ j)).submatrix eo eo =
      ∑ j, (a j : ℂ) • (P₁ j ⊗ₖ P₂ j).submatrix eo eo := by
    ext i j; simp only [submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  refine ⟨n, a, P₁, P₂, ha, fun j => ⟨(hP₁ j).1, (hP₁ j).2⟩, fun j => ⟨(hP₂ j).1, (hP₂ j).2⟩, ?_, ?_⟩
  · have h := r1.submatrix eo
    rwa [submatrix_sub, Pi.sub_apply, Pi.sub_apply, hf, hs] at h
  · have h := r2.submatrix eo
    rwa [submatrix_sub, Pi.sub_apply, Pi.sub_apply, hf, hs] at h

/-! ### The fields -/

namespace OrderFromPressure

omit [DecidableEq o] [DecidableEq o₁] [DecidableEq o₂] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- The inside test acts trivially on the part of the inside on which the boundary product acts trivially. -/
theorem exists_insideTest_eq (eo : o ≃ o₁ × o₂) (ei : ι ≃ (ι₁ × ι₂) × κ) (G₁ : Matrix (o₁ × ι₁) (o₁ × ι₁) ℂ)
    (G₂ : Matrix (o₂ × ι₂) (o₂ × ι₂) ℂ) (ζ : Matrix o o ℂ) : ∃ N : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ,
      insideTest (twoSided eo ei G₁ G₂) ζ = (N ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix ei ei := by
  refine ⟨fun p q => ∑ x, ∑ y, ζ x y * ((G₁ * G₁ᴴ) ((eo y).1, p.1) ((eo x).1, q.1) *
    (G₂ * G₂ᴴ) ((eo y).2, p.2) ((eo x).2, q.2)), ?_⟩
  ext i j
  rw [insideTest, twoSided_adj, twoSided_mul]
  simp only [matPtrace1, submatrix_apply, kroneckerMap_apply, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [kroneckerMap_apply, Matrix.one_apply_eq, mul_one, twoSided, submatrix_apply, regroup,
      Equiv.coe_fn_mk]
    ring
  · intro k _ hk
    rw [kroneckerMap_apply, Matrix.one_apply_ne hk.symm, mul_zero, zero_mul]
  · intro h; exact absurd (mem_univ i) h

omit [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- The pairing with an operator that acts on the two strips sees only the reduction to the strips. -/
theorem trace_mul_onStrips (X : Matrix ι ι ℂ) (N : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) :
    trace (X * (N ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix ei ei) = trace (stripMarginal ei X * N) := by
  rw [stripMarginal, trace_ptrace2_mul, ← trace_submatrix_mul ei.symm X]
  congr 2
  ext i j; simp

omit [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] in
theorem stripMarginal_onStrips (P₁ : Matrix ι₁ ι₁ ℂ) (P₂ : Matrix ι₂ ι₂ ℂ) :
    stripMarginal ei (onStrips ei P₁ P₂) = (Fintype.card κ : ℂ) • (P₁ ⊗ₖ P₂) := by
  have h : (onStrips ei P₁ P₂).submatrix ei.symm ei.symm = matKron (P₁ ⊗ₖ P₂) (1 : Matrix κ κ ℂ) := by
    ext i j; simp only [onStrips, submatrix_apply, Equiv.apply_symm_apply]; rfl
  rw [stripMarginal, h, matPtrace2_matKron, trace_one]

omit [DecidableEq o] [DecidableEq o₁] [DecidableEq o₂] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- The premise (394) passes to every operator whose reduction to the two strips is a positive combination of
products. -/
theorem trace_le_of_stripsLE (hGe : G = twoSided eo ei G₁ G₂) {ζ₁ ζ₂ : Matrix o o ℂ} {t₁ t₂ : ℝ}
    (h : StripsLE G ei ζ₁ ζ₂ t₁ t₂) {X : Matrix ι ι ℂ} (hX : PosProductSum (stripMarginal ei X)) :
    Real.exp t₂ * (trace (X * insideTest G ζ₂)).re ≤ Real.exp t₁ * (trace (X * insideTest G ζ₁)).re := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · haveI : IsEmpty ι := ei.isEmpty
    simp [trace]
  obtain ⟨n, a, P₁, P₂, ha, hP₁, hP₂, hX⟩ := hX
  have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have e : ∀ ζ : Matrix o o ℂ, Fintype.card κ * (trace (X * insideTest G ζ)).re =
      ∑ j, a j * (trace (insideTest G ζ * onStrips ei (P₁ j) (P₂ j))).re := by
    intro ζ
    obtain ⟨N, hN⟩ := exists_insideTest_eq eo ei G₁ G₂ ζ
    rw [← hGe] at hN
    have e1 : ∀ j, (trace (insideTest G ζ * onStrips ei (P₁ j) (P₂ j))).re =
        Fintype.card κ * (trace ((P₁ j ⊗ₖ P₂ j) * N)).re := fun j => by
      rw [trace_mul_comm, hN, trace_mul_onStrips, stripMarginal_onStrips, Matrix.smul_mul, trace_smul,
        smul_eq_mul, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    have e2 : (trace (X * insideTest G ζ)).re = ∑ j, a j * (trace ((P₁ j ⊗ₖ P₂ j) * N)).re := by
      rw [hN, trace_mul_onStrips, hX, Matrix.sum_mul, trace_sum, Complex.re_sum]
      exact sum_congr rfl fun j _ => by rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [e2, mul_sum]
    exact sum_congr rfl fun j _ => by rw [e1]; ring
  have key : Real.exp t₂ * (Fintype.card κ * (trace (X * insideTest G ζ₂)).re) ≤
      Real.exp t₁ * (Fintype.card κ * (trace (X * insideTest G ζ₁)).re) := by
    rw [e, e, mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (h (P₁ j) (P₂ j) (hP₁ j) (hP₂ j)) (ha j)
    linarith
  refine le_of_mul_le_mul_left ?_ hc
  linarith

end OrderFromPressure

section Fields
variable {K' : Matrix ι ι ℂ} {ζ₁ ζ₂ : Matrix o o ℂ} {t₁ t₂ : ℝ}

/-- **Eq. (396).** The partition function with a test is that of the corrected Hamiltonian. -/
theorem trace_exp_mul_insideTest [Nonempty ι] (hG : IsUnit G) (hζ : IsDensity ζ) (hK' : K'.IsHermitian) :
    (trace (NormedSpace.exp (-K') * insideTest G ζ)).re =
      Real.exp (pressure (K' - pressureCorrection G K' ζ)) := by
  obtain ⟨A, R, -, -, hRR, -, -, hL⟩ := exists_boundaryTest hG hζ
  have hJ := hL K' hK'
  have e1 : -(K' - pressureCorrection G K' ζ) = testLog G K' ζ := by rw [pressureCorrection]; abel
  have e2 : NormedSpace.exp (-K') = gibbsRoot K' * gibbsRoot K' := by
    have h := (logTest_one hK').rel
    rwa [Matrix.mul_one, Matrix.mul_one] at h
  have e3 : trace (NormedSpace.exp (testLog G K' ζ)) = trace (NormedSpace.exp (-K') * insideTest G ζ) := by
    rw [hJ.rel, hRR, trace_mul_comm, ← Matrix.mul_assoc, e2]
  have hpos : 0 < (trace (NormedSpace.exp (testLog G K' ζ))).re :=
    (Complex.lt_def.mp (posSemidef_exp hJ.hermJ).trace_pos).1
  rw [pressure, e1, Real.exp_log hpos, e3]

omit [DecidableEq o] [DecidableEq o₁] [DecidableEq o₂] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- **Eq. (395).** Let the reduction of `e^{-K'}` to the two inside strips be a positive combination of
products, for instance for a Hamiltonian `K'` on two disjoint arms. Then the premise (394) orders the
partition functions of `K'` with the two tests. -/
theorem trace_exp_le_of_stripsLE (hGe : G = twoSided eo ei G₁ G₂)
    (hs : PosProductSum (stripMarginal ei (NormedSpace.exp (-K')))) (h : StripsLE G ei ζ₁ ζ₂ t₁ t₂) :
    Real.exp t₂ * (trace (NormedSpace.exp (-K') * insideTest G ζ₂)).re ≤
      Real.exp t₁ * (trace (NormedSpace.exp (-K') * insideTest G ζ₁)).re :=
  trace_le_of_stripsLE hGe h hs

omit [DecidableEq o₁] [DecidableEq o₂] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- **Eqs. (395), (396) for the pressures.** -/
theorem pressure_le_of_stripsLE [Nonempty ι] (hGe : G = twoSided eo ei G₁ G₂) (hG : IsUnit G)
    (hK' : K'.IsHermitian) (hs : PosProductSum (stripMarginal ei (NormedSpace.exp (-K'))))
    (h₁ : IsDensity ζ₁) (h₂ : IsDensity ζ₂) (h : StripsLE G ei ζ₁ ζ₂ t₁ t₂) :
    pressure (K' - pressureCorrection G K' ζ₂) + t₂ ≤ pressure (K' - pressureCorrection G K' ζ₁) + t₁ := by
  have h3 := trace_exp_le_of_stripsLE hGe hs h
  rw [trace_exp_mul_insideTest hG h₁ hK', trace_exp_mul_insideTest hG h₂ hK', ← Real.exp_add,
    ← Real.exp_add, Real.exp_le_exp] at h3
  linarith

omit [DecidableEq o₁] [DecidableEq o₂] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- The same with a common correction, up to `2 ε`. This is the hypothesis (320) for the two signs. -/
theorem pressure_le_of_stripsLE' [Nonempty ι] (hGe : G = twoSided eo ei G₁ G₂) (hG : IsUnit G)
    (hK' : K'.IsHermitian) (hs : PosProductSum (stripMarginal ei (NormedSpace.exp (-K'))))
    (h₁ : IsDensity ζ₁) (h₂ : IsDensity ζ₂) {B₁ B₂ : Matrix ι ι ℂ} (hB₁ : B₁.IsHermitian)
    (hB₂ : B₂.IsHermitian) (hε₁ : ‖pressureCorrection G K' ζ₁ - B₁‖ ≤ ε)
    (hε₂ : ‖pressureCorrection G K' ζ₂ - B₂‖ ≤ ε) (h : StripsLE G ei ζ₁ ζ₂ t₁ t₂) :
    pressure (K' - B₂) + t₂ - 2 * ε ≤ pressure (K' - B₁) + t₁ := by
  have h3 := pressure_le_of_stripsLE hGe hG hK' hs h₁ h₂ h
  have key : ∀ {ζ : Matrix o o ℂ} {B : Matrix ι ι ℂ}, IsDensity ζ → B.IsHermitian →
      ‖pressureCorrection G K' ζ - B‖ ≤ ε →
      |pressure (K' - pressureCorrection G K' ζ) - pressure (K' - B)| ≤ ε := fun hζ hB hBε => by
    refine (abs_pressure_sub_le (hK'.sub (pressureCorrection_isHermitian hG hζ hK')) (hK'.sub hB)).trans ?_
    rwa [sub_sub_sub_cancel_left, norm_sub_rev]
  have k1 := abs_le.mp (key h₁ hB₁ hε₁)
  have k2 := abs_le.mp (key h₂ hB₂ hε₂)
  linarith [k1.1, k1.2, k2.1, k2.2]

end Fields

/-- **Section 16.4: a separable approximation from separate fields.** This combines the premise (394), its
consequence (395), (396) for the Hamiltonians `Kf θ` with separate fields, and the order criterion. It
suffices that the comparison (320) for all `Kf θ`, with the error `2 ε`, implies the comparison of the
pressures for `K` with the error `c₀`. -/
theorem order_of_fields {Θ : Type*} {Kf : Θ → Matrix ι ι ℂ} (hGe : G = twoSided eo ei G₁ G₂) (h₁ : IsUnit G₁)
    (h₂ : IsUnit G₂) (nG : ‖G‖ ≤ Real.exp Λ) (nGi : ‖G⁻¹‖ ≤ Real.exp Λ) (hε : ε ≤ 1 / 6) (hK : K.IsHermitian)
    (hM : RegularFor G K ε M) (hKf : ∀ θ, (Kf θ).IsHermitian)
    (hs : ∀ θ, PosProductSum (stripMarginal ei (NormedSpace.exp (-Kf θ))))
    (hBc : ∀ ζ, IsDensity ζ → (Bc ζ).IsHermitian)
    (hB : ∀ ζ, IsDensity ζ → ‖pressureCorrection G K ζ - Bc ζ‖ ≤ ε)
    (hBf : ∀ ζ, IsDensity ζ → ∀ θ, ‖pressureCorrection G (Kf θ) ζ - Bc ζ‖ ≤ ε)
    (hcomp : ∀ ζ₁ ζ₂, IsDensity ζ₁ → IsDensity ζ₂ → ∀ t₁ t₂ : ℝ, |t₁| ≤ 2 * Λ → |t₂| ≤ 2 * Λ →
      (∀ θ, pressure (Kf θ - Bc ζ₂) + t₂ - 2 * ε ≤ pressure (Kf θ - Bc ζ₁) + t₁) →
      pressure (K - Bc ζ₂) + t₂ - c₀ ≤ pressure (K - Bc ζ₁) + t₁) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (P₁ : Fin n → Matrix o₁ o₁ ℂ) (P₂ : Fin n → Matrix o₂ o₂ ℂ),
      (∀ j, 0 ≤ a j) ∧ (∀ j, IsDensity (P₁ j)) ∧ (∀ j, IsDensity (P₂ j)) ∧
      (∑ j, (a j : ℂ) • (P₁ j ⊗ₖ P₂ j).submatrix eo eo -
        ((1 - (c₀ + 26 * ε) : ℝ) : ℂ) • outsideWeight G M).PosSemidef ∧
      (((1 + (c₀ + 26 * ε) : ℝ) : ℂ) • outsideWeight G M -
        ∑ j, (a j : ℂ) • (P₁ j ⊗ₖ P₂ j).submatrix eo eo).PosSemidef := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact products_of_isEmpty _ _
  · exact order_of_products_of_bounded hGe h₁ h₂ nG nGi hε hK hM hBc hB fun ζ₁ ζ₂ d₁ d₂ t₁ t₂ ht₁ ht₂ h =>
      hcomp ζ₁ ζ₂ d₁ d₂ t₁ t₂ ht₁ ht₂ fun θ => pressure_le_of_stripsLE' hGe (hGe ▸ isUnit_twoSided h₁ h₂)
        (hKf θ) (hs θ) d₁ d₂ (hBc _ d₁) (hBc _ d₂) (hBf _ d₁ θ) (hBf _ d₂ θ) h

/-! ### Two arms -/

section Arms
variable {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
  {K₁ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ} {K₂ : Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ}

/-- The inside as two arms, if the sites `κ` away from the strips are divided into `κ₁` and `κ₂`. -/
def OrderFromPressure.arms (ei : ι ≃ (ι₁ × ι₂) × κ) (f : κ ≃ κ₁ × κ₂) : ι ≃ (ι₁ × κ₁) × (ι₂ × κ₂) :=
  (ei.trans ((Equiv.refl (ι₁ × ι₂)).prodCongr f)).trans (Equiv.prodProdProdComm ι₁ ι₂ κ₁ κ₂)

/-- The Hamiltonian with `K₁` on one arm and `K₂` on the other arm, without interaction between them. -/
def onArms (ei : ι ≃ (ι₁ × ι₂) × κ) (f : κ ≃ κ₁ × κ₂) (K₁ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ)
    (K₂ : Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ) : Matrix ι ι ℂ :=
  (K₁ ⊗ₖ (1 : Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ) + (1 : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ) ⊗ₖ K₂).submatrix
    (arms ei f) (arms ei f)

theorem OrderFromPressure.exp_submatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (X : Matrix n n ℂ) :
    NormedSpace.exp (X.submatrix e e) = (NormedSpace.exp X).submatrix e e := by
  letI : NormedAlgebra ℚ (Matrix m m ℂ) := .restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  exact (NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ e.symm)
    (LinearMap.continuous_of_finiteDimensional (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toLinearMap) X).symm

omit [DecidableEq κ] in
/-- For a Hamiltonian on two disjoint arms the reduction of `e^{-K'}` to the two strips is a product. -/
theorem stripMarginal_onArms (f : κ ≃ κ₁ × κ₂) :
    stripMarginal ei (NormedSpace.exp (-onArms ei f K₁ K₂)) =
      matPtrace2 (NormedSpace.exp (-K₁)) ⊗ₖ matPtrace2 (NormedSpace.exp (-K₂)) := by
  have h1 : NormedSpace.exp (-onArms ei f K₁ K₂) =
      (NormedSpace.exp (-K₁) ⊗ₖ NormedSpace.exp (-K₂)).submatrix (arms ei f) (arms ei f) := by
    have h := ex_cut (-1) K₁ K₂
    simp only [ex, neg_smul, one_smul] at h
    rw [← h, ← exp_submatrix]
    rfl
  rw [stripMarginal, h1]
  ext p q
  simp only [matPtrace2, submatrix_apply, kroneckerMap_apply, arms, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Equiv.prodProdProdComm_apply, Prod.map_apply,
    Equiv.coe_refl, id_eq]
  rw [f.sum_comp fun k : κ₁ × κ₂ => NormedSpace.exp (-K₁) (p.1, k.1) (q.1, k.1) *
    NormedSpace.exp (-K₂) (p.2, k.2) (q.2, k.2), Fintype.sum_prod_type, sum_mul_sum]

omit [DecidableEq κ] in
/-- **The marginal in Section 16.4.** For a Hamiltonian on two disjoint arms the reduction of `e^{-K'}` to
the two strips is a positive product. Sites on which `K'` acts trivially may belong to either arm. -/
theorem posProductSum_onArms (f : κ ≃ κ₁ × κ₂) (h₁ : K₁.IsHermitian) (h₂ : K₂.IsHermitian) :
    PosProductSum (stripMarginal ei (NormedSpace.exp (-onArms ei f K₁ K₂))) := by
  refine ⟨1, fun _ => 1, fun _ => matPtrace2 (NormedSpace.exp (-K₁)),
    fun _ => matPtrace2 (NormedSpace.exp (-K₂)), fun _ => zero_le_one,
    fun _ => posSemidef_matPtrace2 (posSemidef_exp h₁.neg).posSemidef,
    fun _ => posSemidef_matPtrace2 (posSemidef_exp h₂.neg).posSemidef, ?_⟩
  rw [stripMarginal_onArms, univ_unique, sum_singleton, Complex.ofReal_one, one_smul]

end Arms

/-! ### Literal products -/

/-- **Section 16.4 for literal products of index types.** The outside is `o₁ × o₂`, the inside is
`(ι₁ × ι₂) × κ`, and `G` is the product of `G₁` and `G₂`. The hypothesis is assumed for all `t₁`, `t₂`. -/
theorem order_of_products {G : Matrix ((o₁ × o₂) × ((ι₁ × ι₂) × κ)) ((o₁ × o₂) × ((ι₁ × ι₂) × κ)) ℂ}
    {K M : Matrix ((ι₁ × ι₂) × κ) ((ι₁ × ι₂) × κ) ℂ}
    {Bc : Matrix (o₁ × o₂) (o₁ × o₂) ℂ → Matrix ((ι₁ × ι₂) × κ) ((ι₁ × ι₂) × κ) ℂ}
    (hGe : ∀ x₁ x₂ i₁ i₂ k y₁ y₂ j₁ j₂ l, G ((x₁, x₂), ((i₁, i₂), k)) ((y₁, y₂), ((j₁, j₂), l)) =
      G₁ (x₁, i₁) (y₁, j₁) * G₂ (x₂, i₂) (y₂, j₂) * (1 : Matrix κ κ ℂ) k l)
    (h₁ : IsUnit G₁) (h₂ : IsUnit G₂) (hε : ε ≤ 1 / 6) (hK : K.IsHermitian) (hM : RegularFor G K ε M)
    (hBc : ∀ ζ, IsDensity ζ → (Bc ζ).IsHermitian)
    (hB : ∀ ζ, IsDensity ζ → ‖pressureCorrection G K ζ - Bc ζ‖ ≤ ε)
    (hcomp : ∀ ζ₁ ζ₂, IsDensity ζ₁ → IsDensity ζ₂ → ∀ t₁ t₂ : ℝ,
      (∀ (P₁ : Matrix ι₁ ι₁ ℂ) (P₂ : Matrix ι₂ ι₂ ℂ), P₁.PosSemidef → P₂.PosSemidef →
        Real.exp t₂ * (trace (insideTest G ζ₂ * ((P₁ ⊗ₖ P₂) ⊗ₖ (1 : Matrix κ κ ℂ)))).re ≤
          Real.exp t₁ * (trace (insideTest G ζ₁ * ((P₁ ⊗ₖ P₂) ⊗ₖ (1 : Matrix κ κ ℂ)))).re) →
      pressure (K - Bc ζ₂) + t₂ - c₀ ≤ pressure (K - Bc ζ₁) + t₁) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (P₁ : Fin n → Matrix o₁ o₁ ℂ) (P₂ : Fin n → Matrix o₂ o₂ ℂ),
      (∀ j, 0 ≤ a j) ∧ (∀ j, IsDensity (P₁ j)) ∧ (∀ j, IsDensity (P₂ j)) ∧
      (∑ j, (a j : ℂ) • (P₁ j ⊗ₖ P₂ j) - ((1 - (c₀ + 26 * ε) : ℝ) : ℂ) • outsideWeight G M).PosSemidef ∧
      (((1 + (c₀ + 26 * ε) : ℝ) : ℂ) • outsideWeight G M - ∑ j, (a j : ℂ) • (P₁ j ⊗ₖ P₂ j)).PosSemidef := by
  obtain ⟨Λ, nG, nGi⟩ := exists_cost G
  have e : G = twoSided (Equiv.refl (o₁ × o₂)) (Equiv.refl ((ι₁ × ι₂) × κ)) G₁ G₂ := by
    ext ⟨⟨x₁, x₂⟩, ⟨⟨i₁, i₂⟩, k⟩⟩ ⟨⟨y₁, y₂⟩, ⟨⟨j₁, j₂⟩, l⟩⟩
    exact hGe x₁ x₂ i₁ i₂ k y₁ y₂ j₁ j₂ l
  obtain ⟨n, a, P₁, P₂, ha, hP₁, hP₂, r1, r2⟩ := order_of_products_of_bounded (c₀ := c₀) (Bc := Bc) e h₁ h₂
    nG nGi hε hK hM hBc hB fun ζ₁ ζ₂ d₁ d₂ t₁ t₂ _ _ h => hcomp ζ₁ ζ₂ d₁ d₂ t₁ t₂ fun P₁ P₂ hP₁ hP₂ => by
      have h3 := h P₁ P₂ hP₁ hP₂
      rwa [onStrips_refl] at h3
  simp only [Equiv.coe_refl, submatrix_id_id] at r1 r2
  exact ⟨n, a, P₁, P₂, ha, hP₁, hP₂, r1, r2⟩

end Corridor

end GibbsDepth
