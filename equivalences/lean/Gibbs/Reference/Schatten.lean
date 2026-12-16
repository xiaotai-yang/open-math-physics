/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from the user-supplied CkgGap project, CkgGap/Core/Schatten.lean.
Modified by Codex for Gibbs. Changes include imports, the Lean 4.29.1 API,
computability annotations and explicit typeclass parameters. See NOTICE.md.
-/
import Gibbs.Reference.MatrixAnalysis
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Schatten Norms, Polar Decomposition, Operator Monotonicity of `log`, and Uhlmann's Theorem

This file continues `CkgGap.Core.MatrixAnalysis` with:
- Singular values, trace norm (`trNorm`), and Schatten `p`-norms.
- Polar decomposition (`A = U * |A|` with `U` unitary for square matrices).
- Trace-norm duality (`‖A‖₁ = sup_{‖V‖≤1} |Tr(V A)|`), triangle inequality, and submultiplicativity.
- Operator monotonicity of `log` and isometry compression of `x^(1+θ)` (for `0 < θ < 1`).
- Powers–Størmer inequality `‖√A - √B‖₂² ≤ ‖A - B‖₁`.
- Uhlmann's theorem and Fuchs–van de Graaf fidelity inequalities.
-/

open scoped Matrix ComplexOrder MatrixOrder

noncomputable section
namespace CkgGap

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### Absolute Value, Singular Values, and Trace Norm -/

/-- Matrix absolute value `|A| = √(Aᴴ A)`. -/
noncomputable def matAbs (A : Matrix m n ℂ) : Matrix n n ℂ :=
  hermFn (Matrix.posSemidef_conjTranspose_mul_self A).1 Real.sqrt

omit [DecidableEq m] in
lemma matAbs_posSemidef (A : Matrix m n ℂ) : (matAbs A).PosSemidef := by
  apply hermFn_posSemidef
  intro i
  exact Real.sqrt_nonneg _

omit [DecidableEq m] in
lemma matAbs_isHermitian (A : Matrix m n ℂ) : (matAbs A).IsHermitian :=
  (matAbs_posSemidef A).1

omit [DecidableEq m] in
lemma matAbs_sq (A : Matrix m n ℂ) : matAbs A * matAbs A = Aᴴ * A := by
  unfold matAbs
  rw [hermFn_mul]
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self A
  have hEq : hermFn hpsd.1 (fun x => Real.sqrt x * Real.sqrt x) = hermFn hpsd.1 id := by
    unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      simp [Real.mul_self_sqrt (hpsd.eigenvalues_nonneg i)]
    · rfl
  rw [hEq, hermFn_eq_spectral]

/-- Singular values of `A : Matrix m n ℂ`, defined as the eigenvalues of `|A| = √(Aᴴ A)`. -/
noncomputable def singVals (A : Matrix m n ℂ) (i : n) : ℝ :=
  Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues i)

omit [DecidableEq m] in
lemma singVals_nonneg (A : Matrix m n ℂ) (i : n) : 0 ≤ singVals A i :=
  Real.sqrt_nonneg _

/-- Trace norm (Schatten 1-norm) `‖A‖₁ = Tr(|A|) = ∑ i, s_i(A)`. -/
noncomputable def trNorm (A : Matrix m n ℂ) : ℝ :=
  ∑ i : n, singVals A i

/-- Schatten `p`-norm `‖A‖_p = (∑ i, s_i(A)^p)^(1/p)` for `p > 0`. -/
noncomputable def schattenNorm (p : ℝ) (A : Matrix m n ℂ) : ℝ :=
  (∑ i : n, singVals A i ^ p) ^ (1 / p)

omit [DecidableEq m] in
lemma trNorm_nonneg (A : Matrix m n ℂ) : 0 ≤ trNorm A :=
  Finset.sum_nonneg (fun i _ => singVals_nonneg A i)

omit [DecidableEq m] in
lemma trNorm_eq_trace_matAbs (A : Matrix m n ℂ) :
    (trNorm A : ℂ) = (matAbs A).trace := by
  unfold trNorm matAbs singVals
  rw [hermFn_trace]
  push_cast
  rfl

omit [DecidableEq m] in
lemma matHsNormSq_eq_sum_singVals_sq (A : Matrix m n ℂ) :
    matHsNormSq A = ∑ i : n, singVals A i ^ 2 := by
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self A
  have htr : (Aᴴ * A).trace = ∑ i : n, (hpsd.1.eigenvalues i : ℂ) := hpsd.1.trace_eq_sum_eigenvalues
  unfold matHsNormSq matInner
  rw [htr, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  simp only [Complex.ofReal_re, singVals]
  exact (Real.sq_sqrt (hpsd.eigenvalues_nonneg i)).symm

lemma hermFn_sqrt_sq {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    hermFn hA.1 Real.sqrt * hermFn hA.1 Real.sqrt = A := by
  rw [hermFn_mul]
  have hEq : hermFn hA.1 (fun x => Real.sqrt x * Real.sqrt x) = hermFn hA.1 id := by
    unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; simp [Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    · rfl
  rw [hEq, hermFn_eq_spectral]

omit [DecidableEq n] in
private lemma vec_eq_zero_of_star_dot_self_re {v : n → ℂ} (h : (star v ⬝ᵥ v).re = 0) : v = 0 := by
  funext j
  have hsum : ∑ k : n, ‖v k‖ ^ 2 = 0 := by
    convert h using 1
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hle : ‖v j‖ ^ 2 ≤ ∑ k : n, ‖v k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hsum ▸ hle) (sq_nonneg _)))

/-- Uniqueness of PSD square root: if `A, B` are positive semidefinite and `B * B = A * A`,
then `B = A`. -/
lemma posSemidef_sqrt_unique {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hsq : B * B = A * A) : B = A := by
  have hmulVec : ∀ i : n, B *ᵥ (hA.1.eigenvectorBasis i : n → ℂ) =
      A *ᵥ (hA.1.eigenvectorBasis i : n → ℂ) := by
    intro i
    let v : n → ℂ := hA.1.eigenvectorBasis i
    set lam : ℝ := hA.1.eigenvalues i
    have hlam : 0 ≤ lam := hA.eigenvalues_nonneg i
    have hAv : A *ᵥ v = (lam : ℂ) • v := by simpa [v] using hA.1.mulVec_eigenvectorBasis i
    have hB2v : (B * B) *ᵥ v = ((lam * lam : ℝ) : ℂ) • v := by
      rw [hsq, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, hAv, smul_smul]
      push_cast; rfl
    by_cases h0 : lam = 0
    · have hnorm0 : (star (B *ᵥ v) ⬝ᵥ (B *ᵥ v)).re = 0 := by
        have h1 : star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = 0 := by
          rw [Matrix.star_mulVec, hB.1.eq, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec, hB2v, h0]
          simp
        rw [h1, Complex.zero_re]
      have hv0 : B *ᵥ v = 0 := vec_eq_zero_of_star_dot_self_re hnorm0
      rw [hv0, hAv, h0]; simp
    · have hpos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm h0)
      let w : n → ℂ := B *ᵥ v - (lam : ℂ) • v
      have hMw : B *ᵥ w + (lam : ℂ) • w = 0 := by
        simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, smul_smul,
          Matrix.mulVec_mulVec, hB2v]
        push_cast; abel
      have hdot0 : (star w ⬝ᵥ (B *ᵥ w)).re + lam * (star w ⬝ᵥ w).re = 0 := by
        have h1 : star w ⬝ᵥ (B *ᵥ w + (lam : ℂ) • w) = 0 := by rw [hMw, dotProduct_zero]
        have hre := congrArg Complex.re h1
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
        exact hre
      have h1_nn : 0 ≤ (star w ⬝ᵥ (B *ᵥ w)).re := hB.re_dotProduct_nonneg w
      have h2_nn : 0 ≤ (star w ⬝ᵥ w).re := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        exact Finset.sum_nonneg (fun k _ => by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
          exact Complex.normSq_nonneg _)
      have hw0 : w = 0 := vec_eq_zero_of_star_dot_self_re (by nlinarith)
      rw [sub_eq_zero.mp hw0, hAv]
  let U : Matrix n n ℂ := hA.1.eigenvectorUnitary
  have hU : B * U = A * U := by
    ext r c
    have hcol := congrFun (hmulVec c) r
    have hcolU : ∀ k, U k c = (hA.1.eigenvectorBasis c : n → ℂ) k := fun k =>
      hA.1.eigenvectorUnitary_apply k c
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hcolU] using hcol
  have hUU : U * (star hA.1.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
  calc B = (B * U) * (star hA.1.eigenvectorUnitary : Matrix n n ℂ) := by
        rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
    _ = (A * U) * (star hA.1.eigenvectorUnitary : Matrix n n ℂ) := by rw [hU]
    _ = A := by rw [Matrix.mul_assoc, hUU, Matrix.mul_one]

/-- For positive semidefinite `A`, `matAbs A = A` and `trNorm A = A.trace.re`. -/
lemma matAbs_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    matAbs A = A :=
  posSemidef_sqrt_unique hA (matAbs_posSemidef A) (by rw [matAbs_sq, hA.1.eq])

lemma trNorm_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    trNorm A = A.trace.re := by
  have := congrArg Complex.re (trNorm_eq_trace_matAbs A)
  simpa [matAbs_of_posSemidef hA] using this

/-! ### Polar Decomposition and Trace-Norm Duality -/

private noncomputable def orthonormalBasisToMatrix (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    Matrix n n ℂ :=
  fun r c => (w c) r

private lemma orthonormalBasisToMatrix_unitary (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    orthonormalBasisToMatrix w ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, orthonormalBasisToMatrix]
  have horth := orthonormal_iff_ite.mp w.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at horth
  exact horth

private lemma orthonormalBasis_change_mulVec {P : Matrix n n ℂ} (hP_h : P.IsHermitian)
    (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (i : n) :
    (orthonormalBasisToMatrix w * (hP_h.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *ᵥ
      (hP_h.eigenvectorBasis i : n → ℂ) = (w i : n → ℂ) := by
  let U : Matrix n n ℂ := hP_h.eigenvectorUnitary
  have hcol : ∀ k, (hP_h.eigenvectorBasis i : n → ℂ) k = U k i := fun k =>
    (hP_h.eigenvectorUnitary_apply k i).symm
  have hVhv : Uᴴ *ᵥ (hP_h.eigenvectorBasis i : n → ℂ) = Pi.single i 1 := by
    funext j
    have h1 : (Uᴴ * U) j i = (1 : Matrix n n ℂ) j i := by
      change ((star hP_h.eigenvectorUnitary : Matrix n n ℂ) * (hP_h.eigenvectorUnitary : Matrix n n ℂ)) j i = _
      rw [Unitary.coe_star_mul_self hP_h.eigenvectorUnitary]
    rw [Matrix.one_apply] at h1
    simp only [Matrix.mulVec, dotProduct, hcol, Pi.single_apply]
    simpa only [Matrix.mul_apply, eq_comm] using h1
  change (orthonormalBasisToMatrix w * Uᴴ) *ᵥ (hP_h.eigenvectorBasis i : n → ℂ) = _
  rw [← Matrix.mulVec_mulVec, hVhv]
  funext r
  simp [Matrix.mulVec, dotProduct, orthonormalBasisToMatrix, Pi.single_apply]

private lemma inner_mulVec_eigenvector {A P : Matrix n n ℂ} (hP_h : P.IsHermitian)
    (hsq : P * P = Aᴴ * A) (i j : n) :
    inner ℂ (WithLp.toLp 2 (A *ᵥ (hP_h.eigenvectorBasis i : n → ℂ)))
      (WithLp.toLp 2 (A *ᵥ (hP_h.eigenvectorBasis j : n → ℂ))) =
      if i = j then ((hP_h.eigenvalues i ^ 2 : ℝ) : ℂ) else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change star (A *ᵥ (hP_h.eigenvectorBasis i : n → ℂ)) ⬝ᵥ (A *ᵥ (hP_h.eigenvectorBasis j : n → ℂ)) = _
  have hPv : ∀ k, P *ᵥ (hP_h.eigenvectorBasis k : n → ℂ) =
      (hP_h.eigenvalues k : ℂ) • (hP_h.eigenvectorBasis k : n → ℂ) := fun k => by
    simpa using hP_h.mulVec_eigenvectorBasis k
  have hvis : ∀ a b, star (hP_h.eigenvectorBasis a : n → ℂ) ⬝ᵥ (hP_h.eigenvectorBasis b : n → ℂ) =
      if a = b then 1 else 0 := by
    intro a b
    have := orthonormal_iff_ite.mp hP_h.eigenvectorBasis.orthonormal a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
    exact this
  have h2 : star (A *ᵥ (hP_h.eigenvectorBasis i : n → ℂ)) ⬝ᵥ (A *ᵥ (hP_h.eigenvectorBasis j : n → ℂ)) =
      star (hP_h.eigenvectorBasis i : n → ℂ) ⬝ᵥ ((P * P) *ᵥ (hP_h.eigenvectorBasis j : n → ℂ)) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hsq]
  have h3 : (P * P) *ᵥ (hP_h.eigenvectorBasis j : n → ℂ) =
      ((hP_h.eigenvalues j ^ 2 : ℝ) : ℂ) • (hP_h.eigenvectorBasis j : n → ℂ) := by
    rw [← Matrix.mulVec_mulVec, hPv j, Matrix.mulVec_smul, hPv j, smul_smul]
    push_cast; rw [sq]
  rw [h2, h3, dotProduct_smul, hvis i j]
  split_ifs with hij
  · subst hij; simp
  · simp

private lemma mulVec_eq_zero_of_eigenvalue_zero {A P : Matrix n n ℂ} (hP_h : P.IsHermitian)
    (hsq : P * P = Aᴴ * A) {c : n} (h0 : hP_h.eigenvalues c = 0) :
    A *ᵥ (hP_h.eigenvectorBasis c : n → ℂ) = 0 := by
  have hn := inner_mulVec_eigenvector hP_h hsq c c
  simp only [ite_true, h0, zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero] at hn
  have hnorm : ‖WithLp.toLp 2 (A *ᵥ (hP_h.eigenvectorBasis c : n → ℂ))‖ = 0 := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 (A *ᵥ (hP_h.eigenvectorBasis c : n → ℂ)))
    rw [hn] at this
    have hsq0 : (‖WithLp.toLp 2 (A *ᵥ (hP_h.eigenvectorBasis c : n → ℂ))‖ : ℂ) ^ 2 = 0 := by
      simpa using this.symm
    exact Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  exact congrArg WithLp.ofLp (norm_eq_zero.mp hnorm)

private lemma polar_matrix_eq_of_cols {A P U : Matrix n n ℂ} (hP_h : P.IsHermitian)
    (hcol_eq : ∀ c : n, A *ᵥ (hP_h.eigenvectorBasis c : n → ℂ) =
      (U * P) *ᵥ (hP_h.eigenvectorBasis c : n → ℂ)) :
    A = U * P := by
  let V : Matrix n n ℂ := hP_h.eigenvectorUnitary
  have hV_unitary : V ∈ Matrix.unitaryGroup n ℂ := hP_h.eigenvectorUnitary.2
  have hmul : A * V = (U * P) * V := by
    ext r c
    have hcolV : ∀ k, V k c = (hP_h.eigenvectorBasis c : n → ℂ) k := fun k =>
      hP_h.eigenvectorUnitary_apply k c
    have hL : (A * V) r c = (A *ᵥ (hP_h.eigenvectorBasis c : n → ℂ)) r := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hcolV]
    have hR : ((U * P) * V) r c = ((U * P) *ᵥ (hP_h.eigenvectorBasis c : n → ℂ)) r := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hcolV]
    rw [hL, hR, hcol_eq c]
  calc A = (A * V) * Vᴴ := by
        rw [Matrix.mul_assoc, unitaryGroup_mul_conjTranspose hV_unitary, Matrix.mul_one]
    _ = ((U * P) * V) * Vᴴ := by rw [hmul]
    _ = U * P := by
        rw [Matrix.mul_assoc, unitaryGroup_mul_conjTranspose hV_unitary, Matrix.mul_one]

private noncomputable def polarVec {A P : Matrix n n ℂ} (hP_h : P.IsHermitian)
    (k : n) : EuclideanSpace ℂ n :=
  ((hP_h.eigenvalues k : ℂ)⁻¹) • WithLp.toLp 2 (A *ᵥ (hP_h.eigenvectorBasis k : n → ℂ))

private lemma orthonormal_polarVec {A P : Matrix n n ℂ} (hP_h : P.IsHermitian)
    (hsq : P * P = Aᴴ * A) :
    Orthonormal ℂ (({k : n | hP_h.eigenvalues k ≠ 0} : Set n).restrict (polarVec (A := A) hP_h)) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [Set.restrict_apply, polarVec, inner_smul_left, inner_smul_right,
    inner_mulVec_eigenvector hP_h hsq i.1 j.1]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, map_inv₀, Complex.conj_ofReal, Complex.ofReal_pow]
    have hne : (hP_h.eigenvalues i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr i.2
    field_simp [hne]
  · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    simp only [if_neg hne, mul_zero]
    simp_all

private lemma polar_col_eq {A P : Matrix n n ℂ} (hP_h : P.IsHermitian)
    (hsq : P * P = Aᴴ * A) (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (hw : ∀ k ∈ ({k : n | hP_h.eigenvalues k ≠ 0} : Set n), w k = polarVec (A := A) hP_h k) (c : n) :
    A *ᵥ (hP_h.eigenvectorBasis c : n → ℂ) =
      ((orthonormalBasisToMatrix w * (hP_h.eigenvectorUnitary : Matrix n n ℂ)ᴴ) * P) *ᵥ
        (hP_h.eigenvectorBasis c : n → ℂ) := by
  have hPv : P *ᵥ (hP_h.eigenvectorBasis c : n → ℂ) =
      (hP_h.eigenvalues c : ℂ) • (hP_h.eigenvectorBasis c : n → ℂ) := by
    simpa using hP_h.mulVec_eigenvectorBasis c
  rw [← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_smul, orthonormalBasis_change_mulVec hP_h w c]
  by_cases h0 : hP_h.eigenvalues c = 0
  · rw [mulVec_eq_zero_of_eigenvalue_zero hP_h hsq h0, h0, Complex.ofReal_zero, zero_smul]
  · have hwc : w c = polarVec (A := A) hP_h c := hw c h0
    rw [hwc, polarVec, WithLp.ofLp_smul, WithLp.ofLp_toLp, smul_smul]
    have hne : (hP_h.eigenvalues c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    rw [mul_inv_cancel₀ hne, one_smul]

private theorem exists_polar_decomp_aux (A P : Matrix n n ℂ)
    (hP_psd : P.PosSemidef) (hsq : P * P = Aᴴ * A) :
    ∃ U ∈ Matrix.unitaryGroup n ℂ, A = U * P ∧ P = Uᴴ * A := by
  have hP_h := hP_psd.1
  have hw₀ := orthonormal_polarVec (A := A) hP_h hsq
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  obtain ⟨w, hw⟩ := hw₀.exists_orthonormalBasis_extension_of_card_eq hcard
  have hU_unitary :
      orthonormalBasisToMatrix w * (hP_h.eigenvectorUnitary : Matrix n n ℂ)ᴴ ∈
        Matrix.unitaryGroup n ℂ :=
    Submonoid.mul_mem _ (orthonormalBasisToMatrix_unitary w)
      (unitaryGroup_conjTranspose hP_h.eigenvectorUnitary.2)
  have hA_eq :
      A = (orthonormalBasisToMatrix w * (hP_h.eigenvectorUnitary : Matrix n n ℂ)ᴴ) * P :=
    polar_matrix_eq_of_cols hP_h (fun c => polar_col_eq hP_h hsq w hw c)
  refine ⟨orthonormalBasisToMatrix w * (hP_h.eigenvectorUnitary : Matrix n n ℂ)ᴴ,
    hU_unitary, hA_eq, ?_⟩
  rw [hA_eq, ← Matrix.mul_assoc, unitaryGroup_conjTranspose_mul hU_unitary, Matrix.one_mul]

/-- Polar decomposition for square matrices: for every `A : Matrix n n ℂ`, there exists a
unitary `U ∈ Matrix.unitaryGroup n ℂ` such that `A = U * matAbs A` and `matAbs A = Uᴴ * A`. -/
theorem exists_polar_decomp (A : Matrix n n ℂ) :
    ∃ U ∈ Matrix.unitaryGroup n ℂ, A = U * matAbs A ∧ matAbs A = Uᴴ * A :=
  exists_polar_decomp_aux A (matAbs A) (matAbs_posSemidef A) (matAbs_sq A)

/-- Trace-norm duality upper bound: `‖Tr(B * A)‖ ≤ ‖B‖ * ‖A‖₁`. -/
theorem norm_trace_mul_le_opNorm_mul_trNorm (B A : Matrix n n ℂ) :
    ‖(B * A).trace‖ ≤ opNorm B * trNorm A := by
  obtain ⟨U, hU, hAU, _⟩ := exists_polar_decomp A
  have hP := matAbs_posSemidef A
  let sP := hermFn hP.1 Real.sqrt
  have hsP_sq : sP * sP = matAbs A := hermFn_sqrt_sq hP
  have hsP_hs : matHsNorm sP = Real.sqrt (trNorm A) := by
    unfold matHsNorm matHsNormSq matInner
    rw [(hermFn_isHermitian hP.1 _).eq, hsP_sq]
    congr 1
    exact (congrArg Complex.re (trNorm_eq_trace_matAbs A)).symm
  calc ‖(B * A).trace‖
      = ‖((B * U * sP) * sP).trace‖ := by rw [hAU, ← hsP_sq]; simp only [Matrix.mul_assoc]
    _ ≤ matHsNorm (B * U * sP) * matHsNorm sP := norm_trace_mul_le_hsNorm _ _
    _ ≤ (opNorm (B * U) * matHsNorm sP) * matHsNorm sP :=
        mul_le_mul_of_nonneg_right (matHsNorm_mul_le_opNorm_mul_hsNorm _ _) (matHsNorm_nonneg _)
    _ = opNorm B * (matHsNorm sP) ^ 2 := by
        rw [opNorm_mul_unitary_right hU, mul_assoc, sq]
    _ = opNorm B * trNorm A := by
        rw [hsP_hs, Real.sq_sqrt (trNorm_nonneg A)]

/-- Trace norm equals the maximum of `‖Tr(U * A)‖` over contractions `‖U‖ ≤ 1`, achieved by
the adjoint polar unitary `Uᴴ`. -/
theorem trNorm_le_of_forall_unitary {A : Matrix n n ℂ} {c : ℝ}
    (h : ∀ U ∈ Matrix.unitaryGroup n ℂ, ‖(U * A).trace‖ ≤ c) : trNorm A ≤ c := by
  obtain ⟨U, hU, _, hP⟩ := exists_polar_decomp A
  have hUh : Uᴴ ∈ Matrix.unitaryGroup n ℂ := unitaryGroup_conjTranspose hU
  have htr : (Uᴴ * A).trace = (trNorm A : ℂ) := by
    rw [← hP, trNorm_eq_trace_matAbs]
  have hle := h Uᴴ hUh
  rw [htr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (trNorm_nonneg A)] at hle
  exact hle

/-- Triangle inequality for the trace norm. -/
theorem trNorm_add_le (A B : Matrix n n ℂ) : trNorm (A + B) ≤ trNorm A + trNorm B := by
  by_cases hn : Nonempty n
  · apply trNorm_le_of_forall_unitary
    intro U hU
    rw [Matrix.mul_add, Matrix.trace_add]
    calc ‖(U * A).trace + (U * B).trace‖
        ≤ ‖(U * A).trace‖ + ‖(U * B).trace‖ := norm_add_le _ _
      _ ≤ opNorm U * trNorm A + opNorm U * trNorm B :=
          add_le_add (norm_trace_mul_le_opNorm_mul_trNorm U A)
            (norm_trace_mul_le_opNorm_mul_trNorm U B)
      _ = trNorm A + trNorm B := by rw [opNorm_unitary hU, one_mul, one_mul]
  · haveI : IsEmpty n := not_nonempty_iff.mp hn
    simp [trNorm]

/-- Submultiplicativity of trace norm against operator norm (left). -/
theorem trNorm_mul_le_opNorm_mul_trNorm (B A : Matrix n n ℂ) :
    trNorm (B * A) ≤ opNorm B * trNorm A := by
  by_cases hn : Nonempty n
  · apply trNorm_le_of_forall_unitary
    intro U hU
    rw [← Matrix.mul_assoc]
    calc ‖((U * B) * A).trace‖
        ≤ opNorm (U * B) * trNorm A := norm_trace_mul_le_opNorm_mul_trNorm (U * B) A
      _ = opNorm B * trNorm A := by rw [opNorm_mul_unitary_left hU]
  · haveI : IsEmpty n := not_nonempty_iff.mp hn
    simp [trNorm]

/-- Trace norm is invariant under conjugate transpose. -/
theorem trNorm_conjTranspose (A : Matrix n n ℂ) : trNorm Aᴴ = trNorm A := by
  by_cases hn : Nonempty n
  · have hle : ∀ X : Matrix n n ℂ, trNorm Xᴴ ≤ trNorm X := by
      intro X
      apply trNorm_le_of_forall_unitary
      intro U hU
      have htr : (U * Xᴴ).trace = star ((X * Uᴴ).trace) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      rw [htr, norm_star, Matrix.trace_mul_comm]
      calc ‖(Uᴴ * X).trace‖
          ≤ opNorm Uᴴ * trNorm X := norm_trace_mul_le_opNorm_mul_trNorm Uᴴ X
        _ = trNorm X := by rw [opNorm_conjTranspose, opNorm_unitary hU, one_mul]
    exact le_antisymm (hle A) (by simpa using hle Aᴴ)
  · haveI : IsEmpty n := not_nonempty_iff.mp hn
    simp [trNorm]

/-- Submultiplicativity of trace norm against operator norm (right). -/
theorem trNorm_mul_le_trNorm_mul_opNorm (A B : Matrix n n ℂ) :
    trNorm (A * B) ≤ trNorm A * opNorm B := by
  calc trNorm (A * B) = trNorm ((A * B)ᴴ) := (trNorm_conjTranspose _).symm
    _ = trNorm (Bᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ ≤ opNorm Bᴴ * trNorm Aᴴ := trNorm_mul_le_opNorm_mul_trNorm Bᴴ Aᴴ
    _ = trNorm A * opNorm B := by rw [opNorm_conjTranspose, trNorm_conjTranspose, mul_comm]

/-- Cauchy–Schwarz bound `‖A * B‖₁ ≤ ‖A‖₂ ‖B‖₂`. -/
theorem trNorm_mul_le_hsNorm_mul_hsNorm (A B : Matrix n n ℂ) :
    trNorm (A * B) ≤ matHsNorm A * matHsNorm B := by
  by_cases hn : Nonempty n
  · apply trNorm_le_of_forall_unitary
    intro U hU
    rw [← Matrix.mul_assoc]
    calc ‖((U * A) * B).trace‖
        ≤ matHsNorm (U * A) * matHsNorm B := norm_trace_mul_le_hsNorm (U * A) B
      _ = matHsNorm A * matHsNorm B := by rw [matHsNorm_mul_unitary_left hU]
  · haveI : IsEmpty n := not_nonempty_iff.mp hn
    simp [trNorm, matHsNorm, matHsNormSq, matInner]

/-! ### Powers–Størmer Inequality -/

/-- Powers–Størmer inequality: for positive semidefinite matrices `A, B`,
`‖√A - √B‖₂² ≤ ‖A - B‖₁`. -/
theorem powers_stormer {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    matHsNormSq (hermFn hA.1 Real.sqrt - hermFn hB.1 Real.sqrt) ≤ trNorm (A - B) := by
  -- Let X = √A - √B (Hermitian), Y = √A + √B (PosSemidef).
  -- Note X * Y + Y * X = 2 (A - B), and write X = X_+ - X_- with |X| = X_+ + X_-,
  -- where P = projection onto X ≥ 0, Q = 1 - P, S = P - Q is unitary with S * X = |X| and X * S = |X|!
  -- Wait: Tr(S (A - B)) = (1/2) Tr(S (X Y + Y X)) = (1/2) (Tr(|X| Y) + Tr(Y |X|)) = Tr(|X| Y)!
  -- And since Y = √A + √B ≥ |X|? Wait: Y - X = 2 √B ≥ 0 and Y + X = 2 √A ≥ 0!
  -- So in the eigenbasis of X with eigenvalues λ_i:
  -- ⟨e_i, Y e_i⟩ ≥ |λ_i| (because ⟨e_i, (Y - X) e_i⟩ ≥ 0 gives ≥ λ_i, and ⟨e_i, (Y + X) e_i⟩ ≥ 0 gives ≥ -λ_i)!
  -- Therefore Tr(|X| Y) = ∑ |λ_i| ⟨e_i, Y e_i⟩ ≥ ∑ |λ_i|² = ‖X‖₂²!!
  -- And Tr(S (A - B)) ≤ ‖S‖ * ‖A - B‖₁ = ‖A - B‖₁!!
  -- OH!! WHAT A 15-LINE PROOF!!
  let sA := hermFn hA.1 Real.sqrt
  let sB := hermFn hB.1 Real.sqrt
  let X := sA - sB
  let Y := sA + sB
  have hsA_psd : sA.PosSemidef := hermFn_posSemidef hA.1 (fun _ => Real.sqrt_nonneg _)
  have hsB_psd : sB.PosSemidef := hermFn_posSemidef hB.1 (fun _ => Real.sqrt_nonneg _)
  have hX_h : X.IsHermitian := hsA_psd.1.sub hsB_psd.1
  have hsA_sq : sA * sA = A := hermFn_sqrt_sq hA
  have hsB_sq : sB * sB = B := hermFn_sqrt_sq hB
  have hXY : X * Y + Y * X = (2 : ℂ) • (A - B) := by
    simp only [X, Y, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      hsA_sq, hsB_sq, two_smul]
    abel
  let sgn : ℝ → ℝ := fun t => if 0 ≤ t then 1 else -1
  let S := hermFn hX_h sgn
  have hS_unitary : S ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      (hermFn_isHermitian hX_h sgn).eq, hermFn_mul]
    exact hermFn_eq_one_of_forall hX_h (fun i => by dsimp [sgn]; split_ifs <;> norm_num)
  have hSX : S * X = hermFn hX_h abs := by
    conv_lhs => rw [← hermFn_eq_spectral hX_h]
    rw [hermFn_mul]
    unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      dsimp only [sgn, id_eq]
      split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    · rfl
  have hXS : X * S = hermFn hX_h abs := by
    conv_lhs => rw [← hermFn_eq_spectral hX_h]
    rw [hermFn_mul]
    unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      dsimp only [sgn, id_eq]
      split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    · rfl
  have htr_id : (S * (A - B)).trace = (hermFn hX_h abs * Y).trace := by
    have h2 : (2 : ℂ) * (S * (A - B)).trace = (2 : ℂ) * (hermFn hX_h abs * Y).trace := by
      calc (2 : ℂ) * (S * (A - B)).trace
          = (S * ((2 : ℂ) • (A - B))).trace := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        _ = (S * (X * Y + Y * X)).trace := by rw [hXY]
        _ = (S * X * Y).trace + (S * Y * X).trace := by
            rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (hermFn hX_h abs * Y).trace + (X * S * Y).trace := by
            rw [hSX, Matrix.trace_mul_cycle S Y X]
        _ = (2 : ℂ) * (hermFn hX_h abs * Y).trace := by rw [hXS]; ring
    exact mul_left_cancel₀ (two_ne_zero) h2
  have hge : matHsNormSq X ≤ (hermFn hX_h abs * Y).trace.re := by
    let U : Matrix n n ℂ := hX_h.eigenvectorUnitary
    have htrY : (hermFn hX_h abs * Y).trace =
        ∑ i : n, ((|hX_h.eigenvalues i| : ℝ) : ℂ) * (star (hX_h.eigenvectorBasis i : n → ℂ) ⬝ᵥ
          (Y *ᵥ (hX_h.eigenvectorBasis i : n → ℂ))) := by
      unfold hermFn
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · simp only [ite_true]
        congr 1
        simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro c _
        have hcol1 : (star hX_h.eigenvectorUnitary : Matrix n n ℂ) i c =
            star ((hX_h.eigenvectorBasis i : n → ℂ) c) := by
          change star ((hX_h.eigenvectorUnitary : Matrix n n ℂ) c i) = _
          rw [hX_h.eigenvectorUnitary_apply c i]
        have hcol2 : (hX_h.eigenvectorUnitary : Matrix n n ℂ) r i =
            (hX_h.eigenvectorBasis i : n → ℂ) r := hX_h.eigenvectorUnitary_apply r i
        rw [hcol1, hcol2]; ring
      · intro j _ hji; simp [hji.symm]
      · intro habs; exact absurd (Finset.mem_univ i) habs
    have hX_normsq : matHsNormSq X = ∑ i : n, |hX_h.eigenvalues i| ^ 2 := by
      unfold matHsNormSq matInner
      rw [hX_h.eq]
      conv_lhs => rw [← hermFn_eq_spectral hX_h]
      rw [hermFn_mul, hermFn_trace, Complex.re_sum]
      apply Finset.sum_congr rfl; intro i _
      simp [sq]
    rw [hX_normsq, htrY, Complex.re_sum]
    apply Finset.sum_le_sum; intro i _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sq]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    -- Show `|λ_i| ≤ Re ⟨v_i, Y v_i⟩` from `Y - X = 2 sB ≥ 0` and `Y + X = 2 sA ≥ 0`!
    let v : n → ℂ := hX_h.eigenvectorBasis i
    have hv_norm : (star v ⬝ᵥ v).re = 1 := by
      have h1 := EuclideanSpace.inner_eq_star_dotProduct (hX_h.eigenvectorBasis i)
        (hX_h.eigenvectorBasis i)
      have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hX_h.eigenvectorBasis i)
      rw [hX_h.eigenvectorBasis.orthonormal.1 i] at h2
      rw [h1, dotProduct_comm] at h2
      simpa [v] using congrArg Complex.re h2
    have hXv : (star v ⬝ᵥ (X *ᵥ v)).re = hX_h.eigenvalues i := by
      have hXv0 : X *ᵥ v = (hX_h.eigenvalues i : ℂ) • v := by
        simpa [v] using hX_h.mulVec_eigenvectorBasis i
      rw [hXv0, dotProduct_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hv_norm, mul_one]
    have h1 : 0 ≤ (star v ⬝ᵥ ((Y - X) *ᵥ v)).re := by
      have hEq : Y - X = (2 : ℂ) • sB := by simp only [X, Y, two_smul]; abel
      rw [hEq]
      exact (hsB_psd.smul (by norm_num : (0 : ℂ) ≤ 2)).re_dotProduct_nonneg v
    have h2 : 0 ≤ (star v ⬝ᵥ ((Y + X) *ᵥ v)).re := by
      have hEq : Y + X = (2 : ℂ) • sA := by simp only [X, Y, two_smul]; abel
      rw [hEq]
      exact (hsA_psd.smul (by norm_num : (0 : ℂ) ≤ 2)).re_dotProduct_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hXv] at h1
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hXv] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hn : Nonempty n
  · calc matHsNormSq X
        ≤ (hermFn hX_h abs * Y).trace.re := hge
      _ = (S * (A - B)).trace.re := by rw [htr_id]
      _ ≤ ‖(S * (A - B)).trace‖ := Complex.re_le_norm _
      _ ≤ opNorm S * trNorm (A - B) := norm_trace_mul_le_opNorm_mul_trNorm S (A - B)
      _ = trNorm (A - B) := by rw [opNorm_unitary hS_unitary, one_mul]
  · haveI : IsEmpty n := not_nonempty_iff.mp hn
    simp [matHsNormSq, matInner, trNorm]

/-! ### Operator Monotonicity of `log` -/

lemma posDef_add_smul_one {A : Matrix n n ℂ} (hA : A.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (A + (t : ℂ) • (1 : Matrix n n ℂ)).PosDef :=
  hA.add_posSemidef (by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · change ((t : ℂ) • (1 : Matrix n n ℂ))ᴴ = _
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one]
    · intro x
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (Complex.zero_le_real.mpr ht)
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp Matrix.PosSemidef.one).2 x))

/-- For `t ≥ 0` and positive definite `A`, `A + t • 1` is positive definite and
`hermFn (A + t • 1) (·⁻¹) = hermFn A (fun x => (x + t)⁻¹)`. -/
lemma hermFn_add_smul_one_inv {A : Matrix n n ℂ} (hA : A.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    hermFn (posDef_add_smul_one hA ht).1 (·⁻¹) = hermFn hA.1 (fun x => (x + t)⁻¹) := by
  have hAt := posDef_add_smul_one hA ht
  have hAt_eq : A + (t : ℂ) • (1 : Matrix n n ℂ) = hermFn hA.1 (fun x => x + t) := by
    conv_lhs => rw [← hermFn_eq_spectral hA.1, ← hermFn_one hA.1]
    unfold hermFn
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  have hprod : (A + (t : ℂ) • (1 : Matrix n n ℂ)) * hermFn hA.1 (fun x => (x + t)⁻¹) = 1 := by
    rw [hAt_eq, hermFn_mul, ← hermFn_one hA.1]
    unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      have hpos : 0 < hA.1.eigenvalues i + t := add_pos_of_pos_of_nonneg (hA.eigenvalues_pos i) ht
      simp [mul_inv_cancel₀ (ne_of_gt hpos)]
    · rfl
  calc hermFn hAt.1 (·⁻¹)
      = hermFn hAt.1 (·⁻¹) * ((A + (t : ℂ) • 1) * hermFn hA.1 (fun x => (x + t)⁻¹)) := by
        rw [hprod, Matrix.mul_one]
    _ = (hermFn hAt.1 (·⁻¹) * (A + (t : ℂ) • 1)) * hermFn hA.1 (fun x => (x + t)⁻¹) := by
        rw [Matrix.mul_assoc]
    _ = hermFn hA.1 (fun x => (x + t)⁻¹) := by rw [mul_hermFn_inv hAt, Matrix.one_mul]

private lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    have h1 := hf j (Finset.mem_insert_self j s)
    have h2 := intervalIntegrable_sum_finset s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma intervalIntegral_inv_sub_inv {x M : ℝ} (hx : 0 < x) (hM : 0 ≤ M) :
    ∫ t in (0 : ℝ)..M, ((1 + t)⁻¹ - (x + t)⁻¹) = Real.log x + Real.log ((1 + M) / (x + M)) := by
  have h1 : ∀ t ∈ Set.uIcc (0 : ℝ) M,
      HasDerivAt (fun s => Real.log (1 + s) - Real.log (x + s)) ((1 + t)⁻¹ - (x + t)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hM] at ht
    have h1t : (1 + t) ≠ 0 := by linarith [ht.1]
    have hxt : (x + t) ≠ 0 := by linarith [ht.1]
    have d1 : HasDerivAt (fun s => Real.log (1 + s)) ((1 + t)⁻¹) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1t
      simpa [one_div] using this
    have d2 : HasDerivAt (fun s => Real.log (x + s)) ((x + t)⁻¹) t := by
      have := ((hasDerivAt_id t).const_add x).log hxt
      simpa [one_div] using this
    exact d1.sub d2
  have hint : IntervalIntegrable (fun t => (1 + t)⁻¹ - (x + t)⁻¹) MeasureTheory.volume 0 M := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hM]
    apply ContinuousOn.sub
    · exact (continuousOn_const.add continuousOn_id).inv₀ (fun t ht => by
        show 1 + t ≠ 0; linarith [ht.1])
    · exact (continuousOn_const.add continuousOn_id).inv₀ (fun t ht => by
        show x + t ≠ 0; linarith [ht.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hint]
  simp only [add_zero, Real.log_one, zero_sub, sub_neg_eq_add]
  rw [Real.log_div (by linarith) (by linarith)]
  ring

/-- Operator monotonicity of `log`: if `0 < A ≤ B`, then `log A ≤ log B`. -/
theorem op_monotone_log {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    hermFn hA.1 Real.log ≤ hermFn hB.1 Real.log := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(hermFn_isHermitian hB.1 _).sub (hermFn_isHermitian hA.1 _), ?_⟩
  intro v
  have hquad : ∀ {P : Matrix n n ℂ} (hP : P.IsHermitian) (f : ℝ → ℝ),
      star v ⬝ᵥ (hermFn hP f *ᵥ v) =
        ((∑ i : n, f (hP.eigenvalues i) *
            ‖((star hP.eigenvectorUnitary : Matrix n n ℂ) *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
    intro P hP f
    let U : Matrix n n ℂ := hP.eigenvectorUnitary
    let y : n → ℂ := Uᴴ *ᵥ v
    change star v ⬝ᵥ ((U * Matrix.diagonal (fun i => (f (hP.eigenvalues i) : ℂ)) * Uᴴ) *ᵥ v) = _
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hstar : star v ᵥ* U = star y := by
      change star v ᵥ* U = star (Uᴴ *ᵥ v)
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hstar]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_pow]
    apply Finset.sum_congr rfl; intro i _
    have hy : y i = ((star hP.eigenvectorUnitary : Matrix n n ℂ) *ᵥ v) i := rfl
    rw [Complex.star_def, mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, hy]
  rw [Matrix.sub_mulVec, dotProduct_sub, hquad hB.1 Real.log, hquad hA.1 Real.log,
    ← Complex.ofReal_sub, Complex.zero_le_real]
  set wA : n → ℝ := fun i => ‖((star hA.1.eigenvectorUnitary : Matrix n n ℂ) *ᵥ v) i‖ ^ 2
  set wB : n → ℝ := fun i => ‖((star hB.1.eigenvectorUnitary : Matrix n n ℂ) *ᵥ v) i‖ ^ 2
  set lamA : n → ℝ := hA.1.eigenvalues
  set lamB : n → ℝ := hB.1.eigenvalues
  have hlamA : ∀ i, 0 < lamA i := hA.eigenvalues_pos
  have hlamB : ∀ i, 0 < lamB i := hB.eigenvalues_pos
  have hw_sum_eq : ∑ i : n, wB i = ∑ i : n, wA i := by
    have h1 := hquad hB.1 (fun _ => 1)
    have h2 := hquad hA.1 (fun _ => 1)
    rw [hermFn_one] at h1 h2
    have hre := congrArg Complex.re (h1.symm.trans h2)
    rw [Complex.ofReal_re, Complex.ofReal_re] at hre
    simpa [wA, wB] using hre
  have hgeM : ∀ M : ℝ, 0 ≤ M →
      0 ≤ ∑ i : n, (Real.log (lamB i) + Real.log ((1 + M) / (lamB i + M))) * wB i -
          ∑ i : n, (Real.log (lamA i) + Real.log ((1 + M) / (lamA i + M))) * wA i := by
    intro M hM
    have hcont : ∀ (c w : ℝ), 0 < c →
        IntervalIntegrable (fun t => ((1 + t)⁻¹ - (c + t)⁻¹) * w) MeasureTheory.volume 0 M := by
      intro c w hc
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hM]
      exact (((continuousOn_const.add continuousOn_id).inv₀ (fun t ht => by
        show 1 + t ≠ 0; linarith [ht.1])).sub
        ((continuousOn_const.add continuousOn_id).inv₀ (fun t ht => by
          show c + t ≠ 0; linarith [ht.1]))).mul continuousOn_const
    have hintA : ∀ i ∈ (Finset.univ : Finset n),
        IntervalIntegrable (fun t => ((1 + t)⁻¹ - (lamA i + t)⁻¹) * wA i) MeasureTheory.volume 0 M :=
      fun i _ => hcont (lamA i) (wA i) (hlamA i)
    have hintB : ∀ i ∈ (Finset.univ : Finset n),
        IntervalIntegrable (fun t => ((1 + t)⁻¹ - (lamB i + t)⁻¹) * wB i) MeasureTheory.volume 0 M :=
      fun i _ => hcont (lamB i) (wB i) (hlamB i)
    have hsumB : ∑ i : n, (Real.log (lamB i) + Real.log ((1 + M) / (lamB i + M))) * wB i =
        ∫ t in (0 : ℝ)..M, ∑ i : n, ((1 + t)⁻¹ - (lamB i + t)⁻¹) * wB i := by
      rw [intervalIntegral_sum_finset _ _ hintB]
      apply Finset.sum_congr rfl; intro i _
      rw [intervalIntegral.integral_mul_const, intervalIntegral_inv_sub_inv (hlamB i) hM]
    have hsumA : ∑ i : n, (Real.log (lamA i) + Real.log ((1 + M) / (lamA i + M))) * wA i =
        ∫ t in (0 : ℝ)..M, ∑ i : n, ((1 + t)⁻¹ - (lamA i + t)⁻¹) * wA i := by
      rw [intervalIntegral_sum_finset _ _ hintA]
      apply Finset.sum_congr rfl; intro i _
      rw [intervalIntegral.integral_mul_const, intervalIntegral_inv_sub_inv (hlamA i) hM]
    have hEq :
        ∑ i : n, (Real.log (lamB i) + Real.log ((1 + M) / (lamB i + M))) * wB i -
        ∑ i : n, (Real.log (lamA i) + Real.log ((1 + M) / (lamA i + M))) * wA i =
        ∫ t in (0 : ℝ)..M,
          (∑ i : n, (lamA i + t)⁻¹ * wA i - ∑ i : n, (lamB i + t)⁻¹ * wB i) := by
      rw [hsumB, hsumA, ← intervalIntegral.integral_sub
        (intervalIntegrable_sum_finset _ _ hintB) (intervalIntegrable_sum_finset _ _ hintA)]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum_eq]
      ring
    rw [hEq]
    apply intervalIntegral.integral_nonneg hM
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hAt_pd := posDef_add_smul_one hA ht0
    have hBt_pd := posDef_add_smul_one hB ht0
    have hABt : A + (t : ℂ) • (1 : Matrix n n ℂ) ≤ B + (t : ℂ) • (1 : Matrix n n ℂ) := by
      rw [Matrix.le_iff]
      have hsub : B + (t : ℂ) • (1 : Matrix n n ℂ) - (A + (t : ℂ) • (1 : Matrix n n ℂ)) = B - A := by
        abel
      rw [hsub]
      exact Matrix.le_iff.mp hAB
    have hanti := op_antitone_inv hAt_pd hBt_pd hABt
    rw [hermFn_add_smul_one_inv hA ht0, hermFn_add_smul_one_inv hB ht0] at hanti
    have hre := (Matrix.le_iff.mp hanti).re_dotProduct_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, hquad hA.1 _, hquad hB.1 _,
      ← Complex.ofReal_sub, RCLike.re_to_complex, Complex.ofReal_re] at hre
    exact hre
  have htend_log : ∀ x : ℝ, 0 < x →
      Filter.Tendsto (fun M : ℝ => Real.log ((1 + M) / (x + M))) Filter.atTop (nhds 0) := by
    intro x hx
    have hlim : Filter.Tendsto (fun M : ℝ => (1 + M) / (x + M)) Filter.atTop (nhds 1) := by
      have hEq : ∀ᶠ M : ℝ in Filter.atTop, (1 + M) / (x + M) = (1 / M + 1) / (x / M + 1) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
        field_simp [ne_of_gt hM]
      rw [Filter.tendsto_congr' hEq]
      have h1 : Filter.Tendsto (fun M : ℝ => 1 / M + 1) Filter.atTop (nhds (0 + 1)) :=
        (tendsto_const_nhds.div_atTop Filter.tendsto_id).add tendsto_const_nhds
      have h2 : Filter.Tendsto (fun M : ℝ => x / M + 1) Filter.atTop (nhds (0 + 1)) :=
        (tendsto_const_nhds.div_atTop Filter.tendsto_id).add tendsto_const_nhds
      have hdiv : Filter.Tendsto (fun M : ℝ => (1 / M + 1) / (x / M + 1)) Filter.atTop
          (nhds ((0 + 1) / (0 + 1))) := h1.div h2 (by norm_num)
      simpa only [zero_add, div_one] using hdiv
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hlim
    simpa only [Real.log_one, Function.comp_def] using hlog
  have htend_sum : ∀ (f : n → ℝ → ℝ) (L : n → ℝ),
      (∀ i, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) →
      Filter.Tendsto (fun M => ∑ i : n, f i M) Filter.atTop (nhds (∑ i : n, L i)) := by
    intro f L hf
    have hfin : ∀ s : Finset n,
        Filter.Tendsto (fun M => ∑ i ∈ s, f i M) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact (hf j).add ih
    exact hfin Finset.univ
  have htend : Filter.Tendsto
      (fun M : ℝ =>
        ∑ i : n, (Real.log (lamB i) + Real.log ((1 + M) / (lamB i + M))) * wB i -
        ∑ i : n, (Real.log (lamA i) + Real.log ((1 + M) / (lamA i + M))) * wA i)
      Filter.atTop
      (nhds (∑ i : n, Real.log (lamB i) * wB i -
             ∑ i : n, Real.log (lamA i) * wA i)) := by
    apply Filter.Tendsto.sub
    · exact htend_sum _ _ (fun i => by
        simpa only [add_zero] using
          ((tendsto_const_nhds.add (htend_log _ (hlamB i))).mul_const (wB i)))
    · exact htend_sum _ _ (fun i => by
        simpa only [add_zero] using
          ((tendsto_const_nhds.add (htend_log _ (hlamA i))).mul_const (wA i)))
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, hgeM⟩)

/-! ### Uhlmann's Theorem and Fuchs–van de Graaf Inequalities -/

omit [DecidableEq n] [DecidableEq m] in
lemma posSemidef_mul_conjTranspose_self (Y : Matrix m n ℂ) : (Y * Yᴴ).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self Yᴴ
  rwa [Matrix.conjTranspose_conjTranspose] at h

/-- Quantum fidelity `F(ρ₁, ρ₂) = ‖√ρ₁ √ρ₂‖₁` for positive semidefinite matrices. -/
noncomputable def fidelity {ρ₁ ρ₂ : Matrix n n ℂ}
    (h₁ : ρ₁.PosSemidef) (h₂ : ρ₂.PosSemidef) : ℝ :=
  trNorm (hermFn h₁.1 Real.sqrt * hermFn h₂.1 Real.sqrt)

/-- Uhlmann's theorem for square purifications: if `Y₁ * Y₁ᴴ = ρ₁` and `Y₂ * Y₂ᴴ = ρ₂`,
there exists a unitary `U` on the reference space such that `Tr(Y₁ᴴ * (Y₂ * U)) = F(ρ₁, ρ₂)`. -/
theorem uhlmann_square (Y₁ Y₂ : Matrix n n ℂ) :
    ∃ U ∈ Matrix.unitaryGroup n ℂ,
      (Y₁ᴴ * (Y₂ * U)).trace =
        (fidelity (posSemidef_mul_conjTranspose_self Y₁)
          (posSemidef_mul_conjTranspose_self Y₂) : ℂ) := by
  have h₁ : (Y₁ * Y₁ᴴ).PosSemidef := posSemidef_mul_conjTranspose_self Y₁
  have h₂ : (Y₂ * Y₂ᴴ).PosSemidef := posSemidef_mul_conjTranspose_self Y₂
  obtain ⟨V₁, hV₁, hY₁h, _⟩ := exists_polar_decomp Y₁ᴴ
  obtain ⟨V₂, hV₂, hY₂h, _⟩ := exists_polar_decomp Y₂ᴴ
  have hY₁ : Y₁ = hermFn h₁.1 Real.sqrt * V₁ᴴ := by
    have h1 := congrArg Matrix.conjTranspose hY₁h
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, (matAbs_isHermitian Y₁ᴴ).eq] at h1
    have hpsd : (hermFn h₁.1 Real.sqrt).PosSemidef :=
      hermFn_posSemidef h₁.1 (fun _ => Real.sqrt_nonneg _)
    have hEq : matAbs Y₁ᴴ = hermFn h₁.1 Real.sqrt := by
      apply posSemidef_sqrt_unique hpsd (matAbs_posSemidef Y₁ᴴ)
      rw [matAbs_sq, Matrix.conjTranspose_conjTranspose, hermFn_sqrt_sq h₁]
    rwa [hEq] at h1
  have hY₂ : Y₂ = hermFn h₂.1 Real.sqrt * V₂ᴴ := by
    have h2 := congrArg Matrix.conjTranspose hY₂h
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, (matAbs_isHermitian Y₂ᴴ).eq] at h2
    have hpsd : (hermFn h₂.1 Real.sqrt).PosSemidef :=
      hermFn_posSemidef h₂.1 (fun _ => Real.sqrt_nonneg _)
    have hEq : matAbs Y₂ᴴ = hermFn h₂.1 Real.sqrt := by
      apply posSemidef_sqrt_unique hpsd (matAbs_posSemidef Y₂ᴴ)
      rw [matAbs_sq, Matrix.conjTranspose_conjTranspose, hermFn_sqrt_sq h₂]
    rwa [hEq] at h2
  let s₁ := hermFn h₁.1 Real.sqrt
  let s₂ := hermFn h₂.1 Real.sqrt
  obtain ⟨U₀, hU₀, _, hU₀P⟩ := exists_polar_decomp (s₁ * s₂)
  let U : Matrix n n ℂ := V₂ * U₀ᴴ * V₁ᴴ
  have hU : U ∈ Matrix.unitaryGroup n ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hV₂ (unitaryGroup_conjTranspose hU₀))
      (unitaryGroup_conjTranspose hV₁)
  refine ⟨U, hU, ?_⟩
  have hY₁h_eq : Y₁ᴴ = V₁ * s₁ := by
    rw [hY₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (hermFn_isHermitian h₁.1 _).eq]
  have hV₂inv : V₂ᴴ * V₂ = 1 := unitaryGroup_conjTranspose_mul hV₂
  have hV₁inv : V₁ᴴ * V₁ = 1 := unitaryGroup_conjTranspose_mul hV₁
  calc (Y₁ᴴ * (Y₂ * U)).trace
      = (V₁ * s₁ * (s₂ * V₂ᴴ * (V₂ * U₀ᴴ * V₁ᴴ))).trace := by rw [hY₁h_eq, hY₂]
    _ = ((V₁ * (s₁ * s₂ * (V₂ᴴ * V₂) * U₀ᴴ)) * V₁ᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (V₁ᴴ * V₁ * (s₁ * s₂ * U₀ᴴ)).trace := by
        rw [hV₂inv, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = (U₀ᴴ * (s₁ * s₂)).trace := by
        rw [hV₁inv, Matrix.one_mul, Matrix.trace_mul_comm]
    _ = (matAbs (s₁ * s₂)).trace := by rw [← hU₀P]
    _ = (fidelity h₁ h₂ : ℂ) := (trNorm_eq_trace_matAbs (s₁ * s₂)).symm

/-- Lower Fuchs–van de Graaf inequality: for density matrices `ρ₁, ρ₂` (`Tr = 1`),
`2 * (1 - F(ρ₁, ρ₂)) ≤ ‖ρ₁ - ρ₂‖₁`. -/
theorem two_mul_one_sub_fidelity_le_trNorm {ρ₁ ρ₂ : Matrix n n ℂ}
    (h₁ : ρ₁.PosSemidef) (h₂ : ρ₂.PosSemidef)
    (htr₁ : ρ₁.trace = 1) (htr₂ : ρ₂.trace = 1) :
    2 * (1 - fidelity h₁ h₂) ≤ trNorm (ρ₁ - ρ₂) := by
  let s₁ := hermFn h₁.1 Real.sqrt
  let s₂ := hermFn h₂.1 Real.sqrt
  have hs₁_sq : s₁ * s₁ = ρ₁ := hermFn_sqrt_sq h₁
  have hs₂_sq : s₂ * s₂ = ρ₂ := hermFn_sqrt_sq h₂
  have hexpand : matHsNormSq (s₁ - s₂) = 2 - 2 * (s₁ * s₂).trace.re := by
    unfold matHsNormSq matInner
    rw [Matrix.conjTranspose_sub, (hermFn_isHermitian h₁.1 _).eq, (hermFn_isHermitian h₂.1 _).eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hs₁_sq, hs₂_sq,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, htr₁, htr₂, Matrix.trace_mul_comm s₂ s₁]
    simp only [Complex.sub_re, Complex.one_re]
    ring
  have htr_le_F : (s₁ * s₂).trace.re ≤ fidelity h₁ h₂ := by
    by_cases hn : Nonempty n
    · calc (s₁ * s₂).trace.re
          ≤ ‖(1 * (s₁ * s₂)).trace‖ := by rw [Matrix.one_mul]; exact Complex.re_le_norm _
        _ ≤ opNorm (1 : Matrix n n ℂ) * trNorm (s₁ * s₂) :=
            norm_trace_mul_le_opNorm_mul_trNorm 1 (s₁ * s₂)
        _ = fidelity h₁ h₂ := by rw [opNorm_one, one_mul]; rfl
    · have : IsEmpty n := not_nonempty_iff.mp hn
      simp [fidelity, trNorm, Matrix.trace]
  have hps := powers_stormer h₁ h₂
  rw [hexpand] at hps
  linarith

/-! ### Operator Convexity of `x^(1 + θ)` under Isometry Compression (for Lemma 22) -/

private lemma integrableOn_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (E : Set ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) E MeasureTheory.volume) :
    MeasureTheory.IntegrableOn (fun t => ∑ i ∈ s, f i t) E MeasureTheory.volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma setIntegral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (E : Set ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) E MeasureTheory.volume) :
    ∫ t in E, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in E, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    have h1 := hf j (Finset.mem_insert_self j s)
    have h2 := integrableOn_finset_sum' s f E (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [MeasureTheory.integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma integrableOn_rpow_div_one_add {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (θ - 1) / (1 + t)) (Set.Ioi 0) MeasureTheory.volume := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; by_cases h1 : t ≤ 1
      · exact Or.inl ⟨ht, h1⟩
      · exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · linarith
  rw [hsplit]
  apply MeasureTheory.IntegrableOn.union
  · have hdom : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (θ - 1)) (Set.Ioc 0 1) MeasureTheory.volume := by
      have hi : IntervalIntegrable (fun t : ℝ => t ^ (θ - 1)) MeasureTheory.volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact hi.1
    refine hdom.mono' ?_ ?_
    · refine ((continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt (Set.mem_Ioc.mp ht).1))).div
        (continuousOn_const.add continuousOn_id)
        (fun t ht => by show 1 + t ≠ 0; linarith [(Set.mem_Ioc.mp ht).1])).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := (Set.mem_Ioc.mp ht).1
      have hpos : 0 ≤ t ^ (θ - 1) := Real.rpow_nonneg (le_of_lt ht0) _
      have h1 : 1 ≤ 1 + t := by linarith
      rw [Real.norm_of_nonneg (div_nonneg hpos (by linarith))]
      exact div_le_self hpos h1
  · have hdom : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (θ - 2)) (Set.Ioi 1) MeasureTheory.volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' ?_ ?_
    · refine ((continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp ht))))).div
        (continuousOn_const.add continuousOn_id)
        (fun t ht => by show 1 + t ≠ 0; linarith [Set.mem_Ioi.mp ht])).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := Set.mem_Ioi.mp ht
      have htpos : 0 < t := lt_trans zero_lt_one ht1
      have hpos : 0 ≤ t ^ (θ - 1) := Real.rpow_nonneg (le_of_lt htpos) _
      rw [Real.norm_of_nonneg (div_nonneg hpos (by linarith))]
      calc t ^ (θ - 1) / (1 + t)
          ≤ t ^ (θ - 1) / t := div_le_div_of_nonneg_left hpos htpos (by linarith)
        _ = t ^ (θ - 1) * t ^ (-1 : ℝ) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
        _ = t ^ ((θ - 1) + (-1)) := (Real.rpow_add htpos _ _).symm
        _ = t ^ (θ - 2) := by ring_nf

private lemma integral_rpow_div_one_add_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < ∫ t in Set.Ioi (0 : ℝ), t ^ (θ - 1) / (1 + t) := by
  have hint := integrableOn_rpow_div_one_add hθ0 hθ1
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun t ht => lt_trans zero_lt_one ht.1
  have hle : ∫ t in Set.Ioc (1 : ℝ) 2, t ^ (θ - 1) / (1 + t) ≤
      ∫ t in Set.Ioi (0 : ℝ), t ^ (θ - 1) / (1 + t) := by
    apply MeasureTheory.setIntegral_mono_set hint
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      exact div_nonneg (Real.rpow_nonneg (le_of_lt ht0) _) (by linarith)
    · exact Filter.Eventually.of_forall hsub
  have hlow : (2 ^ (θ - 1) / 3 : ℝ) * (2 - 1) ≤ ∫ t in Set.Ioc (1 : ℝ) 2, t ^ (θ - 1) / (1 + t) := by
    have hconst : ∫ _t in Set.Ioc (1 : ℝ) 2, (2 ^ (θ - 1) / 3 : ℝ) = (2 ^ (θ - 1) / 3 : ℝ) * (2 - 1) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
      ring
    rw [← hconst]
    apply MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const (by simp))
      (hint.mono_set hsub) measurableSet_Ioc
    intro t ht
    have ht1 : 1 ≤ t := le_of_lt ht.1
    have ht2 : t ≤ 2 := ht.2
    have hpow : (2 : ℝ) ^ (θ - 1) ≤ t ^ (θ - 1) :=
      Real.rpow_le_rpow_of_nonpos (lt_trans zero_lt_one ht.1) ht2 (by linarith)
    calc (2 : ℝ) ^ (θ - 1) / 3
        ≤ t ^ (θ - 1) / 3 := div_le_div_of_nonneg_right hpow (by norm_num)
      _ ≤ t ^ (θ - 1) / (1 + t) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _) (by linarith) (by linarith)
  have hpos : 0 < (2 : ℝ) ^ (θ - 1) / 3 * (2 - 1) := by
    have : 0 < (2 : ℝ) ^ (θ - 1) := Real.rpow_pos_of_pos zero_lt_two _
    linarith
  linarith

private lemma integral_rpow_quad_div {θ x : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : 0 < x) :
    MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (θ - 1) * (x ^ 2 / (x + u)))
      (Set.Ioi 0) MeasureTheory.volume ∧
    ∫ u in Set.Ioi (0 : ℝ), u ^ (θ - 1) * (x ^ 2 / (x + u)) =
      x ^ (1 + θ) * ∫ t in Set.Ioi (0 : ℝ), t ^ (θ - 1) / (1 + t) := by
  have hint0 := integrableOn_rpow_div_one_add hθ0 hθ1
  have hEq : Set.EqOn (fun u : ℝ => u ^ (θ - 1) * (x ^ 2 / (x + u)))
      (fun u : ℝ => x ^ (1 + θ) * (x⁻¹ * ((x⁻¹ * u) ^ (θ - 1) / (1 + x⁻¹ * u)))) (Set.Ioi 0) := by
    intro u hu
    dsimp only
    have hu_pos : 0 < u := hu
    have h1xu : 1 + x⁻¹ * u ≠ 0 := by positivity
    rw [Real.mul_rpow (le_of_lt (inv_pos.mpr hx)) (le_of_lt hu_pos)]
    have h1 : x ^ (1 + θ) * (x⁻¹ * (x⁻¹) ^ (θ - 1)) = x := by
      rw [Real.inv_rpow (le_of_lt hx), ← Real.rpow_neg (le_of_lt hx), ← Real.rpow_neg_one,
        ← Real.rpow_add hx, ← Real.rpow_add hx]
      have hexp : (1 + θ) + (-1 + -(θ - 1)) = 1 := by ring
      rw [hexp, Real.rpow_one]
    have h2 : x * (1 + x⁻¹ * u) = x + u := by field_simp [ne_of_gt hx]
    calc u ^ (θ - 1) * (x ^ 2 / (x + u))
        = (x * u ^ (θ - 1)) * (x / (x + u)) := by ring
      _ = (x * u ^ (θ - 1)) / (1 + x⁻¹ * u) := by
          rw [← h2]; field_simp [ne_of_gt hx, h1xu]
      _ = (x ^ (1 + θ) * (x⁻¹ * (x⁻¹) ^ (θ - 1)) * u ^ (θ - 1)) / (1 + x⁻¹ * u) := by rw [h1]
      _ = x ^ (1 + θ) * (x⁻¹ * ((x⁻¹) ^ (θ - 1) * u ^ (θ - 1) / (1 + x⁻¹ * u))) := by ring
  have hcomp : MeasureTheory.IntegrableOn
      (fun u : ℝ => (x⁻¹ * u) ^ (θ - 1) / (1 + x⁻¹ * u)) (Set.Ioi 0) MeasureTheory.volume :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ => t ^ (θ - 1) / (1 + t)) (0 : ℝ) (inv_pos.mpr hx)).mpr
      (by simpa [mul_zero] using hint0)
  have hint_rhs : MeasureTheory.IntegrableOn
      (fun u : ℝ => x ^ (1 + θ) * (x⁻¹ * ((x⁻¹ * u) ^ (θ - 1) / (1 + x⁻¹ * u))))
      (Set.Ioi 0) MeasureTheory.volume :=
    (hcomp.const_mul x⁻¹).const_mul (x ^ (1 + θ))
  refine ⟨hint_rhs.congr_fun (fun u hu => (hEq hu).symm) measurableSet_Ioi, ?_⟩
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hEq,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hch := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ => t ^ (θ - 1) / (1 + t)) (0 : ℝ) (inv_pos.mpr hx)
  simp only [mul_zero, smul_eq_mul, inv_inv] at hch
  rw [hch]
  have hxne : x ≠ 0 := ne_of_gt hx
  field_simp [hxne]

/-! ### Spectral Functional Calculus Uniqueness and Functoriality -/

/-- If `A` is Hermitian and `A = U * diagonal d * Uᴴ` for a unitary `U` and real `d`, then
`hermFn hA f = U * diagonal (f ∘ d) * Uᴴ` for EVERY function `f : ℝ → ℝ`. -/
theorem hermFn_eq_of_unitary_diag {A U : Matrix n n ℂ} (hA : A.IsHermitian)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hdiag : A = U * Matrix.diagonal (fun j => (d j : ℂ)) * Uᴴ) (f : ℝ → ℝ) :
    hermFn hA f = U * Matrix.diagonal (fun j => (f (d j) : ℂ)) * Uᴴ := by
  let V : Matrix n n ℂ := hA.eigenvectorUnitary
  have hV : V ∈ Matrix.unitaryGroup n ℂ := hA.eigenvectorUnitary.2
  let W : Matrix n n ℂ := Vᴴ * U
  have hW : W ∈ Matrix.unitaryGroup n ℂ := Submonoid.mul_mem _ (unitaryGroup_conjTranspose hV) hU
  have hA_sp : A = V * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Vᴴ := by
    simpa only [hermFn, id_eq, Matrix.star_eq_conjTranspose] using (hermFn_eq_spectral hA).symm
  have hDW : Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * W =
      W * Matrix.diagonal (fun j => (d j : ℂ)) := by
    have h1 : Vᴴ * A * U = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * W := by
      conv_lhs => rw [hA_sp]
      calc Vᴴ * (V * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Vᴴ) * U
          = (Vᴴ * V) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * (Vᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * W := by
            rw [unitaryGroup_conjTranspose_mul hV, Matrix.one_mul]
    have h2 : Vᴴ * A * U = W * Matrix.diagonal (fun j => (d j : ℂ)) := by
      conv_lhs => rw [hdiag]
      calc Vᴴ * (U * Matrix.diagonal (fun j => (d j : ℂ)) * Uᴴ) * U
          = (Vᴴ * U) * Matrix.diagonal (fun j => (d j : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = W * Matrix.diagonal (fun j => (d j : ℂ)) := by
            rw [unitaryGroup_conjTranspose_mul hU, Matrix.mul_one]
    exact h1.symm.trans h2
  have hcomm_entry : ∀ i j : n, W i j ≠ 0 → hA.eigenvalues i = d j := by
    intro i j hne
    have hij := congrFun (congrFun hDW i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
    exact Complex.ofReal_injective (mul_right_cancel₀ hne (by linear_combination hij))
  have hfW : Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * W =
      W * Matrix.diagonal (fun j => (f (d j) : ℂ)) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h0 : W i j = 0
    · simp [h0]
    · rw [hcomm_entry i j h0, mul_comm]
  have hf_conj : Wᴴ * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * W =
      Matrix.diagonal (fun j => (f (d j) : ℂ)) := by
    rw [Matrix.mul_assoc, hfW, ← Matrix.mul_assoc, unitaryGroup_conjTranspose_mul hW, Matrix.one_mul]
  have hU_eq : U = V * W := by
    simp only [W, ← Matrix.mul_assoc, unitaryGroup_mul_conjTranspose hV, Matrix.one_mul]
  have hUh_eq : Uᴴ = Wᴴ * Vᴴ := by
    rw [hU_eq, Matrix.conjTranspose_mul]
  unfold hermFn
  change V * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Vᴴ = _
  conv_rhs => rw [hU_eq, Matrix.conjTranspose_mul]
  calc V * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Vᴴ
      = V * (W * Wᴴ) * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * (W * Wᴴ) * Vᴴ := by
          rw [unitaryGroup_mul_conjTranspose hW, Matrix.mul_one, Matrix.mul_one]
    _ = (V * W) * (Wᴴ * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * W) * (Wᴴ * Vᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = (V * W) * Matrix.diagonal (fun j => (f (d j) : ℂ)) * (Wᴴ * Vᴴ) := by rw [hf_conj]

/-- Proof-irrelevance congruence for `hermFn` along matrix equality (avoids dependent `congrArg`). -/
lemma hermFn_congr {k : Type*} [Fintype k] [DecidableEq k] {A B : Matrix k k ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) (f : ℝ → ℝ) :
    hermFn hA f = hermFn hB f := by
  subst h; rfl

/-- Sum of `f` over eigenvalues of `A = U * diagonal d * Uᴴ` equals `∑ j, f (d j)`. -/
theorem sum_eigenvalues_eq_of_unitary_diag {A U : Matrix n n ℂ} (hA : A.IsHermitian)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hdiag : A = U * Matrix.diagonal (fun j => (d j : ℂ)) * Uᴴ) (f : ℝ → ℝ) :
    ∑ i : n, f (hA.eigenvalues i) = ∑ j : n, f (d j) := by
  have h1 := congrArg (fun M : Matrix n n ℂ => M.trace.re) (hermFn_eq_of_unitary_diag hA hU d hdiag f)
  have hL : (hermFn hA f).trace.re = ∑ i : n, f (hA.eigenvalues i) := by
    rw [hermFn_trace, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _; exact Complex.ofReal_re _
  have hR : (U * Matrix.diagonal (fun j => (f (d j) : ℂ)) * Uᴴ).trace.re = ∑ j : n, f (d j) := by
    have htr : (U * Matrix.diagonal (fun j => (f (d j) : ℂ)) * Uᴴ).trace =
        (Matrix.diagonal (fun j => (f (d j) : ℂ))).trace := by
      calc (U * Matrix.diagonal (fun j => (f (d j) : ℂ)) * Uᴴ).trace
          = (Uᴴ * (U * Matrix.diagonal (fun j => (f (d j) : ℂ)))).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * U) * Matrix.diagonal (fun j => (f (d j) : ℂ))).trace := by rw [Matrix.mul_assoc]
        _ = _ := by rw [unitaryGroup_conjTranspose_mul hU, Matrix.one_mul]
    rw [htr, Matrix.trace_diagonal, Complex.re_sum]
    apply Finset.sum_congr rfl; intro j _; exact Complex.ofReal_re _
  dsimp only at h1
  rw [hL, hR] at h1
  exact h1

/-- Composition law for `hermFn`: `g(f(A)) = (g ∘ f)(A)` for any `f, g : ℝ → ℝ`. -/
theorem hermFn_comp {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFn (hermFn_isHermitian hA f) g = hermFn hA (g ∘ f) := by
  have hU : (hA.eigenvectorUnitary : Matrix n n ℂ) ∈ Matrix.unitaryGroup n ℂ :=
    hA.eigenvectorUnitary.2
  have hdiag : hermFn hA f =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun j => (f (hA.eigenvalues j) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    unfold hermFn; rfl
  exact hermFn_eq_of_unitary_diag (hermFn_isHermitian hA f) hU (fun j => f (hA.eigenvalues j)) hdiag g

/-- Unitary conjugation commutes with `hermFn`: `f(U A Uᴴ) = U f(A) Uᴴ`. -/
theorem hermFn_unitary_conj {A U : Matrix n n ℂ} (hA : A.IsHermitian)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (f : ℝ → ℝ) :
    hermFn (by
      change (U * A * Uᴴ)ᴴ = U * A * Uᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hA.eq, Matrix.mul_assoc] : (U * A * Uᴴ).IsHermitian) f = U * hermFn hA f * Uᴴ := by
  let V : Matrix n n ℂ := hA.eigenvectorUnitary
  have hUV : U * V ∈ Matrix.unitaryGroup n ℂ := Submonoid.mul_mem _ hU hA.eigenvectorUnitary.2
  have hA_sp : A = V * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * Vᴴ := by
    simpa only [hermFn, id_eq, Matrix.star_eq_conjTranspose] using (hermFn_eq_spectral hA).symm
  have hdiag : U * A * Uᴴ = (U * V) * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * (U * V)ᴴ := by
    conv_lhs => rw [hA_sp]
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [hermFn_eq_of_unitary_diag _ hUV hA.eigenvalues hdiag f]
  unfold hermFn
  rw [Matrix.conjTranspose_mul]
  simp only [V, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]

/-- Real scalar multiplication inside `hermFn`: `f(c • A) = (fun x => f (c * x))(A)`. -/
theorem hermFn_smul_real {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    hermFn (by
      change ((c : ℂ) • A)ᴴ = (c : ℂ) • A
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq] :
      ((c : ℂ) • A).IsHermitian) f = hermFn hA (fun x => f (c * x)) := by
  let V : Matrix n n ℂ := hA.eigenvectorUnitary
  have hA_sp : A = V * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * Vᴴ := by
    simpa only [hermFn, id_eq, Matrix.star_eq_conjTranspose] using (hermFn_eq_spectral hA).symm
  have hdiag : (c : ℂ) • A = V * Matrix.diagonal (fun j => ((c * hA.eigenvalues j : ℝ) : ℂ)) * Vᴴ := by
    conv_lhs => rw [hA_sp]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp [Complex.ofReal_mul]
  exact hermFn_eq_of_unitary_diag _ hA.eigenvectorUnitary.2 (fun j => c * hA.eigenvalues j) hdiag f

private lemma hermFn_quad_div_eq {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℂ} (hM : M.PosDef) {u : ℝ} (hu : 0 < u) :
    hermFn hM.1 (fun x => x ^ 2 / (x + u)) =
      M - (u : ℂ) • 1 + ((u ^ 2 : ℝ) : ℂ) •
        hermFn (hM.add (posDef_smul_real Matrix.PosDef.one hu)).1 (fun x => x⁻¹) := by
  let V : Matrix k k ℂ := hM.1.eigenvectorUnitary
  have hV : V ∈ Matrix.unitaryGroup k ℂ := hM.1.eigenvectorUnitary.2
  have hM_sp : M = V * Matrix.diagonal (fun i => (hM.1.eigenvalues i : ℂ)) * Vᴴ := by
    simpa only [hermFn, id_eq, Matrix.star_eq_conjTranspose] using (hermFn_eq_spectral hM.1).symm
  have h1_sp : (1 : Matrix k k ℂ) = V * Matrix.diagonal (fun _ => (1 : ℂ)) * Vᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, unitaryGroup_mul_conjTranspose hV]
  have hMu : (M + (u : ℂ) • (1 : Matrix k k ℂ)).PosDef :=
    hM.add (posDef_smul_real Matrix.PosDef.one hu)
  have hMu_diag : M + (u : ℂ) • (1 : Matrix k k ℂ) =
      V * Matrix.diagonal (fun i => ((hM.1.eigenvalues i + u : ℝ) : ℂ)) * Vᴴ := by
    conv_lhs => rw [hM_sp, h1_sp]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp [Complex.ofReal_add]
  have hinv_eq : hermFn hMu.1 (fun x => x⁻¹) = hermFn hM.1 (fun x => (x + u)⁻¹) :=
    hermFn_eq_of_unitary_diag hMu.1 hV (fun i => hM.1.eigenvalues i + u) hMu_diag (fun x => x⁻¹)
  rw [hinv_eq]
  have hsub_eq : M - (u : ℂ) • (1 : Matrix k k ℂ) =
      V * Matrix.diagonal (fun i => (hM.1.eigenvalues i : ℂ)) * Vᴴ -
        (u : ℂ) • (V * Matrix.diagonal (fun _ => (1 : ℂ)) * Vᴴ) := by
    conv_lhs => rw [hM_sp, h1_sp]
  rw [hsub_eq]
  unfold hermFn
  simp only [Matrix.star_eq_conjTranspose]
  change V * Matrix.diagonal (fun i => (((hM.1.eigenvalues i) ^ 2 / (hM.1.eigenvalues i + u) : ℝ) : ℂ)) * Vᴴ =
    V * Matrix.diagonal (fun i => (hM.1.eigenvalues i : ℂ)) * Vᴴ -
      (u : ℂ) • (V * Matrix.diagonal (fun _ => (1 : ℂ)) * Vᴴ) +
      ((u ^ 2 : ℝ) : ℂ) • (V * Matrix.diagonal (fun i => (((hM.1.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Vᴴ)
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hij
  · have hpos : hM.1.eigenvalues i + u ≠ 0 := by linarith [hM.eigenvalues_pos i]
    have halg : hM.1.eigenvalues i ^ 2 / (hM.1.eigenvalues i + u) =
        hM.1.eigenvalues i - u * 1 + u ^ 2 * (hM.1.eigenvalues i + u)⁻¹ := by
      field_simp [hpos]; ring
    exact_mod_cast halg
  · simp

private lemma isometry_quad_div_le {A : Matrix n n ℂ} {V : Matrix n m ℂ}
    (hA : A.PosDef) (hV : Vᴴ * V = 1) {u : ℝ} (hu : 0 < u) :
    hermFn (posDef_conj_isometry hA hV).1 (fun x => x ^ 2 / (x + u)) ≤
      Vᴴ * hermFn hA.1 (fun x => x ^ 2 / (x + u)) * V := by
  have hAu : (A + (u : ℂ) • (1 : Matrix n n ℂ)).PosDef :=
    hA.add (posDef_smul_real Matrix.PosDef.one hu)
  have hVA : (Vᴴ * A * V).PosDef := posDef_conj_isometry hA hV
  have hVAu : (Vᴴ * A * V + (u : ℂ) • (1 : Matrix m m ℂ)).PosDef :=
    hVA.add (posDef_smul_real Matrix.PosDef.one hu)
  have hVAu_eq : Vᴴ * (A + (u : ℂ) • 1) * V = Vᴴ * A * V + (u : ℂ) • 1 := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
  have hinv : hermFn hVAu.1 (fun x => x⁻¹) ≤ Vᴴ * hermFn hAu.1 (fun x => x⁻¹) * V := by
    have h := isometry_inv_le hAu hV
    have hL : hermFn (posDef_conj_isometry hAu hV).1 (fun x => x⁻¹) = hermFn hVAu.1 (fun x => x⁻¹) :=
      hermFn_congr _ _ hVAu_eq _
    rwa [hL] at h
  rw [hermFn_quad_div_eq hVA hu, hermFn_quad_div_eq hA hu]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV, Matrix.le_iff]
  have hdiff : Vᴴ * A * V - (u : ℂ) • 1 + ((u ^ 2 : ℝ) : ℂ) • (Vᴴ * hermFn hAu.1 (fun x => x⁻¹) * V) -
      (Vᴴ * A * V - (u : ℂ) • 1 + ((u ^ 2 : ℝ) : ℂ) • hermFn hVAu.1 (fun x => x⁻¹)) =
      ((u ^ 2 : ℝ) : ℂ) • (Vᴴ * hermFn hAu.1 (fun x => x⁻¹) * V - hermFn hVAu.1 (fun x => x⁻¹)) := by
    rw [smul_sub]; abel
  rw [hdiff]
  have hsub_psd : (Vᴴ * hermFn hAu.1 (fun x => x⁻¹) * V - hermFn hVAu.1 (fun x => x⁻¹)).PosSemidef :=
    Matrix.le_iff.mp hinv
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hsub_psd ⊢
  refine ⟨?_, ?_⟩
  · have hstar : star ((u ^ 2 : ℝ) : ℂ) = ((u ^ 2 : ℝ) : ℂ) := by simp
    change (((u ^ 2 : ℝ) : ℂ) • _)ᴴ = _
    rw [Matrix.conjTranspose_smul, hstar, hsub_psd.1.eq]
  · intro x
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr (sq_nonneg u)) (hsub_psd.2 x)

private lemma herm_quad_im_zero {k : Type*} [Fintype k] {M : Matrix k k ℂ} (hM : M.IsHermitian)
    (x : k → ℂ) : (star x ⬝ᵥ M *ᵥ x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [← Complex.star_def]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum
    ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have hMij : star (M j i) = M i j := by
    have := congrFun (congrFun hM.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [hMij]; ring

private lemma quad_form_hermFn {k : Type*} [Fintype k] [DecidableEq k] {M : Matrix k k ℂ}
    (hM : M.IsHermitian) (f : ℝ → ℝ) (y : k → ℂ) :
    (star y ⬝ᵥ hermFn hM f *ᵥ y).re =
      ∑ i : k, f (hM.eigenvalues i) * ‖((hM.eigenvectorUnitary : Matrix k k ℂ)ᴴ *ᵥ y) i‖ ^ 2 := by
  let U : Matrix k k ℂ := hM.eigenvectorUnitary
  let z : k → ℂ := Uᴴ *ᵥ y
  have h1 : star y ⬝ᵥ hermFn hM f *ᵥ y =
      star z ⬝ᵥ (Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ))) *ᵥ z := by
    unfold hermFn
    change star y ⬝ᵥ (U * Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) * Uᴴ) *ᵥ y = _
    have hsz : star z = star y ᵥ* U := by
      simp only [z, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hsz, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
  rw [h1]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  have hmul : star (z i) * ((f (hM.eigenvalues i) : ℂ) * z i) =
      ((f (hM.eigenvalues i) * ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [hmul, Complex.ofReal_re]

/-- **Operator convexity of `x ↦ x^(1 + θ)` under isometry compression** (used in Lemma 22):
for positive definite `A`, isometry `V` (`Vᴴ * V = 1`), and `0 < θ < 1`,
`(Vᴴ A V)^(1 + θ) ≤ Vᴴ A^(1 + θ) V`. -/
theorem isometry_rpow_one_add_le {A : Matrix n n ℂ} {V : Matrix n m ℂ}
    (hA : A.PosDef) (hV : Vᴴ * V = 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    hermFn (posDef_conj_isometry hA hV).1 (fun x => x ^ (1 + θ)) ≤
      Vᴴ * hermFn hA.1 (fun x => x ^ (1 + θ)) * V := by
  have hVA : (Vᴴ * A * V).PosDef := posDef_conj_isometry hA hV
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH_rhs : (Vᴴ * hermFn hA.1 (fun x => x ^ (1 + θ)) * V).IsHermitian := by
    change (Vᴴ * hermFn hA.1 (fun x => x ^ (1 + θ)) * V)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (hermFn_isHermitian hA.1 _).eq, Matrix.mul_assoc]
  have hH_lhs : (hermFn hVA.1 (fun x => x ^ (1 + θ))).IsHermitian := hermFn_isHermitian hVA.1 _
  refine ⟨hH_rhs.sub hH_lhs, ?_⟩
  intro x
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, Complex.le_def]
  refine ⟨?_, by rw [herm_quad_im_zero hH_lhs x, herm_quad_im_zero hH_rhs x]⟩
  let y : n → ℂ := V *ᵥ x
  have hVy : ∀ f : ℝ → ℝ,
      (star x ⬝ᵥ (Vᴴ * hermFn hA.1 f * V) *ᵥ x).re = (star y ⬝ᵥ hermFn hA.1 f *ᵥ y).re := by
    intro f
    congr 1
    have hsy : star y = star x ᵥ* Vᴴ := by simp only [y, Matrix.star_mulVec]
    rw [hsy, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
  set Iθ := ∫ t in Set.Ioi (0 : ℝ), t ^ (θ - 1) / (1 + t)
  have hIθ : 0 < Iθ := integral_rpow_div_one_add_pos hθ0 hθ1
  let wL : m → ℝ := fun i => ‖((hVA.1.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ x) i‖ ^ 2
  let wR : n → ℝ := fun j => ‖((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ y) j‖ ^ 2
  have hIntL : MeasureTheory.IntegrableOn
      (fun u : ℝ => ∑ i : m, u ^ (θ - 1) * ((hVA.1.eigenvalues i) ^ 2 / (hVA.1.eigenvalues i + u)) * wL i)
      (Set.Ioi 0) MeasureTheory.volume ∧
      ∫ u in Set.Ioi (0 : ℝ),
        (∑ i : m, u ^ (θ - 1) * ((hVA.1.eigenvalues i) ^ 2 / (hVA.1.eigenvalues i + u)) * wL i) =
      (∑ i : m, (hVA.1.eigenvalues i) ^ (1 + θ) * wL i) * Iθ := by
    have hterm : ∀ i : m, MeasureTheory.IntegrableOn
        (fun u : ℝ => u ^ (θ - 1) * ((hVA.1.eigenvalues i) ^ 2 / (hVA.1.eigenvalues i + u)) * wL i)
        (Set.Ioi 0) MeasureTheory.volume :=
      fun i => (integral_rpow_quad_div hθ0 hθ1 (hVA.eigenvalues_pos i)).1.mul_const (wL i)
    refine ⟨integrableOn_finset_sum' _ _ _ (fun i _ => hterm i), ?_⟩
    rw [setIntegral_finset_sum' _ _ _ (fun i _ => hterm i), Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [MeasureTheory.integral_mul_const, (integral_rpow_quad_div hθ0 hθ1 (hVA.eigenvalues_pos i)).2]
    ring
  have hIntR : MeasureTheory.IntegrableOn
      (fun u : ℝ => ∑ j : n, u ^ (θ - 1) * ((hA.1.eigenvalues j) ^ 2 / (hA.1.eigenvalues j + u)) * wR j)
      (Set.Ioi 0) MeasureTheory.volume ∧
      ∫ u in Set.Ioi (0 : ℝ),
        (∑ j : n, u ^ (θ - 1) * ((hA.1.eigenvalues j) ^ 2 / (hA.1.eigenvalues j + u)) * wR j) =
      (∑ j : n, (hA.1.eigenvalues j) ^ (1 + θ) * wR j) * Iθ := by
    have hterm : ∀ j : n, MeasureTheory.IntegrableOn
        (fun u : ℝ => u ^ (θ - 1) * ((hA.1.eigenvalues j) ^ 2 / (hA.1.eigenvalues j + u)) * wR j)
        (Set.Ioi 0) MeasureTheory.volume :=
      fun j => (integral_rpow_quad_div hθ0 hθ1 (hA.eigenvalues_pos j)).1.mul_const (wR j)
    refine ⟨integrableOn_finset_sum' _ _ _ (fun j _ => hterm j), ?_⟩
    rw [setIntegral_finset_sum' _ _ _ (fun j _ => hterm j), Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [MeasureTheory.integral_mul_const, (integral_rpow_quad_div hθ0 hθ1 (hA.eigenvalues_pos j)).2]
    ring
  have hpt : ∀ u ∈ Set.Ioi (0 : ℝ),
      (∑ i : m, u ^ (θ - 1) * ((hVA.1.eigenvalues i) ^ 2 / (hVA.1.eigenvalues i + u)) * wL i) ≤
      (∑ j : n, u ^ (θ - 1) * ((hA.1.eigenvalues j) ^ 2 / (hA.1.eigenvalues j + u)) * wR j) := by
    intro u hu
    have hle := isometry_quad_div_le hA hV hu
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hle
    have hdot := (Complex.le_def.mp (hle.2 x)).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Complex.zero_re, sub_nonneg, hVy] at hdot
    rw [quad_form_hermFn hVA.1 _ x, quad_form_hermFn hA.1 _ y] at hdot
    have hu_nn : 0 ≤ u ^ (θ - 1) := Real.rpow_nonneg (le_of_lt hu) _
    have hmul := mul_le_mul_of_nonneg_left hdot hu_nn
    simpa only [Finset.mul_sum, mul_assoc, wL, wR] using hmul
  have hint_le := MeasureTheory.setIntegral_mono_on hIntL.1 hIntR.1 measurableSet_Ioi hpt
  rw [hIntL.2, hIntR.2] at hint_le
  have hfinal := le_of_mul_le_mul_right hint_le hIθ
  rw [hVy, quad_form_hermFn hVA.1 _ x, quad_form_hermFn hA.1 _ y]
  exact hfinal

/-! ### Schatten `p`-Norm Properties, SVD, and Schatten Hölder Inequalities (for Lemma 20) -/

omit [DecidableEq m] in
/-- Exact spectral decomposition of `matAbs A` in terms of `singVals A`. -/
lemma matAbs_eq_svd (A : Matrix m n ℂ) :
    matAbs A = ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (singVals A i : ℂ)) *
      ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  unfold matAbs singVals hermFn
  simp only [Matrix.star_eq_conjTranspose]

/-- Singular Value Decomposition for square matrices: `A = U * diagonal (singVals A) * Vᴴ`
with `U, V` unitary. -/
theorem exists_svd (A : Matrix n n ℂ) :
    ∃ U V : Matrix n n ℂ, U ∈ Matrix.unitaryGroup n ℂ ∧ V ∈ Matrix.unitaryGroup n ℂ ∧
      A = U * Matrix.diagonal (fun i => (singVals A i : ℂ)) * Vᴴ := by
  obtain ⟨U₀, hU₀, hAU, _⟩ := exists_polar_decomp A
  let V : Matrix n n ℂ := (Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary
  have hV : V ∈ Matrix.unitaryGroup n ℂ :=
    (Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary.2
  refine ⟨U₀ * V, V, Submonoid.mul_mem _ hU₀ hV, hV, ?_⟩
  conv_lhs => rw [hAU, matAbs_eq_svd A]
  simp only [V, Matrix.mul_assoc]

omit [DecidableEq m] in
/-- If `matAbs A = U * diagonal d * Uᴴ` with unitary `U` and real `d`, then
`∑ i, f (singVals A i) = ∑ j, f (d j)` for every `f : ℝ → ℝ`. -/
lemma sum_singVals_eq_of_matAbs_diag {A : Matrix m n ℂ} {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hdiag : matAbs A = U * Matrix.diagonal (fun j => (d j : ℂ)) * Uᴴ) (f : ℝ → ℝ) :
    ∑ i : n, f (singVals A i) = ∑ j : n, f (d j) := by
  have h1 := sum_eigenvalues_eq_of_unitary_diag (matAbs_isHermitian A)
    (Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary.2 (singVals A)
    (matAbs_eq_svd A) f
  have h2 := sum_eigenvalues_eq_of_unitary_diag (matAbs_isHermitian A) hU d hdiag f
  exact h1.symm.trans h2

omit [DecidableEq m] in
lemma trNorm_eq_zero_iff (A : Matrix m n ℂ) : trNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h0
    have hsv : ∀ i : n, singVals A i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => singVals_nonneg A j)).mp h0 i (Finset.mem_univ i)
    have hhs : matHsNormSq A = 0 := by
      rw [matHsNormSq_eq_sum_singVals_sq]
      simp [hsv]
    rw [matHsNormSq_eq_sum] at hhs
    ext i j
    have hi : ∑ c : n, ‖A i c‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Finset.sum_nonneg (fun c _ => sq_nonneg _))).mp
        hhs i (Finset.mem_univ i)
    have hij : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl
    have hhs : matHsNormSq (0 : Matrix m n ℂ) = 0 := by rw [matHsNormSq_eq_sum]; simp
    rw [matHsNormSq_eq_sum_singVals_sq] at hhs
    unfold trNorm
    apply Finset.sum_eq_zero; intro i _
    have hi : singVals (0 : Matrix m n ℂ) i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hhs i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi

omit [DecidableEq m] in
lemma schattenNorm_nonneg (p : ℝ) (A : Matrix m n ℂ) : 0 ≤ schattenNorm p A := by
  unfold schattenNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (singVals_nonneg A i) p)) _

omit [DecidableEq m] in
lemma schattenNorm_rpow_eq {p : ℝ} (hp : 0 < p) (A : Matrix m n ℂ) :
    (schattenNorm p A) ^ p = ∑ i : n, (singVals A i) ^ p := by
  unfold schattenNorm
  have hnn : 0 ≤ ∑ i : n, (singVals A i) ^ p :=
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (singVals_nonneg A i) p)
  rw [← Real.rpow_mul hnn, one_div_mul_cancel (ne_of_gt hp), Real.rpow_one]

omit [DecidableEq m] in
lemma schattenNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (A : Matrix m n ℂ) :
    schattenNorm p A = 0 ↔ A = 0 := by
  constructor
  · intro h0
    have hsum : ∑ i : n, (singVals A i) ^ p = 0 := by
      rw [← schattenNorm_rpow_eq hp A, h0, Real.zero_rpow (ne_of_gt hp)]
    have htr : trNorm A = 0 := by
      unfold trNorm
      apply Finset.sum_eq_zero; intro i _
      have hi : (singVals A i) ^ p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Real.rpow_nonneg (singVals_nonneg A j) p)).mp
          hsum i (Finset.mem_univ i)
      by_contra hne
      have hpos : 0 < singVals A i := lt_of_le_of_ne (singVals_nonneg A i) (Ne.symm hne)
      exact ne_of_gt (Real.rpow_pos_of_pos hpos p) hi
    exact (trNorm_eq_zero_iff A).mp htr
  · rintro rfl
    have htr0 : trNorm (0 : Matrix m n ℂ) = 0 := (trNorm_eq_zero_iff 0).mpr rfl
    have hsv : ∀ i : n, singVals (0 : Matrix m n ℂ) i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => singVals_nonneg _ j)).mp htr0 i (Finset.mem_univ i)
    unfold schattenNorm
    simp only [hsv, Real.zero_rpow (ne_of_gt hp), Finset.sum_const_zero,
      Real.zero_rpow (one_div_ne_zero (ne_of_gt hp))]

omit [DecidableEq m] in
lemma schattenNorm_one (A : Matrix m n ℂ) : schattenNorm 1 A = trNorm A := by
  unfold schattenNorm trNorm
  simp

omit [DecidableEq m] in
lemma schattenNorm_two (A : Matrix m n ℂ) : schattenNorm 2 A = matHsNorm A := by
  unfold schattenNorm matHsNorm
  rw [matHsNormSq_eq_sum_singVals_sq, Real.sqrt_eq_rpow]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  exact Real.rpow_two (singVals A i)

omit [DecidableEq m] in
lemma schattenNorm_smul {p : ℝ} (hp : 0 < p) (c : ℂ) (A : Matrix m n ℂ) :
    schattenNorm p (c • A) = ‖c‖ * schattenNorm p A := by
  by_cases hc : c = 0
  · subst hc; simp [schattenNorm_eq_zero_iff hp]
  have hmatAbs : matAbs (c • A) = ((‖c‖ : ℝ) : ℂ) • matAbs A := by
    have hpsd1 : (matAbs (c • A)).PosSemidef := matAbs_posSemidef (c • A)
    have hpsd2 : (((‖c‖ : ℝ) : ℂ) • matAbs A).PosSemidef := by
      have := matAbs_posSemidef A
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at this ⊢
      refine ⟨?_, ?_⟩
      · change (((‖c‖ : ℝ) : ℂ) • matAbs A)ᴴ = _
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, this.1.eq]
      · intro x; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (Complex.zero_le_real.mpr (norm_nonneg c)) (this.2 x)
    apply posSemidef_sqrt_unique hpsd2 hpsd1
    rw [matAbs_sq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, matAbs_sq]
    congr 1
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, sq]
    push_cast; rfl
  let V : Matrix n n ℂ := (Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary
  have hV : V ∈ Matrix.unitaryGroup n ℂ :=
    (Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary.2
  have hdiag : matAbs (c • A) =
      V * Matrix.diagonal (fun j => ((‖c‖ * singVals A j : ℝ) : ℂ)) * Vᴴ := by
    rw [hmatAbs, matAbs_eq_svd A, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp [Complex.ofReal_mul]
  have hsum : ∑ i : n, (singVals (c • A) i) ^ p = ‖c‖ ^ p * ∑ j : n, (singVals A j) ^ p := by
    rw [sum_singVals_eq_of_matAbs_diag hV (fun j => ‖c‖ * singVals A j) hdiag (fun x => x ^ p),
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    exact Real.mul_rpow (norm_nonneg c) (singVals_nonneg A j)
  unfold schattenNorm
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
      (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (singVals_nonneg A j) p)),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel (ne_of_gt hp), Real.rpow_one]

lemma schattenNorm_unitary_mul_left {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (p : ℝ) (A : Matrix m n ℂ) : schattenNorm p (U * A) = schattenNorm p A := by
  have hmatAbs : matAbs (U * A) = matAbs A := by
    apply posSemidef_sqrt_unique (matAbs_posSemidef A) (matAbs_posSemidef (U * A))
    rw [matAbs_sq, matAbs_sq, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ U, unitaryGroup_conjTranspose_mul hU, Matrix.one_mul]
  have hsum := sum_singVals_eq_of_matAbs_diag
    (Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary.2 (singVals A)
    (hmatAbs.trans (matAbs_eq_svd A)) (fun x => x ^ p)
  unfold schattenNorm
  exact congrArg (fun s : ℝ => s ^ (1 / p)) hsum

omit [DecidableEq m] in
lemma schattenNorm_unitary_mul_right {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (p : ℝ) (A : Matrix m n ℂ) : schattenNorm p (A * U) = schattenNorm p A := by
  have hmatAbs : matAbs (A * U) = Uᴴ * matAbs A * U := by
    have hpsd : (Uᴴ * matAbs A * U).PosSemidef := by
      have h := matAbs_posSemidef A
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h ⊢
      refine ⟨?_, ?_⟩
      · change (Uᴴ * matAbs A * U)ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          h.1.eq, Matrix.mul_assoc]
      · intro x
        have hsy : star (U *ᵥ x) = star x ᵥ* Uᴴ := by simp only [Matrix.star_mulVec]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← hsy]
        exact h.2 (U *ᵥ x)
    apply posSemidef_sqrt_unique hpsd (matAbs_posSemidef (A * U))
    rw [matAbs_sq]
    symm
    calc (Uᴴ * matAbs A * U) * (Uᴴ * matAbs A * U)
        = Uᴴ * matAbs A * (U * Uᴴ) * matAbs A * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (matAbs A * matAbs A) * U := by
            rw [unitaryGroup_mul_conjTranspose hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (A * U)ᴴ * (A * U) := by rw [matAbs_sq, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  let V : Matrix n n ℂ := (Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary
  have hUhV : Uᴴ * V ∈ Matrix.unitaryGroup n ℂ :=
    Submonoid.mul_mem _ (unitaryGroup_conjTranspose hU)
      (Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary.2
  have hdiag : matAbs (A * U) =
      (Uᴴ * V) * Matrix.diagonal (fun j => (singVals A j : ℂ)) * (Uᴴ * V)ᴴ := by
    rw [hmatAbs, matAbs_eq_svd A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [V, Matrix.mul_assoc]
  have hsum := sum_singVals_eq_of_matAbs_diag hUhV (singVals A) hdiag (fun x => x ^ p)
  unfold schattenNorm
  exact congrArg (fun s : ℝ => s ^ (1 / p)) hsum

lemma schattenNorm_diagonal (p : ℝ) (d : n → ℂ) :
    schattenNorm p (Matrix.diagonal d) = (∑ i : n, ‖d i‖ ^ p) ^ (1 / p) := by
  have hmatAbs : matAbs (Matrix.diagonal d) = Matrix.diagonal (fun i => (‖d i‖ : ℂ)) := by
    have hpsd : (Matrix.diagonal (fun i => (‖d i‖ : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; exact Complex.zero_le_real.mpr (norm_nonneg _)
    apply posSemidef_sqrt_unique hpsd (matAbs_posSemidef (Matrix.diagonal d))
    rw [matAbs_sq, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    simp only [Pi.star_apply]
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, sq]
    push_cast; rfl
  have h1 : (1 : Matrix n n ℂ) ∈ Matrix.unitaryGroup n ℂ := Submonoid.one_mem _
  have hdiag : matAbs (Matrix.diagonal d) =
      (1 : Matrix n n ℂ) * Matrix.diagonal (fun i => (‖d i‖ : ℂ)) * (1 : Matrix n n ℂ)ᴴ := by
    rw [hmatAbs, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  have hsum := sum_singVals_eq_of_matAbs_diag h1 (fun i => ‖d i‖) hdiag (fun x => x ^ p)
  unfold schattenNorm
  exact congrArg (fun s : ℝ => s ^ (1 / p)) hsum

lemma schattenNorm_conjTranspose (p : ℝ) (A : Matrix n n ℂ) :
    schattenNorm p Aᴴ = schattenNorm p A := by
  obtain ⟨U, hU, hA_pol, _⟩ := exists_polar_decomp A
  have hAh : Aᴴ = (matAbs A) * Uᴴ := by
    conv_lhs => rw [hA_pol]
    rw [Matrix.conjTranspose_mul, (matAbs_isHermitian A).eq]
  rw [hAh, schattenNorm_unitary_mul_right (unitaryGroup_conjTranspose hU)]
  conv_rhs => rw [hA_pol]
  exact (schattenNorm_unitary_mul_left hU p (matAbs A)).symm

/-- **Schatten trace Hölder inequality** (von Neumann trace inequality for conjugate exponents):
for `1 < p, q` with `1 / p + 1 / q = 1` and any `A, B : Matrix n n ℂ`,
`‖(A * B).trace‖ ≤ schattenNorm p A * schattenNorm q B`. -/
theorem norm_trace_mul_le_schattenNorm {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (A B : Matrix n n ℂ) :
    ‖(A * B).trace‖ ≤ schattenNorm p A * schattenNorm q B := by
  by_cases hA : A = 0
  · subst hA; rw [Matrix.zero_mul, Matrix.trace_zero, norm_zero]
    exact mul_nonneg (schattenNorm_nonneg p 0) (schattenNorm_nonneg q B)
  by_cases hB : B = 0
  · subst hB; rw [Matrix.mul_zero, Matrix.trace_zero, norm_zero]
    exact mul_nonneg (schattenNorm_nonneg p A) (schattenNorm_nonneg q 0)
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hAp : 0 < schattenNorm p A :=
    lt_of_le_of_ne (schattenNorm_nonneg p A) (Ne.symm (mt (schattenNorm_eq_zero_iff hp0 A).mp hA))
  have hBq : 0 < schattenNorm q B :=
    lt_of_le_of_ne (schattenNorm_nonneg q B) (Ne.symm (mt (schattenNorm_eq_zero_iff hq0 B).mp hB))
  obtain ⟨UA, VA, hUA, hVA, hA_svd⟩ := exists_svd A
  obtain ⟨UB, VB, hUB, hVB, hB_svd⟩ := exists_svd B
  let W₁ : Matrix n n ℂ := VAᴴ * UB
  let W₂ : Matrix n n ℂ := VBᴴ * UA
  have hW₁ : W₁ ∈ Matrix.unitaryGroup n ℂ := Submonoid.mul_mem _ (unitaryGroup_conjTranspose hVA) hUB
  have hW₂ : W₂ ∈ Matrix.unitaryGroup n ℂ := Submonoid.mul_mem _ (unitaryGroup_conjTranspose hVB) hUA
  have htr : (A * B).trace =
      ∑ i : n, ∑ j : n, (singVals A i : ℂ) * (singVals B j : ℂ) * (W₁ i j * W₂ j i) := by
    have h1 : (A * B).trace =
        (Matrix.diagonal (fun i => (singVals A i : ℂ)) * W₁ *
          Matrix.diagonal (fun j => (singVals B j : ℂ)) * W₂).trace := by
      conv_lhs => rw [hA_svd, hB_svd]
      calc (UA * Matrix.diagonal (fun i => (singVals A i : ℂ)) * VAᴴ *
              (UB * Matrix.diagonal (fun j => (singVals B j : ℂ)) * VBᴴ)).trace
          = (UA * (Matrix.diagonal (fun i => (singVals A i : ℂ)) * (VAᴴ * UB) *
              Matrix.diagonal (fun j => (singVals B j : ℂ)) * VBᴴ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (singVals A i : ℂ)) * W₁ *
              Matrix.diagonal (fun j => (singVals B j : ℂ)) * W₂).trace := by
            rw [Matrix.trace_mul_comm]; simp only [W₁, W₂, Matrix.mul_assoc]
    rw [h1, Matrix.trace]
    apply Finset.sum_congr rfl; intro i _
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp only [ite_true]; ring
      · intro l _ hli; simp [hli.symm]
      · intro habs; exact absurd (Finset.mem_univ i) habs
    · intro k _ hkj; simp [hkj]
    · intro habs; exact absurd (Finset.mem_univ j) habs
  have hrow1 : ∀ i : n, ∑ j : n, ‖W₁ i j‖ ^ 2 = 1 := fun i => by
    have h := congrArg Complex.re (by
      rw [unitaryGroup_mul_conjTranspose hW₁, Matrix.one_apply_eq] : (W₁ * W₁ᴴ) i i = 1)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at h
    convert h using 1; apply Finset.sum_congr rfl; intro j _
    rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hcol1 : ∀ j : n, ∑ i : n, ‖W₁ i j‖ ^ 2 = 1 := fun j => by
    have h := congrArg Complex.re (by
      rw [unitaryGroup_conjTranspose_mul hW₁, Matrix.one_apply_eq] : (W₁ᴴ * W₁) j j = 1)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at h
    convert h using 1; apply Finset.sum_congr rfl; intro i _
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hrow2 : ∀ j : n, ∑ i : n, ‖W₂ j i‖ ^ 2 = 1 := fun j => by
    have h := congrArg Complex.re (by
      rw [unitaryGroup_mul_conjTranspose hW₂, Matrix.one_apply_eq] : (W₂ * W₂ᴴ) j j = 1)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at h
    convert h using 1; apply Finset.sum_congr rfl; intro i _
    rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hcol2 : ∀ i : n, ∑ j : n, ‖W₂ j i‖ ^ 2 = 1 := fun i => by
    have h := congrArg Complex.re (by
      rw [unitaryGroup_conjTranspose_mul hW₂, Matrix.one_apply_eq] : (W₂ᴴ * W₂) i i = 1)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at h
    convert h using 1; apply Finset.sum_congr rfl; intro j _
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  let M : n → n → ℝ := fun i j => (‖W₁ i j‖ ^ 2 + ‖W₂ j i‖ ^ 2) / 2
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j => by unfold M; positivity
  have hM_row : ∀ i, ∑ j : n, M i j = 1 := fun i => by
    simp only [M, ← Finset.sum_div, Finset.sum_add_distrib, hrow1 i, hcol2 i]; norm_num
  have hM_col : ∀ j, ∑ i : n, M i j = 1 := fun j => by
    simp only [M, ← Finset.sum_div, Finset.sum_add_distrib, hcol1 j, hrow2 j]; norm_num
  have hbound : ‖(A * B).trace‖ / (schattenNorm p A * schattenNorm q B) ≤ 1 := by
    rw [htr]
    calc ‖∑ i : n, ∑ j : n, (singVals A i : ℂ) * (singVals B j : ℂ) * (W₁ i j * W₂ j i)‖ /
            (schattenNorm p A * schattenNorm q B)
        ≤ (∑ i : n, ∑ j : n,
            ‖(singVals A i : ℂ) * (singVals B j : ℂ) * (W₁ i j * W₂ j i)‖) /
            (schattenNorm p A * schattenNorm q B) := by
          apply div_le_div_of_nonneg_right _ (mul_nonneg (le_of_lt hAp) (le_of_lt hBq))
          exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
      _ ≤ ∑ i : n, ∑ j : n,
            M i j * ((singVals A i / schattenNorm p A) * (singVals B j / schattenNorm q B)) := by
          rw [Finset.sum_div]
          apply Finset.sum_le_sum; intro i _
          rw [Finset.sum_div]
          apply Finset.sum_le_sum; intro j _
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (singVals_nonneg A i), abs_of_nonneg (singVals_nonneg B j)]
          have hAM : ‖W₁ i j‖ * ‖W₂ j i‖ ≤ M i j := by
            unfold M; nlinarith [sq_nonneg (‖W₁ i j‖ - ‖W₂ j i‖)]
          have hprod_nn : 0 ≤ (singVals A i / schattenNorm p A) * (singVals B j / schattenNorm q B) :=
            mul_nonneg (div_nonneg (singVals_nonneg A i) (le_of_lt hAp))
              (div_nonneg (singVals_nonneg B j) (le_of_lt hBq))
          have hrew : singVals A i * singVals B j * (‖W₁ i j‖ * ‖W₂ j i‖) /
              (schattenNorm p A * schattenNorm q B) =
              (‖W₁ i j‖ * ‖W₂ j i‖) *
                ((singVals A i / schattenNorm p A) * (singVals B j / schattenNorm q B)) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right hAM hprod_nn
      _ ≤ ∑ i : n, ∑ j : n,
            M i j * ((singVals A i / schattenNorm p A) ^ p / p +
              (singVals B j / schattenNorm q B) ^ q / q) := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          apply mul_le_mul_of_nonneg_left _ (hM_nn i j)
          have ha : 0 ≤ singVals A i / schattenNorm p A := div_nonneg (singVals_nonneg A i) (le_of_lt hAp)
          have hb : 0 ≤ singVals B j / schattenNorm q B := div_nonneg (singVals_nonneg B j) (le_of_lt hBq)
          have hY := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / p)
            (by positivity : 0 ≤ 1 / q) (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb q) hpq
          rw [← Real.rpow_mul ha, mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one,
            ← Real.rpow_mul hb, mul_one_div_cancel (ne_of_gt hq0), Real.rpow_one] at hY
          simp only [one_div_mul_eq_div] at hY
          linarith
      _ = 1 := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have hS1 : ∑ i : n, ∑ j : n, M i j * ((singVals A i / schattenNorm p A) ^ p / p) = 1 / p := by
            have h1 : ∀ i : n, ∑ j : n, M i j * ((singVals A i / schattenNorm p A) ^ p / p) =
                (singVals A i / schattenNorm p A) ^ p / p := fun i => by
              rw [← Finset.sum_mul, hM_row i, one_mul]
            simp_rw [h1, ← Finset.sum_div]
            have hsumA : ∑ i : n, (singVals A i / schattenNorm p A) ^ p = 1 := by
              have h2 : ∀ i : n, (singVals A i / schattenNorm p A) ^ p =
                  (singVals A i) ^ p / (schattenNorm p A) ^ p := fun i =>
                Real.div_rpow (singVals_nonneg A i) (le_of_lt hAp) p
              simp_rw [h2, ← Finset.sum_div]
              rw [← schattenNorm_rpow_eq hp0 A]
              exact div_self (ne_of_gt (Real.rpow_pos_of_pos hAp p))
            rw [hsumA]
          have hS2 : ∑ i : n, ∑ j : n, M i j * ((singVals B j / schattenNorm q B) ^ q / q) = 1 / q := by
            rw [Finset.sum_comm]
            have h1 : ∀ j : n, ∑ i : n, M i j * ((singVals B j / schattenNorm q B) ^ q / q) =
                (singVals B j / schattenNorm q B) ^ q / q := fun j => by
              rw [← Finset.sum_mul, hM_col j, one_mul]
            simp_rw [h1, ← Finset.sum_div]
            have hsumB : ∑ j : n, (singVals B j / schattenNorm q B) ^ q = 1 := by
              have h2 : ∀ j : n, (singVals B j / schattenNorm q B) ^ q =
                  (singVals B j) ^ q / (schattenNorm q B) ^ q := fun j =>
                Real.div_rpow (singVals_nonneg B j) (le_of_lt hBq) q
              simp_rw [h2, ← Finset.sum_div]
              rw [← schattenNorm_rpow_eq hq0 B]
              exact div_self (ne_of_gt (Real.rpow_pos_of_pos hBq q))
            rw [hsumB]
          rw [hS1, hS2, hpq]
  exact (div_le_one (mul_pos hAp hBq)).mp hbound

/-- Duality witness: for `p > 1` with conjugate `q = p / (p - 1)` and `A ≠ 0`, there exists `C`
with `schattenNorm q C = 1` and `(C * A).trace = (schattenNorm p A : ℂ)`. -/
lemma exists_schattenNorm_dual_witness {p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1)
    {A : Matrix n n ℂ} (hA : A ≠ 0) :
    ∃ C : Matrix n n ℂ, schattenNorm q C = 1 ∧ (C * A).trace = (schattenNorm p A : ℂ) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by
    by_contra h
    have hle : q ≤ 0 := not_lt.mp h
    have h1q : 1 / q ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hle
    have h1p : 1 / p < 1 := (div_lt_one hp0).mpr hp
    linarith
  have hAp : 0 < schattenNorm p A :=
    lt_of_le_of_ne (schattenNorm_nonneg p A) (Ne.symm (mt (schattenNorm_eq_zero_iff hp0 A).mp hA))
  have hqp : (p - 1) * q = p := by
    have h1 : 1 / q = (p - 1) / p := by
      have : 1 - 1 / p = (p - 1) / p := by field_simp [ne_of_gt hp0]
      linarith
    field_simp [ne_of_gt hp0, ne_of_gt hq0] at h1
    linarith
  obtain ⟨U, V, hU, hV, hA_svd⟩ := exists_svd A
  let d : n → ℂ := fun i => (((singVals A i) ^ (p - 1) / (schattenNorm p A) ^ (p - 1) : ℝ) : ℂ)
  let C : Matrix n n ℂ := V * Matrix.diagonal d * Uᴴ
  refine ⟨C, ?_, ?_⟩
  · rw [show C = V * (Matrix.diagonal d * Uᴴ) by simp only [C, Matrix.mul_assoc],
      schattenNorm_unitary_mul_left hV,
      schattenNorm_unitary_mul_right (unitaryGroup_conjTranspose hU), schattenNorm_diagonal]
    have hsum : ∑ i : n, ‖d i‖ ^ q = 1 := by
      have hterm : ∀ i : n, ‖d i‖ ^ q = (singVals A i) ^ p / (schattenNorm p A) ^ p := fun i => by
        have hnn : 0 ≤ (singVals A i) ^ (p - 1) / (schattenNorm p A) ^ (p - 1) :=
          div_nonneg (Real.rpow_nonneg (singVals_nonneg A i) _)
            (Real.rpow_nonneg (le_of_lt hAp) _)
        simp only [d, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        rw [Real.div_rpow (Real.rpow_nonneg (singVals_nonneg A i) _)
            (Real.rpow_nonneg (le_of_lt hAp) _) q,
          ← Real.rpow_mul (singVals_nonneg A i), ← Real.rpow_mul (le_of_lt hAp), hqp]
      simp_rw [hterm, ← Finset.sum_div]
      rw [← schattenNorm_rpow_eq hp0 A]
      exact div_self (ne_of_gt (Real.rpow_pos_of_pos hAp p))
    rw [hsum, Real.one_rpow]
  · have hCA : (C * A).trace =
        (Matrix.diagonal d * Matrix.diagonal (fun i => (singVals A i : ℂ))).trace := by
      conv_lhs => rw [hA_svd]
      calc (V * Matrix.diagonal d * Uᴴ * (U * Matrix.diagonal (fun i => (singVals A i : ℂ)) * Vᴴ)).trace
          = (V * (Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal (fun i => (singVals A i : ℂ))) * Vᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Vᴴ * (V * (Matrix.diagonal d * Matrix.diagonal (fun i => (singVals A i : ℂ))))).trace := by
            rw [unitaryGroup_conjTranspose_mul hU, Matrix.mul_one, Matrix.trace_mul_comm]
        _ = ((Vᴴ * V) * (Matrix.diagonal d * Matrix.diagonal (fun i => (singVals A i : ℂ)))).trace := by
            rw [← Matrix.mul_assoc Vᴴ V]
        _ = _ := by rw [unitaryGroup_conjTranspose_mul hV, Matrix.one_mul]
    rw [hCA, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    have hterm : ∀ i : n, d i * (singVals A i : ℂ) =
        (((singVals A i) ^ p / (schattenNorm p A) ^ (p - 1) : ℝ) : ℂ) := fun i => by
      simp only [d, ← Complex.ofReal_mul]
      congr 1
      by_cases h0 : singVals A i = 0
      · rw [h0, Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_div, zero_mul,
          Real.zero_rpow (ne_of_gt hp0), zero_div]
      · have hpos : 0 < singVals A i := lt_of_le_of_ne (singVals_nonneg A i) (Ne.symm h0)
        rw [div_mul_eq_mul_div, ← Real.rpow_add_one (ne_of_gt hpos), sub_add_cancel]
    simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.sum_div]
    rw [← schattenNorm_rpow_eq hp0 A]
    congr 1
    rw [← Real.rpow_sub hAp, sub_sub_cancel, Real.rpow_one]

/-- Helper for complex-exponent diagonal matrix `D^z` (setting `0^z = 0`). -/
private noncomputable def diagCpow (σ : n → ℝ) (z : ℂ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => if σ i = 0 then 0 else Complex.exp (z * (Real.log (σ i) : ℂ)))

omit [Fintype n] in
private lemma diagCpow_differentiable (σ : n → ℝ) (i j : n) :
    Differentiable ℂ (fun z : ℂ => diagCpow σ z i j) := by
  unfold diagCpow
  simp only [Matrix.diagonal_apply]
  split_ifs with hij h0
  · exact differentiable_const 0
  · exact (differentiable_id.mul (differentiable_const _)).cexp
  · exact differentiable_const 0

private lemma opNorm_diagCpow_pureImag (σ : n → ℝ) (y : ℝ) :
    opNorm (diagCpow σ (Complex.I * y)) ≤ 1 := by
  unfold diagCpow
  rw [opNorm_diagonal, Pi.norm_def]
  have hle : ∀ i : n, ‖if σ i = 0 then (0 : ℂ) else Complex.exp (Complex.I * y * (Real.log (σ i) : ℂ))‖ ≤ 1 := by
    intro i; split_ifs with h0
    · simp
    · rw [Complex.norm_exp]
      have hre : (Complex.I * (y : ℂ) * (Real.log (σ i) : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [hre, Real.exp_zero]
  have hsup : Finset.univ.sup (fun i => ‖if σ i = 0 then (0 : ℂ) else
      Complex.exp (Complex.I * y * (Real.log (σ i) : ℂ))‖₊) ≤ (1 : NNReal) :=
    Finset.sup_le (fun i _ => by exact_mod_cast hle i)
  exact_mod_cast hsup

private lemma trNorm_diagCpow_realPart_eq {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    trNorm (diagCpow σ ((a : ℂ) + Complex.I * y)) = ∑ i : n, (σ i) ^ a := by
  rw [← schattenNorm_one, diagCpow, schattenNorm_diagonal]
  simp only [one_div_one, Real.rpow_one]
  apply Finset.sum_congr rfl; intro i _
  split_ifs with h0
  · rw [h0, norm_zero, Real.zero_rpow (ne_of_gt ha)]
  · have hpos : 0 < σ i := lt_of_le_of_ne (hσ i) (Ne.symm h0)
    rw [Complex.norm_exp]
    have hre : (((a : ℂ) + Complex.I * (y : ℂ)) * (Real.log (σ i) : ℂ)).re = Real.log (σ i) * a := by
      simp [Complex.add_re, Complex.mul_re]; ring
    rw [hre, ← Real.rpow_def_of_pos hpos]

omit [Fintype n] in
private lemma diagCpow_real {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i) {a : ℝ} (ha : 0 < a) :
    diagCpow σ (a : ℂ) = Matrix.diagonal (fun i => (((σ i) ^ a : ℝ) : ℂ)) := by
  unfold diagCpow; congr 1; funext i
  split_ifs with h0
  · rw [h0, Real.zero_rpow (ne_of_gt ha), Complex.ofReal_zero]
  · have hpos : 0 < σ i := lt_of_le_of_ne (hσ i) (Ne.symm h0)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos hpos]

private lemma trace_triple_entire_bdd (U₁ V₁ B U₂ V₂ : Matrix n n ℂ)
    (σ₁ σ₂ : n → ℝ) (α₁ β₁ α₂ β₂ : ℝ) :
    let F : ℂ → ℂ := fun z =>
      (U₁ * diagCpow σ₁ ((α₁ : ℂ) + (β₁ : ℂ) * z) * V₁ * B *
        U₂ * diagCpow σ₂ ((α₂ : ℂ) + (β₂ : ℂ) * z) * V₂).trace
    Differentiable ℂ F ∧
    BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  intro F
  have hdiff_sum : ∀ (s : Finset n) (f : n → ℂ → ℂ),
      (∀ i ∈ s, Differentiable ℂ (f i)) → Differentiable ℂ (fun z => ∑ i ∈ s, f i z) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [differentiable_const]
    | insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self _ _)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  have hbdd_sum : ∀ (s : Finset n) (f : n → ℂ → ℂ),
      (∀ i ∈ s, ∃ M : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1, ‖f i z‖ ≤ M) →
      ∃ M : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1, ‖∑ i ∈ s, f i z‖ ≤ M := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ _ => by simp⟩
    | insert x s hx ih =>
      obtain ⟨M₁, hM₁⟩ := hf x (Finset.mem_insert_self _ _)
      obtain ⟨M₂, hM₂⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      refine ⟨M₁ + M₂, fun z hz => ?_⟩
      rw [Finset.sum_insert hx]
      exact le_trans (norm_add_le _ _) (add_le_add (hM₁ z hz) (hM₂ z hz))
  have hmat_diff_bdd : ∀ (P Q : ℂ → Matrix n n ℂ),
      (∀ i j, Differentiable ℂ (fun z => P z i j)) →
      (∀ i j, ∃ M : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1, ‖P z i j‖ ≤ M) →
      (∀ i j, Differentiable ℂ (fun z => Q z i j)) →
      (∀ i j, ∃ M : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1, ‖Q z i j‖ ≤ M) →
      (∀ i j, Differentiable ℂ (fun z => (P z * Q z) i j)) ∧
      (∀ i j, ∃ M : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1, ‖(P z * Q z) i j‖ ≤ M) := by
    intro P Q hPd hPb hQd hQb
    constructor
    · intro i j
      simp only [Matrix.mul_apply]
      exact hdiff_sum _ _ (fun k _ => (hPd i k).mul (hQd k j))
    · intro i j
      simp only [Matrix.mul_apply]
      apply hbdd_sum
      intro k _
      obtain ⟨M₁, hM₁⟩ := hPb i k
      obtain ⟨M₂, hM₂⟩ := hQb k j
      refine ⟨max M₁ 0 * max M₂ 0, fun z hz => ?_⟩
      rw [norm_mul]
      exact mul_le_mul (le_trans (hM₁ z hz) (le_max_left _ _))
        (le_trans (hM₂ z hz) (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have hconst_db : ∀ (C : Matrix n n ℂ),
      (∀ i j, Differentiable ℂ (fun _ : ℂ => C i j)) ∧
      (∀ i j, ∃ M : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1, ‖C i j‖ ≤ M) :=
    fun C => ⟨fun i j => differentiable_const _, fun i j => ⟨‖C i j‖, fun _ _ => le_refl _⟩⟩
  have hdiag_db : ∀ (σ : n → ℝ) (α β : ℝ),
      (∀ i j, Differentiable ℂ (fun z : ℂ => diagCpow σ ((α : ℂ) + (β : ℂ) * z) i j)) ∧
      (∀ i j, ∃ M : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
        ‖diagCpow σ ((α : ℂ) + (β : ℂ) * z) i j‖ ≤ M) := by
    intro σ α β
    refine ⟨fun i j => (diagCpow_differentiable σ i j).comp
      ((differentiable_const _).add ((differentiable_const _).mul differentiable_id)), ?_⟩
    intro i j
    refine ⟨Real.exp ((|α| + |β|) * |Real.log (σ i)|) + 1, fun z hz => ?_⟩
    simp only [diagCpow, Matrix.diagonal_apply]
    split_ifs with hij h0
    · rw [norm_zero]; positivity
    · rw [Complex.norm_exp]
      have hre : (((α : ℂ) + (β : ℂ) * z) * (Real.log (σ i) : ℂ)).re =
          (α + β * z.re) * Real.log (σ i) := by simp [Complex.add_re, Complex.mul_re]
      rw [hre]
      have hzre : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
      have h1 : (α + β * z.re) * Real.log (σ i) ≤ (|α| + |β|) * |Real.log (σ i)| := by
        calc (α + β * z.re) * Real.log (σ i)
            ≤ |(α + β * z.re) * Real.log (σ i)| := le_abs_self _
          _ = |α + β * z.re| * |Real.log (σ i)| := abs_mul _ _
          _ ≤ (|α| + |β| * |z.re|) * |Real.log (σ i)| := by
              apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ (|α| + |β| * 1) * |Real.log (σ i)| := by
              apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
              linarith [mul_le_mul_of_nonneg_left hzre (abs_nonneg β)]
          _ = (|α| + |β|) * |Real.log (σ i)| := by ring
      linarith [Real.exp_le_exp.mpr h1]
    · rw [norm_zero]; positivity
  have p1 := hmat_diff_bdd _ _ (hconst_db U₁).1 (hconst_db U₁).2 (hdiag_db σ₁ α₁ β₁).1 (hdiag_db σ₁ α₁ β₁).2
  have p2 := hmat_diff_bdd _ _ p1.1 p1.2 (hconst_db V₁).1 (hconst_db V₁).2
  have p3 := hmat_diff_bdd _ _ p2.1 p2.2 (hconst_db B).1 (hconst_db B).2
  have p4 := hmat_diff_bdd _ _ p3.1 p3.2 (hconst_db U₂).1 (hconst_db U₂).2
  have p5 := hmat_diff_bdd _ _ p4.1 p4.2 (hdiag_db σ₂ α₂ β₂).1 (hdiag_db σ₂ α₂ β₂).2
  have p6 := hmat_diff_bdd _ _ p5.1 p5.2 (hconst_db V₂).1 (hconst_db V₂).2
  refine ⟨?_, ?_⟩
  · change Differentiable ℂ (fun z => ∑ i : n,
      (U₁ * diagCpow σ₁ ((α₁ : ℂ) + (β₁ : ℂ) * z) * V₁ * B *
        U₂ * diagCpow σ₂ ((α₂ : ℂ) + (β₂ : ℂ) * z) * V₂) i i)
    exact hdiff_sum _ _ (fun i _ => p6.1 i i)
  · obtain ⟨M, hM⟩ := hbdd_sum Finset.univ (fun i z =>
      (U₁ * diagCpow σ₁ ((α₁ : ℂ) + (β₁ : ℂ) * z) * V₁ * B *
        U₂ * diagCpow σ₂ ((α₂ : ℂ) + (β₂ : ℂ) * z) * V₂) i i) (fun i _ => p6.2 i i)
    refine ⟨M, ?_⟩
    rintro w ⟨z, hz, rfl⟩
    exact hM z hz

/-- **Left operator-norm Schatten bound**: `‖B * A‖_p ≤ ‖B‖_op * ‖A‖_p` for all `1 ≤ p`. -/
theorem schattenNorm_opNorm_mul_le {p : ℝ} (hp : 1 ≤ p) (B A : Matrix n n ℂ) :
    schattenNorm p (B * A) ≤ opNorm B * schattenNorm p A := by
  by_cases hp1 : p = 1
  · subst hp1; rw [schattenNorm_one, schattenNorm_one]; exact trNorm_mul_le_opNorm_mul_trNorm B A
  have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
  have hp0 : 0 < p := by linarith
  by_cases hBA : B * A = 0
  · rw [hBA, (schattenNorm_eq_zero_iff hp0 0).mpr rfl]
    exact mul_nonneg (opNorm_nonneg B) (schattenNorm_nonneg p A)
  have hA : A ≠ 0 := fun h => hBA (by rw [h, Matrix.mul_zero])
  have hAp : 0 < schattenNorm p A :=
    lt_of_le_of_ne (schattenNorm_nonneg p A) (Ne.symm (mt (schattenNorm_eq_zero_iff hp0 A).mp hA))
  let q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 (by linarith)
  have hpq : 1 / p + 1 / q = 1 := by simp only [q]; field_simp [ne_of_gt hp0, show p - 1 ≠ 0 by linarith]; ring
  obtain ⟨C, hCq, hCBA⟩ := exists_schattenNorm_dual_witness hp_gt hpq hBA
  let A₀ : Matrix n n ℂ := ((schattenNorm p A : ℂ)⁻¹) • A
  have hA₀_norm : schattenNorm p A₀ = 1 := by
    rw [schattenNorm_smul hp0, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hAp,
      inv_mul_cancel₀ (ne_of_gt hAp)]
  obtain ⟨UC, VC, hUC, hVC, hC_svd⟩ := exists_svd C
  obtain ⟨UA, VA, hUA, hVA, hA₀_svd⟩ := exists_svd A₀
  let F : ℂ → ℂ := fun z =>
    (UC * diagCpow (singVals C) ((q : ℂ) + ((-q : ℝ) : ℂ) * z) * VCᴴ * B *
      UA * diagCpow (singVals A₀) ((0 : ℝ) + (p : ℂ) * z) * VAᴴ).trace
  have hdb := trace_triple_entire_bdd UC VCᴴ B UA VAᴴ (singVals C) (singVals A₀) q (-q) 0 p
  have hF0 : ∀ y : ℝ, ‖F (Complex.I * y)‖ ≤ opNorm B := by
    intro y
    let X : Matrix n n ℂ := UC * diagCpow (singVals C) ((q : ℂ) + Complex.I * ((-q * y : ℝ) : ℂ)) * VCᴴ
    let Y : Matrix n n ℂ := B * (UA * diagCpow (singVals A₀) (Complex.I * ((p * y : ℝ) : ℂ)) * VAᴴ)
    have hFeq : F (Complex.I * y) = (Y * X).trace := by
      have ha : (q : ℂ) + ((-q : ℝ) : ℂ) * (Complex.I * (y : ℂ)) = (q : ℂ) + Complex.I * ((-q * y : ℝ) : ℂ) := by
        push_cast; ring
      have hb : ((0 : ℝ) : ℂ) + (p : ℂ) * (Complex.I * (y : ℂ)) = Complex.I * ((p * y : ℝ) : ℂ) := by
        push_cast; ring
      rw [Matrix.trace_mul_comm]
      dsimp only [F, X, Y]
      rw [ha, hb]
      simp only [Matrix.mul_assoc]
    rw [hFeq]
    have hX1 : trNorm X = 1 := by
      rw [← schattenNorm_one,
        show X = UC * (diagCpow (singVals C) ((q : ℂ) + Complex.I * ((-q * y : ℝ) : ℂ)) * VCᴴ) by
          simp only [X, Matrix.mul_assoc],
        schattenNorm_unitary_mul_left hUC,
        schattenNorm_unitary_mul_right (unitaryGroup_conjTranspose hVC),
        schattenNorm_one, trNorm_diagCpow_realPart_eq (singVals_nonneg C) hq0 (-q * y),
        ← schattenNorm_rpow_eq hq0 C, hCq, Real.one_rpow]
    have hYop : opNorm Y ≤ opNorm B := by
      calc opNorm Y ≤ opNorm B * opNorm (UA * diagCpow (singVals A₀) (Complex.I * ((p * y : ℝ) : ℂ)) * VAᴴ) :=
            opNorm_mul_le _ _
        _ = opNorm B * opNorm (diagCpow (singVals A₀) (Complex.I * ((p * y : ℝ) : ℂ))) := by
            rw [opNorm_mul_unitary_right (unitaryGroup_conjTranspose hVA),
              opNorm_mul_unitary_left hUA]
        _ ≤ opNorm B * 1 := mul_le_mul_of_nonneg_left (opNorm_diagCpow_pureImag (singVals A₀) (p * y)) (opNorm_nonneg B)
        _ = opNorm B := mul_one _
    calc ‖(Y * X).trace‖ ≤ opNorm Y * trNorm X := norm_trace_mul_le_opNorm_mul_trNorm Y X
      _ ≤ opNorm B * 1 := by rw [hX1]; exact mul_le_mul_of_nonneg_right hYop zero_le_one
      _ = opNorm B := mul_one _
  have hF1 : ∀ y : ℝ, ‖F (1 + Complex.I * y)‖ ≤ opNorm B := by
    intro y
    let X : Matrix n n ℂ := (UC * diagCpow (singVals C) (Complex.I * ((-q * y : ℝ) : ℂ)) * VCᴴ) * B
    let Y : Matrix n n ℂ := UA * diagCpow (singVals A₀) ((p : ℂ) + Complex.I * ((p * y : ℝ) : ℂ)) * VAᴴ
    have hFeq : F (1 + Complex.I * y) = (X * Y).trace := by
      have ha : (q : ℂ) + ((-q : ℝ) : ℂ) * (1 + Complex.I * (y : ℂ)) = Complex.I * ((-q * y : ℝ) : ℂ) := by
        push_cast; ring
      have hb : ((0 : ℝ) : ℂ) + (p : ℂ) * (1 + Complex.I * (y : ℂ)) = (p : ℂ) + Complex.I * ((p * y : ℝ) : ℂ) := by
        push_cast; ring
      dsimp only [F, X, Y]
      rw [ha, hb]
      simp only [Matrix.mul_assoc]
    rw [hFeq]
    have hY1 : trNorm Y = 1 := by
      rw [← schattenNorm_one,
        show Y = UA * (diagCpow (singVals A₀) ((p : ℂ) + Complex.I * ((p * y : ℝ) : ℂ)) * VAᴴ) by
          simp only [Y, Matrix.mul_assoc],
        schattenNorm_unitary_mul_left hUA,
        schattenNorm_unitary_mul_right (unitaryGroup_conjTranspose hVA),
        schattenNorm_one, trNorm_diagCpow_realPart_eq (singVals_nonneg A₀) hp0 (p * y),
        ← schattenNorm_rpow_eq hp0 A₀, hA₀_norm, Real.one_rpow]
    have hXop : opNorm X ≤ opNorm B := by
      calc opNorm X ≤ opNorm (UC * diagCpow (singVals C) (Complex.I * ((-q * y : ℝ) : ℂ)) * VCᴴ) * opNorm B :=
            opNorm_mul_le _ _
        _ = opNorm (diagCpow (singVals C) (Complex.I * ((-q * y : ℝ) : ℂ))) * opNorm B := by
            rw [opNorm_mul_unitary_right (unitaryGroup_conjTranspose hVC),
              opNorm_mul_unitary_left hUC]
        _ ≤ 1 * opNorm B := mul_le_mul_of_nonneg_right (opNorm_diagCpow_pureImag (singVals C) (-q * y)) (opNorm_nonneg B)
        _ = opNorm B := one_mul _
    calc ‖(X * Y).trace‖ ≤ opNorm X * trNorm Y := norm_trace_mul_le_opNorm_mul_trNorm X Y
      _ ≤ opNorm B * 1 := by rw [hY1]; exact mul_le_mul_of_nonneg_right hXop zero_le_one
      _ = opNorm B := mul_one _
  have hmem : ((1 / p : ℝ) : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    refine ⟨?_, ?_⟩
    · rw [Complex.ofReal_re]; positivity
    · rw [Complex.ofReal_re]; exact le_of_lt ((div_lt_one hp0).mpr hp_gt)
  have hinterp := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    F hmem hdb.1.diffContOnCl hdb.2
    (fun z hz => by
      have hre : z.re = 0 := hz
      have hzeq : z = Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hre]
      rw [hzeq]; exact hF0 z.im)
    (fun z hz => by
      have hre : z.re = 1 := hz
      have hzeq : z = 1 + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hre]
      rw [hzeq]; exact hF1 z.im)
  have hF_eval : F ((1 / p : ℝ) : ℂ) = (C * (B * A₀)).trace := by
    have h1 : (q : ℂ) + ((-q : ℝ) : ℂ) * ((1 / p : ℝ) : ℂ) = (1 : ℝ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1; simp only [q]; field_simp [ne_of_gt hp0, show p - 1 ≠ 0 by linarith]; ring
    have h2 : ((0 : ℝ) : ℂ) + (p : ℂ) * ((1 / p : ℝ) : ℂ) = (1 : ℝ) := by
      rw [Complex.ofReal_zero, zero_add, ← Complex.ofReal_mul]
      congr 1; field_simp [ne_of_gt hp0]
    dsimp only [F]
    rw [h1, h2, diagCpow_real (singVals_nonneg C) one_pos, diagCpow_real (singVals_nonneg A₀) one_pos]
    simp only [Real.rpow_one]
    conv_rhs => rw [hC_svd, hA₀_svd]
    simp only [Matrix.mul_assoc]
  have hCBA₀ : (C * (B * A₀)).trace = ((schattenNorm p (B * A) / schattenNorm p A : ℝ) : ℂ) := by
    simp only [A₀, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hCBA]
    rw [Complex.ofReal_div, div_eq_inv_mul]
  rw [hF_eval, hCBA₀, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (schattenNorm_nonneg p (B * A)) (le_of_lt hAp))] at hinterp
  have hrhs : opNorm B ^ (1 - ((1 / p : ℝ) : ℂ).re) * opNorm B ^ ((1 / p : ℝ) : ℂ).re = opNorm B := by
    rw [Complex.ofReal_re]
    by_cases hB0 : opNorm B = 0
    · rw [hB0, Real.zero_rpow (by linarith [(div_lt_one hp0).mpr hp_gt]), zero_mul]
    · have hBpos : 0 < opNorm B := lt_of_le_of_ne (opNorm_nonneg B) (Ne.symm hB0)
      rw [← Real.rpow_add hBpos, sub_add_cancel, Real.rpow_one]
  rw [hrhs] at hinterp
  exact (div_le_iff₀ hAp).mp hinterp

/-- **Right operator-norm Schatten bound**: `‖A * B‖_p ≤ ‖A‖_p * ‖B‖_op` for all `1 ≤ p`. -/
theorem schattenNorm_mul_opNorm_le {p : ℝ} (hp : 1 ≤ p) (A B : Matrix n n ℂ) :
    schattenNorm p (A * B) ≤ schattenNorm p A * opNorm B := by
  rw [← schattenNorm_conjTranspose p (A * B), Matrix.conjTranspose_mul]
  calc schattenNorm p (Bᴴ * Aᴴ) ≤ opNorm Bᴴ * schattenNorm p Aᴴ :=
        schattenNorm_opNorm_mul_le hp Bᴴ Aᴴ
    _ = schattenNorm p A * opNorm B := by rw [opNorm_conjTranspose, schattenNorm_conjTranspose, mul_comm]

/-- **Multiplicative Schatten Hölder inequality**: for `1 ≤ r` and `0 < p, q` with `1 / p + 1 / q = 1 / r`,
`‖A * B‖_r ≤ ‖A‖_p * ‖B‖_q`. -/
theorem schattenNorm_mul_le {p q r : ℝ} (hr : 1 ≤ r) (hp : 0 < p) (hq : 0 < q)
    (hpqr : 1 / p + 1 / q = 1 / r) (A B : Matrix n n ℂ) :
    schattenNorm r (A * B) ≤ schattenNorm p A * schattenNorm q B := by
  have hr0 : 0 < r := by linarith
  by_cases hAB : A * B = 0
  · rw [hAB, (schattenNorm_eq_zero_iff hr0 0).mpr rfl]
    exact mul_nonneg (schattenNorm_nonneg p A) (schattenNorm_nonneg q B)
  have hA : A ≠ 0 := fun h => hAB (by rw [h, Matrix.zero_mul])
  have hB : B ≠ 0 := fun h => hAB (by rw [h, Matrix.mul_zero])
  have hAp : 0 < schattenNorm p A :=
    lt_of_le_of_ne (schattenNorm_nonneg p A) (Ne.symm (mt (schattenNorm_eq_zero_iff hp A).mp hA))
  have hBq : 0 < schattenNorm q B :=
    lt_of_le_of_ne (schattenNorm_nonneg q B) (Ne.symm (mt (schattenNorm_eq_zero_iff hq B).mp hB))
  have hr_lt_p : r < p := by
    have : 1 / p < 1 / r := by linarith [div_pos one_pos hq]
    exact (one_div_lt_one_div hp hr0).mp this
  have hdual : ∃ C : Matrix n n ℂ,
      (C * (A * B)).trace = (schattenNorm r (A * B) : ℂ) ∧
      ∀ X : Matrix n n ℂ, ‖(C * X).trace‖ ≤ schattenNorm r X := by
    by_cases hr1 : r = 1
    · subst hr1
      obtain ⟨U, hU, _, hUP⟩ := exists_polar_decomp (A * B)
      refine ⟨Uᴴ, ?_, ?_⟩
      · rw [← hUP, schattenNorm_one]; exact (trNorm_eq_trace_matAbs (A * B)).symm
      · intro X
        rw [schattenNorm_one]
        by_cases hn : Nonempty n
        · calc ‖(Uᴴ * X).trace‖ ≤ opNorm Uᴴ * trNorm X := norm_trace_mul_le_opNorm_mul_trNorm Uᴴ X
            _ = trNorm X := by rw [opNorm_unitary (unitaryGroup_conjTranspose hU), one_mul]
        · have : IsEmpty n := not_nonempty_iff.mp hn
          simp [Matrix.trace, trNorm]
    · have hr_gt : 1 < r := lt_of_le_of_ne hr (Ne.symm hr1)
      let r' : ℝ := r / (r - 1)
      have hr'1 : 1 < r' := by
        simp only [r']; rw [one_lt_div (by linarith : 0 < r - 1)]; linarith
      have hrr' : 1 / r + 1 / r' = 1 := by
        simp only [r']; field_simp [ne_of_gt hr0, show r - 1 ≠ 0 by linarith]; ring
      obtain ⟨C, hCr', hCAB⟩ := exists_schattenNorm_dual_witness hr_gt hrr' hAB
      refine ⟨C, hCAB, fun X => ?_⟩
      have h := norm_trace_mul_le_schattenNorm hr'1 hr_gt (by linarith) C X
      rwa [hCr', one_mul] at h
  obtain ⟨C, hCAB, hC_bound⟩ := hdual
  let A₀ : Matrix n n ℂ := ((schattenNorm p A : ℂ)⁻¹) • A
  let B₀ : Matrix n n ℂ := ((schattenNorm q B : ℂ)⁻¹) • B
  have hA₀_norm : schattenNorm p A₀ = 1 := by
    rw [schattenNorm_smul hp, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hAp,
      inv_mul_cancel₀ (ne_of_gt hAp)]
  have hB₀_norm : schattenNorm q B₀ = 1 := by
    rw [schattenNorm_smul hq, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBq,
      inv_mul_cancel₀ (ne_of_gt hBq)]
  obtain ⟨UA, VA, hUA, hVA, hA₀_svd⟩ := exists_svd A₀
  obtain ⟨UB, VB, hUB, hVB, hB₀_svd⟩ := exists_svd B₀
  let F : ℂ → ℂ := fun z =>
    ((C * UA) * diagCpow (singVals A₀) ((0 : ℝ) + ((p / r : ℝ) : ℂ) * z) * VAᴴ * 1 *
      UB * diagCpow (singVals B₀) (((q / r : ℝ) : ℂ) + ((-(q / r) : ℝ) : ℂ) * z) * VBᴴ).trace
  have hdb := trace_triple_entire_bdd (C * UA) VAᴴ 1 UB VBᴴ
    (singVals A₀) (singVals B₀) 0 (p / r) (q / r) (-(q / r))
  have hF0 : ∀ y : ℝ, ‖F (Complex.I * y)‖ ≤ 1 := by
    intro y
    let X : Matrix n n ℂ := UA * diagCpow (singVals A₀) (Complex.I * (((p / r) * y : ℝ) : ℂ)) * VAᴴ
    let Y : Matrix n n ℂ := UB * diagCpow (singVals B₀) (((q / r : ℝ) : ℂ) + Complex.I * ((-(q / r) * y : ℝ) : ℂ)) * VBᴴ
    have hFeq : F (Complex.I * y) = (C * (X * Y)).trace := by
      have ha : ((0 : ℝ) : ℂ) + ((p / r : ℝ) : ℂ) * (Complex.I * (y : ℂ)) =
          Complex.I * (((p / r) * y : ℝ) : ℂ) := by push_cast; ring
      have hb : ((q / r : ℝ) : ℂ) + ((-(q / r) : ℝ) : ℂ) * (Complex.I * (y : ℂ)) =
          ((q / r : ℝ) : ℂ) + Complex.I * ((-(q / r) * y : ℝ) : ℂ) := by push_cast; ring
      dsimp only [F, X, Y]
      rw [ha, hb]
      simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hFeq]
    have hXop : opNorm X ≤ 1 := by
      rw [opNorm_mul_unitary_right (unitaryGroup_conjTranspose hVA), opNorm_mul_unitary_left hUA]
      exact opNorm_diagCpow_pureImag (singVals A₀) ((p / r) * y)
    have hYr : schattenNorm r Y = 1 := by
      rw [show Y = UB * (diagCpow (singVals B₀) (((q / r : ℝ) : ℂ) + Complex.I * ((-(q / r) * y : ℝ) : ℂ)) * VBᴴ) by
          simp only [Y, Matrix.mul_assoc],
        schattenNorm_unitary_mul_left hUB,
        schattenNorm_unitary_mul_right (unitaryGroup_conjTranspose hVB),
        diagCpow, schattenNorm_diagonal]
      have hsum : ∑ i : n, ‖if singVals B₀ i = 0 then (0 : ℂ) else
          Complex.exp ((((q / r : ℝ) : ℂ) + Complex.I * ((-(q / r) * y : ℝ) : ℂ)) * (Real.log (singVals B₀ i) : ℂ))‖ ^ r = 1 := by
        have hterm : ∀ i : n, ‖if singVals B₀ i = 0 then (0 : ℂ) else
            Complex.exp ((((q / r : ℝ) : ℂ) + Complex.I * ((-(q / r) * y : ℝ) : ℂ)) * (Real.log (singVals B₀ i) : ℂ))‖ ^ r =
            (singVals B₀ i) ^ q := fun i => by
          split_ifs with h0
          · rw [h0, norm_zero, Real.zero_rpow (ne_of_gt hr0), Real.zero_rpow (ne_of_gt hq)]
          · have hpos : 0 < singVals B₀ i := lt_of_le_of_ne (singVals_nonneg B₀ i) (Ne.symm h0)
            rw [Complex.norm_exp]
            have hre : ((((q / r : ℝ) : ℂ) + Complex.I * ((-(q / r) * y : ℝ) : ℂ)) * (Real.log (singVals B₀ i) : ℂ)).re =
                (q / r) * Real.log (singVals B₀ i) := by
              simp [Complex.add_re, Complex.mul_re]
            rw [hre, ← Real.exp_mul, Real.rpow_def_of_pos hpos]
            congr 1; field_simp [ne_of_gt hr0]
        simp_rw [hterm, ← schattenNorm_rpow_eq hq B₀, hB₀_norm, Real.one_rpow]
      rw [hsum, Real.one_rpow]
    calc ‖(C * (X * Y)).trace‖ ≤ schattenNorm r (X * Y) := hC_bound (X * Y)
      _ ≤ opNorm X * schattenNorm r Y := schattenNorm_opNorm_mul_le hr X Y
      _ ≤ 1 * 1 := by rw [hYr]; exact mul_le_mul_of_nonneg_right hXop zero_le_one
      _ = 1 := one_mul 1
  have hF1 : ∀ y : ℝ, ‖F (1 + Complex.I * y)‖ ≤ 1 := by
    intro y
    let X : Matrix n n ℂ := UA * diagCpow (singVals A₀) (((p / r : ℝ) : ℂ) + Complex.I * (((p / r) * y : ℝ) : ℂ)) * VAᴴ
    let Y : Matrix n n ℂ := UB * diagCpow (singVals B₀) (Complex.I * ((-(q / r) * y : ℝ) : ℂ)) * VBᴴ
    have hFeq : F (1 + Complex.I * y) = (C * (X * Y)).trace := by
      have ha : ((0 : ℝ) : ℂ) + ((p / r : ℝ) : ℂ) * (1 + Complex.I * (y : ℂ)) =
          ((p / r : ℝ) : ℂ) + Complex.I * (((p / r) * y : ℝ) : ℂ) := by push_cast; ring
      have hb : ((q / r : ℝ) : ℂ) + ((-(q / r) : ℝ) : ℂ) * (1 + Complex.I * (y : ℂ)) =
          Complex.I * ((-(q / r) * y : ℝ) : ℂ) := by push_cast; ring
      dsimp only [F, X, Y]
      rw [ha, hb]
      simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hFeq]
    have hYop : opNorm Y ≤ 1 := by
      rw [opNorm_mul_unitary_right (unitaryGroup_conjTranspose hVB), opNorm_mul_unitary_left hUB]
      exact opNorm_diagCpow_pureImag (singVals B₀) (-(q / r) * y)
    have hXr : schattenNorm r X = 1 := by
      rw [show X = UA * (diagCpow (singVals A₀) (((p / r : ℝ) : ℂ) + Complex.I * (((p / r) * y : ℝ) : ℂ)) * VAᴴ) by
          simp only [X, Matrix.mul_assoc],
        schattenNorm_unitary_mul_left hUA,
        schattenNorm_unitary_mul_right (unitaryGroup_conjTranspose hVA),
        diagCpow, schattenNorm_diagonal]
      have hsum : ∑ i : n, ‖if singVals A₀ i = 0 then (0 : ℂ) else
          Complex.exp ((((p / r : ℝ) : ℂ) + Complex.I * (((p / r) * y : ℝ) : ℂ)) * (Real.log (singVals A₀ i) : ℂ))‖ ^ r = 1 := by
        have hterm : ∀ i : n, ‖if singVals A₀ i = 0 then (0 : ℂ) else
            Complex.exp ((((p / r : ℝ) : ℂ) + Complex.I * (((p / r) * y : ℝ) : ℂ)) * (Real.log (singVals A₀ i) : ℂ))‖ ^ r =
            (singVals A₀ i) ^ p := fun i => by
          split_ifs with h0
          · rw [h0, norm_zero, Real.zero_rpow (ne_of_gt hr0), Real.zero_rpow (ne_of_gt hp)]
          · have hpos : 0 < singVals A₀ i := lt_of_le_of_ne (singVals_nonneg A₀ i) (Ne.symm h0)
            rw [Complex.norm_exp]
            have hre : ((((p / r : ℝ) : ℂ) + Complex.I * (((p / r) * y : ℝ) : ℂ)) * (Real.log (singVals A₀ i) : ℂ)).re =
                (p / r) * Real.log (singVals A₀ i) := by
              simp [Complex.add_re, Complex.mul_re]
            rw [hre, ← Real.exp_mul, Real.rpow_def_of_pos hpos]
            congr 1; field_simp [ne_of_gt hr0]
        simp_rw [hterm, ← schattenNorm_rpow_eq hp A₀, hA₀_norm, Real.one_rpow]
      rw [hsum, Real.one_rpow]
    calc ‖(C * (X * Y)).trace‖ ≤ schattenNorm r (X * Y) := hC_bound (X * Y)
      _ ≤ schattenNorm r X * opNorm Y := schattenNorm_mul_opNorm_le hr X Y
      _ ≤ 1 * 1 := by rw [hXr]; exact mul_le_mul_of_nonneg_left hYop zero_le_one
      _ = 1 := one_mul 1
  have hmem : ((r / p : ℝ) : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    refine ⟨?_, ?_⟩
    · rw [Complex.ofReal_re]; positivity
    · rw [Complex.ofReal_re]; exact le_of_lt ((div_lt_one hp).mpr hr_lt_p)
  have hinterp := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    F hmem hdb.1.diffContOnCl hdb.2
    (fun z hz => by
      have hre : z.re = 0 := hz
      have hzeq : z = Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hre]
      rw [hzeq]; exact hF0 z.im)
    (fun z hz => by
      have hre : z.re = 1 := hz
      have hzeq : z = 1 + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hre]
      rw [hzeq]; exact hF1 z.im)
  have hF_eval : F ((r / p : ℝ) : ℂ) = (C * (A₀ * B₀)).trace := by
    have h1 : ((0 : ℝ) : ℂ) + ((p / r : ℝ) : ℂ) * ((r / p : ℝ) : ℂ) = (1 : ℝ) := by
      rw [Complex.ofReal_zero, zero_add, ← Complex.ofReal_mul]; congr 1; field_simp [ne_of_gt hp, ne_of_gt hr0]
    have h2 : ((q / r : ℝ) : ℂ) + ((-(q / r) : ℝ) : ℂ) * ((r / p : ℝ) : ℂ) = (1 : ℝ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add]; congr 1
      have hmul : q / r * (1 - r / p) = 1 := by
        have h1' : 1 - r / p = r / q := by
          have := congrArg (fun x => r * x) hpqr
          field_simp [ne_of_gt hp, ne_of_gt hq, ne_of_gt hr0] at this ⊢
          linarith
        rw [h1']; field_simp [ne_of_gt hq, ne_of_gt hr0]
      linarith
    dsimp only [F]
    rw [h1, h2, diagCpow_real (singVals_nonneg A₀) one_pos, diagCpow_real (singVals_nonneg B₀) one_pos]
    simp only [Real.rpow_one, Matrix.mul_one]
    conv_rhs => rw [hA₀_svd, hB₀_svd]
    simp only [Matrix.mul_assoc]
  have hCAB₀ : (C * (A₀ * B₀)).trace =
      ((schattenNorm r (A * B) / (schattenNorm p A * schattenNorm q B) : ℝ) : ℂ) := by
    simp only [A₀, B₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      hCAB]
    rw [Complex.ofReal_div, Complex.ofReal_mul, div_eq_inv_mul, mul_inv]
    ring
  rw [hF_eval, hCAB₀, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (schattenNorm_nonneg r (A * B)) (mul_nonneg (le_of_lt hAp) (le_of_lt hBq))),
    Real.one_rpow, Real.one_rpow, one_mul] at hinterp
  exact (div_le_one (mul_pos hAp hBq)).mp hinterp

end CkgGap

