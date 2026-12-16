/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from the user-supplied CkgGap project, CkgGap/Core/Entropy.lean.
Modified by Codex for Gibbs. Changes include imports, the Lean 4.29.1 API,
computability annotations and explicit typeclass parameters. See NOTICE.md.
-/
import Gibbs.Reference.Schatten
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Quantum Entropy, Relative Entropy, Joint Convexity, Golden–Thompson, SSA, and Winter's Bound

This file proves the quantum information theory core needed across Sections 9–17 of the paper:
- von Neumann entropy `vnEntropy`, quantum relative entropy `relEntropy`.
- Klein's inequality, Hellinger–KL bound (`‖√μ - √ν‖₂² ≤ D(μ ‖ ν)`), and Pinsker-type bound.
- **Joint convexity of quantum relative entropy** via the elementary variational representation
  of `⟨ρ, (R_σ + s L_ρ)⁻¹ ρ⟩_HS` integrated over `s ∈ [0, M]` as `M → ∞`.
- **Unnormalized Gibbs variational principle** and **Lieb's concavity theorem** (`C ↦ Tr exp(A + log C)`).
- **Golden–Thompson inequality**: `Tr(exp(A + B)) ≤ Tr(exp(A) exp(B))` for Hermitian `A, B`.
- **Data Processing Inequality (DPI)** under partial trace (via Weyl–Heisenberg unitary averaging).
- **Strong Subadditivity (SSA)** and **Weak Monotonicity**.
- **Chain rule** for relative entropy and **Winter's uniform continuity bound** for conditional entropy.
-/

open scoped Matrix ComplexOrder MatrixOrder
open Filter Topology

noncomputable section
namespace CkgGap

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- `hermFn hA (fun _ => c) = (c : ℂ) • 1`. -/
lemma hermFn_const {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    hermFn hA (fun _ => c) = (c : ℂ) • (1 : Matrix n n ℂ) := by
  unfold hermFn
  have hdiag : Matrix.diagonal (fun _ : n => (c : ℂ)) = (c : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.star_eq_conjTranspose,
    unitaryGroup_mul_conjTranspose hA.eigenvectorUnitary.2]

/-- `hermFn hA (fun x => f x + g x) = hermFn hA f + hermFn hA g`. -/
lemma hermFn_add {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFn hA (fun x => f x + g x) = hermFn hA f + hermFn hA g := by
  unfold hermFn
  have hdiag : Matrix.diagonal (fun i => ((f (hA.eigenvalues i) + g (hA.eigenvalues i) : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) +
      Matrix.diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) := by
    ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
  rw [hdiag, Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq n] in
/-- Nonnegative real scalar multiple of a positive semidefinite matrix is positive semidefinite. -/
lemma posSemidef_smul_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, ?_⟩
  · have hstar : star (c : ℂ) = (c : ℂ) := by simp
    change ((c : ℂ) • A)ᴴ = _
    rw [Matrix.conjTranspose_smul, hstar, hA.1.eq]
  · intro x
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr hc) (hA.2 x)

/-- Partial sums of the real exponential series converge to `Real.exp x`. -/
private lemma tendsto_sum_range_div_factorial (x : ℝ) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, x ^ k / (k.factorial : ℝ))
      atTop (𝓝 (Real.exp x)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x).tendsto_sum_nat
  simpa [← Real.exp_eq_exp_ℝ] using h

/-! ### von Neumann Entropy and Relative Entropy -/

/-- `x * log x` extended continuously by `0` on `x ≤ 0`. -/
noncomputable def xlogx (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x * Real.log x

/-- Binary entropy `h₂(p) = -p log p - (1 - p) log (1 - p)`. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  -(xlogx p + xlogx (1 - p))

/-- von Neumann entropy `S(ρ) = -Tr(ρ log ρ) = -∑_i λ_i log λ_i` for positive semidefinite `ρ`. -/
noncomputable def vnEntropy {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) : ℝ :=
  -∑ i : n, xlogx (hρ.1.eigenvalues i)

lemma vnEntropy_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (h : X = Y) : vnEntropy hX = vnEntropy hY := by
  subst h; rfl

/-- Quantum relative entropy `D(ρ ‖ σ) = Tr(ρ (log ρ - log σ))` for positive definite `ρ, σ`. -/
noncomputable def relEntropyPD {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) : ℝ :=
  (ρ * (hermFn hρ.1 Real.log - hermFn hσ.1 Real.log)).trace.re

lemma relEntropyPD_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ₁ ρ₂ σ₁ σ₂ : Matrix ι ι ℂ}
    (hρ₁ : ρ₁.PosDef) (hσ₁ : σ₁.PosDef) (hρ₂ : ρ₂.PosDef) (hσ₂ : σ₂.PosDef)
    (hρ : ρ₁ = ρ₂) (hσ : σ₁ = σ₂) : relEntropyPD hρ₁ hσ₁ = relEntropyPD hρ₂ hσ₂ := by
  subst hρ; subst hσ; rfl

/-- Quantum relative entropy `D(ρ ‖ σ)` for `ρ` positive semidefinite and `σ` positive definite
(using `0 log 0 = 0` on the kernel of `ρ`). -/
noncomputable def relEntropy {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosDef) : ℝ :=
  -vnEntropy hρ - (ρ * hermFn hσ.1 Real.log).trace.re

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = (‖z‖ : ℂ) ^ 2 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
  rw [mul_comm, star_mul_self_eq_norm_sq]

private lemma herm_eq_spectral_conj {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa only [hermFn, id_eq, Matrix.star_eq_conjTranspose] using (hermFn_eq_spectral hA).symm

private lemma trace_re_eq_sum_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.trace.re = ∑ i : n, hA.eigenvalues i := by
  rw [hA.trace_eq_sum_eigenvalues, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  exact Complex.ofReal_re _

private lemma tr_pow_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (k : ℕ) :
    (M ^ (k + 1)).trace.re = ∑ i : ι, (hM.eigenvalues i) ^ (k + 1) := by
  have hMp : M ^ (k + 1) = hermFn hM (fun x => x ^ (k + 1)) := by
    induction k with
    | zero =>
      have h1 : (fun x : ℝ => x ^ 1) = id := by funext x; simp
      rw [pow_one, h1, hermFn_eq_spectral hM]
    | succ r ih =>
      rw [pow_succ, ih]
      conv_lhs => arg 2; rw [← hermFn_eq_spectral hM]
      rw [hermFn_mul]
      rfl
  rw [hMp, hermFn_trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

lemma relEntropy_eq_relEntropyPD {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    relEntropy hρ.posSemidef hσ = relEntropyPD hρ hσ := by
  unfold relEntropy relEntropyPD vnEntropy
  rw [neg_neg, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  congr 1
  have h1 : (ρ * hermFn hρ.1 Real.log).trace = ∑ i : n, (hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i) : ℂ) := by
    have hmul : ρ * hermFn hρ.1 Real.log = hermFn hρ.1 (fun x => x * Real.log x) := by
      conv_lhs => arg 1; rw [← hermFn_eq_spectral hρ.1]
      rw [hermFn_mul]
      rfl
    rw [hmul, hermFn_trace]
    apply Finset.sum_congr rfl; intro i _
    simp
  rw [h1, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  have hpos := hρ.eigenvalues_pos i
  simp [xlogx, not_le.mpr hpos]

/-- Mixed eigenbasis overlap expansion of `Tr(ρ * hermFn hσ f)`:
`Tr(ρ * f(σ)) = ∑ i j, ‖⟨e_i | g_j⟩‖² * p_i * f(q_j)`. -/
lemma trace_mul_hermFn_eigenbasis {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (f : ℝ → ℝ) :
    (ρ * hermFn hσ f).trace.re =
      ∑ i : n, ∑ j : n,
        ‖((star hρ.eigenvectorUnitary : Matrix n n ℂ) *
           (hσ.eigenvectorUnitary : Matrix n n ℂ)) i j‖ ^ 2 *
        hρ.eigenvalues i * f (hσ.eigenvalues j) := by
  let U : Matrix n n ℂ := hρ.eigenvectorUnitary
  let V : Matrix n n ℂ := hσ.eigenvectorUnitary
  let W : Matrix n n ℂ := Uᴴ * V
  have hρ_eq : ρ = U * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Uᴴ :=
    herm_eq_spectral_conj hρ
  have htr : (ρ * hermFn hσ f).trace =
      (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
        W * Matrix.diagonal (fun j => (f (hσ.eigenvalues j) : ℂ)) * Wᴴ).trace := by
    conv_lhs => rw [hρ_eq]
    unfold hermFn
    have hWh : Wᴴ = Vᴴ * U := by
      simp [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hWh]
    calc (U * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Uᴴ *
           (V * Matrix.diagonal (fun j => (f (hσ.eigenvalues j) : ℂ)) * Vᴴ)).trace
        = (U * (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
           (Uᴴ * V) * Matrix.diagonal (fun j => (f (hσ.eigenvalues j) : ℂ)) * Vᴴ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
           W * Matrix.diagonal (fun j => (f (hσ.eigenvalues j) : ℂ)) * (Vᴴ * U)).trace := by
          rw [Matrix.trace_mul_comm]
          simp only [W, Matrix.mul_assoc]
  rw [htr, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
  have hinner : ∑ k : n,
      (∑ j : n,
        (∑ l : n, (if i = l then (hρ.eigenvalues i : ℂ) else 0) * W l j) *
        (if j = k then (f (hσ.eigenvalues j) : ℂ) else 0)) * star (W i k) =
      ∑ j : n, ((‖W i j‖ ^ 2 * hρ.eigenvalues i * f (hσ.eigenvalues j) : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp only [ite_true, Complex.ofReal_mul, Complex.ofReal_pow]
        calc (hρ.eigenvalues i : ℂ) * W i j * (f (hσ.eigenvalues j) : ℂ) * star (W i j)
            = (W i j * star (W i j)) * (hρ.eigenvalues i : ℂ) * (f (hσ.eigenvalues j) : ℂ) := by ring
          _ = (‖W i j‖ : ℂ) ^ 2 * (hρ.eigenvalues i : ℂ) * (f (hσ.eigenvalues j) : ℂ) := by
              rw [mul_star_self_eq_norm_sq]
      · intro l _ hli; simp [hli.symm]
      · intro habs; exact absurd (Finset.mem_univ i) habs
    · intro k _ hkj; simp [hkj]
    · intro habs; exact absurd (Finset.mem_univ j) habs
  rw [hinner, Complex.re_sum]
  apply Finset.sum_congr rfl; intro j _
  simp only [Complex.ofReal_re, W, U, V, Matrix.star_eq_conjTranspose, Matrix.mul_apply]

/-- Eigenbasis overlap sum identity: `∑ j, ‖W i j‖² = 1` and `∑ i, ‖W i j‖² = 1` for unitary `W`. -/
lemma unitary_row_norm_sq_sum {W : Matrix n n ℂ} (hW : W ∈ Matrix.unitaryGroup n ℂ) (i : n) :
    ∑ j : n, ‖W i j‖ ^ 2 = 1 := by
  have h1 : (W * Wᴴ) i i = 1 := by
    rw [unitaryGroup_mul_conjTranspose hW, Matrix.one_apply_eq]
  have hre := congrArg Complex.re h1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at hre
  convert hre using 1
  apply Finset.sum_congr rfl; intro j _
  rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma unitary_col_norm_sq_sum {W : Matrix n n ℂ} (hW : W ∈ Matrix.unitaryGroup n ℂ) (j : n) :
    ∑ i : n, ‖W i j‖ ^ 2 = 1 := by
  have h1 := unitary_row_norm_sq_sum (unitaryGroup_conjTranspose hW) j
  convert h1 using 1
  apply Finset.sum_congr rfl; intro i _
  simp [Matrix.conjTranspose_apply]

/-- Eigenbasis overlap formula for relative entropy `D(ρ ‖ σ)` of positive definite matrices. -/
theorem relEntropyPD_eq_sum {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    relEntropyPD hρ hσ =
      ∑ i : n, ∑ j : n,
        ‖((star hρ.1.eigenvectorUnitary : Matrix n n ℂ) *
           (hσ.1.eigenvectorUnitary : Matrix n n ℂ)) i j‖ ^ 2 *
        hρ.1.eigenvalues i * (Real.log (hρ.1.eigenvalues i) - Real.log (hσ.1.eigenvalues j)) := by
  let W : Matrix n n ℂ :=
    (star hρ.1.eigenvectorUnitary : Matrix n n ℂ) * (hσ.1.eigenvectorUnitary : Matrix n n ℂ)
  have hW : W ∈ Matrix.unitaryGroup n ℂ :=
    Submonoid.mul_mem _ (unitaryGroup_conjTranspose hρ.1.eigenvectorUnitary.2)
      hσ.1.eigenvectorUnitary.2
  rw [← relEntropy_eq_relEntropyPD hρ hσ, relEntropy, vnEntropy, neg_neg,
    trace_mul_hermFn_eigenbasis hρ.1 hσ.1 Real.log]
  have h1 : ∑ i : n, xlogx (hρ.1.eigenvalues i) =
      ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i) := by
    apply Finset.sum_congr rfl; intro i _
    have hpos := hρ.eigenvalues_pos i
    simp only [xlogx, not_le.mpr hpos, ite_false]
    have hsum := unitary_row_norm_sq_sum hW i
    calc hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i)
        = (∑ j : n, ‖W i j‖ ^ 2) * (hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i)) := by
          rw [hsum, one_mul]
      _ = ∑ j : n, ‖W i j‖ ^ 2 * hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
  rw [h1, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  ring

/-! ### Klein's Inequality and Hellinger–KL Inequality -/

/-- Unnormalized Klein's inequality: for all positive definite `ρ, σ`,
`D(ρ ‖ σ) - Tr ρ + Tr σ ≥ 0`. -/
theorem relEntropyPD_klein {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    0 ≤ relEntropyPD hρ hσ - ρ.trace.re + σ.trace.re := by
  let W : Matrix n n ℂ :=
    (star hρ.1.eigenvectorUnitary : Matrix n n ℂ) * (hσ.1.eigenvectorUnitary : Matrix n n ℂ)
  have hW : W ∈ Matrix.unitaryGroup n ℂ :=
    Submonoid.mul_mem _ (unitaryGroup_conjTranspose hρ.1.eigenvectorUnitary.2)
      hσ.1.eigenvectorUnitary.2
  have htrρ : ρ.trace.re = ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * hρ.1.eigenvalues i := by
    rw [trace_re_eq_sum_eigenvalues hρ.1]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_mul, unitary_row_norm_sq_sum hW i, one_mul]
  have htrσ : σ.trace.re = ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * hσ.1.eigenvalues j := by
    rw [trace_re_eq_sum_eigenvalues hσ.1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_mul, unitary_col_norm_sq_sum hW j, one_mul]
  rw [relEntropyPD_eq_sum hρ hσ, htrρ, htrσ]
  have hcomb :
      (∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * hρ.1.eigenvalues i *
          (Real.log (hρ.1.eigenvalues i) - Real.log (hσ.1.eigenvalues j))) -
      (∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * hρ.1.eigenvalues i) +
      (∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * hσ.1.eigenvalues j) =
      ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 *
        (hρ.1.eigenvalues i * (Real.log (hρ.1.eigenvalues i) - Real.log (hσ.1.eigenvalues j)) -
          hρ.1.eigenvalues i + hσ.1.eigenvalues j) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hcomb]
  apply Finset.sum_nonneg; intro i _
  apply Finset.sum_nonneg; intro j _
  apply mul_nonneg (sq_nonneg _)
  set p := hρ.1.eigenvalues i
  set q := hσ.1.eigenvalues j
  have hp : 0 < p := hρ.eigenvalues_pos i
  have hq : 0 < q := hσ.eigenvalues_pos j
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div (ne_of_gt hq) (ne_of_gt hp)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp)
  have hdiv : p * (q / p - 1) = q - p := by field_simp [ne_of_gt hp]
  linarith

/-- Hellinger–KL inequality (used in Lemma 17): for positive definite densities `ρ, σ`
(`Tr ρ = Tr σ`), `‖√ρ - √σ‖₂² ≤ D(ρ ‖ σ)`. -/
theorem hsNormSq_sqrt_sub_le_relEntropyPD {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (htr : ρ.trace.re = σ.trace.re) :
    matHsNormSq (hermFn hρ.1 Real.sqrt - hermFn hσ.1 Real.sqrt) ≤ relEntropyPD hρ hσ := by
  let sρ := hermFn hρ.1 Real.sqrt
  let sσ := hermFn hσ.1 Real.sqrt
  let U : Matrix n n ℂ := hρ.1.eigenvectorUnitary
  let V : Matrix n n ℂ := hσ.1.eigenvectorUnitary
  let W : Matrix n n ℂ := Uᴴ * V
  have hW : W ∈ Matrix.unitaryGroup n ℂ :=
    Submonoid.mul_mem _ (unitaryGroup_conjTranspose hρ.1.eigenvectorUnitary.2)
      hσ.1.eigenvectorUnitary.2
  have hsρ_sq : sρ * sρ = ρ := hermFn_sqrt_sq hρ.posSemidef
  have hsσ_sq : sσ * sσ = σ := hermFn_sqrt_sq hσ.posSemidef
  have htr_cross : (sρ * sσ).trace.re =
      ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * Real.sqrt (hρ.1.eigenvalues i) * Real.sqrt (hσ.1.eigenvalues j) := by
    have htr1 : (sρ * sσ).trace =
        (Matrix.diagonal (fun i => (Real.sqrt (hρ.1.eigenvalues i) : ℂ)) *
          W * Matrix.diagonal (fun j => (Real.sqrt (hσ.1.eigenvalues j) : ℂ)) * Wᴴ).trace := by
      unfold sρ sσ hermFn
      have hWh : Wᴴ = Vᴴ * U := by
        simp [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [hWh]
      calc (U * Matrix.diagonal (fun i => (Real.sqrt (hρ.1.eigenvalues i) : ℂ)) * Uᴴ *
             (V * Matrix.diagonal (fun j => (Real.sqrt (hσ.1.eigenvalues j) : ℂ)) * Vᴴ)).trace
          = (U * (Matrix.diagonal (fun i => (Real.sqrt (hρ.1.eigenvalues i) : ℂ)) *
             (Uᴴ * V) * Matrix.diagonal (fun j => (Real.sqrt (hσ.1.eigenvalues j) : ℂ)) * Vᴴ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (Real.sqrt (hρ.1.eigenvalues i) : ℂ)) *
             W * Matrix.diagonal (fun j => (Real.sqrt (hσ.1.eigenvalues j) : ℂ)) * (Vᴴ * U)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [W, Matrix.mul_assoc]
    rw [htr1, Matrix.trace, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    have hinner : ∑ k : n,
        (∑ j : n,
          (∑ l : n, (if i = l then (Real.sqrt (hρ.1.eigenvalues i) : ℂ) else 0) * W l j) *
          (if j = k then (Real.sqrt (hσ.1.eigenvalues j) : ℂ) else 0)) * star (W i k) =
        ∑ j : n, ((‖W i j‖ ^ 2 * Real.sqrt (hρ.1.eigenvalues i) * Real.sqrt (hσ.1.eigenvalues j) : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp only [ite_true, Complex.ofReal_mul, Complex.ofReal_pow]
          calc (Real.sqrt (hρ.1.eigenvalues i) : ℂ) * W i j * (Real.sqrt (hσ.1.eigenvalues j) : ℂ) *
                star (W i j)
              = (W i j * star (W i j)) * (Real.sqrt (hρ.1.eigenvalues i) : ℂ) *
                (Real.sqrt (hσ.1.eigenvalues j) : ℂ) := by ring
            _ = _ := by rw [mul_star_self_eq_norm_sq]
        · intro l _ hli; simp [hli.symm]
        · intro habs; exact absurd (Finset.mem_univ i) habs
      · intro k _ hkj; simp [hkj]
      · intro habs; exact absurd (Finset.mem_univ j) habs
    rw [hinner, Complex.re_sum]
    apply Finset.sum_congr rfl; intro j _
    exact Complex.ofReal_re _
  have htrρ : ρ.trace.re = ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * hρ.1.eigenvalues i := by
    rw [trace_re_eq_sum_eigenvalues hρ.1]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_mul, unitary_row_norm_sq_sum hW i, one_mul]
  have hnormsq : matHsNormSq (sρ - sσ) = 2 * ρ.trace.re - 2 * (sρ * sσ).trace.re := by
    unfold matHsNormSq matInner
    rw [Matrix.conjTranspose_sub, (hermFn_isHermitian hρ.1 _).eq, (hermFn_isHermitian hσ.1 _).eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hsρ_sq, hsσ_sq,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm sσ sρ]
    simp only [Complex.sub_re]
    linarith
  rw [hnormsq, htrρ, htr_cross, relEntropyPD_eq_sum hρ hσ]
  have hLHS : 2 * (∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * hρ.1.eigenvalues i) -
      2 * (∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * Real.sqrt (hρ.1.eigenvalues i) *
          Real.sqrt (hσ.1.eigenvalues j)) =
      ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 *
        (2 * hρ.1.eigenvalues i - 2 * Real.sqrt (hρ.1.eigenvalues i) * Real.sqrt (hσ.1.eigenvalues j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hLHS]
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  have hWeq : (star hρ.1.eigenvectorUnitary : Matrix n n ℂ) * (hσ.1.eigenvectorUnitary : Matrix n n ℂ) = W := by
    simp only [W, U, V, Matrix.star_eq_conjTranspose]
  rw [hWeq, mul_assoc (‖W i j‖ ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  set p := hρ.1.eigenvalues i
  set q := hσ.1.eigenvalues j
  have hp : 0 < p := hρ.eigenvalues_pos i
  have hq : 0 < q := hσ.eigenvalues_pos j
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hq hp))
  rw [Real.log_sqrt (le_of_lt (div_pos hq hp)), Real.log_div (ne_of_gt hq) (ne_of_gt hp),
    Real.sqrt_div (le_of_lt hq)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ 2 * p)
  have hdiv : 2 * p * (Real.sqrt q / Real.sqrt p - 1) = 2 * Real.sqrt p * Real.sqrt q - 2 * p := by
    have hsp : Real.sqrt p ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
    calc 2 * p * (Real.sqrt q / Real.sqrt p - 1)
        = 2 * (Real.sqrt p * Real.sqrt p) * (Real.sqrt q / Real.sqrt p - 1) := by
            rw [Real.mul_self_sqrt (le_of_lt hp)]
      _ = 2 * Real.sqrt p * Real.sqrt q - 2 * (Real.sqrt p * Real.sqrt p) := by
            field_simp [hsp]
      _ = 2 * Real.sqrt p * Real.sqrt q - 2 * p := by
            rw [Real.mul_self_sqrt (le_of_lt hp)]
  linarith

/-! ### Joint Convexity of Quantum Relative Entropy -/

/-- The elementary quadratic-over-operator variational bound at parameter `s > 0`:
for positive definite `ρ, σ` and ANY matrix `W : Matrix n n ℂ`,
`2 Re Tr(Wᴴ ρ) - Re Tr(Wᴴ (W σ + s ρ W)) ≤ ∑ i j, ‖U_ij‖² p_i² / (q_j + s p_i)`,
with equality achieved at a specific `W_*`. -/
private lemma relEntropy_variational_step {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) {s : ℝ} (hs : 0 ≤ s) :
    let W0 := (star hρ.1.eigenvectorUnitary : Matrix n n ℂ) * (hσ.1.eigenvectorUnitary : Matrix n n ℂ)
    let val := ∑ i : n, ∑ j : n,
        ‖W0 i j‖ ^ 2 * (hρ.1.eigenvalues i) ^ 2 / (hσ.1.eigenvalues j + s * hρ.1.eigenvalues i)
    (∀ X : Matrix n n ℂ,
      2 * (Xᴴ * ρ).trace.re - ((Xᴴ * X * σ).trace.re + s * (Xᴴ * ρ * X).trace.re) ≤ val) ∧
    (∃ X : Matrix n n ℂ,
      2 * (Xᴴ * ρ).trace.re - ((Xᴴ * X * σ).trace.re + s * (Xᴴ * ρ * X).trace.re) = val) := by
  intro W0 val
  let U : Matrix n n ℂ := hρ.1.eigenvectorUnitary
  let V : Matrix n n ℂ := hσ.1.eigenvectorUnitary
  have hU_inv : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.1.eigenvectorUnitary
  have hU_inv' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hρ.1.eigenvectorUnitary
  have hV_inv : Vᴴ * V = 1 := Unitary.coe_star_mul_self hσ.1.eigenvectorUnitary
  have hV_inv' : V * Vᴴ = 1 := Unitary.coe_mul_star_self hσ.1.eigenvectorUnitary
  have hexpr : ∀ X : Matrix n n ℂ,
      let Y := Uᴴ * X * V
      2 * (Xᴴ * ρ).trace.re - ((Xᴴ * X * σ).trace.re + s * (Xᴴ * ρ * X).trace.re) =
        ∑ i : n, ∑ j : n,
          (2 * (star (Y i j) * ((hρ.1.eigenvalues i : ℂ) * W0 i j)).re -
            ‖Y i j‖ ^ 2 * (hσ.1.eigenvalues j + s * hρ.1.eigenvalues i)) := by
    intro X Y
    have hX : X = U * Y * Vᴴ := by
      simp only [Y, Matrix.mul_assoc, hV_inv', Matrix.mul_one, ← Matrix.mul_assoc U Uᴴ X, hU_inv',
        Matrix.one_mul]
    have hXh : Xᴴ = V * Yᴴ * Uᴴ := by
      rw [hX, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have hρ_eq : ρ = U * Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * Uᴴ :=
      herm_eq_spectral_conj hρ.1
    have hσ_eq : σ = V * Matrix.diagonal (fun j => (hσ.1.eigenvalues j : ℂ)) * Vᴴ :=
      herm_eq_spectral_conj hσ.1
    have h1 : (Xᴴ * ρ).trace = ∑ i : n, ∑ j : n, star (Y i j) * ((hρ.1.eigenvalues i : ℂ) * W0 i j) := by
      have ht : (Xᴴ * ρ).trace = (Yᴴ * Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * W0).trace := by
        conv_lhs => rw [hXh, hρ_eq]
        calc (V * Yᴴ * Uᴴ * (U * Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * Uᴴ)).trace
            = (V * (Yᴴ * (Uᴴ * U) * Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * Uᴴ)).trace := by
              simp only [Matrix.mul_assoc]
          _ = (Yᴴ * Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * (Uᴴ * V)).trace := by
              rw [hU_inv, Matrix.mul_one, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = _ := rfl
      rw [ht]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_eq_single i]
      · simp [mul_assoc]
      · intro k _ hki; simp [hki]
      · intro habs; exact absurd (Finset.mem_univ i) habs
    have h2 : (Xᴴ * X * σ).trace.re = ∑ i : n, ∑ j : n, ‖Y i j‖ ^ 2 * hσ.1.eigenvalues j := by
      have ht : (Xᴴ * X * σ).trace = (Yᴴ * Y * Matrix.diagonal (fun j => (hσ.1.eigenvalues j : ℂ))).trace := by
        conv_lhs => rw [hXh, hX, hσ_eq]
        calc (V * Yᴴ * Uᴴ * (U * Y * Vᴴ) * (V * Matrix.diagonal (fun j => (hσ.1.eigenvalues j : ℂ)) * Vᴴ)).trace
            = (V * (Yᴴ * (Uᴴ * U) * Y * (Vᴴ * V) * Matrix.diagonal (fun j => (hσ.1.eigenvalues j : ℂ))) * Vᴴ).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((Vᴴ * V) * (Yᴴ * Y * Matrix.diagonal (fun j => (hσ.1.eigenvalues j : ℂ)))).trace := by
              rw [hU_inv, hV_inv, Matrix.mul_one, Matrix.mul_one, Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Vᴴ V, hV_inv]
          _ = _ := by rw [hV_inv, Matrix.one_mul]
      rw [ht, Matrix.trace, Complex.re_sum]
      have hdiag : ∀ j : n,
          ((Yᴴ * Y * Matrix.diagonal (fun j => (hσ.1.eigenvalues j : ℂ))).diag j).re =
          ∑ i : n, ‖Y i j‖ ^ 2 * hσ.1.eigenvalues j := by
        intro j
        simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single j]
        · simp only [ite_true, Finset.sum_mul, Complex.re_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [star_mul_self_eq_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        · intro k _ hkj; simp [hkj]
        · intro habs; exact absurd (Finset.mem_univ j) habs
      calc ∑ j : n, ((Yᴴ * Y * Matrix.diagonal (fun j => (hσ.1.eigenvalues j : ℂ))).diag j).re
          = ∑ j : n, ∑ i : n, ‖Y i j‖ ^ 2 * hσ.1.eigenvalues j :=
            Finset.sum_congr rfl (fun j _ => hdiag j)
        _ = ∑ i : n, ∑ j : n, ‖Y i j‖ ^ 2 * hσ.1.eigenvalues j := Finset.sum_comm
    have h3 : (Xᴴ * ρ * X).trace.re = ∑ i : n, ∑ j : n, ‖Y i j‖ ^ 2 * hρ.1.eigenvalues i := by
      have ht : (Xᴴ * ρ * X).trace = (Yᴴ * Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * Y).trace := by
        conv_lhs => rw [hXh, hX, hρ_eq]
        calc (V * Yᴴ * Uᴴ * (U * Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * Uᴴ) * (U * Y * Vᴴ)).trace
            = (V * (Yᴴ * (Uᴴ * U) * Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * (Uᴴ * U) * Y) * Vᴴ).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((Vᴴ * V) * (Yᴴ * Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * Y)).trace := by
              rw [hU_inv, Matrix.mul_one, Matrix.mul_one, Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hV_inv, Matrix.one_mul]
      rw [ht, Matrix.trace, Complex.re_sum]
      have hdiag : ∀ j : n,
          ((Yᴴ * Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * Y).diag j).re =
          ∑ i : n, ‖Y i j‖ ^ 2 * hρ.1.eigenvalues i := by
        intro j
        simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_eq_single i]
        · simp only [ite_true]
          have hmul : star (Y i j) * (hρ.1.eigenvalues i : ℂ) * Y i j =
              ((‖Y i j‖ ^ 2 * hρ.1.eigenvalues i : ℝ) : ℂ) := by
            rw [mul_right_comm, star_mul_self_eq_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
          rw [hmul, Complex.ofReal_re]
        · intro k _ hki; simp [hki]
        · intro habs; exact absurd (Finset.mem_univ i) habs
      calc ∑ j : n, ((Yᴴ * Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * Y).diag j).re
          = ∑ j : n, ∑ i : n, ‖Y i j‖ ^ 2 * hρ.1.eigenvalues i :=
            Finset.sum_congr rfl (fun j _ => hdiag j)
        _ = ∑ i : n, ∑ j : n, ‖Y i j‖ ^ 2 * hρ.1.eigenvalues i := Finset.sum_comm
    rw [h1, Complex.re_sum, h2, h3]
    simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  constructor
  · intro X
    rw [hexpr X]
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    set p := hρ.1.eigenvalues i
    set q := hσ.1.eigenvalues j
    set c := q + s * p
    have hc : 0 < c := add_pos_of_pos_of_nonneg (hσ.eigenvalues_pos j)
      (mul_nonneg hs (le_of_lt (hρ.eigenvalues_pos i)))
    set y := (Uᴴ * X * V) i j
    set z := (p : ℂ) * W0 i j
    have hsq : 0 ≤ c * ‖y - ((c : ℂ)⁻¹ * z)‖ ^ 2 := mul_nonneg (le_of_lt hc) (sq_nonneg _)
    have hexp : c * ‖y - ((c : ℂ)⁻¹ * z)‖ ^ 2 =
        ‖y‖ ^ 2 * c - 2 * (star y * z).re + ‖z‖ ^ 2 / c := by
      have hnorm : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (star a * b).re + ‖b‖ ^ 2 := by
        intro a b
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq]
        have hre : (a * starRingEnd ℂ b).re = (star a * b).re := by
          rw [Complex.star_def, ← Complex.conj_re (a * starRingEnd ℂ b), map_mul,
            Complex.conj_conj]
        linarith
      have hterm : (star y * ((c : ℂ)⁻¹ * z)).re = c⁻¹ * (star y * z).re := by
        have h1 : star y * ((c : ℂ)⁻¹ * z) = ((c⁻¹ : ℝ) : ℂ) * (star y * z) := by
          rw [Complex.ofReal_inv]; ring
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hnorm, hterm, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
        mul_pow, inv_pow]
      field_simp [ne_of_gt hc]
    have hz_norm : ‖z‖ ^ 2 = ‖W0 i j‖ ^ 2 * p ^ 2 := by
      simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hexp, hz_norm] at hsq
    linarith
  · let Y : Matrix n n ℂ := fun i j =>
      ((hρ.1.eigenvalues i / (hσ.1.eigenvalues j + s * hρ.1.eigenvalues i) : ℝ) : ℂ) * W0 i j
    refine ⟨U * Y * Vᴴ, ?_⟩
    rw [hexpr (U * Y * Vᴴ)]
    have hYeq : Uᴴ * (U * Y * Vᴴ) * V = Y := by
      calc Uᴴ * (U * Y * Vᴴ) * V
          = (Uᴴ * U) * Y * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = Y := by rw [hU_inv, hV_inv, Matrix.one_mul, Matrix.mul_one]
    rw [hYeq]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    set p := hρ.1.eigenvalues i
    set q := hσ.1.eigenvalues j
    set c := q + s * p
    have hc : 0 < c := add_pos_of_pos_of_nonneg (hσ.eigenvalues_pos j)
      (mul_nonneg hs (le_of_lt (hρ.eigenvalues_pos i)))
    have h1 : (star (Y i j) * ((p : ℂ) * W0 i j)).re = ‖W0 i j‖ ^ 2 * p ^ 2 / c := by
      have hmul : star (Y i j) * ((p : ℂ) * W0 i j) = (((p / c) * p * ‖W0 i j‖ ^ 2 : ℝ) : ℂ) := by
        have hYstar : star (Y i j) = ((p / c : ℝ) : ℂ) * star (W0 i j) := by
          change star (((p / c : ℝ) : ℂ) * W0 i j) = _
          rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
        rw [hYstar]
        calc ((p / c : ℝ) : ℂ) * star (W0 i j) * ((p : ℂ) * W0 i j)
            = ((p / c : ℝ) : ℂ) * (p : ℂ) * (star (W0 i j) * W0 i j) := by ring
          _ = ((p / c : ℝ) : ℂ) * (p : ℂ) * (‖W0 i j‖ : ℂ) ^ 2 := by rw [star_mul_self_eq_norm_sq]
          _ = (((p / c) * p * ‖W0 i j‖ ^ 2 : ℝ) : ℂ) := by
              simp only [Complex.ofReal_mul, Complex.ofReal_pow]
      rw [hmul, Complex.ofReal_re]
      ring
    have h2 : ‖Y i j‖ ^ 2 * c = ‖W0 i j‖ ^ 2 * p ^ 2 / c := by
      simp only [Y, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hceq : hσ.1.eigenvalues j + s * hρ.1.eigenvalues i = c := rfl
      rw [hceq]
      field_simp [ne_of_gt hc]
      ring
    rw [h1, h2]
    ring

private lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    have h1 := hf j (Finset.mem_insert_self j s)
    have h2 := intervalIntegrable_finset_sum' s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma intervalIntegral_relEntropy_scalar {p q M : ℝ} (hp : 0 < p) (hq : 0 < q) (hM : 0 ≤ M) :
    ∫ s in (0 : ℝ)..M, (p ^ 2 / (q + s * p) - p / (1 + s)) =
      p * (Real.log ((q + M * p) / (1 + M)) - Real.log q) := by
  have h1 : ∀ s ∈ Set.uIcc (0 : ℝ) M,
      HasDerivAt (fun t => p * (Real.log (q + t * p) - Real.log (1 + t)))
        (p ^ 2 / (q + s * p) - p / (1 + s)) s := by
    intro s hs
    rw [Set.uIcc_of_le hM] at hs
    have h1s : 1 + s ≠ 0 := by linarith [hs.1]
    have hqs : q + s * p ≠ 0 := by nlinarith [hs.1]
    have d1 : HasDerivAt (fun t => Real.log (q + t * p)) (p / (q + s * p)) s := by
      have ha : HasDerivAt (fun t => q + t * p) p s := by
        simpa using ((hasDerivAt_id s).mul_const p).const_add q
      exact ha.log hqs
    have d2 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + s)) s := by
      have ha : HasDerivAt (fun t => 1 + t) 1 s := by
        simpa using (hasDerivAt_id s).const_add 1
      exact ha.log h1s
    have hsub := (d1.sub d2).const_mul p
    convert hsub using 1
    ring
  have hint : IntervalIntegrable (fun s => p ^ 2 / (q + s * p) - p / (1 + s))
      MeasureTheory.volume 0 M := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hM]
    apply ContinuousOn.sub
    · exact continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        (fun s hs => by show q + s * p ≠ 0; nlinarith [hs.1])
    · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun s hs => by show 1 + s ≠ 0; linarith [hs.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hint]
  simp only [zero_mul, add_zero, Real.log_one, sub_zero]
  rw [Real.log_div (by nlinarith) (by linarith)]
  ring

/-- **Joint convexity of quantum relative entropy** for positive definite matrices:
`D((1-t) ρ₁ + t ρ₂ ‖ (1-t) σ₁ + t σ₂) ≤ (1-t) D(ρ₁ ‖ σ₁) + t D(ρ₂ ‖ σ₂)`. -/
theorem relEntropyPD_joint_convex {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    relEntropyPD (posDef_convex_comb hρ₁ hρ₂ ht0 ht1) (posDef_convex_comb hσ₁ hσ₂ ht0 ht1) ≤
      (1 - t) * relEntropyPD hρ₁ hσ₁ + t * relEntropyPD hρ₂ hσ₂ := by
  let ρt := ((1 - t : ℝ) : ℂ) • ρ₁ + (t : ℂ) • ρ₂
  let σt := ((1 - t : ℝ) : ℂ) • σ₁ + (t : ℂ) • σ₂
  have hρt : ρt.PosDef := posDef_convex_comb hρ₁ hρ₂ ht0 ht1
  have hσt : σt.PosDef := posDef_convex_comb hσ₁ hσ₂ ht0 ht1
  let valFn : ∀ {P Q : Matrix n n ℂ}, P.PosDef → Q.PosDef → ℝ → ℝ := fun {P Q} hP hQ s =>
    let W := (star hP.1.eigenvectorUnitary : Matrix n n ℂ) * (hQ.1.eigenvectorUnitary : Matrix n n ℂ)
    ∑ i : n, ∑ j : n,
      ‖W i j‖ ^ 2 * (hP.1.eigenvalues i) ^ 2 / (hQ.1.eigenvalues j + s * hP.1.eigenvalues i)
  let intFn : ∀ {P Q : Matrix n n ℂ}, P.PosDef → Q.PosDef → ℝ → ℝ := fun {P Q} hP hQ M =>
    let W := (star hP.1.eigenvectorUnitary : Matrix n n ℂ) * (hQ.1.eigenvectorUnitary : Matrix n n ℂ)
    ∑ i : n, ∑ j : n,
      ‖W i j‖ ^ 2 * hP.1.eigenvalues i *
        (Real.log ((hQ.1.eigenvalues j + M * hP.1.eigenvalues i) / (1 + M)) -
         Real.log (hQ.1.eigenvalues j))
  have hpt : ∀ s : ℝ, 0 ≤ s →
      valFn hρt hσt s - ρt.trace.re / (1 + s) ≤
        (1 - t) * (valFn hρ₁ hσ₁ s - ρ₁.trace.re / (1 + s)) +
        t * (valFn hρ₂ hσ₂ s - ρ₂.trace.re / (1 + s)) := by
    intro s hs
    obtain ⟨X, hX⟩ := (relEntropy_variational_step hρt hσt hs).2
    have hle1 := (relEntropy_variational_step hρ₁ hσ₁ hs).1 X
    have hle2 := (relEntropy_variational_step hρ₂ hσ₂ hs).1 X
    have hlin :
        2 * (Xᴴ * ρt).trace.re - ((Xᴴ * X * σt).trace.re + s * (Xᴴ * ρt * X).trace.re) =
        (1 - t) * (2 * (Xᴴ * ρ₁).trace.re - ((Xᴴ * X * σ₁).trace.re + s * (Xᴴ * ρ₁ * X).trace.re)) +
        t * (2 * (Xᴴ * ρ₂).trace.re - ((Xᴴ * X * σ₂).trace.re + s * (Xᴴ * ρ₂ * X).trace.re)) := by
      simp only [ρt, σt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have htr : ρt.trace.re = (1 - t) * ρ₁.trace.re + t * ρ₂.trace.re := by
      simp only [ρt, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hval_le : valFn hρt hσt s ≤ (1 - t) * valFn hρ₁ hσ₁ s + t * valFn hρ₂ hσ₂ s := by
      dsimp only [valFn]
      rw [← hX, hlin]
      have h1 : (1 - t) * _ ≤ (1 - t) * _ := mul_le_mul_of_nonneg_left hle1 (by linarith)
      have h2 : t * _ ≤ t * _ := mul_le_mul_of_nonneg_left hle2 ht0
      linarith
    rw [htr]
    have hdiv : ((1 - t) * ρ₁.trace.re + t * ρ₂.trace.re) / (1 + s) =
        (1 - t) * (ρ₁.trace.re / (1 + s)) + t * (ρ₂.trace.re / (1 + s)) := by ring
    linarith
  have hint_eq : ∀ {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) {M : ℝ} (hM : 0 ≤ M),
      IntervalIntegrable (fun s => valFn hP hQ s - P.trace.re / (1 + s)) MeasureTheory.volume 0 M ∧
      ∫ s in (0 : ℝ)..M, (valFn hP hQ s - P.trace.re / (1 + s)) = intFn hP hQ M := by
    intro P Q hP hQ M hM
    let W := (star hP.1.eigenvectorUnitary : Matrix n n ℂ) * (hQ.1.eigenvectorUnitary : Matrix n n ℂ)
    have hW : W ∈ Matrix.unitaryGroup n ℂ :=
      Submonoid.mul_mem _ (unitaryGroup_conjTranspose hP.1.eigenvectorUnitary.2)
        hQ.1.eigenvectorUnitary.2
    have htrP : P.trace.re = ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * hP.1.eigenvalues i := by
      rw [trace_re_eq_sum_eigenvalues hP.1]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_mul, unitary_row_norm_sq_sum hW i, one_mul]
    have hfn_eq : (fun s => valFn hP hQ s - P.trace.re / (1 + s)) =
        fun s => ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 *
          ((hP.1.eigenvalues i) ^ 2 / (hQ.1.eigenvalues j + s * hP.1.eigenvalues i) -
           hP.1.eigenvalues i / (1 + s)) := by
      funext s
      simp only [valFn, W, htrP, Finset.sum_div, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    have hint_ij : ∀ i j : n, IntervalIntegrable
        (fun s => ‖W i j‖ ^ 2 *
          ((hP.1.eigenvalues i) ^ 2 / (hQ.1.eigenvalues j + s * hP.1.eigenvalues i) -
           hP.1.eigenvalues i / (1 + s))) MeasureTheory.volume 0 M := by
      intro i j
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hM]
      apply continuousOn_const.mul
      apply ContinuousOn.sub
      · exact continuousOn_const.div
          (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
          (fun s hs => by
            show hQ.1.eigenvalues j + s * hP.1.eigenvalues i ≠ 0
            nlinarith [hs.1, hQ.eigenvalues_pos j, hP.eigenvalues_pos i])
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
          (fun s hs => by show 1 + s ≠ 0; linarith [hs.1])
    have hint_i : ∀ i : n, IntervalIntegrable
        (fun s => ∑ j : n, ‖W i j‖ ^ 2 *
          ((hP.1.eigenvalues i) ^ 2 / (hQ.1.eigenvalues j + s * hP.1.eigenvalues i) -
           hP.1.eigenvalues i / (1 + s))) MeasureTheory.volume 0 M :=
      fun i => intervalIntegrable_finset_sum' _ _ (fun j _ => hint_ij i j)
    rw [hfn_eq]
    refine ⟨intervalIntegrable_finset_sum' _ _ (fun i _ => hint_i i), ?_⟩
    rw [intervalIntegral_finset_sum' _ _ (fun i _ => hint_i i)]
    apply Finset.sum_congr rfl; intro i _
    rw [intervalIntegral_finset_sum' _ _ (fun j _ => hint_ij i j)]
    apply Finset.sum_congr rfl; intro j _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_relEntropy_scalar (hP.eigenvalues_pos i) (hQ.eigenvalues_pos j) hM]
    ring
  have hM_le : ∀ M : ℝ, 0 ≤ M →
      intFn hρt hσt M ≤ (1 - t) * intFn hρ₁ hσ₁ M + t * intFn hρ₂ hσ₂ M := by
    intro M hM
    obtain ⟨hi_t, heq_t⟩ := hint_eq hρt hσt hM
    obtain ⟨hi_1, heq_1⟩ := hint_eq hρ₁ hσ₁ hM
    obtain ⟨hi_2, heq_2⟩ := hint_eq hρ₂ hσ₂ hM
    rw [← heq_t, ← heq_1, ← heq_2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi_1.const_mul _) (hi_2.const_mul _)]
    exact intervalIntegral.integral_mono_on hM hi_t
      ((hi_1.const_mul _).add (hi_2.const_mul _)) (fun s hs => hpt s hs.1)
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
  have htend_int : ∀ {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef),
      Filter.Tendsto (intFn hP hQ) Filter.atTop (nhds (relEntropyPD hP hQ)) := by
    intro P Q hP hQ
    rw [relEntropyPD_eq_sum hP hQ]
    refine htend_sum _ _ (fun i => htend_sum _ _ (fun j => ?_))
    have hp := hP.eigenvalues_pos i
    have hquot : Filter.Tendsto
        (fun M : ℝ => (hQ.1.eigenvalues j + M * hP.1.eigenvalues i) / (1 + M))
        Filter.atTop (nhds (hP.1.eigenvalues i)) := by
      have hEq : ∀ᶠ M : ℝ in Filter.atTop,
          (hQ.1.eigenvalues j + M * hP.1.eigenvalues i) / (1 + M) =
          (hQ.1.eigenvalues j / M + hP.1.eigenvalues i) / (1 / M + 1) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
        field_simp [ne_of_gt hM]
      rw [Filter.tendsto_congr' hEq]
      have hnum : Filter.Tendsto (fun M : ℝ => hQ.1.eigenvalues j / M + hP.1.eigenvalues i)
          Filter.atTop (nhds (0 + hP.1.eigenvalues i)) :=
        (tendsto_const_nhds.div_atTop Filter.tendsto_id).add tendsto_const_nhds
      have hden : Filter.Tendsto (fun M : ℝ => 1 / M + 1) Filter.atTop (nhds (0 + 1)) :=
        (tendsto_const_nhds.div_atTop Filter.tendsto_id).add tendsto_const_nhds
      have hdiv : Filter.Tendsto
          (fun M : ℝ => (hQ.1.eigenvalues j / M + hP.1.eigenvalues i) / (1 / M + 1))
          Filter.atTop (nhds ((0 + hP.1.eigenvalues i) / (0 + 1))) :=
        hnum.div hden (by norm_num)
      simpa only [zero_add, div_one] using hdiv
    have hlog : Filter.Tendsto
        (fun M : ℝ => Real.log ((hQ.1.eigenvalues j + M * hP.1.eigenvalues i) / (1 + M)) -
          Real.log (hQ.1.eigenvalues j))
        Filter.atTop (nhds (Real.log (hP.1.eigenvalues i) - Real.log (hQ.1.eigenvalues j))) := by
      have h1 : Filter.Tendsto
          (fun M : ℝ => Real.log ((hQ.1.eigenvalues j + M * hP.1.eigenvalues i) / (1 + M)))
          Filter.atTop (nhds (Real.log (hP.1.eigenvalues i))) :=
        (Real.continuousAt_log (ne_of_gt hp)).tendsto.comp hquot
      exact h1.sub tendsto_const_nhds
    exact tendsto_const_nhds.mul hlog
  exact le_of_tendsto_of_tendsto (htend_int hρt hσt)
    (((htend_int hρ₁ hσ₁).const_mul (1 - t)).add ((htend_int hρ₂ hσ₂).const_mul t))
    (Filter.eventually_atTop.mpr ⟨0, hM_le⟩)

/-! ### Exponential/Logarithm Functional Calculus, Gibbs Variational Principle, Lieb's Concavity, and Golden–Thompson -/

lemma hermFn_posDef_exp {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hermFn hA Real.exp).PosDef :=
  hermFn_posDef hA (fun _ => Real.exp_pos _)

lemma hermFn_log_exp {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hermFn (hermFn_posDef_exp hA).1 Real.log = A := by
  rw [hermFn_comp]
  have hcomp : Real.log ∘ Real.exp = id := funext Real.log_exp
  rw [hcomp, hermFn_eq_spectral hA]

lemma hermFn_exp_log {A : Matrix n n ℂ} (hA : A.PosDef) :
    hermFn (hermFn_isHermitian hA.1 Real.log) Real.exp = A := by
  rw [hermFn_comp]
  have heq : hermFn hA.1 (Real.exp ∘ Real.log) = hermFn hA.1 id := by
    unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · simp [Real.exp_log (hA.eigenvalues_pos i)]
    · rfl
  rw [heq, hermFn_eq_spectral hA.1]

lemma exp_inj_isHermitian {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : hermFn hA Real.exp = hermFn hB Real.exp) : A = B := by
  have h1 := hermFn_log_exp hA
  have h2 := hermFn_log_exp hB
  rw [← h1, ← h2]
  exact hermFn_congr _ _ h Real.log

lemma hermFn_log_smul_pos {A : Matrix n n ℂ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    hermFn (posDef_smul_real hA hc).1 Real.log = hermFn hA.1 Real.log + (Real.log c : ℂ) • 1 := by
  rw [hermFn_smul_real hA.1 c Real.log]
  have hdiag : hermFn hA.1 (fun x => Real.log (c * x)) =
      hermFn hA.1 (fun x => Real.log x + Real.log c) := by
    unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · rw [Real.log_mul (ne_of_gt hc) (ne_of_gt (hA.eigenvalues_pos i)), add_comm]
    · rfl
  rw [hdiag, hermFn_add, hermFn_const]

lemma posDef_unitary_conj {A U : Matrix n n ℂ} (hA : A.PosDef) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    (U * A * Uᴴ).PosDef := by
  have hUh : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact unitaryGroup_mul_conjTranspose hU
  have h := posDef_conj_isometry hA hUh
  rwa [Matrix.conjTranspose_conjTranspose] at h

lemma relEntropyPD_smul {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    {c : ℝ} (hc : 0 < c) :
    relEntropyPD (posDef_smul_real hρ hc) (posDef_smul_real hσ hc) = c * relEntropyPD hρ hσ := by
  unfold relEntropyPD
  rw [hermFn_log_smul_pos hρ hc, hermFn_log_smul_pos hσ hc]
  have hsub : (hermFn hρ.1 Real.log + (Real.log c : ℂ) • 1) -
      (hermFn hσ.1 Real.log + (Real.log c : ℂ) • 1) =
      hermFn hρ.1 Real.log - hermFn hσ.1 Real.log := by abel
  rw [hsub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma relEntropyPD_unitary_conj {ρ σ U : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    relEntropyPD (posDef_unitary_conj hρ hU) (posDef_unitary_conj hσ hU) = relEntropyPD hρ hσ := by
  unfold relEntropyPD
  rw [hermFn_unitary_conj hρ.1 hU Real.log, hermFn_unitary_conj hσ.1 hU Real.log]
  have h1 : (U * ρ * Uᴴ * (U * hermFn hρ.1 Real.log * Uᴴ - U * hermFn hσ.1 Real.log * Uᴴ)).trace =
      (ρ * (hermFn hρ.1 Real.log - hermFn hσ.1 Real.log)).trace := by
    have hsub : U * hermFn hρ.1 Real.log * Uᴴ - U * hermFn hσ.1 Real.log * Uᴴ =
        U * (hermFn hρ.1 Real.log - hermFn hσ.1 Real.log) * Uᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    calc (U * ρ * Uᴴ * (U * (hermFn hρ.1 Real.log - hermFn hσ.1 Real.log) * Uᴴ)).trace
        = (U * (ρ * (Uᴴ * U) * (hermFn hρ.1 Real.log - hermFn hσ.1 Real.log)) * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (U * (ρ * (hermFn hρ.1 Real.log - hermFn hσ.1 Real.log)))).trace := by
            rw [unitaryGroup_conjTranspose_mul hU, Matrix.mul_one, Matrix.trace_mul_comm]
      _ = ((Uᴴ * U) * (ρ * (hermFn hρ.1 Real.log - hermFn hσ.1 Real.log))).trace := by
            rw [← Matrix.mul_assoc Uᴴ U]
      _ = _ := by rw [unitaryGroup_conjTranspose_mul hU, Matrix.one_mul]
  rw [h1]

/-- Subadditivity of quantum relative entropy for positive definite matrices:
`D(ρ₁ + ρ₂ ‖ σ₁ + σ₂) ≤ D(ρ₁ ‖ σ₁) + D(ρ₂ ‖ σ₂)`. -/
theorem relEntropyPD_add_le {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) :
    relEntropyPD (hρ₁.add hρ₂) (hσ₁.add hσ₂) ≤ relEntropyPD hρ₁ hσ₁ + relEntropyPD hρ₂ hσ₂ := by
  have hhalf := relEntropyPD_joint_convex hρ₁ hρ₂ hσ₁ hσ₂ (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hρ_eq : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) • ρ₁ + ((1 / 2 : ℝ) : ℂ) • ρ₂ =
      ((1 / 2 : ℝ) : ℂ) • (ρ₁ + ρ₂) := by
    rw [smul_add]; norm_num
  have hσ_eq : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) • σ₁ + ((1 / 2 : ℝ) : ℂ) • σ₂ =
      ((1 / 2 : ℝ) : ℂ) • (σ₁ + σ₂) := by
    rw [smul_add]; norm_num
  have hLHS : relEntropyPD (posDef_convex_comb hρ₁ hρ₂ (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      (posDef_convex_comb hσ₁ hσ₂ (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) =
      (1 / 2 : ℝ) * relEntropyPD (hρ₁.add hρ₂) (hσ₁.add hσ₂) := by
    rw [← relEntropyPD_smul (hρ₁.add hρ₂) (hσ₁.add hσ₂) (by norm_num : (0 : ℝ) < 1 / 2)]
    exact relEntropyPD_congr _ _ _ _ hρ_eq hσ_eq
  rw [hLHS] at hhalf
  linarith

/-- Subadditivity of quantum relative entropy over finite nonempty sums. -/
theorem relEntropyPD_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (ρ σ : ι → Matrix n n ℂ)
    (hρ : ∀ i ∈ s, (ρ i).PosDef) (hσ : ∀ i ∈ s, (σ i).PosDef) :
    ∃ (hρs : (∑ i ∈ s, ρ i).PosDef) (hσs : (∑ i ∈ s, σ i).PosDef),
      relEntropyPD hρs hσs ≤ ∑ i ∈ s.attach, relEntropyPD (hρ i.1 i.2) (hσ i.1 i.2) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have hρt : ∀ i ∈ t, (ρ i).PosDef := fun i hi => hρ i (Finset.mem_insert_of_mem hi)
      have hσt : ∀ i ∈ t, (σ i).PosDef := fun i hi => hσ i (Finset.mem_insert_of_mem hi)
      obtain ⟨h1, h2, hih⟩ := ih ht hρt hσt
      have hρs : (∑ i ∈ insert a t, ρ i).PosDef := by
        rw [Finset.sum_insert ha]; exact (hρ a (Finset.mem_insert_self _ _)).add h1
      have hσs : (∑ i ∈ insert a t, σ i).PosDef := by
        rw [Finset.sum_insert ha]; exact (hσ a (Finset.mem_insert_self _ _)).add h2
      refine ⟨hρs, hσs, ?_⟩
      have hstep := relEntropyPD_add_le (hρ a (Finset.mem_insert_self _ _)) h1
        (hσ a (Finset.mem_insert_self _ _)) h2
      have hEq : relEntropyPD hρs hσs =
          relEntropyPD ((hρ a (Finset.mem_insert_self _ _)).add h1)
            ((hσ a (Finset.mem_insert_self _ _)).add h2) :=
        relEntropyPD_congr _ _ _ _ (Finset.sum_insert ha) (Finset.sum_insert ha)
      have hsum_eq : ∑ i ∈ (insert a t).attach, relEntropyPD (hρ i.1 i.2) (hσ i.1 i.2) =
          relEntropyPD (hρ a (Finset.mem_insert_self _ _)) (hσ a (Finset.mem_insert_self _ _)) +
          ∑ i ∈ t.attach, relEntropyPD (hρt i.1 i.2) (hσt i.1 i.2) := by
        rw [Finset.attach_insert, Finset.sum_insert (by simp [ha]), Finset.sum_image (by
          intro x _ y _ hxy; exact Subtype.ext (Subtype.mk.inj hxy))]
      rw [hEq, hsum_eq]
      linarith
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst ht0
      have hρs : (∑ i ∈ insert a ∅, ρ i).PosDef := by
        simpa using hρ a (Finset.mem_insert_self _ _)
      have hσs : (∑ i ∈ insert a ∅, σ i).PosDef := by
        simpa using hσ a (Finset.mem_insert_self _ _)
      refine ⟨hρs, hσs, ?_⟩
      have hEq : relEntropyPD hρs hσs =
          relEntropyPD (hρ a (Finset.mem_insert_self _ _)) (hσ a (Finset.mem_insert_self _ _)) :=
        relEntropyPD_congr _ _ _ _ (by simp) (by simp)
      rw [hEq, Finset.attach_insert, Finset.attach_empty, Finset.image_empty,
        Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]

/-- **Unnormalized Gibbs variational principle**: for Hermitian `H` and positive definite `ρ`,
`Re Tr(ρ H) + S(ρ) + Re Tr(ρ) ≤ Re Tr(exp H)`, with equality at `ρ = exp H`. -/
theorem gibbs_variational_unnorm {H ρ : Matrix n n ℂ} (hH : H.IsHermitian) (hρ : ρ.PosDef) :
    (ρ * H).trace.re + vnEntropy hρ.posSemidef + ρ.trace.re ≤ (hermFn hH Real.exp).trace.re := by
  have hklein := relEntropyPD_klein hρ (hermFn_posDef_exp hH)
  rw [← relEntropy_eq_relEntropyPD hρ (hermFn_posDef_exp hH), relEntropy, hermFn_log_exp hH] at hklein
  linarith

/-- **Normalized Gibbs variational principle**: for Hermitian `H` and positive definite density `ρ`
(`Re Tr ρ = 1`), `Re Tr(ρ H) + S(ρ) ≤ log Re Tr(exp H)`. -/
theorem gibbs_variational [Nonempty n] {H ρ : Matrix n n ℂ} (hH : H.IsHermitian) (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    (ρ * H).trace.re + vnEntropy hρ.posSemidef ≤ Real.log (hermFn hH Real.exp).trace.re := by
  set Z := (hermFn hH Real.exp).trace.re
  have hZpos : 0 < Z := by
    rw [show Z = ∑ i : n, Real.exp (hH.eigenvalues i) from by
      simp only [Z, hermFn_trace, Complex.re_sum]
      exact Finset.sum_congr rfl (fun i _ => Complex.ofReal_re _)]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hσ : (((Z⁻¹ : ℝ) : ℂ) • hermFn hH Real.exp).PosDef :=
    posDef_smul_real (hermFn_posDef_exp hH) (inv_pos.mpr hZpos)
  have htrσ : (((Z⁻¹ : ℝ) : ℂ) • hermFn hH Real.exp).trace.re = 1 := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact inv_mul_cancel₀ (ne_of_gt hZpos)
  have hklein := relEntropyPD_klein hρ hσ
  rw [htr, htrσ, sub_add_cancel, ← relEntropy_eq_relEntropyPD hρ hσ, relEntropy,
    hermFn_log_smul_pos (hermFn_posDef_exp hH) (inv_pos.mpr hZpos), hermFn_log_exp hH,
    Real.log_inv, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, htr] at hklein
  linarith

/-- **Lieb's Concavity Theorem**: for Hermitian `A` and positive definite `C₁, C₂`,
`C ↦ Re Tr(exp(A + log C))` is concave on the positive definite cone. -/
theorem lieb_concavity {A C₁ C₂ : Matrix n n ℂ} (hA : A.IsHermitian)
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * (hermFn (hA.add (hermFn_isHermitian hC₁.1 Real.log)) Real.exp).trace.re +
    t * (hermFn (hA.add (hermFn_isHermitian hC₂.1 Real.log)) Real.exp).trace.re ≤
      (hermFn (hA.add (hermFn_isHermitian (posDef_convex_comb hC₁ hC₂ ht0 ht1).1 Real.log))
        Real.exp).trace.re := by
  let Ct := ((1 - t : ℝ) : ℂ) • C₁ + (t : ℂ) • C₂
  have hCt : Ct.PosDef := posDef_convex_comb hC₁ hC₂ ht0 ht1
  let R₁ := hermFn (hA.add (hermFn_isHermitian hC₁.1 Real.log)) Real.exp
  let R₂ := hermFn (hA.add (hermFn_isHermitian hC₂.1 Real.log)) Real.exp
  have hR₁ : R₁.PosDef := hermFn_posDef_exp _
  have hR₂ : R₂.PosDef := hermFn_posDef_exp _
  let Rt := ((1 - t : ℝ) : ℂ) • R₁ + (t : ℂ) • R₂
  have hRt : Rt.PosDef := posDef_convex_comb hR₁ hR₂ ht0 ht1
  have hvar := gibbs_variational_unnorm (hA.add (hermFn_isHermitian hCt.1 Real.log)) hRt
  have hrel_t : (Rt * (A + hermFn hCt.1 Real.log)).trace.re + vnEntropy hRt.posSemidef =
      (Rt * A).trace.re - relEntropyPD hRt hCt := by
    rw [← relEntropy_eq_relEntropyPD hRt hCt, relEntropy, Matrix.mul_add, Matrix.trace_add,
      Complex.add_re]
    ring
  have hrel_eq : ∀ {C : Matrix n n ℂ} (hC : C.PosDef),
      let R := hermFn (hA.add (hermFn_isHermitian hC.1 Real.log)) Real.exp
      let hR : R.PosDef := hermFn_posDef_exp _
      (R * A).trace.re - relEntropyPD hR hC = 0 := by
    intro C hC R hR
    unfold relEntropyPD
    rw [hermFn_log_exp (hA.add (hermFn_isHermitian hC.1 Real.log))]
    have hsub : A + hermFn hC.1 Real.log - hermFn hC.1 Real.log = A := by abel
    rw [hsub, sub_self]
  have hjc : relEntropyPD hRt hCt ≤ (1 - t) * relEntropyPD hR₁ hC₁ + t * relEntropyPD hR₂ hC₂ :=
    relEntropyPD_joint_convex hR₁ hR₂ hC₁ hC₂ ht0 ht1
  have hlinA : (Rt * A).trace.re = (1 - t) * (R₁ * A).trace.re + t * (R₂ * A).trace.re := by
    simp only [Rt, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hlinTr : Rt.trace.re = (1 - t) * R₁.trace.re + t * R₂.trace.re := by
    simp only [Rt, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h1 := hrel_eq hC₁
  have h2 := hrel_eq hC₂
  change (R₁ * A).trace.re - relEntropyPD hR₁ hC₁ = 0 at h1
  change (R₂ * A).trace.re - relEntropyPD hR₂ hC₂ = 0 at h2
  rw [hrel_t, hlinA, hlinTr] at hvar
  change (1 - t) * R₁.trace.re + t * R₂.trace.re ≤ (hermFn (hA.add (hermFn_isHermitian hCt.1 Real.log)) Real.exp).trace.re
  nlinarith

/-! ### Elementary Exponential-Trace Remainder and Golden–Thompson Inequality -/

private def matQuadRem (A X : Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => 0
  | k + 1 => (A + X) * matQuadRem A X k +
      X * (∑ j ∈ Finset.range k, A ^ j * X * A ^ (k - 1 - j))

private lemma pow_add_decomp (A X : Matrix n n ℂ) : ∀ k : ℕ,
    (A + X) ^ k = A ^ k + (∑ j ∈ Finset.range k, A ^ j * X * A ^ (k - 1 - j)) +
      matQuadRem A X k := by
  intro k
  induction k with
  | zero => simp [matQuadRem]
  | succ k ih =>
    rw [pow_succ', ih, matQuadRem]
    have hlin : (A + X) * A ^ k + (A + X) * (∑ j ∈ Finset.range k, A ^ j * X * A ^ (k - 1 - j)) =
        A ^ (k + 1) + (∑ j ∈ Finset.range (k + 1), A ^ j * X * A ^ (k - j)) +
          X * (∑ j ∈ Finset.range k, A ^ j * X * A ^ (k - 1 - j)) := by
      rw [add_mul, add_mul, ← pow_succ']
      have hsum : ∑ j ∈ Finset.range (k + 1), A ^ j * X * A ^ (k - j) =
          X * A ^ k + A * (∑ j ∈ Finset.range k, A ^ j * X * A ^ (k - 1 - j)) := by
        rw [Finset.sum_range_succ', pow_zero, Matrix.one_mul, Nat.sub_zero, add_comm,
          Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro j _
        have hsub : k - (j + 1) = k - 1 - j := by omega
        simp only [pow_succ', Matrix.mul_assoc, hsub]
      rw [hsum]; abel
    simp only [mul_add]
    have hstep : (A + X) * A ^ k +
        (A + X) * ∑ j ∈ Finset.range k, A ^ j * X * A ^ (k - 1 - j) +
        (A + X) * matQuadRem A X k =
        A ^ (k + 1) + ∑ j ∈ Finset.range (k + 1), A ^ j * X * A ^ (k + 1 - 1 - j) +
        ((A + X) * matQuadRem A X k +
          X * ∑ j ∈ Finset.range k, A ^ j * X * A ^ (k - 1 - j)) := by
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub, hlin]; abel
    exact hstep

private lemma opNorm_matQuadRem_le (A X : Matrix n n ℂ) : ∀ k : ℕ,
    opNorm (matQuadRem A X k) ≤
      (opNorm A + opNorm X) ^ k - (opNorm A) ^ k -
        (k : ℝ) * (opNorm A) ^ (k - 1) * opNorm X := by
  intro k
  set a := opNorm A
  set x := opNorm X
  have ha : 0 ≤ a := opNorm_nonneg A
  have hx : 0 ≤ x := opNorm_nonneg X
  have hpow : ∀ (M : Matrix n n ℂ) (m : ℕ), opNorm (M ^ m) ≤ (opNorm M) ^ m := by
    intro M m
    induction m with
    | zero =>
      by_cases hn : Nonempty n
      · simp [opNorm_one]
      · have : IsEmpty n := not_nonempty_iff.mp hn
        have h0 : (1 : Matrix n n ℂ) = 0 := by ext i; exact (IsEmpty.false i).elim
        rw [pow_zero, h0, opNorm_zero, pow_zero]; norm_num
    | succ m ih =>
      rw [pow_succ', pow_succ']
      exact le_trans (opNorm_mul_le M (M ^ m)) (mul_le_mul_of_nonneg_left ih (opNorm_nonneg M))
  have hsum_le : ∀ (s : Finset ℕ) (f : ℕ → Matrix n n ℂ),
      opNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, opNorm (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [opNorm_zero]
    | insert i s hi ihs =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact le_trans (opNorm_add_le (f i) (∑ j ∈ s, f j)) (add_le_add_right ihs (opNorm (f i)))
  induction k with
  | zero => simp [matQuadRem, opNorm_zero]
  | succ k ih =>
    rw [matQuadRem]
    have hL : opNorm (∑ j ∈ Finset.range k, A ^ j * X * A ^ (k - 1 - j)) ≤
        (k : ℝ) * a ^ (k - 1) * x := by
      refine le_trans (hsum_le (Finset.range k) _) ?_
      calc ∑ j ∈ Finset.range k, opNorm (A ^ j * X * A ^ (k - 1 - j))
          ≤ ∑ j ∈ Finset.range k, (a ^ (k - 1) * x) := by
            apply Finset.sum_le_sum; intro j hj
            have hjk : j < k := Finset.mem_range.mp hj
            calc opNorm (A ^ j * X * A ^ (k - 1 - j))
                ≤ opNorm (A ^ j * X) * opNorm (A ^ (k - 1 - j)) := opNorm_mul_le _ _
              _ ≤ (opNorm (A ^ j) * x) * a ^ (k - 1 - j) :=
                  mul_le_mul (opNorm_mul_le _ _) (hpow A _) (opNorm_nonneg _)
                    (mul_nonneg (opNorm_nonneg _) hx)
              _ ≤ (a ^ j * x) * a ^ (k - 1 - j) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hpow A j) hx) (pow_nonneg ha _)
              _ = (a ^ j * a ^ (k - 1 - j)) * x := by ring
              _ = a ^ (j + (k - 1 - j)) * x := by rw [← pow_add]
              _ = a ^ (k - 1) * x := by rw [Nat.add_sub_of_le (by omega : j ≤ k - 1)]
        _ = (k : ℝ) * a ^ (k - 1) * x := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have h1 : opNorm ((A + X) * matQuadRem A X k) ≤
        (a + x) * ((a + x) ^ k - a ^ k - (k : ℝ) * a ^ (k - 1) * x) := by
      calc opNorm ((A + X) * matQuadRem A X k)
          ≤ opNorm (A + X) * opNorm (matQuadRem A X k) := opNorm_mul_le _ _
        _ ≤ (a + x) * ((a + x) ^ k - a ^ k - (k : ℝ) * a ^ (k - 1) * x) :=
            mul_le_mul (opNorm_add_le A X) ih (opNorm_nonneg _) (add_nonneg ha hx)
    have h2 : opNorm (X * ∑ j ∈ Finset.range k, A ^ j * X * A ^ (k - 1 - j)) ≤
        x * ((k : ℝ) * a ^ (k - 1) * x) :=
      le_trans (opNorm_mul_le X _) (mul_le_mul_of_nonneg_left hL hx)
    have htot := le_trans (opNorm_add_le _ _) (add_le_add h1 h2)
    cases k with
    | zero =>
      simp only [Nat.zero_add, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
        sub_self, mul_zero, add_zero, Nat.sub_self] at htot ⊢
      linarith
    | succ k' =>
      have hk : k' + 1 - 1 = k' := Nat.add_sub_cancel k' 1
      have hkk : k' + 1 + 1 - 1 = k' + 1 := Nat.add_sub_cancel (k' + 1) 1
      rw [hk] at htot ⊢
      rw [hkk]
      have halg : (a + x) * ((a + x) ^ (k' + 1) - a ^ (k' + 1) - ↑(k' + 1) * a ^ k' * x) +
          x * (↑(k' + 1) * a ^ k' * x) =
          (a + x) ^ (k' + 1 + 1) - a ^ (k' + 1 + 1) - ↑(k' + 1 + 1) * a ^ (k' + 1) * x := by
        push_cast; ring
      linarith

private lemma trace_hermFn_exp_tendsto {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    Filter.Tendsto (fun N : ℕ =>
        (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) • M ^ k).trace)
      Filter.atTop (nhds (hermFn hM Real.exp).trace) := by
  have hpow : ∀ k : ℕ, M ^ k = hermFn hM (fun x => x ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      have h1 : (fun _ : ℝ => (1 : ℝ)) = (fun x : ℝ => x ^ 0) := by funext x; simp
      rw [← h1, hermFn_const, Complex.ofReal_one, one_smul]
    | succ k ih =>
      rw [pow_succ', ih]
      conv_lhs => arg 1; rw [← hermFn_eq_spectral hM]
      rw [hermFn_mul]
      congr 1; funext x; simp [pow_succ']
  have hsum_eq : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) • M ^ k).trace =
      ∑ i : n, ((∑ k ∈ Finset.range N, (hM.eigenvalues i) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
    intro N
    rw [Matrix.trace_sum]
    have hterm : ∀ k : ℕ, (((k.factorial : ℝ)⁻¹ : ℂ) • M ^ k).trace =
        ∑ i : n, (((hM.eigenvalues i) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
      intro k
      rw [Matrix.trace_smul, smul_eq_mul, hpow k, hermFn_trace, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Complex.ofReal_div, div_eq_inv_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Complex.ofReal_sum]
  simp_rw [hsum_eq]
  rw [hermFn_trace]
  have htend_fin : ∀ (s : Finset n) (f : n → ℕ → ℂ) (L : n → ℂ),
      (∀ i, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) →
      Filter.Tendsto (fun N => ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
    intro s f L hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  apply htend_fin Finset.univ
  intro i
  have hR := tendsto_sum_range_div_factorial (hM.eigenvalues i)
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp hR

private lemma trace_hermFn_exp_mul_tendsto {M X : Matrix n n ℂ} (hM : M.IsHermitian) :
    Filter.Tendsto (fun N : ℕ =>
        ((∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) • M ^ k) * X).trace)
      Filter.atTop (nhds ((hermFn hM Real.exp * X).trace)) := by
  have hpow : ∀ k : ℕ, M ^ k = hermFn hM (fun x => x ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      have h1 : (fun _ : ℝ => (1 : ℝ)) = (fun x : ℝ => x ^ 0) := by funext x; simp
      rw [← h1, hermFn_const, Complex.ofReal_one, one_smul]
    | succ k ih =>
      rw [pow_succ', ih]
      conv_lhs => arg 1; rw [← hermFn_eq_spectral hM]
      rw [hermFn_mul]
      congr 1; funext x; simp [pow_succ']
  let U : Matrix n n ℂ := hM.eigenvectorUnitary
  let Y : Matrix n n ℂ := Uᴴ * X * U
  have htr_f : ∀ f : ℝ → ℝ, (hermFn hM f * X).trace = ∑ i : n, (f (hM.eigenvalues i) : ℂ) * Y i i := by
    intro f
    have h1 : (hermFn hM f * X).trace = (Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) * Y).trace := by
      unfold hermFn
      calc (U * Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) * Uᴴ * X).trace
          = (U * (Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) * (Uᴴ * X))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) * (Uᴴ * X * U)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace]
    apply Finset.sum_congr rfl; intro i _
    simp [Matrix.diag, Matrix.diagonal_mul]
  have hsum_eq : ∀ N : ℕ,
      ((∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) • M ^ k) * X).trace =
      ∑ i : n, ((∑ k ∈ Finset.range N, (hM.eigenvalues i) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * Y i i := by
    intro N
    rw [Finset.sum_mul, Matrix.trace_sum]
    have hterm : ∀ k : ℕ, (((k.factorial : ℝ)⁻¹ : ℂ) • M ^ k * X).trace =
        ∑ i : n, (((hM.eigenvalues i) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * Y i i := by
      intro k
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hpow k, htr_f, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Complex.ofReal_div, div_eq_inv_mul, mul_assoc]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_mul, Complex.ofReal_sum]
  simp_rw [hsum_eq]
  rw [htr_f Real.exp]
  have htend_fin : ∀ (s : Finset n) (f : n → ℕ → ℂ) (L : n → ℂ),
      (∀ i, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) →
      Filter.Tendsto (fun N => ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
    intro s f L hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  apply htend_fin Finset.univ
  intro i
  have hR := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_sum_range_div_factorial (hM.eigenvalues i))
  exact hR.mul_const (Y i i)

/-- Elementary non-asymptotic remainder bound for `Tr(exp(A + X))`:
`‖Tr(exp(A + X)) - Tr(exp(A)) - Tr(exp(A) * X)‖ ≤ |n| * exp(‖A‖) * (exp(‖X‖) - 1 - ‖X‖)`. -/
theorem trace_exp_taylor_bound {A X : Matrix n n ℂ} (hA : A.IsHermitian) (hX : X.IsHermitian) :
    ‖(hermFn (hA.add hX) Real.exp).trace - (hermFn hA Real.exp).trace -
        (hermFn hA Real.exp * X).trace‖ ≤
      (Fintype.card n : ℝ) * Real.exp (opNorm A) *
        (Real.exp (opNorm X) - 1 - opNorm X) := by
  have htr_le : ∀ M : Matrix n n ℂ, ‖M.trace‖ ≤ (Fintype.card n : ℝ) * opNorm M := fun M => by
    calc ‖M.trace‖ = ‖(M * 1).trace‖ := by rw [Matrix.mul_one]
      _ ≤ opNorm M * trNorm (1 : Matrix n n ℂ) := norm_trace_mul_le_opNorm_mul_trNorm M 1
      _ = opNorm M * (Fintype.card n : ℝ) := by
          congr 1
          have h := congrArg Complex.re (trNorm_eq_trace_matAbs (1 : Matrix n n ℂ))
          rw [matAbs_of_posSemidef Matrix.PosSemidef.one] at h
          simp only [Matrix.trace_one, Complex.natCast_re, Complex.ofReal_re] at h
          exact h
      _ = (Fintype.card n : ℝ) * opNorm M := mul_comm _ _
  let S_AX : ℕ → ℂ := fun N => (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) • (A + X) ^ k).trace
  let S_A : ℕ → ℂ := fun N => (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) • A ^ k).trace
  let S_L : ℕ → ℂ := fun N => ((∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) • A ^ k) * X).trace
  have hN : ∀ N : ℕ,
      ‖S_AX (N + 1) - S_A (N + 1) - S_L N‖ ≤
        (Fintype.card n : ℝ) * Real.exp (opNorm A) * (Real.exp (opNorm X) - 1 - opNorm X) := by
    intro N
    have hdiff : S_AX (N + 1) - S_A (N + 1) - S_L N =
        (∑ k ∈ Finset.range (N + 1), ((k.factorial : ℝ)⁻¹ : ℂ) • matQuadRem A X k).trace := by
      simp only [S_AX, S_A, S_L]
      have hL : ((∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) • A ^ k) * X).trace =
          ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℝ)⁻¹ : ℂ) *
            (∑ j ∈ Finset.range k, A ^ j * X * A ^ (k - 1 - j)).trace := by
        rw [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, Matrix.trace_zero,
          mul_zero, add_zero, Finset.sum_mul, Matrix.trace_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
        have hcyc : ∀ j ∈ Finset.range (k + 1), (A ^ j * X * A ^ (k - j)).trace = (A ^ k * X).trace := by
          intro j hj
          have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add, Nat.sub_add_cancel hjk]
        have hsum_cyc : ∑ j ∈ Finset.range (k + 1), (A ^ j * X * A ^ (k + 1 - 1 - j)).trace =
            ((k + 1 : ℕ) : ℂ) * (A ^ k * X).trace := by
          have hk1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
          simp_rw [hk1]
          rw [Finset.sum_congr rfl hcyc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hsum_cyc, Nat.factorial_succ]
        push_cast
        have hk_ne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have hfac_ne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        field_simp [hk_ne, hfac_ne]
      rw [hL, Matrix.trace_sum, Matrix.trace_sum, Matrix.trace_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _
      rw [pow_add_decomp A X k, smul_add, smul_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul]
      ring
    rw [hdiff, Matrix.trace_sum]
    set a := opNorm A
    set x := opNorm X
    have ha : 0 ≤ a := opNorm_nonneg A
    have hx : 0 ≤ x := opNorm_nonneg X
    calc ‖∑ k ∈ Finset.range (N + 1), (((k.factorial : ℝ)⁻¹ : ℂ) • matQuadRem A X k).trace‖
        ≤ ∑ k ∈ Finset.range (N + 1), ‖(((k.factorial : ℝ)⁻¹ : ℂ) • matQuadRem A X k).trace‖ :=
            norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            (Fintype.card n : ℝ) * (((a + x) ^ k - a ^ k - (k : ℝ) * a ^ (k - 1) * x) / (k.factorial : ℝ)) := by
          apply Finset.sum_le_sum; intro k _
          rw [Matrix.trace_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          have h1 := htr_le (matQuadRem A X k)
          have h2 := opNorm_matQuadRem_le A X k
          have hfac : (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
          have h3 : (k.factorial : ℝ)⁻¹ * ‖(matQuadRem A X k).trace‖ ≤
              (k.factorial : ℝ)⁻¹ * ((Fintype.card n : ℝ) *
                ((a + x) ^ k - a ^ k - (k : ℝ) * a ^ (k - 1) * x)) :=
            mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))) hfac
          linarith [show (k.factorial : ℝ)⁻¹ * ((Fintype.card n : ℝ) *
              ((a + x) ^ k - a ^ k - (k : ℝ) * a ^ (k - 1) * x)) =
              (Fintype.card n : ℝ) * (((a + x) ^ k - a ^ k - (k : ℝ) * a ^ (k - 1) * x) / (k.factorial : ℝ)) by ring]
      _ = (Fintype.card n : ℝ) *
            (∑ k ∈ Finset.range (N + 1), ((a + x) ^ k - a ^ k - (k : ℝ) * a ^ (k - 1) * x) / (k.factorial : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (Fintype.card n : ℝ) * (Real.exp a * (Real.exp x - 1 - x)) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          -- Bound by the full convergent Taylor series `exp(a + x) - exp(a) - x * exp(a)`!
          have hnonneg : ∀ k : ℕ, 0 ≤ ((a + x) ^ k - a ^ k - (k : ℝ) * a ^ (k - 1) * x) / (k.factorial : ℝ) := by
            intro k
            apply div_nonneg _ (Nat.cast_nonneg _)
            exact le_trans (opNorm_nonneg (matQuadRem A X k)) (opNorm_matQuadRem_le A X k)
          have hsum_tend : Filter.Tendsto
              (fun M : ℕ => ∑ k ∈ Finset.range (M + 1),
                ((a + x) ^ k - a ^ k - (k : ℝ) * a ^ (k - 1) * x) / (k.factorial : ℝ))
              Filter.atTop (nhds (Real.exp a * (Real.exp x - 1 - x))) := by
            have hrew : ∀ M : ℕ,
                ∑ k ∈ Finset.range (M + 1),
                  ((a + x) ^ k - a ^ k - (k : ℝ) * a ^ (k - 1) * x) / (k.factorial : ℝ) =
                (∑ k ∈ Finset.range (M + 1), (a + x) ^ k / (k.factorial : ℝ)) -
                (∑ k ∈ Finset.range (M + 1), a ^ k / (k.factorial : ℝ)) -
                x * (∑ k ∈ Finset.range M, a ^ k / (k.factorial : ℝ)) := by
              intro M
              simp_rw [sub_div, Finset.sum_sub_distrib]
              congr 1
              rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, zero_div, add_zero,
                Finset.mul_sum]
              apply Finset.sum_congr rfl; intro k _
              rw [Nat.add_sub_cancel, Nat.factorial_succ]
              push_cast
              have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
              have hfac_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
              field_simp [hk_ne, hfac_ne]
            simp_rw [hrew]
            have h1 := (tendsto_sum_range_div_factorial (a + x)).comp (Filter.tendsto_add_atTop_nat 1)
            have h2 := (tendsto_sum_range_div_factorial a).comp (Filter.tendsto_add_atTop_nat 1)
            have h3 := (tendsto_sum_range_div_factorial a).const_mul x
            have hlim : Real.exp (a + x) - Real.exp a - x * Real.exp a =
                Real.exp a * (Real.exp x - 1 - x) := by rw [Real.exp_add]; ring
            rw [← hlim]
            exact (h1.sub h2).sub h3
          have hmono : Monotone (fun M : ℕ => ∑ k ∈ Finset.range (M + 1),
              ((a + x) ^ k - a ^ k - (k : ℝ) * a ^ (k - 1) * x) / (k.factorial : ℝ)) := by
            intro m₁ m₂ hm
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hm 1))
              (fun k _ _ => hnonneg k)
          exact ge_of_tendsto hsum_tend (Filter.eventually_atTop.mpr ⟨N, fun M hM => hmono hM⟩)
      _ = (Fintype.card n : ℝ) * Real.exp a * (Real.exp x - 1 - x) := by ring
  have ht1 : Filter.Tendsto (fun N : ℕ => S_AX (N + 1)) Filter.atTop (nhds (hermFn (hA.add hX) Real.exp).trace) :=
    (trace_hermFn_exp_tendsto (hA.add hX)).comp (Filter.tendsto_add_atTop_nat 1)
  have ht2 : Filter.Tendsto (fun N : ℕ => S_A (N + 1)) Filter.atTop (nhds (hermFn hA Real.exp).trace) :=
    (trace_hermFn_exp_tendsto hA).comp (Filter.tendsto_add_atTop_nat 1)
  have ht3 : Filter.Tendsto S_L Filter.atTop (nhds (hermFn hA Real.exp * X).trace) :=
    trace_hermFn_exp_mul_tendsto hA
  have htend : Filter.Tendsto (fun N : ℕ => ‖S_AX (N + 1) - S_A (N + 1) - S_L N‖) Filter.atTop
      (nhds ‖(hermFn (hA.add hX) Real.exp).trace - (hermFn hA Real.exp).trace -
        (hermFn hA Real.exp * X).trace‖) :=
    ((ht1.sub ht2).sub ht3).norm
  exact le_of_tendsto htend (Filter.Eventually.of_forall hN)

/-- **Golden–Thompson Inequality**: for all Hermitian matrices `A, B : Matrix n n ℂ`,
`Re Tr(exp(A + B)) ≤ Re Tr(exp(A) * exp(B))`. -/
theorem golden_thompson {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hermFn (hA.add hB) Real.exp).trace.re ≤
      (hermFn hA Real.exp * hermFn hB Real.exp).trace.re := by
  let C : Matrix n n ℂ := hermFn hB Real.exp
  have hC : C.PosDef := hermFn_posDef_exp hB
  let Y : Matrix n n ℂ := C - 1
  have hY_herm : Y.IsHermitian := hC.1.sub Matrix.isHermitian_one
  have h1_pd : (1 : Matrix n n ℂ).PosDef := Matrix.PosDef.one
  have hlog1 : hermFn h1_pd.1 Real.log = 0 := by
    have h := hermFn_log_exp (Matrix.isHermitian_zero (n := n) (α := ℂ))
    have hexp0 : hermFn (Matrix.isHermitian_zero (n := n) (α := ℂ)) Real.exp = 1 := by
      have : hermFn (Matrix.isHermitian_zero (n := n) (α := ℂ)) Real.exp =
          hermFn (Matrix.isHermitian_zero (n := n) (α := ℂ)) (fun _ => 1) := by
        unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
        split_ifs with hij
        · have h0 : (Matrix.isHermitian_zero (n := n) (α := ℂ)).eigenvalues i = 0 := by
            have := (Matrix.isHermitian_zero (n := n) (α := ℂ)).mulVec_eigenvectorBasis i
            simp only [Matrix.zero_mulVec] at this
            have hne := (Matrix.isHermitian_zero (n := n) (α := ℂ)).eigenvectorBasis.orthonormal.ne_zero i
            have hv : ((Matrix.isHermitian_zero (n := n) (α := ℂ)).eigenvalues i : ℂ) •
                (Matrix.isHermitian_zero (n := n) (α := ℂ)).eigenvectorBasis i = 0 := by
              ext k; simpa using (congrFun this k).symm
            exact Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp hv).resolve_right hne)
          rw [h0, Real.exp_zero]
        · rfl
      rw [this, hermFn_const, Complex.ofReal_one, one_smul]
    exact (hermFn_congr _ _ hexp0.symm Real.log).trans h
  -- For `s ∈ (0, 1]`, Lieb's concavity at `C₁ = 1, C₂ = exp B, t = s` gives:
  -- `Tr(exp(A + B)) - Tr(exp A) ≤ (Tr(exp(A + log((1-s) 1 + s exp B))) - Tr(exp A)) / s`.
  have hconc : ∀ (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1),
      (hermFn (hA.add hB) Real.exp).trace.re - (hermFn hA Real.exp).trace.re ≤
        ((hermFn (hA.add (hermFn_isHermitian (posDef_convex_comb h1_pd hC (le_of_lt hs0) hs1).1 Real.log))
          Real.exp).trace.re - (hermFn hA Real.exp).trace.re) / s := by
    intro s hs0 hs1
    have hL := lieb_concavity hA h1_pd hC (le_of_lt hs0) hs1
    have hLHS1 : (hermFn (hA.add (hermFn_isHermitian h1_pd.1 Real.log)) Real.exp).trace.re =
        (hermFn hA Real.exp).trace.re := by
      rw [hermFn_congr _ hA (by simp [hlog1]) Real.exp]
    have hLHS2 : (hermFn (hA.add (hermFn_isHermitian hC.1 Real.log)) Real.exp).trace.re =
        (hermFn (hA.add hB) Real.exp).trace.re := by
      rw [hermFn_congr _ (hA.add hB) (by simp [C, hermFn_log_exp hB]) Real.exp]
    rw [hLHS1, hLHS2] at hL
    rw [le_div_iff₀ hs0]
    linarith
  -- Now bound the RHS as `s → 0⁺` via `trace_exp_taylor_bound`!
  let M_Y : ℝ := max (opNorm Y) 1
  have hMY_pos : 0 < M_Y := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hY_le : opNorm Y ≤ M_Y := le_max_left _ _
  have hbound_s : ∀ (s : ℝ) (hs0 : 0 < s) (hs_le : s ≤ min (1 / (2 * M_Y)) 1),
      ((hermFn (hA.add (hermFn_isHermitian (posDef_convex_comb h1_pd hC (le_of_lt hs0) (le_trans hs_le (min_le_right _ _))).1 Real.log))
        Real.exp).trace.re - (hermFn hA Real.exp).trace.re) / s ≤
        (hermFn hA Real.exp * Y).trace.re +
        (2 * (Fintype.card n : ℝ) * opNorm (hermFn hA Real.exp) * M_Y ^ 2 +
          (Fintype.card n : ℝ) * Real.exp (opNorm A) * (Real.exp (2 * M_Y) * (4 * M_Y ^ 2))) * s := by
    intro s hs0 hs_le
    have hs1 : s ≤ 1 := le_trans hs_le (min_le_right _ _)
    have hs_half : s * M_Y ≤ 1 / 2 := by
      have := le_trans hs_le (min_le_left _ _)
      have h1 := mul_le_mul_of_nonneg_right this (le_of_lt hMY_pos)
      have h2 : 1 / (2 * M_Y) * M_Y = 1 / 2 := by field_simp [ne_of_gt hMY_pos]
      linarith
    let Cs := ((1 - s : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (s : ℂ) • C
    have hCs_pd : Cs.PosDef := posDef_convex_comb h1_pd hC (le_of_lt hs0) hs1
    let X : Matrix n n ℂ := hermFn hCs_pd.1 Real.log
    have hX_herm : X.IsHermitian := hermFn_isHermitian hCs_pd.1 Real.log
    -- Since `Cs = 1 + s • Y`, `X = hermFn hY_herm (fun y => Real.log (1 + s * y))`!
    have hCs_eq : Cs = 1 + (s : ℂ) • Y := by
      ext i j
      simp only [Cs, Y, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    have hX_eq : X = hermFn hY_herm (fun y => Real.log (1 + s * y)) := by
      let U : Matrix n n ℂ := hY_herm.eigenvectorUnitary
      have hY_sp : Y = U * Matrix.diagonal (fun j => (hY_herm.eigenvalues j : ℂ)) * Uᴴ := by
        simpa only [hermFn, id_eq, Matrix.star_eq_conjTranspose] using (hermFn_eq_spectral hY_herm).symm
      have hCs_diag : Cs = U * Matrix.diagonal (fun j => ((1 + s * hY_herm.eigenvalues j : ℝ) : ℂ)) * Uᴴ := by
        rw [hCs_eq]
        conv_lhs => rw [hY_sp]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        have h1_diag : (1 : Matrix n n ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_one, Matrix.mul_one, unitaryGroup_mul_conjTranspose hY_herm.eigenvectorUnitary.2]
        conv_lhs => arg 1; rw [h1_diag]
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        split_ifs <;> simp [Complex.ofReal_add, Complex.ofReal_mul]
      exact hermFn_eq_of_unitary_diag hCs_pd.1 hY_herm.eigenvectorUnitary.2
        (fun j => 1 + s * hY_herm.eigenvalues j) hCs_diag Real.log
    -- Eigenvalues of `Y` satisfy `|y_j| ≤ opNorm Y ≤ M_Y`, so `|s * y_j| ≤ 1/2`!
    have hy_le : ∀ j : n, |hY_herm.eigenvalues j| ≤ M_Y := fun j => by
      have h1 : |hY_herm.eigenvalues j| ≤ opNorm Y := by
        have hsp : opNorm Y = opNorm (hermFn hY_herm id) :=
          congrArg opNorm (hermFn_eq_spectral hY_herm).symm
        rw [hsp]
        unfold hermFn
        rw [Matrix.star_eq_conjTranspose,
          opNorm_mul_unitary_right (unitaryGroup_conjTranspose hY_herm.eigenvectorUnitary.2),
          opNorm_mul_unitary_left hY_herm.eigenvectorUnitary.2, opNorm_diagonal]
        have hle := norm_le_pi_norm (fun i => ((id (hY_herm.eigenvalues i) : ℝ) : ℂ)) j
        simpa [Complex.norm_real] using hle
      exact le_trans h1 hY_le
    -- Scalar log Taylor bound: for `|u| ≤ 1/2`, `|log(1 + u) - u| ≤ 2 * u^2` and `|log(1 + u)| ≤ 2 * |u|`!
    have hlog_err : ∀ u : ℝ, |u| ≤ 1 / 2 → |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
      intro u hu
      have h1u : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
      have hupos : 0 < 1 + u := by linarith
      have hupper : Real.log (1 + u) - u ≤ 0 := by linarith [Real.log_le_sub_one_of_pos hupos]
      have hlower : -(2 * u ^ 2) ≤ Real.log (1 + u) - u := by
        have hinv : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr hupos)
        rw [Real.log_inv] at hinv
        have halg : (1 + u)⁻¹ - 1 + u = u ^ 2 / (1 + u) := by field_simp [ne_of_gt hupos]; ring
        have hdiv : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
          rw [div_le_iff₀ hupos]; nlinarith [sq_nonneg u]
        linarith
      exact abs_le.mpr ⟨hlower, by linarith [sq_nonneg u]⟩
    have hE_norm : opNorm (X - (s : ℂ) • Y) ≤ 2 * s ^ 2 * M_Y ^ 2 := by
      have hsub : X - (s : ℂ) • Y = hermFn hY_herm (fun y => Real.log (1 + s * y) - s * y) := by
        rw [hX_eq]
        conv_lhs => arg 2; arg 2; rw [← hermFn_eq_spectral hY_herm]
        unfold hermFn
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, id_eq]
        split_ifs <;> simp [Complex.ofReal_sub, Complex.ofReal_mul]
      rw [hsub]
      unfold hermFn
      rw [Matrix.star_eq_conjTranspose,
        opNorm_mul_unitary_right (unitaryGroup_conjTranspose hY_herm.eigenvectorUnitary.2),
        opNorm_mul_unitary_left hY_herm.eigenvectorUnitary.2, opNorm_diagonal, Pi.norm_def]
      have hpt : ∀ j : n, ‖((Real.log (1 + s * hY_herm.eigenvalues j) - s * hY_herm.eigenvalues j : ℝ) : ℂ)‖ ≤
          2 * s ^ 2 * M_Y ^ 2 := fun j => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hsu : |s * hY_herm.eigenvalues j| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos hs0]
          exact le_trans (mul_le_mul_of_nonneg_left (hy_le j) (le_of_lt hs0)) hs_half
        calc |Real.log (1 + s * hY_herm.eigenvalues j) - s * hY_herm.eigenvalues j|
            ≤ 2 * (s * hY_herm.eigenvalues j) ^ 2 := hlog_err _ hsu
          _ = 2 * s ^ 2 * |hY_herm.eigenvalues j| ^ 2 := by rw [mul_pow, sq_abs]; ring
          _ ≤ 2 * s ^ 2 * M_Y ^ 2 := by
              have hsq : |hY_herm.eigenvalues j| ^ 2 ≤ M_Y ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hy_le j) 2
              have : 0 ≤ 2 * s ^ 2 := by positivity
              nlinarith
      have hnn : 0 ≤ 2 * s ^ 2 * M_Y ^ 2 := by positivity
      rw [← Real.coe_toNNReal _ hnn, NNReal.coe_le_coe]
      refine Finset.sup_le fun j _ => ?_
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hnn]
      exact hpt j
    have hX_norm : opNorm X ≤ 2 * M_Y * s := by
      have htri : opNorm X ≤ opNorm (X - (s : ℂ) • Y) + opNorm ((s : ℂ) • Y) := by
        have := opNorm_add_le (X - (s : ℂ) • Y) ((s : ℂ) • Y)
        rwa [sub_add_cancel] at this
      rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at htri
      have hsm_nn : 0 ≤ s * M_Y := mul_nonneg (le_of_lt hs0) (le_of_lt hMY_pos)
      have h1 : 2 * s ^ 2 * M_Y ^ 2 ≤ M_Y * s := by nlinarith [hs_half, hsm_nn]
      have h2 : s * opNorm Y ≤ M_Y * s := by nlinarith
      linarith
    -- Apply `trace_exp_taylor_bound` to `A` and `X`!
    have htay := trace_exp_taylor_bound hA hX_herm
    have hre_tay : (hermFn (hA.add hX_herm) Real.exp).trace.re - (hermFn hA Real.exp).trace.re -
        (hermFn hA Real.exp * X).trace.re ≤
        (Fintype.card n : ℝ) * Real.exp (opNorm A) * (Real.exp (opNorm X) - 1 - opNorm X) := by
      calc (hermFn (hA.add hX_herm) Real.exp).trace.re - (hermFn hA Real.exp).trace.re -
              (hermFn hA Real.exp * X).trace.re
          = ((hermFn (hA.add hX_herm) Real.exp).trace - (hermFn hA Real.exp).trace -
              (hermFn hA Real.exp * X).trace).re := by simp
        _ ≤ ‖(hermFn (hA.add hX_herm) Real.exp).trace - (hermFn hA Real.exp).trace -
              (hermFn hA Real.exp * X).trace‖ := Complex.re_le_norm _
        _ ≤ _ := htay
    -- Bound `exp(x) - 1 - x ≤ exp(2 M_Y) * x^2` for `0 ≤ x ≤ 2 M_Y`:
    have hexp_quad : Real.exp (opNorm X) - 1 - opNorm X ≤ Real.exp (2 * M_Y) * (4 * M_Y ^ 2) * s ^ 2 := by
      have hx0 : 0 ≤ opNorm X := opNorm_nonneg X
      have hx_le : opNorm X ≤ 2 * M_Y := by nlinarith
      have h1 : Real.exp (opNorm X) - 1 - opNorm X ≤ (opNorm X) ^ 2 * Real.exp (opNorm X) := by
        -- From `e^u - 1 - u ≤ u * (e^u - 1)` and `e^u - 1 ≤ u * e^u` (via `e^{-u} ≥ 1 - u`)!
        have hneg : 1 - opNorm X ≤ Real.exp (-opNorm X) := by
          linarith [Real.add_one_le_exp (-opNorm X)]
        have hmul : (1 - opNorm X) * Real.exp (opNorm X) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hneg (le_of_lt (Real.exp_pos (opNorm X)))
          rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
        have hstep1 : Real.exp (opNorm X) - 1 ≤ opNorm X * Real.exp (opNorm X) := by linarith
        -- Also `e^u - 1 - u ≤ u * (e^u - 1)` since `f(u) = u(e^u - 1) - (e^u - 1 - u)` has `f'(u) = u e^u ≥ 0`!
        have hstep2 : Real.exp (opNorm X) - 1 - opNorm X ≤ opNorm X * (Real.exp (opNorm X) - 1) := by
          let f : ℝ → ℝ := fun u => u * (Real.exp u - 1) - (Real.exp u - 1 - u)
          have hf0 : f 0 = 0 := by simp [f]
          have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) (opNorm X), HasDerivAt f (u * Real.exp u) u := by
            intro u _
            have d1 : HasDerivAt (fun t => t * (Real.exp t - 1)) (1 * (Real.exp u - 1) + u * Real.exp u) u :=
              (hasDerivAt_id u).mul ((Real.hasDerivAt_exp u).sub_const 1)
            have d2 : HasDerivAt (fun t => Real.exp t - 1 - t) (Real.exp u - 1) u :=
              ((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id u)
            convert d1.sub d2 using 1; ring
          have hmono : f 0 ≤ f (opNorm X) :=
            monotoneOn_of_deriv_nonneg (convex_Icc 0 (opNorm X))
              (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
              (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
              (fun u hu => by
                rw [(hderiv u (interior_subset hu)).deriv]
                exact mul_nonneg (interior_subset hu).1 (le_of_lt (Real.exp_pos u)))
              (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
          simp only [f, hf0] at hmono; linarith
        have hstep3 : opNorm X * (Real.exp (opNorm X) - 1) ≤ (opNorm X) ^ 2 * Real.exp (opNorm X) := by
          calc opNorm X * (Real.exp (opNorm X) - 1)
              ≤ opNorm X * (opNorm X * Real.exp (opNorm X)) := mul_le_mul_of_nonneg_left hstep1 hx0
            _ = (opNorm X) ^ 2 * Real.exp (opNorm X) := by ring
        linarith
      calc Real.exp (opNorm X) - 1 - opNorm X
          ≤ (opNorm X) ^ 2 * Real.exp (opNorm X) := h1
        _ ≤ (2 * M_Y * s) ^ 2 * Real.exp (2 * M_Y) :=
            mul_le_mul (pow_le_pow_left₀ hx0 hX_norm 2) (Real.exp_le_exp.mpr hx_le)
              (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = Real.exp (2 * M_Y) * (4 * M_Y ^ 2) * s ^ 2 := by ring
    -- Bound `|(exp(A) * (X - s Y)).trace.re| ≤ |n| * ‖exp A‖ * 2 s^2 M_Y^2`:
    have hlin_err : (hermFn hA Real.exp * X).trace.re - s * (hermFn hA Real.exp * Y).trace.re ≤
        2 * (Fintype.card n : ℝ) * opNorm (hermFn hA Real.exp) * M_Y ^ 2 * s ^ 2 := by
      have hsub : (hermFn hA Real.exp * X).trace.re - s * (hermFn hA Real.exp * Y).trace.re =
          (hermFn hA Real.exp * (X - (s : ℂ) • Y)).trace.re := by
        conv_rhs =>
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
            Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hsub]
      calc (hermFn hA Real.exp * (X - (s : ℂ) • Y)).trace.re
          ≤ ‖(hermFn hA Real.exp * (X - (s : ℂ) • Y)).trace‖ := Complex.re_le_norm _
        _ ≤ opNorm (hermFn hA Real.exp) * trNorm (X - (s : ℂ) • Y) :=
            norm_trace_mul_le_opNorm_mul_trNorm _ _
        _ ≤ opNorm (hermFn hA Real.exp) * ((Fintype.card n : ℝ) * opNorm (X - (s : ℂ) • Y)) := by
            apply mul_le_mul_of_nonneg_left _ (opNorm_nonneg _)
            have htr1 : trNorm (X - (s : ℂ) • Y) ≤ (Fintype.card n : ℝ) * opNorm (X - (s : ℂ) • Y) := by
              have h1 := trNorm_mul_le_opNorm_mul_trNorm (X - (s : ℂ) • Y) (1 : Matrix n n ℂ)
              rw [Matrix.mul_one] at h1
              have htr_id : trNorm (1 : Matrix n n ℂ) = (Fintype.card n : ℝ) := by
                have h := congrArg Complex.re (trNorm_eq_trace_matAbs (1 : Matrix n n ℂ))
                rw [matAbs_of_posSemidef Matrix.PosSemidef.one] at h
                simpa using h
              rw [htr_id] at h1; linarith
            exact htr1
        _ ≤ opNorm (hermFn hA Real.exp) * ((Fintype.card n : ℝ) * (2 * s ^ 2 * M_Y ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (opNorm_nonneg _)
            exact mul_le_mul_of_nonneg_left hE_norm (Nat.cast_nonneg _)
        _ = 2 * (Fintype.card n : ℝ) * opNorm (hermFn hA Real.exp) * M_Y ^ 2 * s ^ 2 := by ring
    -- Combine and divide by `s > 0`!
    rw [div_le_iff₀ hs0]
    have hfac_nn : 0 ≤ (Fintype.card n : ℝ) * Real.exp (opNorm A) := by positivity
    have hstep := mul_le_mul_of_nonneg_left hexp_quad hfac_nn
    nlinarith
  -- Send `s → 0⁺` to conclude `Tr(exp(A + B)) - Tr(exp A) ≤ Tr(exp(A) * Y)`!
  set K : ℝ := 2 * (Fintype.card n : ℝ) * opNorm (hermFn hA Real.exp) * M_Y ^ 2 +
      (Fintype.card n : ℝ) * Real.exp (opNorm A) * (Real.exp (2 * M_Y) * (4 * M_Y ^ 2))
  have hfinal : (hermFn (hA.add hB) Real.exp).trace.re - (hermFn hA Real.exp).trace.re ≤
      (hermFn hA Real.exp * Y).trace.re := by
    by_contra hlt
    push Not at hlt
    set δ := (hermFn (hA.add hB) Real.exp).trace.re - (hermFn hA Real.exp).trace.re -
      (hermFn hA Real.exp * Y).trace.re
    have hδ : 0 < δ := by linarith
    let s : ℝ := min (min (1 / (2 * M_Y)) 1) (δ / (2 * (|K| + 1)))
    have hs0 : 0 < s := by
      apply lt_min
      · apply lt_min (by positivity) one_pos
      · positivity
    have hs_le : s ≤ min (1 / (2 * M_Y)) 1 := min_le_left _ _
    have hs1 : s ≤ 1 := le_trans hs_le (min_le_right _ _)
    have h1 := le_trans (hconc s hs0 hs1) (hbound_s s hs0 hs_le)
    have hKs : K * s ≤ δ / 2 := by
      have hs_d : s ≤ δ / (2 * (|K| + 1)) := min_le_right _ _
      have hK_le : K ≤ |K| + 1 := by linarith [le_abs_self K]
      calc K * s ≤ (|K| + 1) * s := mul_le_mul_of_nonneg_right hK_le (le_of_lt hs0)
        _ ≤ (|K| + 1) * (δ / (2 * (|K| + 1))) := mul_le_mul_of_nonneg_left hs_d (by positivity)
        _ = δ / 2 := by field_simp [show |K| + 1 ≠ 0 by positivity]
    linarith
  have hY_tr : (hermFn hA Real.exp * Y).trace.re =
      (hermFn hA Real.exp * hermFn hB Real.exp).trace.re - (hermFn hA Real.exp).trace.re := by
    simp only [Y, C, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re]
  linarith

/-! ### Kronecker Product, Partial Trace, and Weyl–Heisenberg Data Processing Inequality -/

/-- Kronecker tensor product `A ⊗ B` on `Matrix (n × m) (n × m) ℂ`. -/
def matKron {n m : Type*} (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    Matrix (n × m) (n × m) ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- Partial trace over the second factor `m`: `Tr_2(ρ) : Matrix n n ℂ`. -/
def matPtrace2 {n m : Type*} [Fintype m] (ρ : Matrix (n × m) (n × m) ℂ) : Matrix n n ℂ :=
  fun i j => ∑ k : m, ρ (i, k) (j, k)

/-- Partial trace over the first factor `n`: `Tr_1(ρ) : Matrix m m ℂ`. -/
def matPtrace1 {n m : Type*} [Fintype n] (ρ : Matrix (n × m) (n × m) ℂ) : Matrix m m ℂ :=
  fun k l => ∑ i : n, ρ (i, k) (i, l)

lemma matKron_mul {n m : Type*} [Fintype n] [Fintype m]
    (A₁ A₂ : Matrix n n ℂ) (B₁ B₂ : Matrix m m ℂ) :
    matKron A₁ B₁ * matKron A₂ B₂ = matKron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [matKron, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma matKron_conjTranspose {n m : Type*} (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    (matKron A B)ᴴ = matKron Aᴴ Bᴴ := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [matKron, Matrix.conjTranspose_apply]

lemma matKron_one {n m : Type*} [DecidableEq n] [DecidableEq m] :
    matKron (1 : Matrix n n ℂ) (1 : Matrix m m ℂ) = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [matKron, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]

lemma matKron_smul_left {n m : Type*} (c : ℂ) (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    matKron (c • A) B = c • matKron A B := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [matKron, mul_assoc]

lemma matKron_smul_right {n m : Type*} (c : ℂ) (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    matKron A (c • B) = c • matKron A B := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [matKron]; ring

lemma matKron_add_left {n m : Type*} (A₁ A₂ : Matrix n n ℂ) (B : Matrix m m ℂ) :
    matKron (A₁ + A₂) B = matKron A₁ B + matKron A₂ B := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [matKron, add_mul]

lemma matKron_add_right {n m : Type*} (A : Matrix n n ℂ) (B₁ B₂ : Matrix m m ℂ) :
    matKron A (B₁ + B₂) = matKron A B₁ + matKron A B₂ := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [matKron, mul_add]

lemma matKron_diagonal {n m : Type*} [DecidableEq n] [DecidableEq m] (d₁ : n → ℂ) (d₂ : m → ℂ) :
    matKron (Matrix.diagonal d₁) (Matrix.diagonal d₂) = Matrix.diagonal (fun p : n × m => d₁ p.1 * d₂ p.2) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [matKron, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]

lemma matKron_unitary {U : Matrix n n ℂ} {V : Matrix m m ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hV : V ∈ Matrix.unitaryGroup m ℂ) :
    matKron U V ∈ Matrix.unitaryGroup (n × m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, matKron_conjTranspose, matKron_mul,
    unitaryGroup_mul_conjTranspose hU, unitaryGroup_mul_conjTranspose hV, matKron_one]

lemma matKron_trace {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    (matKron A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, matKron, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma matKron_posDef {A : Matrix n n ℂ} {B : Matrix m m ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (matKron A B).PosDef := by
  let U : Matrix n n ℂ := hA.1.eigenvectorUnitary
  let V : Matrix m m ℂ := hB.1.eigenvectorUnitary
  have hUV : matKron U V ∈ Matrix.unitaryGroup (n × m) ℂ :=
    matKron_unitary hA.1.eigenvectorUnitary.2 hB.1.eigenvectorUnitary.2
  have hA_sp : A = U * Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ)) * Uᴴ :=
    herm_eq_spectral_conj hA.1
  have hB_sp : B = V * Matrix.diagonal (fun j => (hB.1.eigenvalues j : ℂ)) * Vᴴ :=
    herm_eq_spectral_conj hB.1
  have hdiag : matKron A B =
      matKron U V * Matrix.diagonal (fun p : n × m => ((hA.1.eigenvalues p.1 * hB.1.eigenvalues p.2 : ℝ) : ℂ)) *
        (matKron U V)ᴴ := by
    conv_lhs => rw [hA_sp, hB_sp]
    rw [matKron_conjTranspose, ← matKron_mul, ← matKron_mul, matKron_diagonal]
    congr 2; ext p q; simp [Matrix.diagonal_apply]
  rw [hdiag]
  have hD : (Matrix.diagonal (fun p : n × m => ((hA.1.eigenvalues p.1 * hB.1.eigenvalues p.2 : ℝ) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro p; exact Complex.zero_lt_real.mpr (mul_pos (hA.eigenvalues_pos p.1) (hB.eigenvalues_pos p.2))
  exact posDef_unitary_conj hD hUV

lemma matKron_hermFn_log {A : Matrix n n ℂ} {B : Matrix m m ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    hermFn (matKron_posDef hA hB).1 Real.log =
      matKron (hermFn hA.1 Real.log) (1 : Matrix m m ℂ) +
      matKron (1 : Matrix n n ℂ) (hermFn hB.1 Real.log) := by
  let U : Matrix n n ℂ := hA.1.eigenvectorUnitary
  let V : Matrix m m ℂ := hB.1.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup n ℂ := hA.1.eigenvectorUnitary.2
  have hV : V ∈ Matrix.unitaryGroup m ℂ := hB.1.eigenvectorUnitary.2
  have hUV : matKron U V ∈ Matrix.unitaryGroup (n × m) ℂ := matKron_unitary hU hV
  have hA_sp : A = U * Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ)) * Uᴴ :=
    herm_eq_spectral_conj hA.1
  have hB_sp : B = V * Matrix.diagonal (fun j => (hB.1.eigenvalues j : ℂ)) * Vᴴ :=
    herm_eq_spectral_conj hB.1
  have hdiag : matKron A B =
      matKron U V * Matrix.diagonal (fun p : n × m => ((hA.1.eigenvalues p.1 * hB.1.eigenvalues p.2 : ℝ) : ℂ)) *
        (matKron U V)ᴴ := by
    conv_lhs => rw [hA_sp, hB_sp]
    rw [matKron_conjTranspose, ← matKron_mul, ← matKron_mul, matKron_diagonal]
    congr 2; ext p q; simp [Matrix.diagonal_apply]
  rw [hermFn_eq_of_unitary_diag (matKron_posDef hA hB).1 hUV
    (fun p : n × m => hA.1.eigenvalues p.1 * hB.1.eigenvalues p.2) hdiag Real.log]
  have h1U : (1 : Matrix n n ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, unitaryGroup_mul_conjTranspose hU]
  have h1V : (1 : Matrix m m ℂ) = V * Matrix.diagonal (fun _ => (1 : ℂ)) * Vᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, unitaryGroup_mul_conjTranspose hV]
  unfold hermFn
  simp only [Matrix.star_eq_conjTranspose]
  change matKron U V * Matrix.diagonal (fun p : n × m => (Real.log (hA.1.eigenvalues p.1 * hB.1.eigenvalues p.2) : ℂ)) * (matKron U V)ᴴ =
    matKron (U * Matrix.diagonal (fun i => (Real.log (hA.1.eigenvalues i) : ℂ)) * Uᴴ) 1 +
    matKron 1 (V * Matrix.diagonal (fun j => (Real.log (hB.1.eigenvalues j) : ℂ)) * Vᴴ)
  conv_rhs => rw [h1U, h1V]
  rw [← matKron_mul, ← matKron_mul, ← matKron_mul, ← matKron_mul, ← matKron_conjTranspose,
    ← Matrix.add_mul, ← Matrix.mul_add, matKron_diagonal, matKron_diagonal]
  congr 2; ext p q
  simp only [Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs with hpq
  · rw [Real.log_mul (ne_of_gt (hA.eigenvalues_pos p.1)) (ne_of_gt (hB.eigenvalues_pos p.2)),
      Complex.ofReal_add, mul_one, one_mul]
  · simp

lemma matPtrace2_add {n m : Type*} [Fintype m] (A B : Matrix (n × m) (n × m) ℂ) :
    matPtrace2 (A + B) = matPtrace2 A + matPtrace2 B := by
  ext i j; simp [matPtrace2, Finset.sum_add_distrib]

lemma matPtrace2_smul {n m : Type*} [Fintype m] (c : ℂ) (A : Matrix (n × m) (n × m) ℂ) :
    matPtrace2 (c • A) = c • matPtrace2 A := by
  ext i j; simp [matPtrace2, Finset.mul_sum]

lemma matPtrace1_add {n m : Type*} [Fintype n] (A B : Matrix (n × m) (n × m) ℂ) :
    matPtrace1 (A + B) = matPtrace1 A + matPtrace1 B := by
  ext i j; simp [matPtrace1, Finset.sum_add_distrib]

lemma matPtrace1_smul {n m : Type*} [Fintype n] (c : ℂ) (A : Matrix (n × m) (n × m) ℂ) :
    matPtrace1 (c • A) = c • matPtrace1 A := by
  ext i j; simp [matPtrace1, Finset.mul_sum]

lemma matPtrace2_one {n m : Type*} [Fintype m] [DecidableEq n] [DecidableEq m] :
    matPtrace2 (1 : Matrix (n × m) (n × m) ℂ) = (Fintype.card m : ℂ) • (1 : Matrix n n ℂ) := by
  ext i j
  simp only [matPtrace2, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq, and_true]
  by_cases hij : i = j <;> simp [hij]

lemma matPtrace1_one {n m : Type*} [Fintype n] [DecidableEq n] [DecidableEq m] :
    matPtrace1 (1 : Matrix (n × m) (n × m) ℂ) = (Fintype.card n : ℂ) • (1 : Matrix m m ℂ) := by
  ext i j
  simp only [matPtrace1, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq, true_and]
  by_cases hij : i = j <;> simp [hij]

lemma matPtrace2_matKron {n m : Type*} [Fintype m] (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    matPtrace2 (matKron A B) = B.trace • A := by
  ext i j
  simp only [matPtrace2, matKron, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    ← Finset.mul_sum, mul_comm]

lemma matPtrace1_matKron {n m : Type*} [Fintype n] (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    matPtrace1 (matKron A B) = A.trace • B := by
  ext i j
  simp only [matPtrace1, matKron, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    ← Finset.sum_mul]

lemma trace_matPtrace2 {n m : Type*} [Fintype n] [Fintype m] (ρ : Matrix (n × m) (n × m) ℂ) :
    (matPtrace2 ρ).trace = ρ.trace := by
  simp [Matrix.trace, Matrix.diag, matPtrace2, Fintype.sum_prod_type]

lemma trace_matPtrace1 {n m : Type*} [Fintype n] [Fintype m] (ρ : Matrix (n × m) (n × m) ℂ) :
    (matPtrace1 ρ).trace = ρ.trace := by
  simp [Matrix.trace, Matrix.diag, matPtrace1, Fintype.sum_prod_type_right]

lemma trace_mul_matKron_left {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (ρ : Matrix (n × m) (n × m) ℂ) (A : Matrix n n ℂ) :
    (ρ * matKron A (1 : Matrix m m ℂ)).trace = (matPtrace2 ρ * A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matKron, matPtrace2, Matrix.one_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk; simp [hlk]
  · intro habs; exact absurd (Finset.mem_univ k) habs

lemma trace_mul_matKron_right {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (ρ : Matrix (n × m) (n × m) ℂ) (B : Matrix m m ℂ) :
    (ρ * matKron (1 : Matrix n n ℂ) B).trace = (matPtrace1 ρ * B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matKron, matPtrace1, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinner : ∑ i : n, ∑ j : n, ∑ l : m, ρ (i, k) (j, l) * ((if j = i then 1 else 0) * B l k) =
      ∑ l : m, (∑ i : n, ρ (i, k) (i, l)) * B l k := by
    have h1 : ∀ i : n, ∑ j : n, ∑ l : m, ρ (i, k) (j, l) * ((if j = i then 1 else 0) * B l k) =
        ∑ l : m, ρ (i, k) (i, l) * B l k := fun i => by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; apply Finset.sum_eq_zero; intro l _; simp [hji]
      · intro habs; exact absurd (Finset.mem_univ i) habs
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
  exact hinner

omit [DecidableEq n] in
private lemma quadForm_matPtrace2 (ρ : Matrix (n × m) (n × m) ℂ) (x : n → ℂ) :
    star x ⬝ᵥ matPtrace2 ρ *ᵥ x =
      ∑ k : m, star (fun p : n × m => if p.2 = k then x p.1 else 0) ⬝ᵥ
        ρ *ᵥ (fun p : n × m => if p.2 = k then x p.1 else 0) := by
  symm
  have hterm : ∀ k : m,
      star (fun p : n × m => if p.2 = k then x p.1 else 0) ⬝ᵥ
        ρ *ᵥ (fun p : n × m => if p.2 = k then x p.1 else 0) =
      ∑ i : n, star (x i) * ∑ j : n, ρ (i, k) (j, k) * x j := fun k => by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [ite_true]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [ite_true]
      · intro l _ hlk; simp [hlk]
      · intro habs; exact absurd (Finset.mem_univ k) habs
    · intro l _ hlk; simp [hlk]
    · intro habs; exact absurd (Finset.mem_univ k) habs
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, matPtrace2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm

omit [DecidableEq m] in
private lemma quadForm_matPtrace1 (ρ : Matrix (n × m) (n × m) ℂ) (x : m → ℂ) :
    star x ⬝ᵥ matPtrace1 ρ *ᵥ x =
      ∑ i : n, star (fun p : n × m => if p.1 = i then x p.2 else 0) ⬝ᵥ
        ρ *ᵥ (fun p : n × m => if p.1 = i then x p.2 else 0) := by
  symm
  have hterm : ∀ i : n,
      star (fun p : n × m => if p.1 = i then x p.2 else 0) ⬝ᵥ
        ρ *ᵥ (fun p : n × m => if p.1 = i then x p.2 else 0) =
      ∑ k : m, star (x k) * ∑ l : m, ρ (i, k) (i, l) * x l := fun i => by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ite_true]
      congr 1
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun l _ => by simp
      · intro j _ hji; apply Finset.sum_eq_zero; intro l _; simp [hji]
      · intro habs; exact absurd (Finset.mem_univ i) habs
    · intro j _ hji; apply Finset.sum_eq_zero; intro k _; simp [hji]
    · intro habs; exact absurd (Finset.mem_univ i) habs
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, matPtrace1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm

omit [DecidableEq n] in
lemma posSemidef_matPtrace2 {ρ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosSemidef) :
    (matPtrace2 ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hρ ⊢
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, matPtrace2, star_sum]
    refine Finset.sum_congr rfl fun k _ => by
      have h := congrFun (congrFun hρ.1.eq (i, k)) (j, k)
      simpa [Matrix.conjTranspose_apply] using h
  · intro x
    rw [quadForm_matPtrace2]
    exact Finset.sum_nonneg fun k _ => hρ.2 _

omit [DecidableEq n] in
lemma posDef_matPtrace2 [Nonempty m] {ρ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosDef) :
    (matPtrace2 ρ).PosDef := by
  have hpsd := hρ.posSemidef
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hρ ⊢
  refine ⟨(posSemidef_matPtrace2 hpsd).1, ?_⟩
  intro x hx
  rw [quadForm_matPtrace2]
  obtain ⟨k₀⟩ := ‹Nonempty m›
  have hne : (fun p : n × m => if p.2 = k₀ then x p.1 else 0) ≠ 0 := by
    intro h0; apply hx; funext i
    have := congrFun h0 (i, k₀); simpa using this
  have hpos := hρ.2 hne
  have hnn : ∀ k : m, 0 ≤ star (fun p : n × m => if p.2 = k then x p.1 else 0) ⬝ᵥ
      ρ *ᵥ (fun p : n × m => if p.2 = k then x p.1 else 0) := fun k =>
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 _
  have hle := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ k₀)
  exact lt_of_lt_of_le hpos hle

omit [DecidableEq m] in
lemma posSemidef_matPtrace1 {ρ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosSemidef) :
    (matPtrace1 ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hρ ⊢
  refine ⟨?_, ?_⟩
  · ext k l
    simp only [Matrix.conjTranspose_apply, matPtrace1, star_sum]
    refine Finset.sum_congr rfl fun i _ => by
      have h := congrFun (congrFun hρ.1.eq (i, k)) (i, l)
      simpa [Matrix.conjTranspose_apply] using h
  · intro x
    rw [quadForm_matPtrace1]
    exact Finset.sum_nonneg fun i _ => hρ.2 _

omit [DecidableEq m] in
lemma posDef_matPtrace1 [Nonempty n] {ρ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosDef) :
    (matPtrace1 ρ).PosDef := by
  have hpsd := hρ.posSemidef
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hρ ⊢
  refine ⟨(posSemidef_matPtrace1 hpsd).1, ?_⟩
  intro x hx
  rw [quadForm_matPtrace1]
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hne : (fun p : n × m => if p.1 = i₀ then x p.2 else 0) ≠ 0 := by
    intro h0; apply hx; funext k
    have := congrFun h0 (i₀, k); simpa using this
  have hpos := hρ.2 hne
  have hnn : ∀ i : n, 0 ≤ star (fun p : n × m => if p.1 = i then x p.2 else 0) ⬝ᵥ
      ρ *ᵥ (fun p : n × m => if p.1 = i then x p.2 else 0) := fun i =>
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 _
  have hle := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i₀)
  exact lt_of_lt_of_le hpos hle

lemma relEntropyPD_kron_right_id [Nonempty m] {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    let dm : ℝ := (Fintype.card m : ℝ)
    have hdm : 0 < dm⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    relEntropyPD (matKron_posDef hρ (posDef_smul_real (Matrix.PosDef.one (n := m)) hdm))
      (matKron_posDef hσ (posDef_smul_real (Matrix.PosDef.one (n := m)) hdm)) = relEntropyPD hρ hσ := by
  intro dm hdm
  unfold relEntropyPD
  rw [matKron_hermFn_log hρ (posDef_smul_real (Matrix.PosDef.one (n := m)) hdm),
    matKron_hermFn_log hσ (posDef_smul_real (Matrix.PosDef.one (n := m)) hdm)]
  have hsub : (matKron (hermFn hρ.1 Real.log) (1 : Matrix m m ℂ) +
        matKron 1 (hermFn (posDef_smul_real (Matrix.PosDef.one (n := m)) hdm).1 Real.log)) -
      (matKron (hermFn hσ.1 Real.log) (1 : Matrix m m ℂ) +
        matKron 1 (hermFn (posDef_smul_real (Matrix.PosDef.one (n := m)) hdm).1 Real.log)) =
      matKron (hermFn hρ.1 Real.log - hermFn hσ.1 Real.log) (1 : Matrix m m ℂ) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [matKron]; ring
  rw [hsub, matKron_mul, Matrix.mul_one, matKron_trace]
  have htr : (((dm⁻¹ : ℝ) : ℂ) • (1 : Matrix m m ℂ)).trace = 1 := by
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.ofReal_inv]
    have hne : (dm : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (Nat.cast_pos.mpr (Fintype.card_pos (α := m))))
    exact inv_mul_cancel₀ hne
  rw [htr, mul_one]

/-- **Data Processing Inequality (DPI) under partial trace** over the second factor:
for positive definite `ρ, σ : Matrix (n × m) (n × m) ℂ`,
`D(Tr_2 ρ ‖ Tr_2 σ) ≤ D(ρ ‖ σ)`.
Proved via Weyl–Heisenberg shift-clock unitary twirling and joint convexity (`relEntropyPD_sum_le`). -/
theorem relEntropyPD_ptrace2_le [Nonempty m] {ρ σ : Matrix (n × m) (n × m) ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    relEntropyPD (posDef_matPtrace2 hρ) (posDef_matPtrace2 hσ) ≤ relEntropyPD hρ hσ := by
  let d : ℕ := Fintype.card m
  have hd_pos : 0 < d := Fintype.card_pos
  haveI : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  let e : m ≃ ZMod d := Fintype.equivOfCardEq (by simp [d, ZMod.card])
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    rw [Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I / (d : ℂ)).re = 0 := by
      have : 2 * Real.pi * Complex.I / (d : ℂ) = (((2 * Real.pi / (d : ℝ) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [this]; simp
    rw [hre, Real.exp_zero]
  have hω_pow_d : ω ^ d = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have hne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    have : (d : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hne]
    rw [this, Complex.exp_two_pi_mul_I]
  -- Weyl–Heisenberg shift-clock unitaries `W a b` on `m`:
  let W : ZMod d × ZMod d → Matrix m m ℂ := fun ab =>
    Matrix.of fun j k => if e k = e j + ab.1 then ω ^ (ab.2.val * (e j).val) else 0
  have hW_unitary : ∀ ab : ZMod d × ZMod d, W ab ∈ Matrix.unitaryGroup m ℂ := by
    intro ⟨a, b⟩
    rw [Matrix.mem_unitaryGroup_iff]
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, W, Matrix.of_apply]
    let k₀ : m := e.symm (e j₁ + a)
    rw [Finset.sum_eq_single k₀]
    · have hk₀ : e k₀ = e j₁ + a := e.apply_symm_apply _
      rw [if_pos hk₀]
      by_cases hj : j₁ = j₂
      · subst hj
        rw [if_pos hk₀, if_pos rfl, Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq, norm_pow, hω_norm, one_pow, one_pow, Complex.ofReal_one]
      · have hne : e k₀ ≠ e j₂ + a := by
          intro heq; apply hj; apply e.injective
          have : e j₁ + a = e j₂ + a := hk₀.symm.trans heq
          exact add_right_cancel this
        rw [if_neg hne, if_neg hj, star_zero, mul_zero]
    · intro k _ hkne
      have hne : e k ≠ e j₁ + a := fun heq => hkne (by apply e.injective; rw [heq, e.apply_symm_apply])
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ k₀) habs
  -- Twirling sum identity: `∑ ab, (1 ⊗ W ab) * M * (1 ⊗ W ab)ᴴ = d • (Tr_2 M ⊗ 1)`:
  have htwirl : ∀ M : Matrix (n × m) (n × m) ℂ,
      ∑ ab : ZMod d × ZMod d, matKron (1 : Matrix n n ℂ) (W ab) * M * (matKron (1 : Matrix n n ℂ) (W ab))ᴴ =
        (d : ℂ) • matKron (matPtrace2 M) (1 : Matrix m m ℂ) := by
    intro M
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matKron, matPtrace2, Matrix.one_apply]
    have hterm : ∀ ab : ZMod d × ZMod d,
        (matKron (1 : Matrix n n ℂ) (W ab) * M * (matKron (1 : Matrix n n ℂ) (W ab))ᴴ) (i₁, j₁) (i₂, j₂) =
          ω ^ (ab.2.val * (e j₁).val) * star (ω ^ (ab.2.val * (e j₂).val)) *
            M (i₁, e.symm (e j₁ + ab.1)) (i₂, e.symm (e j₂ + ab.1)) := by
      intro ⟨a, b⟩
      let k₁ : m := e.symm (e j₁ + a)
      let k₂ : m := e.symm (e j₂ + a)
      simp only [Matrix.mul_apply, matKron_conjTranspose, matKron, Matrix.one_apply,
        Matrix.conjTranspose_apply, W, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single k₂]
        · rw [Finset.sum_eq_single i₁]
          · rw [Finset.sum_eq_single k₁]
            · simp only [ite_true, one_mul, star_one, e.apply_symm_apply, k₁, k₂]; ring
            · intro l₁ _ hlne
              have hne : e l₁ ≠ e j₁ + a := fun h => hlne (e.injective (h.trans (e.apply_symm_apply _).symm))
              simp [hne]
            · intro habs; exact absurd (Finset.mem_univ k₁) habs
          · intro r₁ _ hrne; apply Finset.sum_eq_zero; intro l₁ _; simp [hrne.symm]
          · intro habs; exact absurd (Finset.mem_univ i₁) habs
        · intro l₂ _ hlne
          have hne : e l₂ ≠ e j₂ + a := fun h => hlne (e.injective (h.trans (e.apply_symm_apply _).symm))
          simp [hne]
        · intro habs; exact absurd (Finset.mem_univ k₂) habs
      · intro r₂ _ hrne; apply Finset.sum_eq_zero; intro l₂ _; simp [hrne.symm]
      · intro habs; exact absurd (Finset.mem_univ i₂) habs
    simp_rw [hterm, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    -- Evaluate the sum over `b : ZMod d`!
    have hsum_b : ∑ b : ZMod d, ω ^ (b.val * (e j₁).val) * star (ω ^ (b.val * (e j₂).val)) =
        if j₁ = j₂ then (d : ℂ) else 0 := by
      by_cases hj : j₁ = j₂
      · subst hj; rw [if_pos rfl]
        have h1 : ∀ b : ZMod d, ω ^ (b.val * (e j₁).val) * star (ω ^ (b.val * (e j₁).val)) = 1 := fun b => by
          rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self,
            Complex.normSq_eq_norm_sq, norm_pow, hω_norm, one_pow, one_pow, Complex.ofReal_one]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      · rw [if_neg hj]
        -- Let `ζ = ω ^ (e j₁).val * star (ω ^ (e j₂).val)`. Then `ζ ≠ 1` and `ζ ^ d = 1`!
        let ζ : ℂ := ω ^ (e j₁).val * star (ω ^ (e j₂).val)
        have hterm_b : ∀ b : ZMod d, ω ^ (b.val * (e j₁).val) * star (ω ^ (b.val * (e j₂).val)) = ζ ^ b.val := by
          intro b
          dsimp only [ζ]
          rw [mul_pow, ← pow_mul, ← star_pow, ← pow_mul, mul_comm (e j₁).val, mul_comm (e j₂).val]
        simp_rw [hterm_b]
        have hsum_range : ∑ b : ZMod d, ζ ^ b.val = ∑ r ∈ Finset.range d, ζ ^ r := by
          refine Finset.sum_bij (fun b _ => b.val) ?_ ?_ ?_ ?_
          · intro b _; exact Finset.mem_range.mpr b.val_lt
          · intro b₁ _ b₂ _ heq; exact ZMod.val_injective d heq
          · intro r hr
            refine ⟨(r : ZMod d), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩
          · intro _ _; rfl
        rw [hsum_range]
        have hζ_pow : ζ ^ d = 1 := by
          dsimp only [ζ]
          rw [mul_pow, ← pow_mul, mul_comm (e j₁).val, pow_mul, hω_pow_d, one_pow, one_mul,
            ← star_pow, ← pow_mul, mul_comm (e j₂).val, pow_mul, hω_pow_d, one_pow, star_one]
        have hζ_ne : ζ ≠ 1 := by
          -- Express `ζ = exp(2 π I * ((e j₁).val - (e j₂).val) / d)`:
          have hstar_ω : star ω = Complex.exp (-(2 * Real.pi * Complex.I / (d : ℂ))) := by
            dsimp only [ω]; rw [Complex.star_def, ← Complex.exp_conj]
            congr 1
            simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
              map_natCast]
            ring
          have hζ_exp : ζ = Complex.exp (2 * Real.pi * Complex.I * (((e j₁).val - (e j₂).val : ℤ) : ℂ) / (d : ℂ)) := by
            dsimp only [ζ]
            rw [star_pow, hstar_ω, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
            congr 1; push_cast; ring
          intro h1
          rw [hζ_exp, Complex.exp_eq_one_iff] at h1
          rcases h1 with ⟨n, hn⟩
          have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))) Complex.I_ne_zero
          have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
          have hint : (((e j₁).val - (e j₂).val : ℤ) : ℂ) = (n : ℂ) * (d : ℂ) := by
            have h' : 2 * Real.pi * Complex.I * ((((e j₁).val - (e j₂).val : ℤ) : ℂ) / (d : ℂ)) =
                2 * Real.pi * Complex.I * (n : ℂ) := by
              calc _ = 2 * Real.pi * Complex.I * (((e j₁).val - (e j₂).val : ℤ) : ℂ) / (d : ℂ) := by ring
                _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
                _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
            have hdiv := mul_left_cancel₀ h2pi h'
            exact (div_eq_iff hdne).mp hdiv
          have hintZ : ((e j₁).val : ℤ) - ((e j₂).val : ℤ) = n * (d : ℤ) := by
            exact_mod_cast hint
          have hlt1 : ((e j₁).val : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr (e j₁).val_lt
          have hlt2 : ((e j₂).val : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr (e j₂).val_lt
          have hn0 : n = 0 := by
            by_contra hnz
            have habs : 1 ≤ |n| := Int.one_le_abs hnz
            have h1 : (d : ℤ) ≤ |n * (d : ℤ)| := by
              rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
              nlinarith
            rw [← hintZ] at h1
            have h2 : |((e j₁).val : ℤ) - ((e j₂).val : ℤ)| < (d : ℤ) := by
              rw [abs_lt]; constructor <;> omega
            omega
          rw [hn0, zero_mul] at hintZ
          have hval : (e j₁).val = (e j₂).val := by omega
          exact hj (e.injective (ZMod.val_injective d hval))
        have hgeom := geom_sum_mul ζ d
        rw [hζ_pow, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
    have hfactor : ∑ b : ZMod d, ∑ a : ZMod d,
        ω ^ (b.val * (e j₁).val) * star (ω ^ (b.val * (e j₂).val)) *
          M (i₁, e.symm (e j₁ + a)) (i₂, e.symm (e j₂ + a)) =
        (∑ b : ZMod d, ω ^ (b.val * (e j₁).val) * star (ω ^ (b.val * (e j₂).val))) *
        (∑ a : ZMod d, M (i₁, e.symm (e j₁ + a)) (i₂, e.symm (e j₂ + a))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    rw [hfactor, hsum_b]
    by_cases hj : j₁ = j₂
    · subst hj
      rw [if_pos rfl, if_pos rfl, mul_one]
      congr 1
      refine Finset.sum_bij (fun a _ => e.symm (e j₁ + a)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ heq
        have := congrArg e heq
        rw [e.apply_symm_apply, e.apply_symm_apply] at this
        exact add_left_cancel this
      · intro k _
        refine ⟨e k - e j₁, Finset.mem_univ _, ?_⟩
        dsimp only; rw [add_sub_cancel, e.symm_apply_apply]
      · intro _ _; rfl
    · rw [if_neg hj, if_neg hj, zero_mul, mul_zero, mul_zero]
  -- Apply `relEntropyPD_sum_le` to the twirling sum!
  let U : ZMod d × ZMod d → Matrix (n × m) (n × m) ℂ := fun ab => matKron (1 : Matrix n n ℂ) (W ab)
  have hU_u : ∀ ab, U ab ∈ Matrix.unitaryGroup (n × m) ℂ := fun ab =>
    matKron_unitary (Submonoid.one_mem _) (hW_unitary ab)
  let fρ : ZMod d × ZMod d → Matrix (n × m) (n × m) ℂ := fun ab => U ab * ρ * (U ab)ᴴ
  let fσ : ZMod d × ZMod d → Matrix (n × m) (n × m) ℂ := fun ab => U ab * σ * (U ab)ᴴ
  have hfρ : ∀ ab ∈ (Finset.univ : Finset (ZMod d × ZMod d)), (fρ ab).PosDef := fun ab _ =>
    posDef_unitary_conj hρ (hU_u ab)
  have hfσ : ∀ ab ∈ (Finset.univ : Finset (ZMod d × ZMod d)), (fσ ab).PosDef := fun ab _ =>
    posDef_unitary_conj hσ (hU_u ab)
  obtain ⟨hρs, hσs, hsum_le⟩ := relEntropyPD_sum_le (Finset.univ : Finset (ZMod d × ZMod d))
    Finset.univ_nonempty fρ fσ hfρ hfσ
  have hsum_eq_ρ : ∑ ab : ZMod d × ZMod d, fρ ab =
      ((d ^ 2 : ℝ) : ℂ) • matKron (matPtrace2 ρ) ((((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix m m ℂ)) := by
    have h1 := htwirl ρ
    rw [matKron_smul_right, smul_smul]
    have hsc : ((d ^ 2 : ℝ) : ℂ) * (((d : ℝ)⁻¹ : ℝ) : ℂ) = (d : ℂ) := by
      have hne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
      push_cast; field_simp [hne]
    rw [hsc]; exact h1
  have hsum_eq_σ : ∑ ab : ZMod d × ZMod d, fσ ab =
      ((d ^ 2 : ℝ) : ℂ) • matKron (matPtrace2 σ) ((((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix m m ℂ)) := by
    have h1 := htwirl σ
    rw [matKron_smul_right, smul_smul]
    have hsc : ((d ^ 2 : ℝ) : ℂ) * (((d : ℝ)⁻¹ : ℝ) : ℂ) = (d : ℂ) := by
      have hne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
      push_cast; field_simp [hne]
    rw [hsc]; exact h1
  have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have hdm_pos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hd_pos)
  have hlhs_eq :
      relEntropyPD hρs hσs =
      (d : ℝ) ^ 2 * relEntropyPD (posDef_matPtrace2 hρ) (posDef_matPtrace2 hσ) := by
    have h1 := relEntropyPD_congr hρs hσs
      (posDef_smul_real (matKron_posDef (posDef_matPtrace2 hρ)
        (posDef_smul_real Matrix.PosDef.one hdm_pos)) hd2_pos)
      (posDef_smul_real (matKron_posDef (posDef_matPtrace2 hσ)
        (posDef_smul_real Matrix.PosDef.one hdm_pos)) hd2_pos)
      hsum_eq_ρ hsum_eq_σ
    rw [h1, relEntropyPD_smul (matKron_posDef (posDef_matPtrace2 hρ)
        (posDef_smul_real Matrix.PosDef.one hdm_pos))
      (matKron_posDef (posDef_matPtrace2 hσ)
        (posDef_smul_real Matrix.PosDef.one hdm_pos)) hd2_pos,
      relEntropyPD_kron_right_id]
  have hrhs_eq : ∑ ab ∈ (Finset.univ : Finset (ZMod d × ZMod d)).attach,
      relEntropyPD (hfρ ab.1 ab.2) (hfσ ab.1 ab.2) =
      (d : ℝ) ^ 2 * relEntropyPD hρ hσ := by
    have hpt : ∀ ab : {x : ZMod d × ZMod d // x ∈ (Finset.univ : Finset (ZMod d × ZMod d))},
        relEntropyPD (hfρ ab.1 ab.2) (hfσ ab.1 ab.2) = relEntropyPD hρ hσ := fun ab =>
      relEntropyPD_unitary_conj hρ hσ (hU_u ab.1)
    simp_rw [hpt, Finset.sum_const, Finset.card_attach, Finset.card_univ, Fintype.card_prod,
      ZMod.card, nsmul_eq_mul]
    push_cast; ring
  rw [hlhs_eq, hrhs_eq] at hsum_le
  exact le_of_mul_le_mul_left hsum_le hd2_pos

/-- Reindexing a square matrix along an equivalence `e : α ≃ β`:
`(matReindex e M) i j = M (e i) (e j)`. -/
def matReindex {α β : Type*} (e : α ≃ β) (M : Matrix β β ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => M (e i) (e j)

lemma matReindex_posSemidef {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {M : Matrix β β ℂ} (hM : M.PosSemidef) :
    (matReindex e M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, ?_⟩
  · ext i j
    simpa [matReindex, Matrix.conjTranspose_apply] using congrFun (congrFun hM.1.eq (e i)) (e j)
  · intro x
    let y : β → ℂ := fun b => x (e.symm b)
    have heq : star x ⬝ᵥ matReindex e M *ᵥ x = star y ⬝ᵥ M *ᵥ y := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, matReindex, Matrix.of_apply, y]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e.symm_apply_apply]
      congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => by rw [e.symm_apply_apply]
    rw [heq]; exact hM.2 y

lemma matReindex_posDef {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {M : Matrix β β ℂ} (hM : M.PosDef) :
    (matReindex e M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, ?_⟩
  · ext i j
    simpa [matReindex, Matrix.conjTranspose_apply] using congrFun (congrFun hM.1.eq (e i)) (e j)
  · intro x hx
    let y : β → ℂ := fun b => x (e.symm b)
    have hy : y ≠ 0 := fun h0 => hx (funext fun a => by simpa [y] using congrFun h0 (e a))
    have heq : star x ⬝ᵥ matReindex e M *ᵥ x = star y ⬝ᵥ M *ᵥ y := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, matReindex, Matrix.of_apply, y]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e.symm_apply_apply]
      congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => by rw [e.symm_apply_apply]
    rw [heq]; exact hM.2 hy

lemma matReindex_hermFn {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {M : Matrix β β ℂ} (hM : M.IsHermitian) (hMe : (matReindex e M).IsHermitian)
    (f : ℝ → ℝ) :
    hermFn hMe f = matReindex e (hermFn hM f) := by
  let P : Matrix α α ℂ := matReindex e (hM.eigenvectorUnitary : Matrix β β ℂ)
  have hP : P ∈ Matrix.unitaryGroup α ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, P, matReindex, Matrix.of_apply]
    have h1 : ∑ r : α, (hM.eigenvectorUnitary : Matrix β β ℂ) (e i) (e r) *
        star ((hM.eigenvectorUnitary : Matrix β β ℂ) (e j) (e r)) =
        ((hM.eigenvectorUnitary : Matrix β β ℂ) * (hM.eigenvectorUnitary : Matrix β β ℂ)ᴴ)
          (e i) (e j) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Equiv.sum_comp e (fun r : β => (hM.eigenvectorUnitary : Matrix β β ℂ) (e i) r *
        star ((hM.eigenvectorUnitary : Matrix β β ℂ) (e j) r))
    rw [h1, unitaryGroup_mul_conjTranspose hM.eigenvectorUnitary.2, Matrix.one_apply]
    by_cases h : i = j <;> simp [h]
  have hdiag_fn : ∀ g : ℝ → ℝ,
      matReindex e ((hM.eigenvectorUnitary : Matrix β β ℂ) *
        Matrix.diagonal (fun b => (g (hM.eigenvalues b) : ℂ)) *
        (hM.eigenvectorUnitary : Matrix β β ℂ)ᴴ) =
      P * Matrix.diagonal (fun a => (g (hM.eigenvalues (e a)) : ℂ)) * Pᴴ := by
    intro g
    ext i j
    simp only [matReindex, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, P]
    rw [← Equiv.sum_comp e (fun r : β =>
      (∑ s : β, (hM.eigenvectorUnitary : Matrix β β ℂ) (e i) s *
        (if s = r then (g (hM.eigenvalues s) : ℂ) else 0)) *
      star ((hM.eigenvectorUnitary : Matrix β β ℂ) (e j) r))]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    rw [← Equiv.sum_comp e (fun s : β =>
      (hM.eigenvectorUnitary : Matrix β β ℂ) (e i) s *
        (if s = e r then (g (hM.eigenvalues s) : ℂ) else 0))]
    refine Finset.sum_congr rfl fun s _ => by
      by_cases hsr : s = r <;> simp [hsr]
  have hdiag : matReindex e M =
      P * Matrix.diagonal (fun a => (hM.eigenvalues (e a) : ℂ)) * Pᴴ := by
    simpa only [id_eq] using (congrArg (matReindex e) (herm_eq_spectral_conj hM)).trans (hdiag_fn id)
  rw [hermFn_eq_of_unitary_diag hMe hP (fun a => hM.eigenvalues (e a)) hdiag f]
  exact (hdiag_fn f).symm

lemma matReindex_trace_mul {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    (matReindex e A * matReindex e B).trace = (A * B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matReindex, Matrix.of_apply]
  rw [← Equiv.sum_comp e (fun i : β => ∑ j : β, A i j * B j i)]
  refine Finset.sum_congr rfl fun i _ =>
    Equiv.sum_comp e (fun j : β => A (e i) j * B j (e i))

lemma relEntropyPD_matReindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {ρ σ : Matrix β β ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    relEntropyPD (matReindex_posDef e hρ) (matReindex_posDef e hσ) = relEntropyPD hρ hσ := by
  unfold relEntropyPD
  rw [matReindex_hermFn e hρ.1 (matReindex_posDef e hρ).1 Real.log,
    matReindex_hermFn e hσ.1 (matReindex_posDef e hσ).1 Real.log]
  have hsub : matReindex e (hermFn hρ.1 Real.log) - matReindex e (hermFn hσ.1 Real.log) =
      matReindex e (hermFn hρ.1 Real.log - hermFn hσ.1 Real.log) := by
    ext i j; rfl
  rw [hsub, matReindex_trace_mul]

/-- **Data Processing Inequality (DPI) under partial trace** over the first factor:
`D(Tr_1 ρ ‖ Tr_1 σ) ≤ D(ρ ‖ σ)`. -/
theorem relEntropyPD_ptrace1_le [Nonempty n] {ρ σ : Matrix (n × m) (n × m) ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    relEntropyPD (posDef_matPtrace1 hρ) (posDef_matPtrace1 hσ) ≤ relEntropyPD hρ hσ := by
  have hρ' := matReindex_posDef (Equiv.prodComm m n) hρ
  have hσ' := matReindex_posDef (Equiv.prodComm m n) hσ
  have hdpi := relEntropyPD_ptrace2_le hρ' hσ'
  have hpt1 : matPtrace2 (matReindex (Equiv.prodComm m n) ρ) = matPtrace1 ρ := by
    ext j₁ j₂; rfl
  have hpt2 : matPtrace2 (matReindex (Equiv.prodComm m n) σ) = matPtrace1 σ := by
    ext j₁ j₂; rfl
  rw [relEntropyPD_congr (posDef_matPtrace2 hρ') (posDef_matPtrace2 hσ')
      (posDef_matPtrace1 hρ) (posDef_matPtrace1 hσ) hpt1 hpt2,
    relEntropyPD_matReindex (Equiv.prodComm m n) hρ hσ] at hdpi
  exact hdpi

/-! ### von Neumann Entropy Properties, Strong Subadditivity, Weak Monotonicity, Chain Rule, and Winter's Bound -/

lemma xlogx_nonpos_of_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : xlogx x ≤ 0 := by
  unfold xlogx
  split_ifs with h
  · exact le_rfl
  · exact mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1)

lemma continuous_xlogx : Continuous xlogx := by
  have heq : xlogx = fun x => if x ≤ 0 then 0 else x * Real.log x := rfl
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x < 0
  · refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [xlogx, le_of_lt hy]
  · by_cases hx0 : x = 0
    · subst hx0
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hcont := Metric.continuousAt_iff.mp (Real.continuous_mul_log.continuousAt (x := 0)) ε hε
      rcases hcont with ⟨δ, hδ, h⟩
      refine ⟨δ, hδ, fun y hy => ?_⟩
      simp only [xlogx, le_refl, ite_true, Real.dist_eq, sub_zero]
      split_ifs with hy0
      · simpa using hε
      · have := h hy
        simpa [Real.dist_eq] using this
    · have hpos : 0 < x := lt_of_le_of_ne (not_lt.mp hx) (Ne.symm hx0)
      refine ContinuousAt.congr (Real.continuous_mul_log.continuousAt (x := x)) ?_
      filter_upwards [lt_mem_nhds hpos] with y hy
      simp [xlogx, not_le.mpr hy]

lemma vnEntropy_eq_of_unitary_diag {ρ U : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hdiag : ρ = U * Matrix.diagonal (fun j => (d j : ℂ)) * Uᴴ) :
    vnEntropy hρ = -∑ j : n, xlogx (d j) := by
  unfold vnEntropy
  congr 1
  exact sum_eigenvalues_eq_of_unitary_diag hρ.1 hU d hdiag xlogx

lemma vnEntropy_unitary_conj {ρ U : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (hUρ : (U * ρ * Uᴴ).PosSemidef) :
    vnEntropy hUρ = vnEntropy hρ := by
  let V : Matrix n n ℂ := hρ.1.eigenvectorUnitary
  have hUV : U * V ∈ Matrix.unitaryGroup n ℂ := Submonoid.mul_mem _ hU hρ.1.eigenvectorUnitary.2
  have hdiag : U * ρ * Uᴴ = (U * V) * Matrix.diagonal (fun j => (hρ.1.eigenvalues j : ℂ)) * (U * V)ᴴ := by
    conv_lhs => rw [herm_eq_spectral_conj hρ.1]
    rw [Matrix.conjTranspose_mul]; simp only [V, Matrix.mul_assoc]
  rw [vnEntropy_eq_of_unitary_diag hUρ hUV hρ.1.eigenvalues hdiag]
  rfl

lemma vnEntropy_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ}
    (hX : X.PosSemidef) (hXt : Xᵀ.PosSemidef) :
    vnEntropy hXt = vnEntropy hX := by
  let U : Matrix ι ι ℂ := hX.1.eigenvectorUnitary
  let Uc : Matrix ι ι ℂ := U.map star
  have hUc : Uc ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, Uc, Matrix.map_apply]
    have h1 : ∑ k : ι, star (U i k) * star (star (U j k)) = star ((U * Uᴴ) i j) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
    rw [h1, unitaryGroup_mul_conjTranspose hX.1.eigenvectorUnitary.2, Matrix.one_apply]
    split_ifs <;> simp
  have hdiag : Xᵀ = Uc * Matrix.diagonal (fun i => (hX.1.eigenvalues i : ℂ)) * Ucᴴ := by
    have hX_sp := herm_eq_spectral_conj hX.1
    ext i j
    have h : Xᵀ i j = star (X i j) := by
      have := congrFun (congrFun hX.1.eq j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hXij := congrFun (congrFun hX_sp i) j
    rw [h, hXij]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Uc,
      Matrix.map_apply, Complex.star_def, map_sum, map_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hlk <;> simp [U, hlk]
  rw [vnEntropy_eq_of_unitary_diag hXt hUc hX.1.eigenvalues hdiag]; rfl

private lemma mix_id_posSemidef [Nonempty n] {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (k : ℕ) :
    (((1 - ((k : ℝ) + 2)⁻¹ : ℝ) : ℂ) • ρ +
      ((((k : ℝ) + 2)⁻¹ / (Fintype.card n : ℝ) : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  have hε0 : 0 < ((k : ℝ) + 2)⁻¹ := by positivity
  have hε1 : 0 < 1 - ((k : ℝ) + 2)⁻¹ := by rw [sub_pos, inv_lt_one_iff₀]; right; linarith
  have hd : 0 < ((k : ℝ) + 2)⁻¹ / (Fintype.card n : ℝ) :=
    div_pos hε0 (Nat.cast_pos.mpr Fintype.card_pos)
  exact (posSemidef_smul_nonneg hρ (le_of_lt hε1)).add (posDef_smul_real Matrix.PosDef.one hd).posSemidef

/-- Continuity of `vnEntropy` along the full-rank mixing path `(1 - ε) ρ + ε (I / d) → ρ`. -/
lemma tendsto_vnEntropy_mix_id [Nonempty n] {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    Tendsto (fun k : ℕ => vnEntropy (mix_id_posSemidef hρ k))
      atTop (𝓝 (vnEntropy hρ)) := by
  let d : ℝ := (Fintype.card n : ℝ)
  let V : Matrix n n ℂ := hρ.1.eigenvectorUnitary
  have hV : V ∈ Matrix.unitaryGroup n ℂ := hρ.1.eigenvectorUnitary.2
  have h1V : (1 : Matrix n n ℂ) = V * Matrix.diagonal (fun _ => (1 : ℂ)) * Vᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, unitaryGroup_mul_conjTranspose hV]
  have hterm : ∀ k : ℕ,
      vnEntropy (mix_id_posSemidef hρ k) =
      -∑ i : n, xlogx ((1 - ((k : ℝ) + 2)⁻¹) * hρ.1.eigenvalues i + ((k : ℝ) + 2)⁻¹ / d) := by
    intro k
    let ε : ℝ := ((k : ℝ) + 2)⁻¹
    have hdiag : ((1 - ε : ℝ) : ℂ) • ρ + ((ε / d : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        V * Matrix.diagonal (fun i => (((1 - ε) * hρ.1.eigenvalues i + ε / d : ℝ) : ℂ)) * Vᴴ := by
      conv_lhs => rw [herm_eq_spectral_conj hρ.1, h1V]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
        ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp [Complex.ofReal_add, Complex.ofReal_mul]
    exact vnEntropy_eq_of_unitary_diag (mix_id_posSemidef hρ k) hV _ hdiag
  simp_rw [hterm]
  unfold vnEntropy
  apply Tendsto.neg
  have hε_lim : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
  have hterm_lim : ∀ i : n,
      Tendsto (fun k : ℕ => xlogx ((1 - ((k : ℝ) + 2)⁻¹) * hρ.1.eigenvalues i + ((k : ℝ) + 2)⁻¹ / d))
        atTop (𝓝 (xlogx (hρ.1.eigenvalues i))) := fun i => by
    have harg : Tendsto (fun k : ℕ => (1 - ((k : ℝ) + 2)⁻¹) * hρ.1.eigenvalues i + ((k : ℝ) + 2)⁻¹ / d)
        atTop (𝓝 (hρ.1.eigenvalues i)) := by
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hε_lim).mul
        (tendsto_const_nhds (x := hρ.1.eigenvalues i))).add (hε_lim.div_const d)
      simpa using h1
    exact continuous_xlogx.continuousAt.tendsto.comp harg
  suffices hsum : ∀ s : Finset n,
      Tendsto (fun k : ℕ => ∑ i ∈ s, xlogx ((1 - ((k : ℝ) + 2)⁻¹) * hρ.1.eigenvalues i + ((k : ℝ) + 2)⁻¹ / d))
        atTop (𝓝 (∑ i ∈ s, xlogx (hρ.1.eigenvalues i))) from hsum Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hterm_lim a).add ih

/-- For any rectangular matrix `A : Matrix n m ℂ`, `S(A * Aᴴ) = S(Aᴴ * A)`! -/
theorem vnEntropy_mul_conjTranspose_eq_conjTranspose_mul (A : Matrix n m ℂ) :
    vnEntropy (posSemidef_mul_conjTranspose_self A) =
      vnEntropy (Matrix.posSemidef_conjTranspose_mul_self A) := by
  let P : Matrix n n ℂ := A * Aᴴ
  let Q : Matrix m m ℂ := Aᴴ * A
  have hP : P.PosSemidef := posSemidef_mul_conjTranspose_self A
  have hQ : Q.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  -- Step 1: `Tr(P^(k+1)) = Tr(Q^(k+1))` for all `k : ℕ`, so `∑ i, (λ_i(P))^(k+1) = ∑ j, (λ_j(Q))^(k+1)`!
  have hpow_tr : ∀ k : ℕ, (P ^ (k + 1)).trace = (Q ^ (k + 1)).trace := by
    intro k
    have hshift : ∀ r : ℕ, A * Q ^ r = P ^ r * A := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ]
        dsimp only [P, Q]; simp only [Matrix.mul_assoc]
    calc (P ^ (k + 1)).trace = (P ^ k * (A * Aᴴ)).trace := by rw [pow_succ]
      _ = ((P ^ k * A) * Aᴴ).trace := by rw [Matrix.mul_assoc]
      _ = ((A * Q ^ k) * Aᴴ).trace := by rw [hshift k]
      _ = (Aᴴ * (A * Q ^ k)).trace := Matrix.trace_mul_comm _ _
      _ = (Q * Q ^ k).trace := by rw [← Matrix.mul_assoc]
      _ = (Q ^ (k + 1)).trace := by rw [← pow_succ']
  have hpow_eig : ∀ k : ℕ, ∑ i : n, (hP.1.eigenvalues i) ^ (k + 1) =
      ∑ j : m, (hQ.1.eigenvalues j) ^ (k + 1) := by
    intro k
    rw [← tr_pow_eq_sum_eigenvalues P hP.1 k, ← tr_pow_eq_sum_eigenvalues Q hQ.1 k, hpow_tr k]
  -- Step 2: Therefore `∑ i, f(λ_i(P)) = ∑ j, f(λ_j(Q))` for every polynomial `f` with `f.eval 0 = 0`!
  have hpoly_eq : ∀ p : Polynomial ℝ, p.eval 0 = 0 →
      ∑ i : n, p.eval (hP.1.eigenvalues i) = ∑ j : m, p.eval (hQ.1.eigenvalues j) := by
    intro p hp0
    have hcoeff0 : p.coeff 0 = 0 := by
      have h0 := Polynomial.eval_eq_sum_range (p := p) (x := (0 : ℝ))
      rw [Finset.sum_range_succ'] at h0
      simp only [pow_zero, mul_one, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero,
        zero_add] at h0
      linarith
    have heval : ∀ x : ℝ, p.eval x = ∑ k ∈ Finset.range p.natDegree, p.coeff (k + 1) * x ^ (k + 1) := by
      intro x
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', hcoeff0, zero_mul, add_zero]
    simp_rw [heval]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, hpow_eig k]
  -- Step 3: Approximate `xlogx` on `[0, M]` by polynomials with `p(0) = 0` via Weierstrass!
  let M : ℝ := 1 + (∑ i : n, hP.1.eigenvalues i) + (∑ j : m, hQ.1.eigenvalues j)
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ ∑ i : n, hP.1.eigenvalues i := Finset.sum_nonneg fun i _ => hP.eigenvalues_nonneg i
    have h2 : 0 ≤ ∑ j : m, hQ.1.eigenvalues j := Finset.sum_nonneg fun j _ => hQ.eigenvalues_nonneg j
    linarith
  have hP_mem : ∀ i : n, hP.1.eigenvalues i ∈ Set.Icc (0 : ℝ) M := fun i =>
    ⟨hP.eigenvalues_nonneg i, by
      have hle := Finset.single_le_sum (fun r _ => hP.eigenvalues_nonneg r) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ j : m, hQ.1.eigenvalues j := Finset.sum_nonneg fun j _ => hQ.eigenvalues_nonneg j
      linarith⟩
  have hQ_mem : ∀ j : m, hQ.1.eigenvalues j ∈ Set.Icc (0 : ℝ) M := fun j =>
    ⟨hQ.eigenvalues_nonneg j, by
      have hle := Finset.single_le_sum (fun r _ => hQ.eigenvalues_nonneg r) (Finset.mem_univ j)
      have h1 : 0 ≤ ∑ i : n, hP.1.eigenvalues i := Finset.sum_nonneg fun i _ => hP.eigenvalues_nonneg i
      linarith⟩
  suffices hdiff : |∑ i : n, xlogx (hP.1.eigenvalues i) - ∑ j : m, xlogx (hQ.1.eigenvalues j)| = 0 by
    unfold vnEntropy; linarith [abs_eq_zero.mp hdiff]
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  let N : ℝ := (Fintype.card n : ℝ) + (Fintype.card m : ℝ) + 1
  have hN : 0 < N := by positivity
  let fC : C(Set.Icc (0 : ℝ) M, ℝ) := ⟨fun x => xlogx x.1, continuous_xlogx.comp continuous_subtype_val⟩
  obtain ⟨q, hq⟩ := exists_polynomial_near_continuousMap 0 M fC (ε / (2 * N)) (by positivity)
  let p : Polynomial ℝ := q - Polynomial.C (q.eval 0)
  have hp0 : p.eval 0 = 0 := by simp [p]
  have hp_near : ∀ x ∈ Set.Icc (0 : ℝ) M, |xlogx x - p.eval x| ≤ ε / N := by
    intro x hx
    have hqx : |xlogx x - q.eval x| < ε / (2 * N) := by
      have h1 := (ContinuousMap.norm_lt_iff (q.toContinuousMapOn (Set.Icc 0 M) - fC) (by positivity)).mp hq ⟨x, hx⟩
      rw [abs_sub_comm]
      simpa [fC, Real.norm_eq_abs] using h1
    have hq0 : |0 - q.eval 0| < ε / (2 * N) := by
      have h1 := (ContinuousMap.norm_lt_iff (q.toContinuousMapOn (Set.Icc 0 M) - fC) (by positivity)).mp hq
        ⟨0, Set.left_mem_Icc.mpr (le_of_lt hM_pos)⟩
      rw [abs_sub_comm]
      simpa [fC, xlogx, Real.norm_eq_abs] using h1
    have hpe : xlogx x - p.eval x = (xlogx x - q.eval x) - (0 - q.eval 0) := by
      simp only [p, Polynomial.eval_sub, Polynomial.eval_C]; ring
    rw [hpe]
    have htri := abs_sub (xlogx x - q.eval x) (0 - q.eval 0)
    have hadd : ε / (2 * N) + ε / (2 * N) = ε / N := by field_simp [ne_of_gt hN]; ring
    linarith
  have hpeq := hpoly_eq p hp0
  have hsplit : ∑ i : n, xlogx (hP.1.eigenvalues i) - ∑ j : m, xlogx (hQ.1.eigenvalues j) =
      (∑ i : n, (xlogx (hP.1.eigenvalues i) - p.eval (hP.1.eigenvalues i))) -
      (∑ j : m, (xlogx (hQ.1.eigenvalues j) - p.eval (hQ.1.eigenvalues j))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hpeq]; ring
  rw [hsplit]
  have h1 : |∑ i : n, (xlogx (hP.1.eigenvalues i) - p.eval (hP.1.eigenvalues i))| ≤ (Fintype.card n : ℝ) * (ε / N) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => hp_near _ (hP_mem i)
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have h2 : |∑ j : m, (xlogx (hQ.1.eigenvalues j) - p.eval (hQ.1.eigenvalues j))| ≤ (Fintype.card m : ℝ) * (ε / N) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have := Finset.sum_le_sum (s := Finset.univ) fun j _ => hp_near _ (hQ_mem j)
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  calc |(∑ i : n, (xlogx (hP.1.eigenvalues i) - p.eval (hP.1.eigenvalues i))) -
          (∑ j : m, (xlogx (hQ.1.eigenvalues j) - p.eval (hQ.1.eigenvalues j)))|
      ≤ (Fintype.card n : ℝ) * (ε / N) + (Fintype.card m : ℝ) * (ε / N) :=
        le_trans (abs_sub _ _) (add_le_add h1 h2)
    _ = ((Fintype.card n : ℝ) + (Fintype.card m : ℝ)) * (ε / N) := by ring
    _ ≤ N * (ε / N) := mul_le_mul_of_nonneg_right (by dsimp only [N]; linarith) (by positivity)
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hN)

/-- **Strong Subadditivity (SSA)** of von Neumann entropy: for any tripartite positive semidefinite
matrix `ρ : Matrix ((n × m) × k) ((n × m) × k) ℂ` (`A = n, B = m, C = k`),
`S(ABC) + S(B) ≤ S(AB) + S(BC)`. -/
theorem strong_subadditivity {k : Type*} [Fintype k] [DecidableEq k]
    [Nonempty n] [Nonempty m] [Nonempty k]
    {ρ : Matrix ((n × m) × k) ((n × m) × k) ℂ} (hρ : ρ.PosSemidef) :
    let ρ_AB := matPtrace2 ρ
    let ρ_BC : Matrix (m × k) (m × k) ℂ :=
      matPtrace1 (matReindex (Equiv.prodAssoc n m k).symm ρ)
    let ρ_B := matPtrace1 ρ_AB
    have hAB : ρ_AB.PosSemidef := posSemidef_matPtrace2 hρ
    have hBC : ρ_BC.PosSemidef := posSemidef_matPtrace1 (matReindex_posSemidef (Equiv.prodAssoc n m k).symm hρ)
    have hB : ρ_B.PosSemidef := posSemidef_matPtrace1 hAB
    vnEntropy hρ + vnEntropy hB ≤ vnEntropy hAB + vnEntropy hBC := by
  -- First prove for positive definite `ρ`:
  have hPD : ∀ {M : Matrix ((n × m) × k) ((n × m) × k) ℂ} (hM : M.PosDef),
      let M_AB := matPtrace2 M
      let M_re : Matrix (n × (m × k)) (n × (m × k)) ℂ :=
        matReindex (Equiv.prodAssoc n m k).symm M
      let M_BC := matPtrace1 M_re
      let M_B := matPtrace1 M_AB
      have hM_re : M_re.PosDef := matReindex_posDef (Equiv.prodAssoc n m k).symm hM
      vnEntropy hM.posSemidef + vnEntropy (posDef_matPtrace1 (posDef_matPtrace2 hM)).posSemidef ≤
        vnEntropy (posDef_matPtrace2 hM).posSemidef + vnEntropy (posDef_matPtrace1 hM_re).posSemidef := by
    intro M hM M_AB M_re M_BC M_B hM_re
    have hBC_pd : M_BC.PosDef := posDef_matPtrace1 hM_re
    have hAB_pd : M_AB.PosDef := posDef_matPtrace2 hM
    have hB_pd : M_B.PosDef := posDef_matPtrace1 hAB_pd
    let σ_re : Matrix (n × (m × k)) (n × (m × k)) ℂ := matKron (1 : Matrix n n ℂ) M_BC
    have hσ_re : σ_re.PosDef := matKron_posDef Matrix.PosDef.one hBC_pd
    let σ : Matrix ((n × m) × k) ((n × m) × k) ℂ :=
      matReindex (Equiv.prodAssoc n m k) σ_re
    have hσ : σ.PosDef := matReindex_posDef (Equiv.prodAssoc n m k) hσ_re
    have hσ_AB : matPtrace2 σ = matKron (1 : Matrix n n ℂ) M_B := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [matPtrace2, σ, matReindex, Matrix.of_apply, Equiv.prodAssoc_apply, σ_re, matKron,
        M_B, M_AB, M_BC, M_re, Equiv.prodAssoc_symm_apply, matPtrace1, Matrix.one_apply]
      by_cases ha : a₁ = a₂
      · subst ha; simp only [ite_true, one_mul]; exact Finset.sum_comm
      · simp [ha]
    have hdpi := relEntropyPD_ptrace2_le hM hσ
    have hlog_1 : hermFn (Matrix.PosDef.one (n := n)).1 Real.log = 0 := by
      have hdiag : (1 : Matrix n n ℂ) = 1 * Matrix.diagonal (fun _ : n => ((1 : ℝ) : ℂ)) * (1 : Matrix n n ℂ)ᴴ := by
        simp [Matrix.diagonal_one]
      rw [hermFn_eq_of_unitary_diag Matrix.isHermitian_one (Submonoid.one_mem _) _ hdiag Real.log]
      simp [Real.log_one]
    have hD_top : relEntropyPD hM hσ = -vnEntropy hM.posSemidef + vnEntropy hBC_pd.posSemidef := by
      rw [← relEntropy_eq_relEntropyPD hM hσ, relEntropy]
      suffices htr : (M * hermFn hσ.1 Real.log).trace.re = -vnEntropy hBC_pd.posSemidef by linarith
      have hlog_σ : hermFn hσ.1 Real.log =
          matReindex (Equiv.prodAssoc n m k) (hermFn hσ_re.1 Real.log) :=
        matReindex_hermFn (Equiv.prodAssoc n m k) hσ_re.1 hσ.1 Real.log
      have hM_eq : M = matReindex (Equiv.prodAssoc n m k) M_re := by
        ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩; rfl
      have htr_re : (M * hermFn hσ.1 Real.log).trace = (M_re * hermFn hσ_re.1 Real.log).trace := by
        conv_lhs => rw [hM_eq, hlog_σ]
        exact matReindex_trace_mul (Equiv.prodAssoc n m k) M_re (hermFn hσ_re.1 Real.log)
      have hlog_kron : hermFn hσ_re.1 Real.log = matKron (1 : Matrix n n ℂ) (hermFn hBC_pd.1 Real.log) := by
        dsimp only [σ_re]
        rw [matKron_hermFn_log Matrix.PosDef.one hBC_pd, hlog_1]
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [matKron]
      rw [htr_re, hlog_kron, trace_mul_matKron_right]
      have h := relEntropy_eq_relEntropyPD hBC_pd hBC_pd
      unfold relEntropy relEntropyPD at h
      simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at h
      linarith
    have hD_bot : relEntropyPD (posDef_matPtrace2 hM) (posDef_matPtrace2 hσ) =
        -vnEntropy hAB_pd.posSemidef + vnEntropy hB_pd.posSemidef := by
      rw [← relEntropy_eq_relEntropyPD, relEntropy]
      suffices htr : (M_AB * hermFn (posDef_matPtrace2 hσ).1 Real.log).trace.re = -vnEntropy hB_pd.posSemidef by
        linarith
      have hlog_bot : hermFn (posDef_matPtrace2 hσ).1 Real.log =
          matKron (1 : Matrix n n ℂ) (hermFn hB_pd.1 Real.log) := by
        rw [hermFn_congr _ (matKron_posDef Matrix.PosDef.one hB_pd).1 hσ_AB Real.log,
          matKron_hermFn_log Matrix.PosDef.one hB_pd, hlog_1]
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [matKron]
      rw [hlog_bot, trace_mul_matKron_right]
      have h := relEntropy_eq_relEntropyPD hB_pd hB_pd
      unfold relEntropy relEntropyPD at h
      simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at h
      linarith
    rw [hD_top, hD_bot] at hdpi
    linarith
  -- Pass from positive definite to arbitrary `ρ.PosSemidef` via `ρ_r = (1 - ε) ρ + ε (I / d)` as `r → ∞`!
  intro ρ_AB ρ_BC ρ_B hAB hBC hB
  let dABC : ℝ := (Fintype.card ((n × m) × k) : ℝ)
  let dAB : ℝ := (Fintype.card (n × m) : ℝ)
  let dBC : ℝ := (Fintype.card (m × k) : ℝ)
  let dB : ℝ := (Fintype.card m : ℝ)
  let ρ_re : Matrix (n × (m × k)) (n × (m × k)) ℂ :=
    matReindex (Equiv.prodAssoc n m k).symm ρ
  let seqL : ℕ → ℝ := fun r =>
    let ε : ℝ := ((r : ℝ) + 2)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : 0 < 1 - ε := by dsimp only [ε]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith
    have hd1 : 0 < ε / dABC := div_pos hε0 (Nat.cast_pos.mpr Fintype.card_pos)
    have hd2 : 0 < ε / dB := div_pos hε0 (Nat.cast_pos.mpr Fintype.card_pos)
    vnEntropy ((posSemidef_smul_nonneg hρ (le_of_lt hε1)).add (posDef_smul_real Matrix.PosDef.one hd1).posSemidef) +
    vnEntropy ((posSemidef_smul_nonneg hB (le_of_lt hε1)).add (posDef_smul_real Matrix.PosDef.one hd2).posSemidef)
  let seqR : ℕ → ℝ := fun r =>
    let ε : ℝ := ((r : ℝ) + 2)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : 0 < 1 - ε := by dsimp only [ε]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith
    have hd1 : 0 < ε / dAB := div_pos hε0 (Nat.cast_pos.mpr Fintype.card_pos)
    have hd2 : 0 < ε / dBC := div_pos hε0 (Nat.cast_pos.mpr Fintype.card_pos)
    vnEntropy ((posSemidef_smul_nonneg hAB (le_of_lt hε1)).add (posDef_smul_real Matrix.PosDef.one hd1).posSemidef) +
    vnEntropy ((posSemidef_smul_nonneg hBC (le_of_lt hε1)).add (posDef_smul_real Matrix.PosDef.one hd2).posSemidef)
  have hle : ∀ r : ℕ, seqL r ≤ seqR r := by
    intro r
    let ε : ℝ := ((r : ℝ) + 2)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : 0 < 1 - ε := by dsimp only [ε]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith
    have hdABC : 0 < ε / dABC := div_pos hε0 (Nat.cast_pos.mpr Fintype.card_pos)
    let M : Matrix ((n × m) × k) ((n × m) × k) ℂ :=
      ((1 - ε : ℝ) : ℂ) • ρ + ((ε / dABC : ℝ) : ℂ) • (1 : Matrix ((n × m) × k) ((n × m) × k) ℂ)
    have hM_pd : M.PosDef := by
      have h1 := posSemidef_smul_nonneg hρ (le_of_lt hε1)
      have h2 := posDef_smul_real (Matrix.PosDef.one (n := (n × m) × k)) hdABC
      rw [Matrix.posDef_iff_dotProduct_mulVec] at h2 ⊢
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h1
      refine ⟨h1.1.add h2.1, fun x hx => ?_⟩
      rw [Matrix.add_mulVec, dotProduct_add]
      exact add_pos_of_nonneg_of_pos (h1.2 x) (h2.2 hx)
    have hstep := hPD hM_pd
    have hM_AB : matPtrace2 M = ((1 - ε : ℝ) : ℂ) • ρ_AB + ((ε / dAB : ℝ) : ℂ) • 1 := by
      simp only [M, matPtrace2_add, matPtrace2_smul, matPtrace2_one, smul_smul, ρ_AB]
      congr 2
      have hcard : dABC = dAB * (Fintype.card k : ℝ) := by
        dsimp only [dABC, dAB]; rw [Fintype.card_prod]; push_cast; rfl
      have hk : (Fintype.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
      have hab : dAB ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
      exact_mod_cast (show ε / dABC * (Fintype.card k : ℝ) = ε / dAB by rw [hcard]; field_simp [hk, hab])
    have hM_B : matPtrace1 (matPtrace2 M) = ((1 - ε : ℝ) : ℂ) • ρ_B + ((ε / dB : ℝ) : ℂ) • 1 := by
      rw [hM_AB, matPtrace1_add, matPtrace1_smul, matPtrace1_smul, matPtrace1_one, smul_smul]
      congr 2
      have hcard : dAB = (Fintype.card n : ℝ) * dB := by
        dsimp only [dAB, dB]; rw [Fintype.card_prod]; push_cast; rfl
      have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
      have hb : dB ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
      exact_mod_cast (show ε / dAB * (Fintype.card n : ℝ) = ε / dB by rw [hcard]; field_simp [hn, hb])
    have hM_BC : matPtrace1 (matReindex (Equiv.prodAssoc n m k).symm M) =
        ((1 - ε : ℝ) : ℂ) • ρ_BC + ((ε / dBC : ℝ) : ℂ) • 1 := by
      have hre_eq : matReindex (Equiv.prodAssoc n m k).symm M =
          ((1 - ε : ℝ) : ℂ) • ρ_re + ((ε / dABC : ℝ) : ℂ) • (1 : Matrix (n × (m × k)) (n × (m × k)) ℂ) := by
        ext ⟨a₁, ⟨b₁, c₁⟩⟩ ⟨a₂, ⟨b₂, c₂⟩⟩
        simp only [M, ρ_re, matReindex, Matrix.of_apply, Equiv.prodAssoc_symm_apply,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
          Prod.mk.injEq, and_assoc]
      rw [hre_eq, matPtrace1_add, matPtrace1_smul, matPtrace1_smul, matPtrace1_one, smul_smul]
      congr 2
      have hcard : dABC = (Fintype.card n : ℝ) * dBC := by
        dsimp only [dABC, dBC]; rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
        push_cast; ring
      have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
      have hbc : dBC ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
      exact_mod_cast (show ε / dABC * (Fintype.card n : ℝ) = ε / dBC by rw [hcard]; field_simp [hn, hbc])
    have h1 := vnEntropy_congr (posDef_matPtrace1 (posDef_matPtrace2 hM_pd)).posSemidef
      ((posSemidef_smul_nonneg hB (le_of_lt hε1)).add
        (posDef_smul_real Matrix.PosDef.one (div_pos hε0 (Nat.cast_pos.mpr Fintype.card_pos))).posSemidef) hM_B
    have h2 := vnEntropy_congr (posDef_matPtrace2 hM_pd).posSemidef
      ((posSemidef_smul_nonneg hAB (le_of_lt hε1)).add
        (posDef_smul_real Matrix.PosDef.one (div_pos hε0 (Nat.cast_pos.mpr Fintype.card_pos))).posSemidef) hM_AB
    have h3 := vnEntropy_congr (posDef_matPtrace1 (matReindex_posDef (Equiv.prodAssoc n m k).symm hM_pd)).posSemidef
      ((posSemidef_smul_nonneg hBC (le_of_lt hε1)).add
        (posDef_smul_real Matrix.PosDef.one (div_pos hε0 (Nat.cast_pos.mpr Fintype.card_pos))).posSemidef) hM_BC
    dsimp only [seqL, seqR]
    linarith [hstep, h1, h2, h3]
  have hL : Tendsto seqL atTop (𝓝 (vnEntropy hρ + vnEntropy hB)) :=
    (tendsto_vnEntropy_mix_id hρ).add (tendsto_vnEntropy_mix_id hB)
  have hR : Tendsto seqR atTop (𝓝 (vnEntropy hAB + vnEntropy hBC)) :=
    (tendsto_vnEntropy_mix_id hAB).add (tendsto_vnEntropy_mix_id hBC)
  exact le_of_tendsto_of_tendsto' hL hR hle

/-- **Weak Monotonicity** of von Neumann entropy: for any tripartite positive semidefinite
matrix `ρ : Matrix ((n × m) × k) ((n × m) × k) ℂ` (`A = n, B = m, C = k`),
`S(A) + S(C) ≤ S(AB) + S(BC)`, i.e., `0 ≤ S(B|A) + S(B|C)`. -/
theorem weak_monotonicity {k : Type*} [Fintype k] [DecidableEq k]
    [Nonempty n] [Nonempty m] [Nonempty k]
    {ρ : Matrix ((n × m) × k) ((n × m) × k) ℂ} (hρ : ρ.PosSemidef) :
    let ρ_AB := matPtrace2 ρ
    let ρ_A := matPtrace2 ρ_AB
    let ρ_BC : Matrix (m × k) (m × k) ℂ :=
      matPtrace1 (matReindex (Equiv.prodAssoc n m k).symm ρ)
    let ρ_C := matPtrace1 ρ_BC
    have hAB : ρ_AB.PosSemidef := posSemidef_matPtrace2 hρ
    have hA : ρ_A.PosSemidef := posSemidef_matPtrace2 hAB
    have hBC : ρ_BC.PosSemidef := posSemidef_matPtrace1 (matReindex_posSemidef (Equiv.prodAssoc n m k).symm hρ)
    have hC : ρ_C.PosSemidef := posSemidef_matPtrace1 hBC
    vnEntropy hA + vnEntropy hC ≤ vnEntropy hAB + vnEntropy hBC := by
  intro ρ_AB ρ_A ρ_BC ρ_C hAB hA hBC hC
  let R := (n × m) × k
  let S : Matrix ((n × m) × k) R ℂ := hermFn hρ.1 Real.sqrt
  have hS_sq : S * Sᴴ = ρ := by
    have hH : S.IsHermitian := hermFn_isHermitian hρ.1 Real.sqrt
    rw [hH.eq, hermFn_mul]
    have h1 : hermFn hρ.1 (fun x => Real.sqrt x * Real.sqrt x) = hermFn hρ.1 id := by
      unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)]
      · simp [hij]
    rw [h1, hermFn_eq_spectral]
  let M : Matrix ((m × k) × R) n ℂ := Matrix.of fun p a => S ((a, p.1.1), p.1.2) p.2
  let ρ_BCR : Matrix ((m × k) × R) ((m × k) × R) ℂ := M * Mᴴ
  have hBCR : ρ_BCR.PosSemidef := posSemidef_mul_conjTranspose_self M
  have hssa := strong_subadditivity hBCR
  have hMA : Mᴴ * M = ρ_Aᵀ := by
    ext a₁ a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, M,
      Matrix.of_apply, ρ_A, ρ_AB, matPtrace2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hinner : ∑ c : k, ∑ r : R, star (S ((a₁, b), c) r) * S ((a₂, b), c) r =
        ∑ c : k, (S * Sᴴ) ((a₂, b), c) ((a₁, b), c) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hinner, hS_sq]
  have hE1 : vnEntropy hBCR = vnEntropy hA := by
    rw [vnEntropy_mul_conjTranspose_eq_conjTranspose_mul M]
    have hAt : ρ_Aᵀ.PosSemidef := hMA ▸ Matrix.posSemidef_conjTranspose_mul_self M
    rw [vnEntropy_congr (Matrix.posSemidef_conjTranspose_mul_self M) hAt hMA, vnEntropy_transpose hA hAt]
  have hP2 : matPtrace2 ρ_BCR = ρ_BC := by
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp only [matPtrace2, ρ_BCR, ρ_BC, matPtrace1, matReindex, Matrix.of_apply,
      Equiv.prodAssoc_symm_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, M]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∑ r : R, S ((a, b₁), c₁) r * star (S ((a, b₂), c₂) r) = (S * Sᴴ) ((a, b₁), c₁) ((a, b₂), c₂) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [this, hS_sq]
  have hE2 : vnEntropy (posSemidef_matPtrace2 hBCR) = vnEntropy hBC :=
    vnEntropy_congr _ hBC hP2
  have hP3 : matPtrace1 (matPtrace2 ρ_BCR) = ρ_C := by rw [hP2]
  have hE3 : vnEntropy (posSemidef_matPtrace1 (posSemidef_matPtrace2 hBCR)) = vnEntropy hC :=
    vnEntropy_congr _ hC hP3
  let N : Matrix (k × R) (n × m) ℂ := Matrix.of fun p ab => S (ab, p.1) p.2
  have hCR_eq : matPtrace1 (matReindex (Equiv.prodAssoc m k R).symm ρ_BCR) = N * Nᴴ := by
    ext ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
    simp only [matPtrace1, matReindex, Matrix.of_apply, Equiv.prodAssoc_symm_apply,
      ρ_BCR, Matrix.mul_apply, Matrix.conjTranspose_apply, M, N, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hNAB : Nᴴ * N = ρ_ABᵀ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, N,
      Matrix.of_apply, ρ_AB, matPtrace2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : ∑ r : R, star (S ((a₁, b₁), c) r) * S ((a₂, b₂), c) r = (S * Sᴴ) ((a₂, b₂), c) ((a₁, b₁), c) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [this, hS_sq]
  have hE4 : vnEntropy (posSemidef_matPtrace1 (matReindex_posSemidef (Equiv.prodAssoc m k R).symm hBCR)) =
      vnEntropy hAB := by
    rw [vnEntropy_congr _ (posSemidef_mul_conjTranspose_self N) hCR_eq,
      vnEntropy_mul_conjTranspose_eq_conjTranspose_mul N]
    have hABt : ρ_ABᵀ.PosSemidef := hNAB ▸ Matrix.posSemidef_conjTranspose_mul_self N
    rw [vnEntropy_congr (Matrix.posSemidef_conjTranspose_mul_self N) hABt hNAB,
      vnEntropy_transpose hAB hABt]
  dsimp only at hssa
  linarith [hssa, hE1, hE2, hE3, hE4]

/-- **Chain rule for quantum relative entropy**: for bipartite `σ` (`σ₁ = Tr_2 σ > 0`) and
positive definite product reference `ρ₁ ⊗ ρ₂`,
`D(σ ‖ ρ₁ ⊗ ρ₂) = D(σ₁ ‖ ρ₁) + D(σ ‖ σ₁ ⊗ ρ₂)`. -/
theorem relEntropy_chain_rule {σ : Matrix (n × m) (n × m) ℂ} {ρ₁ : Matrix n n ℂ} {ρ₂ : Matrix m m ℂ}
    (hσ : σ.PosSemidef) (hσ₁ : (matPtrace2 σ).PosDef) (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) :
    relEntropy hσ (matKron_posDef hρ₁ hρ₂) =
      relEntropy hσ₁.posSemidef hρ₁ + relEntropy hσ (matKron_posDef hσ₁ hρ₂) := by
  unfold relEntropy
  rw [matKron_hermFn_log hρ₁ hρ₂, matKron_hermFn_log hσ₁ hρ₂]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re,
    trace_mul_matKron_left, trace_mul_matKron_left]
  have htr_self : (matPtrace2 σ * hermFn hσ₁.1 Real.log).trace.re = -vnEntropy hσ₁.posSemidef := by
    have h := relEntropy_eq_relEntropyPD hσ₁ hσ₁
    unfold relEntropy relEntropyPD at h
    simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at h
    linarith
  linarith

/-- Quantum conditional entropy `S(A|B)_ρ = S(AB)_ρ - S(B)_ρ` for bipartite `ρ : Matrix (n × m) (n × m) ℂ`. -/
noncomputable def condEntropy {ρ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosSemidef) : ℝ :=
  vnEntropy hρ - vnEntropy (posSemidef_matPtrace1 hρ)

/-- Operator monotonicity of `log` (for PSD matrices shifted by `η > 0`), yielding the
mixing upper bound `S(p ρ₁ + (1 - p) ρ₂) ≤ p S(ρ₁) + (1 - p) S(ρ₂) + h₂(p)`. -/
private lemma vnEntropy_mix_le [Nonempty n] {ρ₁ ρ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (htr₁ : ρ₁.trace = 1) (htr₂ : ρ₂.trace = 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let ω := (p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂
    have hω : ω.PosSemidef := (posSemidef_smul_nonneg hρ₁ (le_of_lt hp0)).add
      (posSemidef_smul_nonneg hρ₂ (by linarith))
    vnEntropy hω ≤ p * vnEntropy hρ₁ + (1 - p) * vnEntropy hρ₂ + binEntropy p := by
  intro ω hω
  let d : ℝ := (Fintype.card n : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  -- Prove for strictly positive `ρ₁, ρ₂` via `op_monotone_log`, then pass `ε → 0⁺`!
  have hPD : ∀ {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef),
      A.trace = 1 → B.trace = 1 →
      let W := (p : ℂ) • A + ((1 - p : ℝ) : ℂ) • B
      have hW : W.PosDef := (posDef_smul_real hA hp0).add (posDef_smul_real hB (by linarith))
      vnEntropy hW.posSemidef ≤ p * vnEntropy hA.posSemidef + (1 - p) * vnEntropy hB.posSemidef + binEntropy p := by
    intro A B hA hB hAt hBt W hW
    have hpA : ((p : ℂ) • A).PosDef := posDef_smul_real hA hp0
    have hqB : (((1 - p : ℝ) : ℂ) • B).PosDef := posDef_smul_real hB (by linarith)
    have hle1 : (p : ℂ) • A ≤ W := by
      rw [Matrix.le_iff]; dsimp only [W]; rw [add_sub_cancel_left]; exact hqB.posSemidef
    have hle2 : ((1 - p : ℝ) : ℂ) • B ≤ W := by
      rw [Matrix.le_iff]; dsimp only [W]; rw [add_sub_cancel_right]; exact hpA.posSemidef
    have hlog1 := op_monotone_log hpA hW hle1
    have hlog2 := op_monotone_log hqB hW hle2
    have htr_nonneg : ∀ {X Y : Matrix n n ℂ}, X.PosSemidef → Y.PosSemidef → 0 ≤ (X * Y).trace.re := by
      intro X Y hX hY
      rw [show Y = hermFn hY.1 id from (hermFn_eq_spectral hY.1).symm,
        trace_mul_hermFn_eigenbasis hX.1 hY.1 id]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (sq_nonneg _) (hX.eigenvalues_nonneg i)) (hY.eigenvalues_nonneg j)
    have h1 : 0 ≤ (((p : ℂ) • A) * (hermFn hW.1 Real.log - hermFn hpA.1 Real.log)).trace.re :=
      htr_nonneg hpA.posSemidef (Matrix.le_iff.mp hlog1)
    have h2 : 0 ≤ ((((1 - p : ℝ) : ℂ) • B) * (hermFn hW.1 Real.log - hermFn hqB.1 Real.log)).trace.re :=
      htr_nonneg hqB.posSemidef (Matrix.le_iff.mp hlog2)
    have hW_tr : (W * hermFn hW.1 Real.log).trace.re = -vnEntropy hW.posSemidef := by
      have h := relEntropy_eq_relEntropyPD hW hW
      unfold relEntropy relEntropyPD at h
      simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at h
      linarith
    have hA_tr : (A * hermFn hA.1 Real.log).trace.re = -vnEntropy hA.posSemidef := by
      have h := relEntropy_eq_relEntropyPD hA hA
      unfold relEntropy relEntropyPD at h
      simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at h
      linarith
    have hB_tr : (B * hermFn hB.1 Real.log).trace.re = -vnEntropy hB.posSemidef := by
      have h := relEntropy_eq_relEntropyPD hB hB
      unfold relEntropy relEntropyPD at h
      simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at h
      linarith
    have hlog_pA : (((p : ℂ) • A) * hermFn hpA.1 Real.log).trace.re =
        p * (-vnEntropy hA.posSemidef) + p * Real.log p := by
      rw [hermFn_log_smul_pos hA hp0, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hA_tr,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.trace_smul, smul_eq_mul,
        hAt, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hlog_qB : ((((1 - p : ℝ) : ℂ) • B) * hermFn hqB.1 Real.log).trace.re =
        (1 - p) * (-vnEntropy hB.posSemidef) + (1 - p) * Real.log (1 - p) := by
      rw [hermFn_log_smul_pos hB (by linarith), Matrix.mul_add, Matrix.trace_add, Complex.add_re,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hB_tr,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.trace_smul, smul_eq_mul,
        hBt, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsum : (((p : ℂ) • A) * hermFn hW.1 Real.log).trace.re +
        ((((1 - p : ℝ) : ℂ) • B) * hermFn hW.1 Real.log).trace.re = -vnEntropy hW.posSemidef := by
      rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul]
      exact hW_tr
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hlog_pA] at h1
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hlog_qB] at h2
    have hbin : binEntropy p = -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
      unfold binEntropy xlogx
      simp [not_le.mpr hp0, not_le.mpr (sub_pos.mpr hp1)]
    linarith
  -- Pass from `PosDef` to `PosSemidef` via `tendsto_vnEntropy_mix_id`!
  let seqL : ℕ → ℝ := fun r =>
    let ε : ℝ := ((r : ℝ) + 2)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : 0 < 1 - ε := by dsimp only [ε]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith
    vnEntropy ((posSemidef_smul_nonneg hω (le_of_lt hε1)).add
      (posDef_smul_real Matrix.PosDef.one (div_pos hε0 hd)).posSemidef)
  let seqR : ℕ → ℝ := fun r =>
    let ε : ℝ := ((r : ℝ) + 2)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : 0 < 1 - ε := by dsimp only [ε]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith
    p * vnEntropy ((posSemidef_smul_nonneg hρ₁ (le_of_lt hε1)).add
      (posDef_smul_real Matrix.PosDef.one (div_pos hε0 hd)).posSemidef) +
    (1 - p) * vnEntropy ((posSemidef_smul_nonneg hρ₂ (le_of_lt hε1)).add
      (posDef_smul_real Matrix.PosDef.one (div_pos hε0 hd)).posSemidef) + binEntropy p
  have hle : ∀ r : ℕ, seqL r ≤ seqR r := by
    intro r
    let ε : ℝ := ((r : ℝ) + 2)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : 0 < 1 - ε := by dsimp only [ε]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith
    let A := ((1 - ε : ℝ) : ℂ) • ρ₁ + ((ε / d : ℝ) : ℂ) • (1 : Matrix n n ℂ)
    let B := ((1 - ε : ℝ) : ℂ) • ρ₂ + ((ε / d : ℝ) : ℂ) • (1 : Matrix n n ℂ)
    have hA_pd : A.PosDef := by
      have h1 := posSemidef_smul_nonneg hρ₁ (le_of_lt hε1)
      have h2 := posDef_smul_real (Matrix.PosDef.one (n := n)) (div_pos hε0 hd)
      rw [Matrix.posDef_iff_dotProduct_mulVec] at h2 ⊢; rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h1
      refine ⟨h1.1.add h2.1, fun x hx => ?_⟩
      rw [Matrix.add_mulVec, dotProduct_add]; exact add_pos_of_nonneg_of_pos (h1.2 x) (h2.2 hx)
    have hB_pd : B.PosDef := by
      have h1 := posSemidef_smul_nonneg hρ₂ (le_of_lt hε1)
      have h2 := posDef_smul_real (Matrix.PosDef.one (n := n)) (div_pos hε0 hd)
      rw [Matrix.posDef_iff_dotProduct_mulVec] at h2 ⊢; rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h1
      refine ⟨h1.1.add h2.1, fun x hx => ?_⟩
      rw [Matrix.add_mulVec, dotProduct_add]; exact add_pos_of_nonneg_of_pos (h1.2 x) (h2.2 hx)
    have hAt : A.trace = 1 := by
      simp only [A, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr₁, Matrix.trace_one, mul_one]
      have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd
      have : ((ε / d : ℝ) : ℂ) * (Fintype.card n : ℂ) = (ε : ℂ) := by
        dsimp only [d]; push_cast; field_simp [hd_ne]
      rw [this]; push_cast; ring
    have hBt : B.trace = 1 := by
      simp only [B, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr₂, Matrix.trace_one, mul_one]
      have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd
      have : ((ε / d : ℝ) : ℂ) * (Fintype.card n : ℂ) = (ε : ℂ) := by
        dsimp only [d]; push_cast; field_simp [hd_ne]
      rw [this]; push_cast; ring
    have hmix_eq : (p : ℂ) • A + ((1 - p : ℝ) : ℂ) • B =
        ((1 - ε : ℝ) : ℂ) • ω + ((ε / d : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j; simp only [A, B, ω, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    have hstep := hPD hA_pd hB_pd hAt hBt
    have heqL := vnEntropy_congr ((posDef_smul_real hA_pd hp0).add (posDef_smul_real hB_pd (by linarith))).posSemidef
      ((posSemidef_smul_nonneg hω (le_of_lt hε1)).add (posDef_smul_real Matrix.PosDef.one (div_pos hε0 hd)).posSemidef)
      hmix_eq
    dsimp only [seqL, seqR]; linarith
  have hL : Tendsto seqL atTop (𝓝 (vnEntropy hω)) := tendsto_vnEntropy_mix_id hω
  have hR : Tendsto seqR atTop (𝓝 (p * vnEntropy hρ₁ + (1 - p) * vnEntropy hρ₂ + binEntropy p)) :=
    ((tendsto_const_nhds.mul (tendsto_vnEntropy_mix_id hρ₁)).add
      (tendsto_const_nhds.mul (tendsto_vnEntropy_mix_id hρ₂))).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto' hL hR hle

/-- Concavity of von Neumann entropy: `p S(ρ₁) + (1 - p) S(ρ₂) ≤ S(p ρ₁ + (1 - p) ρ₂)`. -/
private lemma vnEntropy_concave [Nonempty n] {ρ₁ ρ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (htr₁ : ρ₁.trace = 1) (htr₂ : ρ₂.trace = 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let ω := (p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂
    have hω : ω.PosSemidef := (posSemidef_smul_nonneg hρ₁ (le_of_lt hp0)).add
      (posSemidef_smul_nonneg hρ₂ (by linarith))
    p * vnEntropy hρ₁ + (1 - p) * vnEntropy hρ₂ ≤ vnEntropy hω := by
  intro ω hω
  let d : ℝ := (Fintype.card n : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  -- For `PosDef` matrices, `p D(A ‖ W) + (1-p) D(B ‖ W) ≥ 0` (by Klein's inequality)!
  have hPD : ∀ {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef),
      A.trace = 1 → B.trace = 1 →
      let W := (p : ℂ) • A + ((1 - p : ℝ) : ℂ) • B
      have hW : W.PosDef := (posDef_smul_real hA hp0).add (posDef_smul_real hB (by linarith))
      p * vnEntropy hA.posSemidef + (1 - p) * vnEntropy hB.posSemidef ≤ vnEntropy hW.posSemidef := by
    intro A B hA hB hAt hBt W hW
    have hWt : W.trace = 1 := by
      simp only [W, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hAt, hBt, mul_one]; push_cast; ring
    have hk1 := relEntropyPD_klein hA hW
    have hk2 := relEntropyPD_klein hB hW
    rw [hAt, hWt, Complex.one_re] at hk1
    rw [hBt, hWt, Complex.one_re] at hk2
    rw [← relEntropy_eq_relEntropyPD hA hW, relEntropy] at hk1
    rw [← relEntropy_eq_relEntropyPD hB hW, relEntropy] at hk2
    have hW_tr : (W * hermFn hW.1 Real.log).trace.re = -vnEntropy hW.posSemidef := by
      have h := relEntropy_eq_relEntropyPD hW hW
      unfold relEntropy relEntropyPD at h
      simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at h
      linarith
    have hcomb : p * (A * hermFn hW.1 Real.log).trace.re + (1 - p) * (B * hermFn hW.1 Real.log).trace.re =
        -vnEntropy hW.posSemidef := by
      have hlin : ((p : ℂ) • A * hermFn hW.1 Real.log + ((1 - p : ℝ) : ℂ) • B * hermFn hW.1 Real.log).trace.re =
          (W * hermFn hW.1 Real.log).trace.re := by rw [← Matrix.add_mul]
      rw [Matrix.trace_add, Complex.add_re, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im,
        zero_mul, zero_mul, sub_zero, sub_zero] at hlin
      linarith [hlin, hW_tr]
    have h1 := mul_nonneg (le_of_lt hp0) (show 0 ≤ -vnEntropy hA.posSemidef - (A * hermFn hW.1 Real.log).trace.re by linarith)
    have h2 := mul_nonneg (show 0 ≤ 1 - p by linarith) (show 0 ≤ -vnEntropy hB.posSemidef - (B * hermFn hW.1 Real.log).trace.re by linarith)
    linarith
  -- Pass `ε → 0⁺`:
  let seqL : ℕ → ℝ := fun r =>
    let ε : ℝ := ((r : ℝ) + 2)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : 0 < 1 - ε := by dsimp only [ε]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith
    p * vnEntropy ((posSemidef_smul_nonneg hρ₁ (le_of_lt hε1)).add (posDef_smul_real Matrix.PosDef.one (div_pos hε0 hd)).posSemidef) +
    (1 - p) * vnEntropy ((posSemidef_smul_nonneg hρ₂ (le_of_lt hε1)).add (posDef_smul_real Matrix.PosDef.one (div_pos hε0 hd)).posSemidef)
  let seqR : ℕ → ℝ := fun r =>
    let ε : ℝ := ((r : ℝ) + 2)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : 0 < 1 - ε := by dsimp only [ε]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith
    vnEntropy ((posSemidef_smul_nonneg hω (le_of_lt hε1)).add (posDef_smul_real Matrix.PosDef.one (div_pos hε0 hd)).posSemidef)
  have hle : ∀ r : ℕ, seqL r ≤ seqR r := by
    intro r
    let ε : ℝ := ((r : ℝ) + 2)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : 0 < 1 - ε := by dsimp only [ε]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith
    let A := ((1 - ε : ℝ) : ℂ) • ρ₁ + ((ε / d : ℝ) : ℂ) • (1 : Matrix n n ℂ)
    let B := ((1 - ε : ℝ) : ℂ) • ρ₂ + ((ε / d : ℝ) : ℂ) • (1 : Matrix n n ℂ)
    have hA_pd : A.PosDef := by
      have h1 := posSemidef_smul_nonneg hρ₁ (le_of_lt hε1)
      have h2 := posDef_smul_real (Matrix.PosDef.one (n := n)) (div_pos hε0 hd)
      rw [Matrix.posDef_iff_dotProduct_mulVec] at h2 ⊢; rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h1
      refine ⟨h1.1.add h2.1, fun x hx => ?_⟩
      rw [Matrix.add_mulVec, dotProduct_add]; exact add_pos_of_nonneg_of_pos (h1.2 x) (h2.2 hx)
    have hB_pd : B.PosDef := by
      have h1 := posSemidef_smul_nonneg hρ₂ (le_of_lt hε1)
      have h2 := posDef_smul_real (Matrix.PosDef.one (n := n)) (div_pos hε0 hd)
      rw [Matrix.posDef_iff_dotProduct_mulVec] at h2 ⊢; rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h1
      refine ⟨h1.1.add h2.1, fun x hx => ?_⟩
      rw [Matrix.add_mulVec, dotProduct_add]; exact add_pos_of_nonneg_of_pos (h1.2 x) (h2.2 hx)
    have hAt : A.trace = 1 := by
      simp only [A, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr₁, Matrix.trace_one, mul_one]
      have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd
      have : ((ε / d : ℝ) : ℂ) * (Fintype.card n : ℂ) = (ε : ℂ) := by dsimp only [d]; push_cast; field_simp [hd_ne]
      rw [this]; push_cast; ring
    have hBt : B.trace = 1 := by
      simp only [B, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr₂, Matrix.trace_one, mul_one]
      have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd
      have : ((ε / d : ℝ) : ℂ) * (Fintype.card n : ℂ) = (ε : ℂ) := by dsimp only [d]; push_cast; field_simp [hd_ne]
      rw [this]; push_cast; ring
    have hmix_eq : (p : ℂ) • A + ((1 - p : ℝ) : ℂ) • B =
        ((1 - ε : ℝ) : ℂ) • ω + ((ε / d : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j; simp only [A, B, ω, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    have hstep := hPD hA_pd hB_pd hAt hBt
    have heqR := vnEntropy_congr ((posDef_smul_real hA_pd hp0).add (posDef_smul_real hB_pd (by linarith))).posSemidef
      ((posSemidef_smul_nonneg hω (le_of_lt hε1)).add (posDef_smul_real Matrix.PosDef.one (div_pos hε0 hd)).posSemidef)
      hmix_eq
    dsimp only [seqL, seqR]; linarith
  have hL : Tendsto seqL atTop (𝓝 (p * vnEntropy hρ₁ + (1 - p) * vnEntropy hρ₂)) :=
    (tendsto_const_nhds.mul (tendsto_vnEntropy_mix_id hρ₁)).add
      (tendsto_const_nhds.mul (tendsto_vnEntropy_mix_id hρ₂))
  have hR : Tendsto seqR atTop (𝓝 (vnEntropy hω)) := tendsto_vnEntropy_mix_id hω
  exact le_of_tendsto_of_tendsto' hL hR hle

private def matBlock2 {ι : Type*} (p : ℝ) (X₁ X₂ : Matrix ι ι ℂ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  Matrix.of fun q1 q2 =>
    if q1.2 = q2.2 then (if q1.2 then ((1 - p : ℝ) : ℂ) * X₂ q1.1 q2.1 else (p : ℂ) * X₁ q1.1 q2.1) else 0

private lemma posSemidef_matBlock2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.PosSemidef) (hX₂ : X₂.PosSemidef) :
    (matBlock2 p X₁ X₂).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.conjTranspose_apply, matBlock2, Matrix.of_apply]
    by_cases hb : b₁ = b₂
    · subst hb; cases b₁ <;> simp only [ite_true, Bool.false_eq_true, ite_false, Complex.star_def,
        map_mul, Complex.conj_ofReal]
      · have h1 := congrFun (congrFun hX₁.1.eq a₁) a₂
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at h1
        rw [h1]
      · have h2 := congrFun (congrFun hX₂.1.eq a₁) a₂
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at h2
        rw [h2]
    · rw [if_neg (Ne.symm hb), if_neg hb, star_zero]
  · intro x
    have hsplit : star x ⬝ᵥ matBlock2 p X₁ X₂ *ᵥ x =
        (p : ℂ) * (star (fun a => x (a, false)) ⬝ᵥ X₁ *ᵥ (fun a => x (a, false))) +
        ((1 - p : ℝ) : ℂ) * (star (fun a => x (a, true)) ⬝ᵥ X₂ *ᵥ (fun a => x (a, true))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type_right,
        Fintype.sum_bool, matBlock2, Matrix.of_apply, ite_true, Bool.false_eq_true,
        Bool.true_eq_false, ite_false, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
        Finset.mul_sum]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
      · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
    rw [hsplit]
    exact add_nonneg
      (mul_nonneg (Complex.zero_le_real.mpr (le_of_lt hp0))
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hX₁).2 _))
      (mul_nonneg (Complex.zero_le_real.mpr (by linarith))
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hX₂).2 _))

private lemma vnEntropy_matBlock2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.PosSemidef) (hX₂ : X₂.PosSemidef) (h1 : X₁.trace = 1) (h2 : X₂.trace = 1)
    (hM : (matBlock2 p X₁ X₂).PosSemidef) :
    vnEntropy hM = p * vnEntropy hX₁ + (1 - p) * vnEntropy hX₂ + binEntropy p := by
  let U₁ : Matrix ι ι ℂ := hX₁.1.eigenvectorUnitary
  let U₂ : Matrix ι ι ℂ := hX₂.1.eigenvectorUnitary
  let U : Matrix (ι × Bool) (ι × Bool) ℂ := Matrix.of fun q1 q2 =>
    if q1.2 = q2.2 then (if q1.2 then U₂ q1.1 q2.1 else U₁ q1.1 q2.1) else 0
  have hU : U ∈ Matrix.unitaryGroup (ι × Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fintype.sum_prod_type_right, Fintype.sum_bool, U, Matrix.of_apply, Prod.mk.injEq]
    cases b₁ <;> cases b₂ <;> simp only [ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false,
      zero_mul, mul_zero, star_zero, add_zero, zero_add, and_true, and_false, Finset.sum_const_zero]
    · have := congrFun (congrFun (unitaryGroup_mul_conjTranspose hX₁.1.eigenvectorUnitary.2) i₁) i₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U₁] using this
    · have := congrFun (congrFun (unitaryGroup_mul_conjTranspose hX₂.1.eigenvectorUnitary.2) i₁) i₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U₂] using this
  let d : ι × Bool → ℝ := fun q => if q.2 then (1 - p) * hX₂.1.eigenvalues q.1 else p * hX₁.1.eigenvalues q.1
  have hdiag : matBlock2 p X₁ X₂ = U * Matrix.diagonal (fun q => (d q : ℂ)) * Uᴴ := by
    have hX₁_sp := herm_eq_spectral_conj hX₁.1
    have hX₂_sp := herm_eq_spectral_conj hX₂.1
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    simp only [matBlock2, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type_right, Fintype.sum_bool, U, d,
      Prod.mk.injEq]
    cases b₁ <;> cases b₂ <;> simp only [ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false,
      and_true, and_false, zero_mul, mul_zero, star_zero, add_zero, zero_add, Finset.sum_const_zero]
    · have h := congrFun (congrFun hX₁_sp i₁) i₂
      rw [h]; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Finset.mul_sum, Finset.sum_mul, U₁, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      by_cases hlk : l = k
      · subst hlk; simp; ring
      · simp [hlk]
    · have h := congrFun (congrFun hX₂_sp i₁) i₂
      rw [h]; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Finset.mul_sum, Finset.sum_mul, U₂, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      by_cases hlk : l = k
      · subst hlk; simp; ring
      · simp [hlk]
  rw [vnEntropy_eq_of_unitary_diag hM hU d hdiag, Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]
  have hxlog_mul : ∀ {c x : ℝ}, 0 < c → 0 ≤ x → xlogx (c * x) = c * xlogx x + x * (c * Real.log c) := by
    intro c x hc hx
    by_cases hx0 : x = 0
    · subst hx0; simp [xlogx]
    · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      simp only [xlogx, not_le.mpr (mul_pos hc hpos), not_le.mpr hpos, ite_false,
        Real.log_mul (ne_of_gt hc) (ne_of_gt hpos)]
      ring
  have hsum1 : ∑ i : ι, xlogx (d (i, false)) = p * (-vnEntropy hX₁) + p * Real.log p := by
    have htr : ∑ i : ι, hX₁.1.eigenvalues i = 1 := by
      rw [← trace_re_eq_sum_eigenvalues hX₁.1, h1, Complex.one_re]
    have hd_eq : ∀ i : ι, d (i, false) = p * hX₁.1.eigenvalues i := fun _ => rfl
    simp_rw [hd_eq]
    have hpt : ∀ i : ι, xlogx (p * hX₁.1.eigenvalues i) =
        p * xlogx (hX₁.1.eigenvalues i) + hX₁.1.eigenvalues i * (p * Real.log p) := fun i =>
      hxlog_mul hp0 (hX₁.eigenvalues_nonneg i)
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, htr, one_mul]
    unfold vnEntropy; ring
  have hsum2 : ∑ i : ι, xlogx (d (i, true)) = (1 - p) * (-vnEntropy hX₂) + (1 - p) * Real.log (1 - p) := by
    have htr : ∑ i : ι, hX₂.1.eigenvalues i = 1 := by
      rw [← trace_re_eq_sum_eigenvalues hX₂.1, h2, Complex.one_re]
    have hd_eq : ∀ i : ι, d (i, true) = (1 - p) * hX₂.1.eigenvalues i := fun _ => rfl
    simp_rw [hd_eq]
    have hpt : ∀ i : ι, xlogx ((1 - p) * hX₂.1.eigenvalues i) =
        (1 - p) * xlogx (hX₂.1.eigenvalues i) + hX₂.1.eigenvalues i * ((1 - p) * Real.log (1 - p)) := fun i =>
      hxlog_mul (by linarith) (hX₂.eigenvalues_nonneg i)
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, htr, one_mul]
    unfold vnEntropy; ring
  have hbin : binEntropy p = -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
    unfold binEntropy xlogx; simp [not_le.mpr hp0, not_le.mpr (sub_pos.mpr hp1)]
  rw [hsum1, hsum2, hbin]; ring

/-- Concavity of conditional entropy `S(A|B)`: from SSA on the classical-quantum state
`p |0⟩⟨0| ⊗ ρ₁ + (1 - p) |1⟩⟨1| ⊗ ρ₂`. -/
private lemma condEntropy_concave [Nonempty n] [Nonempty m]
    {ρ₁ ρ₂ : Matrix (n × m) (n × m) ℂ} (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (htr₁ : ρ₁.trace = 1) (htr₂ : ρ₂.trace = 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let ω := (p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂
    have hω : ω.PosSemidef := (posSemidef_smul_nonneg hρ₁ (le_of_lt hp0)).add
      (posSemidef_smul_nonneg hρ₂ (by linarith))
    p * condEntropy hρ₁ + (1 - p) * condEntropy hρ₂ ≤ condEntropy hω := by
  intro ω hω
  let Ω : Matrix ((n × m) × Bool) ((n × m) × Bool) ℂ := matBlock2 p ρ₁ ρ₂
  have hΩ : Ω.PosSemidef := posSemidef_matBlock2 hp0 hp1 hρ₁ hρ₂
  have hssa := strong_subadditivity hΩ
  have hΩ_AB : matPtrace2 Ω = ω := by
    ext a₁ a₂; simp only [matPtrace2, Ω, matBlock2, ω, Fintype.sum_bool, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; simp [add_comm]
  have hΩ_B : matPtrace1 (matPtrace2 Ω) = matPtrace1 ω := by rw [hΩ_AB]
  have hΩ_BX : matPtrace1 (matReindex (Equiv.prodAssoc n m Bool).symm Ω) =
      matBlock2 p (matPtrace1 ρ₁) (matPtrace1 ρ₂) := by
    ext ⟨j₁, b₁⟩ ⟨j₂, b₂⟩
    simp only [matPtrace1, matReindex, matBlock2, Matrix.of_apply, Equiv.prodAssoc_symm_apply, Ω]
    by_cases hb : b₁ = b₂
    · subst hb; cases b₁ <;> simp [Finset.mul_sum]
    · simp [hb]
  have hE_top := vnEntropy_matBlock2 hp0 hp1 hρ₁ hρ₂ htr₁ htr₂ hΩ
  have hE_AB : vnEntropy (posSemidef_matPtrace2 hΩ) = vnEntropy hω := vnEntropy_congr _ hω hΩ_AB
  have hE_B : vnEntropy (posSemidef_matPtrace1 (posSemidef_matPtrace2 hΩ)) =
      vnEntropy (posSemidef_matPtrace1 hω) := vnEntropy_congr _ _ hΩ_B
  have htr₁B : (matPtrace1 ρ₁).trace = 1 := by rw [trace_matPtrace1, htr₁]
  have htr₂B : (matPtrace1 ρ₂).trace = 1 := by rw [trace_matPtrace1, htr₂]
  have hBX_psd : (matBlock2 p (matPtrace1 ρ₁) (matPtrace1 ρ₂)).PosSemidef :=
    posSemidef_matBlock2 hp0 hp1 (posSemidef_matPtrace1 hρ₁) (posSemidef_matPtrace1 hρ₂)
  have hE_BX := vnEntropy_matBlock2 hp0 hp1 (posSemidef_matPtrace1 hρ₁) (posSemidef_matPtrace1 hρ₂)
    htr₁B htr₂B hBX_psd
  have hE_BX' : vnEntropy (posSemidef_matPtrace1 (matReindex_posSemidef (Equiv.prodAssoc n m Bool).symm hΩ)) =
      p * vnEntropy (posSemidef_matPtrace1 hρ₁) + (1 - p) * vnEntropy (posSemidef_matPtrace1 hρ₂) + binEntropy p := by
    rw [vnEntropy_congr _ hBX_psd hΩ_BX, hE_BX]
  dsimp only at hssa
  unfold condEntropy
  linarith [hssa, hE_top, hE_AB, hE_B, hE_BX']

/-- Range bound `|S(A|B)_τ| ≤ log |A|` for any bipartite density matrix `τ` on `n × m`. -/
lemma abs_condEntropy_le_log_card [Nonempty n] [Nonempty m]
    {τ : Matrix (n × m) (n × m) ℂ} (hτ : τ.PosSemidef) (htr : τ.trace = 1) :
    |condEntropy hτ| ≤ Real.log (Fintype.card n : ℝ) := by
  let dn : ℝ := (Fintype.card n : ℝ)
  let dm : ℝ := (Fintype.card m : ℝ)
  have hdn : 0 < dn := Nat.cast_pos.mpr Fintype.card_pos
  have hdm : 0 < dm := Nat.cast_pos.mpr Fintype.card_pos
  -- Pinching inequality: `τ ≤ |n| • (I_n ⊗ Tr_1 τ)` for any PSD bipartite `τ`!
  have hpinch : ∀ {X : Matrix (n × m) (n × m) ℂ}, X.PosSemidef →
      X ≤ (dn : ℂ) • matKron (1 : Matrix n n ℂ) (matPtrace1 X) := by
    intro X hX
    let S : Matrix (n × m) (n × m) ℂ := hermFn hX.1 Real.sqrt
    have hS : Sᴴ * S = X := by
      have hH : S.IsHermitian := hermFn_isHermitian hX.1 Real.sqrt
      rw [hH.eq, hermFn_mul]
      have h1 : hermFn hX.1 (fun x => Real.sqrt x * Real.sqrt x) = hermFn hX.1 id := by
        unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp [Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]
        · simp [hij]
      rw [h1, hermFn_eq_spectral]
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · change ((dn : ℂ) • matKron 1 (matPtrace1 X) - X)ᴴ = _
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        matKron_conjTranspose, Matrix.conjTranspose_one, (posSemidef_matPtrace1 hX).1.eq, hX.1.eq]
    · intro x
      -- Show `star x ⬝ᵥ X *ᵥ x ≤ dn * star x ⬝ᵥ (I ⊗ Tr_1 X) *ᵥ x`!
      rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      -- LHS = `∑ p, ‖(S *ᵥ x) p‖² = ∑ p, ‖∑ a, ∑ b, S p (a, b) * x (a, b)‖² ≤ dn * ∑ a, ∑ p, ‖∑ b, S p (a, b) * x (a, b)‖²`!
      have hX_re : (star x ⬝ᵥ X *ᵥ x) = ((∑ p : n × m, ‖(S *ᵥ x) p‖ ^ 2 : ℝ) : ℂ) := by
        rw [← hS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun p _ => star_mul_self_eq_norm_sq _
      have hdiag_re : ∀ a : n,
          ((∑ p : n × m, ‖∑ b : m, S p (a, b) * x (a, b)‖ ^ 2 : ℝ) : ℂ) =
          star (fun q : n × m => if q.1 = a then x q else 0) ⬝ᵥ X *ᵥ
            (fun q : n × m => if q.1 = a then x q else 0) := by
        intro a
        let xa : n × m → ℂ := fun q => if q.1 = a then x q else 0
        have hSxa : ∀ p : n × m, (S *ᵥ xa) p = ∑ b : m, S p (a, b) * x (a, b) := fun p => by
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, xa]
          rw [Finset.sum_eq_single a]
          · refine Finset.sum_congr rfl fun b _ => by simp
          · intro a' _ hne; apply Finset.sum_eq_zero; intro b _; simp [hne]
          · intro habs; exact absurd (Finset.mem_univ a) habs
        change _ = star xa ⬝ᵥ X *ᵥ xa
        rw [← hS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
        simp only [dotProduct, Pi.star_apply, hSxa, Complex.ofReal_sum, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun p _ => (star_mul_self_eq_norm_sq _).symm
      have hcs_real : ∑ p : n × m, ‖(S *ᵥ x) p‖ ^ 2 ≤
          dn * ∑ a : n, ∑ p : n × m, ‖∑ b : m, S p (a, b) * x (a, b)‖ ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        have hSxp : (S *ᵥ x) p = ∑ a : n, ∑ b : m, S p (a, b) * x (a, b) := by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        rw [hSxp]
        have h1 : ‖∑ a : n, ∑ b : m, S p (a, b) * x (a, b)‖ ≤ ∑ a : n, ‖∑ b : m, S p (a, b) * x (a, b)‖ :=
          norm_sum_le _ _
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
          (fun _ => (1 : ℝ)) (fun a => ‖∑ b : m, S p (a, b) * x (a, b)‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
        calc ‖∑ a : n, ∑ b : m, S p (a, b) * x (a, b)‖ ^ 2
            ≤ (∑ a : n, ‖∑ b : m, S p (a, b) * x (a, b)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ dn * ∑ a : n, ‖∑ b : m, S p (a, b) * x (a, b)‖ ^ 2 := h2
      -- And for each `a`, `X_{a,a} ≤ ∑_{a'} X_{a',a'} = matPtrace1 X`!
      have hblock_le : ∀ a : n,
          star (fun q : n × m => if q.1 = a then x q else 0) ⬝ᵥ X *ᵥ
            (fun q : n × m => if q.1 = a then x q else 0) ≤
          star (fun b : m => x (a, b)) ⬝ᵥ (matPtrace1 X) *ᵥ (fun b : m => x (a, b)) := by
        intro a
        rw [quadForm_matPtrace1]
        have hsingle := Finset.single_le_sum (s := Finset.univ)
          (f := fun a' : n => star (fun q : n × m => if q.1 = a' then x (a, q.2) else 0) ⬝ᵥ X *ᵥ
            (fun q : n × m => if q.1 = a' then x (a, q.2) else 0))
          (fun a' _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 _) (Finset.mem_univ a)
        have heq_a : (fun q : n × m => if q.1 = a then x (a, q.2) else 0) =
            (fun q : n × m => if q.1 = a then x q else 0) := by
          funext ⟨a', b⟩; by_cases h : a' = a <;> simp [h]
        dsimp only at hsingle; rwa [heq_a] at hsingle
      have hrhs_eq : star x ⬝ᵥ matKron (1 : Matrix n n ℂ) (matPtrace1 X) *ᵥ x =
          ∑ a : n, star (fun b : m => x (a, b)) ⬝ᵥ (matPtrace1 X) *ᵥ (fun b : m => x (a, b)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, matKron, Matrix.one_apply,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b₁ _ => ?_
        congr 1
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ hne; apply Finset.sum_eq_zero; intro b₂ _; simp [hne.symm]
        · intro habs; exact absurd (Finset.mem_univ a) habs
      rw [hX_re, hrhs_eq]
      have h1 : ((∑ p : n × m, ‖(S *ᵥ x) p‖ ^ 2 : ℝ) : ℂ) ≤
          (dn : ℂ) * ∑ a : n, star (fun q : n × m => if q.1 = a then x q else 0) ⬝ᵥ X *ᵥ
            (fun q : n × m => if q.1 = a then x q else 0) := by
        simp_rw [← hdiag_re, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
        exact Complex.real_le_real.mpr hcs_real
      have h2 : (dn : ℂ) * ∑ a : n, star (fun q : n × m => if q.1 = a then x q else 0) ⬝ᵥ X *ᵥ
            (fun q : n × m => if q.1 = a then x q else 0) ≤
          (dn : ℂ) * ∑ a : n, star (fun b : m => x (a, b)) ⬝ᵥ (matPtrace1 X) *ᵥ (fun b : m => x (a, b)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hblock_le a)
          (Complex.zero_le_real.mpr (le_of_lt hdn))
      exact le_trans h1 h2
  -- Prove both bounds `-log |n| ≤ S(A|B)_X ≤ log |n|` for positive definite density `X`:
  have hPD : ∀ {X : Matrix (n × m) (n × m) ℂ} (hX : X.PosDef), X.trace = 1 →
      -Real.log dn ≤ condEntropy hX.posSemidef ∧ condEntropy hX.posSemidef ≤ Real.log dn := by
    intro X hX hXt
    have hXB : (matPtrace1 X).PosDef := posDef_matPtrace1 hX
    have hXBt : (matPtrace1 X).trace = 1 := by rw [trace_matPtrace1, hXt]
    have hlog1 : hermFn (Matrix.PosDef.one (n := n)).1 Real.log = 0 := by
      have hdiag : (1 : Matrix n n ℂ) = 1 * Matrix.diagonal (fun _ : n => ((1 : ℝ) : ℂ)) * (1 : Matrix n n ℂ)ᴴ := by
        simp [Matrix.diagonal_one]
      rw [hermFn_eq_of_unitary_diag Matrix.isHermitian_one (Submonoid.one_mem _) _ hdiag Real.log]
      simp [Real.log_one]
    have hX_tr : (X * hermFn hX.1 Real.log).trace.re = -vnEntropy hX.posSemidef := by
      have h := relEntropy_eq_relEntropyPD hX hX
      unfold relEntropy relEntropyPD at h
      simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at h; linarith
    have hXB_tr : (matPtrace1 X * hermFn hXB.1 Real.log).trace.re = -vnEntropy hXB.posSemidef := by
      have h := relEntropy_eq_relEntropyPD hXB hXB
      unfold relEntropy relEntropyPD at h
      simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at h; linarith
    constructor
    · -- Lower bound via pinching `X ≤ dn • (I_n ⊗ X_B)` + `op_monotone_log`!
      have hR : ((dn : ℂ) • matKron (1 : Matrix n n ℂ) (matPtrace1 X)).PosDef :=
        posDef_smul_real (matKron_posDef Matrix.PosDef.one hXB) hdn
      have hlog_le := op_monotone_log hX hR (hpinch hX.posSemidef)
      have htr_nn : 0 ≤ (X * (hermFn hR.1 Real.log - hermFn hX.1 Real.log)).trace.re := by
        have hD := Matrix.le_iff.mp hlog_le
        rw [show hermFn hR.1 Real.log - hermFn hX.1 Real.log = hermFn hD.1 id from (hermFn_eq_spectral hD.1).symm,
          trace_mul_hermFn_eigenbasis hX.1 hD.1 id]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (sq_nonneg _) (hX.posSemidef.eigenvalues_nonneg i)) (hD.eigenvalues_nonneg j)
      have hlogR : hermFn hR.1 Real.log =
          matKron (1 : Matrix n n ℂ) (hermFn hXB.1 Real.log) + (Real.log dn : ℂ) • 1 := by
        rw [hermFn_log_smul_pos (matKron_posDef Matrix.PosDef.one hXB) hdn,
          matKron_hermFn_log Matrix.PosDef.one hXB, hlog1]
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [matKron]
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hlogR, Matrix.mul_add, Matrix.trace_add,
        Complex.add_re, trace_mul_matKron_right, hXB_tr, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul, hXt, mul_one, Complex.ofReal_re, hX_tr] at htr_nn
      unfold condEntropy; linarith
    · -- Upper bound via Klein's inequality `D(X ‖ (1/dn) I_n ⊗ X_B) ≥ 0`!
      have hR : (matKron (((dn⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ)) (matPtrace1 X)).PosDef :=
        matKron_posDef (posDef_smul_real Matrix.PosDef.one (inv_pos.mpr hdn)) hXB
      have hRt : (matKron (((dn⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ)) (matPtrace1 X)).trace = 1 := by
        rw [matKron_trace, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, hXBt, mul_one,
          Complex.ofReal_inv]
        have hd_ne : (dn : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hdn
        exact inv_mul_cancel₀ hd_ne
      have hkl := relEntropyPD_klein hX hR
      rw [hXt, hRt, Complex.one_re, ← relEntropy_eq_relEntropyPD hX hR, relEntropy] at hkl
      have hlogR : hermFn hR.1 Real.log =
          (-Real.log dn : ℂ) • (1 : Matrix (n × m) (n × m) ℂ) +
          matKron (1 : Matrix n n ℂ) (hermFn hXB.1 Real.log) := by
        rw [matKron_hermFn_log (posDef_smul_real Matrix.PosDef.one (inv_pos.mpr hdn)) hXB,
          hermFn_log_smul_pos Matrix.PosDef.one (inv_pos.mpr hdn), hlog1, zero_add,
          Real.log_inv, Complex.ofReal_neg, matKron_smul_left, matKron_one]
      rw [hlogR, Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul, hXt, mul_one, Complex.neg_re, Complex.ofReal_re,
        trace_mul_matKron_right, hXB_tr] at hkl
      unfold condEntropy; linarith
  -- Pass `ε → 0⁺` via `tendsto_vnEntropy_mix_id`!
  let dnm : ℝ := (Fintype.card (n × m) : ℝ)
  have hdnm : 0 < dnm := Nat.cast_pos.mpr Fintype.card_pos
  let seq : ℕ → ℝ := fun r =>
    let ε : ℝ := ((r : ℝ) + 2)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : 0 < 1 - ε := by dsimp only [ε]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith
    vnEntropy ((posSemidef_smul_nonneg hτ (le_of_lt hε1)).add (posDef_smul_real Matrix.PosDef.one (div_pos hε0 hdnm)).posSemidef) -
    vnEntropy ((posSemidef_smul_nonneg (posSemidef_matPtrace1 hτ) (le_of_lt hε1)).add
      (posDef_smul_real Matrix.PosDef.one (div_pos hε0 hdm)).posSemidef)
  have hbd : ∀ r : ℕ, -Real.log dn ≤ seq r ∧ seq r ≤ Real.log dn := by
    intro r
    let ε : ℝ := ((r : ℝ) + 2)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : 0 < 1 - ε := by dsimp only [ε]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith
    let X := ((1 - ε : ℝ) : ℂ) • τ + ((ε / dnm : ℝ) : ℂ) • (1 : Matrix (n × m) (n × m) ℂ)
    have hX_pd : X.PosDef := by
      have h1 := posSemidef_smul_nonneg hτ (le_of_lt hε1)
      have h2 := posDef_smul_real (Matrix.PosDef.one (n := n × m)) (div_pos hε0 hdnm)
      rw [Matrix.posDef_iff_dotProduct_mulVec] at h2 ⊢; rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h1
      refine ⟨h1.1.add h2.1, fun x hx => ?_⟩
      rw [Matrix.add_mulVec, dotProduct_add]; exact add_pos_of_nonneg_of_pos (h1.2 x) (h2.2 hx)
    have hXt : X.trace = 1 := by
      simp only [X, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr, Matrix.trace_one, mul_one]
      have hd_ne : (dnm : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hdnm
      have : ((ε / dnm : ℝ) : ℂ) * (Fintype.card (n × m) : ℂ) = (ε : ℂ) := by dsimp only [dnm]; push_cast; field_simp [hd_ne]
      rw [this]; push_cast; ring
    have hX1 : matPtrace1 X = ((1 - ε : ℝ) : ℂ) • matPtrace1 τ + ((ε / dm : ℝ) : ℂ) • 1 := by
      simp only [X, matPtrace1_add, matPtrace1_smul, matPtrace1_one, smul_smul]
      congr 2
      have hcard : dnm = dn * dm := by dsimp only [dnm, dn, dm]; rw [Fintype.card_prod]; push_cast; rfl
      exact_mod_cast (show ε / dnm * dn = ε / dm by rw [hcard]; field_simp [ne_of_gt hdn, ne_of_gt hdm])
    have heq : condEntropy hX_pd.posSemidef = seq r := by
      unfold condEntropy; dsimp only [seq]
      exact congrArg₂ (· - ·) (vnEntropy_congr _ _ rfl) (vnEntropy_congr _ _ hX1)
    rw [← heq]; exact hPD hX_pd hXt
  have htend : Tendsto seq atTop (𝓝 (condEntropy hτ)) :=
    (tendsto_vnEntropy_mix_id hτ).sub (tendsto_vnEntropy_mix_id (posSemidef_matPtrace1 hτ))
  rw [abs_le]
  exact ⟨ge_of_tendsto' htend (fun r => (hbd r).1), le_of_tendsto' htend (fun r => (hbd r).2)⟩

/-- Monotonicity of Winter's entropy remainder `g(t) = (1 + t) h₂(t / (1 + t))` on `[0, 1]`. -/
private lemma winter_binEntropy_mono {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε) :
    (1 + δ) * binEntropy (δ / (1 + δ)) ≤ (1 + ε) * binEntropy (ε / (1 + ε)) := by
  let g : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - xlogx t
  have hg_eq : ∀ t : ℝ, 0 ≤ t → (1 + t) * binEntropy (t / (1 + t)) = g t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [g, binEntropy, xlogx]
    · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have h1p : 0 < 1 + t := by linarith
      have h1m : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp [ne_of_gt h1p]; ring
      dsimp only [g]
      unfold binEntropy xlogx
      simp only [not_le.mpr (div_pos htp h1p), h1m, not_le.mpr (div_pos one_pos h1p), not_le.mpr htp,
        ite_false, Real.log_div (ne_of_gt htp) (ne_of_gt h1p), Real.log_div one_ne_zero (ne_of_gt h1p),
        Real.log_one, zero_sub]
      field_simp [ne_of_gt h1p]; ring
  rw [hg_eq δ hδ0, hg_eq ε (le_trans hδ0 hδε)]
  by_cases hde : δ = ε
  · rw [hde]
  have hlt : δ < ε := lt_of_le_of_ne hδε hde
  have hcont : ContinuousOn g (Set.Icc δ ε) := by
    refine ContinuousOn.sub ?_ continuous_xlogx.continuousOn
    refine ContinuousOn.mul (continuous_const.add continuous_id).continuousOn ?_
    exact Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
      (fun t ht => ne_of_gt (by linarith [ht.1]))
  have hderiv : ∀ t ∈ Set.Ioo δ ε, HasDerivAt g (Real.log (1 + t) - Real.log t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt hδ0 ht.1
    have h1t : 0 < 1 + t := by linarith
    have d1 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s)) (1 * Real.log (1 + t) + (1 + t) * (1 + t)⁻¹) t := by
      have hd : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
      have hl : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa [one_div] using hd.log (ne_of_gt h1t)
      convert hd.mul hl using 1; field_simp [ne_of_gt h1t]
    have d2 : HasDerivAt xlogx (1 * Real.log t + t * t⁻¹) t := by
      have heq : xlogx =ᶠ[𝓝 t] fun s => s * Real.log s := by
        filter_upwards [lt_mem_nhds ht0] with s hs
        simp [xlogx, not_le.mpr hs]
      have hd : HasDerivAt (fun s : ℝ => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_log (ne_of_gt ht0))
      exact hd.congr_of_eventuallyEq heq
    have hsub := d1.sub d2
    convert hsub using 1
    rw [mul_inv_cancel₀ (ne_of_gt h1t), mul_inv_cancel₀ (ne_of_gt ht0)]; ring
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc δ ε) hcont
    (fun t ht => (hderiv t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht' : t ∈ Set.Ioo δ ε := by simpa [interior_Icc] using ht
      rw [(hderiv t ht').deriv]
      have ht0 : 0 < t := lt_of_le_of_lt hδ0 ht'.1
      linarith [Real.log_le_log ht0 (by linarith : t ≤ 1 + t)])
  exact hmono (Set.left_mem_Icc.mpr hδε) (Set.right_mem_Icc.mpr hδε) hδε

/-- **Winter's Uniform Continuity Bound for Quantum Conditional Entropy** (Winter 2015, Lemma 2):
for bipartite density matrices `ρ, σ : Matrix (n × m) (n × m) ℂ` with `trNorm (ρ - σ) / 2 ≤ ε`,
`|S(A|B)_ρ - S(A|B)_σ| ≤ 2 ε log |A| + (1 + ε) h₂(ε / (1 + ε))`. -/
theorem winter_condEntropy_continuity [Nonempty n] [Nonempty m]
    {ρ σ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ_tr : ρ.trace = 1) (hσ_tr : σ.trace = 1)
    {ε : ℝ} (hε : trNorm (ρ - σ) / 2 ≤ ε) :
    |condEntropy hρ - condEntropy hσ| ≤
      2 * ε * Real.log (Fintype.card n : ℝ) + (1 + ε) * binEntropy (ε / (1 + ε)) := by
  -- Prove the one-sided inequality `condEntropy hσ - condEntropy hρ ≤ ...`, then symmetrize!
  suffices hone : ∀ {ρ σ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef),
      ρ.trace = 1 → σ.trace = 1 → trNorm (ρ - σ) / 2 ≤ ε →
      condEntropy hσ - condEntropy hρ ≤
        2 * ε * Real.log (Fintype.card n : ℝ) + (1 + ε) * binEntropy (ε / (1 + ε)) by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := hone hρ hσ hρ_tr hσ_tr hε; linarith
    · have htr_rev : trNorm (σ - ρ) / 2 ≤ ε := by
        have hneg : σ - ρ = (-1 : ℂ) • (ρ - σ) := by ext i j; simp
        rw [hneg, ← schattenNorm_one, schattenNorm_smul one_pos, schattenNorm_one, norm_neg,
          norm_one, one_mul]
        exact hε
      have h2 := hone hσ hρ hσ_tr hρ_tr htr_rev; linarith
  clear hρ hσ hρ_tr hσ_tr hε ρ σ
  intro ρ σ hρ hσ hρ_tr hσ_tr hε
  set δ : ℝ := trNorm (ρ - σ) / 2
  have hδ0 : 0 ≤ δ := div_nonneg (trNorm_nonneg _) zero_le_two
  have hε0 : 0 ≤ ε := le_trans hδ0 hε
  by_cases hδz : δ = 0
  · have htr0 : trNorm (ρ - σ) = 0 := by dsimp only [δ] at hδz; linarith
    have heq : ρ = σ := sub_eq_zero.mp ((trNorm_eq_zero_iff (ρ - σ)).mp htr0)
    have hce : condEntropy hσ = condEntropy hρ := by subst heq; rfl
    rw [hce, sub_self]
    have hlog_nn : 0 ≤ Real.log (Fintype.card n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := n)))
    have hbin_nn : 0 ≤ (1 + ε) * binEntropy (ε / (1 + ε)) := by
      have h0 := winter_binEntropy_mono le_rfl hε0
      have hlhs : (1 + (0 : ℝ)) * binEntropy ((0 : ℝ) / (1 + 0)) = 0 := by
        norm_num [binEntropy, xlogx]
      linarith
    nlinarith
  have hδp : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδz)
  -- Jordan decomposition of Hermitian `Δ = ρ - σ`:
  let Δ : Matrix (n × m) (n × m) ℂ := ρ - σ
  have hΔ_H : Δ.IsHermitian := hρ.1.sub hσ.1
  let U : Matrix (n × m) (n × m) ℂ := hΔ_H.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup (n × m) ℂ := hΔ_H.eigenvectorUnitary.2
  let lp : n × m → ℝ := fun i => max (hΔ_H.eigenvalues i) 0
  let lm : n × m → ℝ := fun i => max (-hΔ_H.eigenvalues i) 0
  have hsum_diff : ∑ i : n × m, (lp i - lm i) = 0 := by
    have hpt : ∀ i, lp i - lm i = hΔ_H.eigenvalues i := fun i => by
      dsimp only [lp, lm]; rcases le_total (hΔ_H.eigenvalues i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    simp_rw [hpt, ← trace_re_eq_sum_eigenvalues hΔ_H]
    simp [Δ, Matrix.trace_sub, hρ_tr, hσ_tr]
  have hsum_add : ∑ i : n × m, (lp i + lm i) = 2 * δ := by
    have hpt : ∀ i, lp i + lm i = |hΔ_H.eigenvalues i| := fun i => by
      dsimp only [lp, lm]; rcases le_total (hΔ_H.eigenvalues i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    simp_rw [hpt]
    have htr_abs : trNorm Δ = ∑ i : n × m, |hΔ_H.eigenvalues i| := by
      have hmatAbs : matAbs Δ = U * Matrix.diagonal (fun i => ((|hΔ_H.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
        have hpsd : (U * Matrix.diagonal (fun i => ((|hΔ_H.eigenvalues i| : ℝ) : ℂ)) * Uᴴ).PosSemidef := by
          have hD : (Matrix.diagonal (fun i => ((|hΔ_H.eigenvalues i| : ℝ) : ℂ))).PosSemidef := by
            rw [Matrix.posSemidef_diagonal_iff]; intro i; exact Complex.zero_le_real.mpr (abs_nonneg _)
          rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hD ⊢
          refine ⟨by change (U * _ * Uᴴ)ᴴ = _; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, hD.1.eq, Matrix.mul_assoc], fun x => ?_⟩
          have hsy : star (Uᴴ *ᵥ x) = star x ᵥ* U := by
            simp only [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← hsy]
          exact hD.2 (Uᴴ *ᵥ x)
        apply posSemidef_sqrt_unique hpsd (matAbs_posSemidef Δ)
        rw [matAbs_sq, hΔ_H.eq]
        conv_lhs => rw [herm_eq_spectral_conj hΔ_H]
        calc (U * Matrix.diagonal (fun i => (hΔ_H.eigenvalues i : ℂ)) * Uᴴ) *
              (U * Matrix.diagonal (fun i => (hΔ_H.eigenvalues i : ℂ)) * Uᴴ)
            = U * Matrix.diagonal (fun i => (hΔ_H.eigenvalues i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (hΔ_H.eigenvalues i : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => (hΔ_H.eigenvalues i : ℂ)) *
              Matrix.diagonal (fun i => (hΔ_H.eigenvalues i : ℂ))) * Uᴴ := by
              rw [unitaryGroup_conjTranspose_mul hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => ((|hΔ_H.eigenvalues i| : ℝ) : ℂ)) *
              Matrix.diagonal (fun i => ((|hΔ_H.eigenvalues i| : ℝ) : ℂ))) * Uᴴ := by
              congr 2; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              congr 1; funext i; exact_mod_cast (by rw [← sq, ← sq, sq_abs] : hΔ_H.eigenvalues i * hΔ_H.eigenvalues i = |hΔ_H.eigenvalues i| * |hΔ_H.eigenvalues i|)
          _ = U * Matrix.diagonal (fun i => ((|hΔ_H.eigenvalues i| : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => ((|hΔ_H.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
              rw [unitaryGroup_conjTranspose_mul hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      have htr_c : (trNorm Δ : ℂ) = ∑ i : n × m, ((|hΔ_H.eigenvalues i| : ℝ) : ℂ) := by
        rw [trNorm_eq_trace_matAbs, hmatAbs, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          unitaryGroup_conjTranspose_mul hU, Matrix.one_mul, Matrix.trace_diagonal]
      have hre := congrArg Complex.re htr_c
      simpa [Complex.re_sum] using hre
    dsimp only [δ]; linarith
  have hsum_lp : ∑ i : n × m, lp i = δ := by
    rw [Finset.sum_sub_distrib] at hsum_diff; rw [Finset.sum_add_distrib] at hsum_add; linarith
  have hsum_lm : ∑ i : n × m, lm i = δ := by
    rw [Finset.sum_sub_distrib] at hsum_diff; rw [Finset.sum_add_distrib] at hsum_add; linarith
  let τp : Matrix (n × m) (n × m) ℂ := ((δ⁻¹ : ℝ) : ℂ) • (U * Matrix.diagonal (fun i => (lp i : ℂ)) * Uᴴ)
  let τm : Matrix (n × m) (n × m) ℂ := ((δ⁻¹ : ℝ) : ℂ) • (U * Matrix.diagonal (fun i => (lm i : ℂ)) * Uᴴ)
  have hτ_psd : ∀ d : n × m → ℝ, (∀ i, 0 ≤ d i) →
      (((δ⁻¹ : ℝ) : ℂ) • (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ)).PosSemidef := by
    intro d hd
    apply posSemidef_smul_nonneg _ (inv_nonneg.mpr hδ0)
    have hD : (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro i; exact Complex.zero_le_real.mpr (hd i)
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hD ⊢
    refine ⟨by change (U * _ * Uᴴ)ᴴ = _; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hD.1.eq, Matrix.mul_assoc], fun x => ?_⟩
    have hsy : star (Uᴴ *ᵥ x) = star x ᵥ* U := by
      simp only [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hsy]
    exact hD.2 (Uᴴ *ᵥ x)
  have hτp : τp.PosSemidef := hτ_psd lp (fun i => le_max_right _ _)
  have hτm : τm.PosSemidef := hτ_psd lm (fun i => le_max_right _ _)
  have hτp_tr : τp.trace = 1 := by
    have htr_u : (U * Matrix.diagonal (fun i => (lp i : ℂ)) * Uᴴ).trace = (Matrix.diagonal (fun i => (lp i : ℂ))).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitaryGroup_conjTranspose_mul hU, Matrix.one_mul]
    rw [Matrix.trace_smul, smul_eq_mul, htr_u, Matrix.trace_diagonal, ← Complex.ofReal_sum, hsum_lp,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hδp), Complex.ofReal_one]
  have hτm_tr : τm.trace = 1 := by
    have htr_u : (U * Matrix.diagonal (fun i => (lm i : ℂ)) * Uᴴ).trace = (Matrix.diagonal (fun i => (lm i : ℂ))).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitaryGroup_conjTranspose_mul hU, Matrix.one_mul]
    rw [Matrix.trace_smul, smul_eq_mul, htr_u, Matrix.trace_diagonal, ← Complex.ofReal_sum, hsum_lm,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hδp), Complex.ofReal_one]
  have hdiff_eq : ρ - σ = (δ : ℂ) • (τp - τm) := by
    have h1 : (δ : ℂ) • (τp - τm) = U * Matrix.diagonal (fun i => ((lp i - lm i : ℝ) : ℂ)) * Uᴴ := by
      dsimp only [τp, τm]
      rw [← smul_sub, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hδp),
        Complex.ofReal_one, one_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> simp
    rw [h1]
    have hpt : (fun i => ((lp i - lm i : ℝ) : ℂ)) = fun i => (hΔ_H.eigenvalues i : ℂ) := by
      funext i; congr 1; dsimp only [lp, lm]
      rcases le_total (hΔ_H.eigenvalues i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    rw [hpt]; exact herm_eq_spectral_conj hΔ_H
  -- Midpoint `ω = (1 - p) ρ + p τm = (1 - p) σ + p τp` with `p = δ / (1 + δ)`:
  set p : ℝ := δ / (1 + δ)
  have hp0 : 0 < p := div_pos hδp (by linarith)
  have hp1 : p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hq0 : 0 ≤ 1 - p := by linarith
  have h1mp : 1 - p = 1 / (1 + δ) := by dsimp only [p]; field_simp [show 1 + δ ≠ 0 by linarith]; ring
  let ω₁ := ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • τm
  let ω₂ := ((1 - p : ℝ) : ℂ) • σ + (p : ℂ) • τp
  have hω_eq : ω₁ = ω₂ := by
    dsimp only [ω₁, ω₂]
    have hsub : ω₁ - ω₂ = ((1 - p : ℝ) : ℂ) • (ρ - σ) - (p : ℂ) • (τp - τm) := by
      simp only [ω₁, ω₂, smul_sub]; abel
    apply sub_eq_zero.mp
    rw [hsub, hdiff_eq, smul_smul]
    have hcoef : ((1 - p : ℝ) : ℂ) * (δ : ℂ) = (p : ℂ) := by
      exact_mod_cast (show (1 - p) * δ = p by rw [h1mp]; dsimp only [p]; field_simp [show 1 + δ ≠ 0 by linarith])
    rw [hcoef, sub_self]
  have hω₁ : ω₁.PosSemidef :=
    (posSemidef_smul_nonneg hρ hq0).add (posSemidef_smul_nonneg hτm (le_of_lt hp0))
  have hω₂ : ω₂.PosSemidef :=
    (posSemidef_smul_nonneg hσ hq0).add (posSemidef_smul_nonneg hτp (le_of_lt hp0))
  -- Lower bound on `condEntropy hω₂` by concavity (`condEntropy_concave`):
  have hlo := condEntropy_concave hτp hσ hτp_tr hσ_tr hp0 hp1
  have hlo_eq : (p : ℂ) • τp + ((1 - p : ℝ) : ℂ) • σ = ω₂ := add_comm _ _
  -- Upper bound on `condEntropy hω₁` by `vnEntropy_mix_le` on `AB` minus `vnEntropy_concave` on `B`:
  have hhi_AB := vnEntropy_mix_le hτm hρ hτm_tr hρ_tr hp0 hp1
  have hhi_B := vnEntropy_concave (posSemidef_matPtrace1 hτm) (posSemidef_matPtrace1 hρ)
    (by rw [trace_matPtrace1, hτm_tr]) (by rw [trace_matPtrace1, hρ_tr]) hp0 hp1
  have hhi_eq : (p : ℂ) • τm + ((1 - p : ℝ) : ℂ) • ρ = ω₁ := add_comm _ _
  have hhi_B_eq : (p : ℂ) • matPtrace1 τm + ((1 - p : ℝ) : ℂ) • matPtrace1 ρ = matPtrace1 ω₁ := by
    rw [← matPtrace1_smul, ← matPtrace1_smul, ← matPtrace1_add, hhi_eq]
  have hce_eq : condEntropy hω₁ = condEntropy hω₂ := by
    unfold condEntropy
    rw [vnEntropy_congr hω₁ hω₂ hω_eq, vnEntropy_congr (posSemidef_matPtrace1 hω₁) (posSemidef_matPtrace1 hω₂)
      (congrArg matPtrace1 hω_eq)]
  have hlo' : p * condEntropy hτp + (1 - p) * condEntropy hσ ≤ condEntropy hω₂ := by
    dsimp only at hlo
    have hlo_psd : ((p : ℂ) • τp + ((1 - p : ℝ) : ℂ) • σ).PosSemidef :=
      (posSemidef_smul_nonneg hτp (le_of_lt hp0)).add (posSemidef_smul_nonneg hσ hq0)
    have hc : condEntropy hlo_psd = condEntropy hω₂ := by
      unfold condEntropy
      rw [vnEntropy_congr hlo_psd hω₂ hlo_eq,
        vnEntropy_congr (posSemidef_matPtrace1 hlo_psd) (posSemidef_matPtrace1 hω₂) (congrArg matPtrace1 hlo_eq)]
    linarith
  have hhi' : condEntropy hω₁ ≤ p * condEntropy hτm + (1 - p) * condEntropy hρ + binEntropy p := by
    dsimp only at hhi_AB hhi_B
    have h1 := vnEntropy_congr ((posSemidef_smul_nonneg hτm (le_of_lt hp0)).add (posSemidef_smul_nonneg hρ hq0))
      hω₁ hhi_eq
    have h2 := vnEntropy_congr ((posSemidef_smul_nonneg (posSemidef_matPtrace1 hτm) (le_of_lt hp0)).add
      (posSemidef_smul_nonneg (posSemidef_matPtrace1 hρ) hq0)) (posSemidef_matPtrace1 hω₁) hhi_B_eq
    unfold condEntropy at *
    linarith
  have hcomb : (1 - p) * (condEntropy hσ - condEntropy hρ) ≤
      p * (condEntropy hτm - condEntropy hτp) + binEntropy p := by linarith
  -- Multiply by `1 + δ > 0`, apply `abs_condEntropy_le_log_card` and `winter_binEntropy_mono`:
  have h1d : 0 < 1 + δ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt h1d)
  have h1 : (1 + δ) * ((1 - p) * (condEntropy hσ - condEntropy hρ)) = condEntropy hσ - condEntropy hρ := by
    rw [h1mp]; field_simp [ne_of_gt h1d]
  have h2 : (1 + δ) * (p * (condEntropy hτm - condEntropy hτp) + binEntropy p) =
      δ * (condEntropy hτm - condEntropy hτp) + (1 + δ) * binEntropy (δ / (1 + δ)) := by
    dsimp only [p]; field_simp [ne_of_gt h1d]
  rw [h1, h2] at hmul
  have hbd_p := abs_le.mp (abs_condEntropy_le_log_card hτp hτp_tr)
  have hbd_m := abs_le.mp (abs_condEntropy_le_log_card hτm hτm_tr)
  have hdiff_bd : condEntropy hτm - condEntropy hτp ≤ 2 * Real.log (Fintype.card n : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (Fintype.card n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := n)))
  have hmono_bin := winter_binEntropy_mono hδ0 hε
  calc condEntropy hσ - condEntropy hρ
      ≤ δ * (condEntropy hτm - condEntropy hτp) + (1 + δ) * binEntropy (δ / (1 + δ)) := hmul
    _ ≤ δ * (2 * Real.log (Fintype.card n : ℝ)) + (1 + ε) * binEntropy (ε / (1 + ε)) :=
        add_le_add (mul_le_mul_of_nonneg_left hdiff_bd hδ0) hmono_bin
    _ ≤ ε * (2 * Real.log (Fintype.card n : ℝ)) + (1 + ε) * binEntropy (ε / (1 + ε)) :=
        add_le_add (mul_le_mul_of_nonneg_right hε (show 0 ≤ 2 * Real.log (Fintype.card n : ℝ) by linarith)) le_rfl
    _ = 2 * ε * Real.log (Fintype.card n : ℝ) + (1 + ε) * binEntropy (ε / (1 + ε)) := by ring

end CkgGap

