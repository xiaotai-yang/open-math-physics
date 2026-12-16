/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from the user-supplied CkgGap project, CkgGap/Core/MatrixAnalysis.lean.
Modified by Codex for Gibbs. Changes include imports, the Lean 4.29.1 API,
computability annotations and explicit typeclass parameters. See NOTICE.md.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Complex.Hadamard

/-!
# Matrix Analysis Toolkit (Part 1)

This file provides:
- Operator norm (`opNorm`) and Hilbert–Schmidt norm (`matHsNorm`) on `Matrix m n ℂ`.
- Functional calculus (`hermFn`) for Hermitian matrices via `Matrix.IsHermitian.spectral_theorem`.
- Identification `NormedSpace.exp A = hermFn hA Real.exp` for Hermitian `A`.
- Operator monotonicity of `√·`, operator antitonicity of `·⁻¹`, isometry compression
  `(Vᴴ A V)⁻¹ ≤ Vᴴ A⁻¹ V`, and operator convexity of `·⁻¹`.
-/

open scoped Matrix ComplexOrder MatrixOrder

namespace CkgGap

/-! ### Operator Norm (localized `Matrix.Norms.L2Operator` scope to avoid topology diamonds) -/

section L2Op

open scoped Matrix.Norms.L2Operator

/-- Operator norm (spectral / `ℓ² → ℓ²` norm) on `Matrix m n ℂ`. -/
noncomputable def opNorm {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ℝ := ‖A‖

lemma opNorm_nonneg {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : 0 ≤ opNorm A := norm_nonneg A

lemma opNorm_conjTranspose {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNorm Aᴴ = opNorm A :=
  Matrix.l2_opNorm_conjTranspose A

lemma opNorm_mul_le {m n k : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (A : Matrix m n ℂ) (B : Matrix n k ℂ) :
    opNorm (A * B) ≤ opNorm A * opNorm B :=
  Matrix.l2_opNorm_mul A B

lemma opNorm_add_le {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : opNorm (A + B) ≤ opNorm A + opNorm B :=
  norm_add_le A B

lemma opNorm_sub_le {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : opNorm (A - B) ≤ opNorm A + opNorm B :=
  norm_sub_le A B

lemma opNorm_smul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (c : ℂ) (A : Matrix m n ℂ) : opNorm (c • A) = ‖c‖ * opNorm A :=
  norm_smul c A

lemma opNorm_zero {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    opNorm (0 : Matrix m n ℂ) = 0 :=
  norm_zero

lemma opNorm_conjTranspose_mul_self {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    opNorm (Aᴴ * A) = opNorm A * opNorm A :=
  Matrix.l2_opNorm_conjTranspose_mul_self A

lemma opNorm_diagonal {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℂ) :
    opNorm (Matrix.diagonal v) = ‖v‖ :=
  Matrix.l2_opNorm_diagonal v

lemma opNorm_mulVec_le {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ opNorm A * ‖v‖ :=
  Matrix.l2_opNorm_mulVec A v

end L2Op

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

lemma unitaryGroup_conjTranspose {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

lemma unitaryGroup_conjTranspose_mul {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU

lemma unitaryGroup_mul_conjTranspose {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU

lemma opNorm_one [Nonempty n] : opNorm (1 : Matrix n n ℂ) = 1 := by
  have h1 : (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [h1, opNorm_diagonal, Pi.norm_def]
  simp [Finset.sup_const Finset.univ_nonempty]

lemma opNorm_unitary {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) [Nonempty n] :
    opNorm U = 1 := by
  have hsq : opNorm U * opNorm U = 1 := by
    rw [← opNorm_conjTranspose_mul_self, unitaryGroup_conjTranspose_mul hU, opNorm_one]
  have hnn : 0 ≤ opNorm U := opNorm_nonneg U
  nlinarith

lemma opNorm_mul_unitary_right {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (A : Matrix m n ℂ) : opNorm (A * U) = opNorm A := by
  by_cases hn : Nonempty n
  · have hUinv : U * Uᴴ = 1 := unitaryGroup_mul_conjTranspose hU
    have h1 : opNorm (A * U) ≤ opNorm A := by
      calc opNorm (A * U) ≤ opNorm A * opNorm U := opNorm_mul_le A U
        _ = opNorm A * 1 := by rw [opNorm_unitary hU]
        _ = opNorm A := mul_one _
    have h2 : opNorm A ≤ opNorm (A * U) := by
      calc opNorm A = opNorm ((A * U) * Uᴴ) := by rw [Matrix.mul_assoc, hUinv, Matrix.mul_one]
        _ ≤ opNorm (A * U) * opNorm Uᴴ := opNorm_mul_le _ _
        _ = opNorm (A * U) * 1 := by rw [opNorm_unitary (unitaryGroup_conjTranspose hU)]
        _ = opNorm (A * U) := mul_one _
    exact le_antisymm h1 h2
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hA : A = 0 := by ext i j; exact (IsEmpty.false j).elim
    rw [hA, Matrix.zero_mul]

lemma opNorm_mul_unitary_left {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (A : Matrix m n ℂ) : opNorm (U * A) = opNorm A := by
  rw [← opNorm_conjTranspose, Matrix.conjTranspose_mul,
    opNorm_mul_unitary_right (unitaryGroup_conjTranspose hU), opNorm_conjTranspose]

/-! ### Hilbert–Schmidt Inner Product and Norm -/

/-- Hilbert–Schmidt inner product `⟨A, B⟩_HS = Tr(Aᴴ B)` on `Matrix m n ℂ`. -/
noncomputable def matInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) : ℂ :=
  (Aᴴ * B).trace

/-- Squared Hilbert–Schmidt norm `‖A‖₂² = Re Tr(Aᴴ A)`. -/
noncomputable def matHsNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  (matInner A A).re

/-- Hilbert–Schmidt norm `‖A‖₂ = √(Re Tr(Aᴴ A))`. -/
noncomputable def matHsNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (matHsNormSq A)

lemma matHsNormSq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    matHsNormSq A = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  simp only [matHsNormSq, matInner, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma matHsNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ matHsNormSq A := by
  rw [matHsNormSq_eq_sum]
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma matHsNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ matHsNorm A := Real.sqrt_nonneg _

lemma matHsNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    matHsNorm A ^ 2 = matHsNormSq A :=
  Real.sq_sqrt (matHsNormSq_nonneg A)

lemma matHsNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    matHsNorm Aᴴ = matHsNorm A := by
  unfold matHsNorm
  congr 1
  rw [matHsNormSq_eq_sum, matHsNormSq_eq_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp [Matrix.conjTranspose_apply]

omit [DecidableEq n] in
lemma matHsNorm_mul_unitary_left {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (A : Matrix m n ℂ) : matHsNorm (U * A) = matHsNorm A := by
  unfold matHsNorm matHsNormSq matInner
  have h1 : (U * A)ᴴ * (U * A) = Aᴴ * ((Uᴴ * U) * A) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h1, unitaryGroup_conjTranspose_mul hU, Matrix.one_mul]

omit [DecidableEq m] in
lemma matHsNorm_mul_unitary_right {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (A : Matrix m n ℂ) : matHsNorm (A * U) = matHsNorm A := by
  rw [← matHsNorm_conjTranspose, Matrix.conjTranspose_mul,
    matHsNorm_mul_unitary_left (unitaryGroup_conjTranspose hU), matHsNorm_conjTranspose]

lemma matHsNorm_mul_le_opNorm_mul_hsNorm {m n k : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℂ) (B : Matrix n k ℂ) :
    matHsNorm (A * B) ≤ opNorm A * matHsNorm B := by
  rw [← sq_le_sq₀ (matHsNorm_nonneg _) (mul_nonneg (opNorm_nonneg _) (matHsNorm_nonneg _)),
    mul_pow, matHsNorm_sq, matHsNorm_sq, matHsNormSq_eq_sum, matHsNormSq_eq_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => ‖(A * B) i j‖ ^ 2)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => ‖B i j‖ ^ 2)]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let v : EuclideanSpace ℂ n := WithLp.toLp 2 (fun i => B i j)
  have hmv := opNorm_mulVec_le A v
  have hnorm_v : ‖v‖ ^ 2 = ∑ i : n, ‖B i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hnorm_Av : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 = ∑ i : m, ‖(A * B) i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl; intro i _
    congr 2
  rw [← hnorm_Av, ← hnorm_v]
  calc ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2
      ≤ (opNorm A * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmv 2
    _ = opNorm A ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2

lemma matHsNorm_mul_le_hsNorm_mul_opNorm {m n k : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℂ) (B : Matrix n k ℂ) :
    matHsNorm (A * B) ≤ matHsNorm A * opNorm B := by
  calc matHsNorm (A * B) = matHsNorm ((A * B)ᴴ) := (matHsNorm_conjTranspose _).symm
    _ = matHsNorm (Bᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ ≤ opNorm Bᴴ * matHsNorm Aᴴ := matHsNorm_mul_le_opNorm_mul_hsNorm Bᴴ Aᴴ
    _ = matHsNorm A * opNorm B := by rw [opNorm_conjTranspose, matHsNorm_conjTranspose, mul_comm]

lemma norm_trace_mul_le_hsNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    ‖(A * B).trace‖ ≤ matHsNorm A * matHsNorm B := by
  have hsum : (A * B).trace = ∑ p : m × n, A p.1 p.2 * B p.2 p.1 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [hsum]
  have h1 : ‖∑ p : m × n, A p.1 p.2 * B p.2 p.1‖ ≤ ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum; intro p _; rw [norm_mul]
  refine le_trans h1 ?_
  rw [← sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg (matHsNorm_nonneg _) (matHsNorm_nonneg _)), mul_pow, matHsNorm_sq, matHsNorm_sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
    (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)
  refine le_trans hcs ?_
  rw [matHsNormSq_eq_sum, matHsNormSq_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => ‖B j i‖ ^ 2)]

/-! ### Functional Calculus Helpers for Hermitian Matrices -/

/-- Apply a real function `f : ℝ → ℝ` to a Hermitian matrix `A` via spectral diagonalization. -/
noncomputable def hermFn {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
    (star hA.eigenvectorUnitary : Matrix n n ℂ)

lemma hermFn_eq_spectral {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hermFn hA id = A := by
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  simpa [hermFn, Function.comp_def] using hs.symm

lemma hermFn_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hermFn hA f).IsHermitian := by
  change (hermFn hA f)ᴴ = hermFn hA f
  unfold hermFn
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have h1 : ((star hA.eigenvectorUnitary : Matrix n n ℂ))ᴴ = (hA.eigenvectorUnitary : Matrix n n ℂ) := by
    change ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ)ᴴ = _
    exact Matrix.conjTranspose_conjTranspose _
  have h2 : ((hA.eigenvectorUnitary : Matrix n n ℂ))ᴴ = (star hA.eigenvectorUnitary : Matrix n n ℂ) := rfl
  rw [h1, h2, Matrix.diagonal_conjTranspose]
  have hd : Matrix.diagonal (star fun i => (f (hA.eigenvalues i) : ℂ)) =
      Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) := by
    ext i j; simp [Matrix.diagonal_apply]
  rw [hd]

lemma hermFn_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFn hA f * hermFn hA g = hermFn hA (fun x => f x * g x) := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let Ustar : Matrix n n ℂ := star hA.eigenvectorUnitary
  let D₁ := Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ))
  let D₂ := Matrix.diagonal (fun i => (g (hA.eigenvalues i) : ℂ))
  have hU : Ustar * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  calc (U * D₁ * Ustar) * (U * D₂ * Ustar)
      = U * (D₁ * ((Ustar * U) * D₂)) * Ustar := by simp only [Matrix.mul_assoc]
    _ = U * (D₁ * D₂) * Ustar := by rw [hU, Matrix.one_mul]
    _ = hermFn hA (fun x => f x * g x) := by
        rw [Matrix.diagonal_mul_diagonal]
        unfold hermFn
        congr 2; ext i j; simp only [Matrix.diagonal_apply]; split_ifs <;> simp

lemma hermFn_one {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hermFn hA (fun _ => 1) = 1 := by
  unfold hermFn
  have hdiag : Matrix.diagonal (fun (_ : n) => ((1 : ℝ) : ℂ)) = 1 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hA.eigenvectorUnitary

lemma hermFn_trace {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hermFn hA f).trace = ∑ i : n, (f (hA.eigenvalues i) : ℂ) := by
  unfold hermFn
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self hA.eigenvectorUnitary, Matrix.one_mul,
    Matrix.trace_diagonal]

lemma hermFn_posSemidef {A : Matrix n n ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (hermFn hA f).PosSemidef := by
  let g : ℝ → ℝ := fun x => Real.sqrt (max 0 (f x))
  have hEq : hermFn hA f = (hermFn hA g)ᴴ * hermFn hA g := by
    rw [(hermFn_isHermitian hA g).eq, hermFn_mul]
    unfold hermFn
    congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      have hnn := hf i
      simp only [g, max_eq_right hnn, Real.mul_self_sqrt hnn]
    · rfl
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma hermFn_posDef {A : Matrix n n ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 < f (hA.eigenvalues i)) : (hermFn hA f).PosDef := by
  have hpsd := hermFn_posSemidef hA (fun i => le_of_lt (hf i))
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.1, ?_⟩
  intro x hx
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let y : n → ℂ := Uᴴ *ᵥ x
  have hy : y ≠ 0 := by
    intro h0
    apply hx
    have hUUh : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    calc x = (1 : Matrix n n ℂ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (U * Uᴴ) *ᵥ x := by rw [hUUh]
      _ = U *ᵥ y := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hquad : star x ⬝ᵥ (hermFn hA f *ᵥ x) =
      ∑ i : n, ((f (hA.eigenvalues i) : ℝ) : ℂ) * (‖y i‖ ^ 2 : ℂ) := by
    change star x ⬝ᵥ ((U * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ) *ᵥ x) = _
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hstar : star y = star x ᵥ* U := by
      change star (Uᴴ *ᵥ x) = star x ᵥ* U
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [← hstar]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    apply Finset.sum_congr rfl; intro i _
    rw [Complex.star_def, mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hquad]
  have hreal : (∑ i : n, ((f (hA.eigenvalues i) : ℝ) : ℂ) * (‖y i‖ ^ 2 : ℂ)) =
      ((∑ i : n, f (hA.eigenvalues i) * ‖y i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, y i₀ ≠ 0 := Function.ne_iff.mp hy
  have hpos : 0 < ∑ i : n, f (hA.eigenvalues i) * ‖y i‖ ^ 2 :=
    Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hf i)) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ _, mul_pos (hf i₀) (pow_pos (norm_pos_iff.mpr hi₀) 2)⟩
  exact Complex.zero_lt_real.mpr hpos

lemma hermFn_opNorm {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    opNorm (hermFn hA f) = ‖fun i : n => (f (hA.eigenvalues i) : ℂ)‖ := by
  unfold hermFn
  have hU1 : (hA.eigenvectorUnitary : Matrix n n ℂ) ∈ Matrix.unitaryGroup n ℂ :=
    hA.eigenvectorUnitary.2
  have hU2 : (star hA.eigenvectorUnitary : Matrix n n ℂ) ∈ Matrix.unitaryGroup n ℂ :=
    unitaryGroup_conjTranspose hU1
  rw [opNorm_mul_unitary_right hU2, opNorm_mul_unitary_left hU1, opNorm_diagonal]

lemma hermFn_exp_eq_normedExp {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    NormedSpace.exp A = hermFn hA Real.exp := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let Uinv : Matrix n n ℂ := star hA.eigenvectorUnitary
  have hU1 : U * Uinv = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU2 : Uinv * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let u : (Matrix n n ℂ)ˣ := ⟨U, Uinv, hU1, hU2⟩
  have hAeq : A = (u : Matrix n n ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    simpa [hermFn, u, U, Uinv] using (hermFn_eq_spectral hA).symm
  have hconj := Matrix.exp_units_conj u (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)))
  calc NormedSpace.exp A
      = NormedSpace.exp ((u : Matrix n n ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
          ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) := by conv_lhs => rw [hAeq]
    _ = (u : Matrix n n ℂ) * NormedSpace.exp (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) *
          ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := hconj
    _ = U * Matrix.diagonal (fun i => (Real.exp (hA.eigenvalues i) : ℂ)) * Uinv := by
        rw [Matrix.exp_diagonal]
        congr 2; ext i j; simp only [Matrix.diagonal_apply]
        split_ifs <;> simp [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
    _ = hermFn hA Real.exp := rfl

/-! ### Operator Monotonicity of Square Root and Operator Convexity of Inverse -/

/-- Operator monotonicity of `√·` on positive definite matrices: if `0 < A ≤ B`, then `√A ≤ √B`. -/
theorem op_monotone_sqrt_posDef {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    hermFn hA.1 Real.sqrt ≤ hermFn hB.1 Real.sqrt := by
  let sA := hermFn hA.1 Real.sqrt
  let sB := hermFn hB.1 Real.sqrt
  have hsA_pd : sA.PosDef := hermFn_posDef hA.1 (fun i => Real.sqrt_pos.mpr (hA.eigenvalues_pos i))
  have hsB_pd : sB.PosDef := hermFn_posDef hB.1 (fun i => Real.sqrt_pos.mpr (hB.eigenvalues_pos i))
  have hsA_sq : sA * sA = A := by
    rw [hermFn_mul]
    have hEq : hermFn hA.1 (fun x => Real.sqrt x * Real.sqrt x) = hermFn hA.1 id := by
      unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij; simp [Real.mul_self_sqrt (le_of_lt (hA.eigenvalues_pos i))]
      · rfl
    rw [hEq, hermFn_eq_spectral]
  have hsB_sq : sB * sB = B := by
    rw [hermFn_mul]
    have hEq : hermFn hB.1 (fun x => Real.sqrt x * Real.sqrt x) = hermFn hB.1 id := by
      unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij; simp [Real.mul_self_sqrt (le_of_lt (hB.eigenvalues_pos i))]
      · rfl
    rw [hEq, hermFn_eq_spectral]
  let X := sB - sA
  have hX : X.IsHermitian := hsB_pd.1.sub hsA_pd.1
  rw [Matrix.le_iff]
  change X.PosSemidef
  rw [hX.posSemidef_iff_eigenvalues_nonneg]
  intro i
  change (0 : ℝ) ≤ hX.eigenvalues i
  set lam := hX.eigenvalues i
  let v : n → ℂ := hX.eigenvectorBasis i
  have hv_ne : v ≠ 0 := by
    intro h0
    have hnorm := hX.eigenvectorBasis.orthonormal.1 i
    have : ‖hX.eigenvectorBasis i‖ = 0 := by
      rw [EuclideanSpace.norm_eq]
      simp [v, h0]
    linarith
  have hXv : X *ᵥ v = (lam : ℂ) • v := by
    simpa [v, lam] using hX.mulVec_eigenvectorBasis i
  have hid : X * sB + sA * X = B - A := by
    simp only [X, Matrix.sub_mul, Matrix.mul_sub, hsA_sq, hsB_sq]
    abel
  have hge0 : 0 ≤ (star v ⬝ᵥ ((B - A) *ᵥ v)).re := (Matrix.le_iff.mp hAB).re_dotProduct_nonneg v
  have hcalc : star v ⬝ᵥ ((B - A) *ᵥ v) =
      (lam : ℂ) * (star v ⬝ᵥ (sB *ᵥ v) + star v ⬝ᵥ (sA *ᵥ v)) := by
    rw [← hid, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : star v ⬝ᵥ (X *ᵥ (sB *ᵥ v)) = (lam : ℂ) * (star v ⬝ᵥ (sB *ᵥ v)) := by
      rw [Matrix.dotProduct_mulVec]
      have hvec : star v ᵥ* X = (lam : ℂ) • star v := by
        have := congrArg star hXv
        rw [Matrix.star_mulVec, hX.eq] at this
        simpa [Pi.star_def] using this
      rw [hvec, smul_dotProduct, smul_eq_mul]
    have h2 : star v ⬝ᵥ (sA *ᵥ (X *ᵥ v)) = (lam : ℂ) * (star v ⬝ᵥ (sA *ᵥ v)) := by
      rw [hXv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [h1, h2, mul_add]
  have hpos_sum : 0 < (star v ⬝ᵥ (sB *ᵥ v)).re + (star v ⬝ᵥ (sA *ᵥ v)).re :=
    add_pos (hsB_pd.re_dotProduct_pos hv_ne) (hsA_pd.re_dotProduct_pos hv_ne)
  have hre : (star v ⬝ᵥ ((B - A) *ᵥ v)).re =
      lam * ((star v ⬝ᵥ (sB *ᵥ v)).re + (star v ⬝ᵥ (sA *ᵥ v)).re) := by
    rw [hcalc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re]
  rw [hre] at hge0
  nlinarith

/-- Positive definite inverse satisfies `A * hermFn hA (·⁻¹) = 1`. -/
lemma hermFn_inv_mul {A : Matrix n n ℂ} (hA : A.PosDef) :
    A * hermFn hA.1 (·⁻¹) = 1 := by
  have hEq : hermFn hA.1 id * hermFn hA.1 (·⁻¹) = 1 := by
    rw [hermFn_mul, ← hermFn_one hA.1]
    unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      have hne : hA.1.eigenvalues i ≠ 0 := ne_of_gt (hA.eigenvalues_pos i)
      simp [mul_inv_cancel₀ hne]
    · rfl
  rwa [hermFn_eq_spectral hA.1] at hEq

lemma mul_hermFn_inv {A : Matrix n n ℂ} (hA : A.PosDef) :
    hermFn hA.1 (·⁻¹) * A = 1 := by
  have hEq : hermFn hA.1 (·⁻¹) * hermFn hA.1 id = 1 := by
    rw [hermFn_mul, ← hermFn_one hA.1]
    unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      have hne : hA.1.eigenvalues i ≠ 0 := ne_of_gt (hA.eigenvalues_pos i)
      simp [inv_mul_cancel₀ hne]
    · rfl
  rwa [hermFn_eq_spectral hA.1] at hEq

/-- Helper: `hermFn hA f = 1` if `f` equals `1` on all eigenvalues of `A`. -/
lemma hermFn_eq_one_of_forall {A : Matrix n n ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, f (hA.eigenvalues i) = 1) : hermFn hA f = 1 := by
  rw [← hermFn_one hA]
  unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij; simp [hf i]
  · rfl

/-- Operator antitonicity of inversion: if `0 < A ≤ B`, then `B⁻¹ ≤ A⁻¹`. -/
theorem op_antitone_inv {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    hermFn hB.1 (·⁻¹) ≤ hermFn hA.1 (·⁻¹) := by
  let sA := hermFn hA.1 Real.sqrt
  let sAinv := hermFn hA.1 (fun x => (Real.sqrt x)⁻¹)
  have hne : ∀ i, Real.sqrt (hA.1.eigenvalues i) ≠ 0 := fun i =>
    ne_of_gt (Real.sqrt_pos.mpr (hA.eigenvalues_pos i))
  have hsA_inv1 : sA * sAinv = 1 := by
    rw [hermFn_mul]; exact hermFn_eq_one_of_forall hA.1 (fun i => mul_inv_cancel₀ (hne i))
  have hsA_inv2 : sAinv * sA = 1 := by
    rw [hermFn_mul]; exact hermFn_eq_one_of_forall hA.1 (fun i => inv_mul_cancel₀ (hne i))
  let M := sAinv * B * sAinv
  have hsAinv_h : sAinv.IsHermitian := hermFn_isHermitian hA.1 _
  have hM_ge_one : (1 : Matrix n n ℂ) ≤ M := by
    rw [Matrix.le_iff]
    have h1 : sAinv * A * sAinv = 1 := by
      have h1' : sAinv * hermFn hA.1 id * sAinv = 1 := by
        rw [hermFn_mul, hermFn_mul]
        apply hermFn_eq_one_of_forall hA.1; intro i
        have hpos := hA.eigenvalues_pos i
        have hi := hne i
        simp only [id_eq]
        field_simp [hi]
        exact (Real.sq_sqrt (le_of_lt hpos)).symm
      rwa [hermFn_eq_spectral hA.1] at h1'
    have hEq : M - 1 = sAinvᴴ * (B - A) * sAinv := by
      rw [hsAinv_h.eq, Matrix.mul_sub, Matrix.sub_mul, h1]
    rw [hEq]
    exact (Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same sAinv
  have hM_pd : M.PosDef := by
    have hM_eq : M = 1 + (M - 1) := by abel
    rw [hM_eq]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp hM_ge_one)
  have hMinv_le_one : hermFn hM_pd.1 (·⁻¹) ≤ 1 := by
    rw [Matrix.le_iff]
    have hEq : 1 - hermFn hM_pd.1 (·⁻¹) = hermFn hM_pd.1 (fun x => 1 - x⁻¹) := by
      rw [← hermFn_one hM_pd.1]
      unfold hermFn
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hEq]
    apply hermFn_posSemidef hM_pd.1
    intro i
    have heig : 1 ≤ hM_pd.1.eigenvalues i := by
      let v : n → ℂ := hM_pd.1.eigenvectorBasis i
      have hv_norm : (star v ⬝ᵥ v).re = 1 := by
        have h1 := EuclideanSpace.inner_eq_star_dotProduct (hM_pd.1.eigenvectorBasis i)
          (hM_pd.1.eigenvectorBasis i)
        have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hM_pd.1.eigenvectorBasis i)
        rw [hM_pd.1.eigenvectorBasis.orthonormal.1 i] at h2
        rw [h1, dotProduct_comm] at h2
        simpa [v] using congrArg Complex.re h2
      have hge := (Matrix.le_iff.mp hM_ge_one).re_dotProduct_nonneg v
      simp only [RCLike.re_to_complex, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
        Complex.sub_re] at hge
      have hMv : M *ᵥ v = (hM_pd.1.eigenvalues i : ℂ) • v := by
        simpa [v] using hM_pd.1.mulVec_eigenvectorBasis i
      rw [hMv, dotProduct_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hv_norm, mul_one] at hge
      linarith
    have : (hM_pd.1.eigenvalues i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ heig
    linarith
  have hMinv_eq : sAinv * hermFn hM_pd.1 (·⁻¹) * sAinv = hermFn hB.1 (·⁻¹) := by
    have hprod : B * (sAinv * hermFn hM_pd.1 (·⁻¹) * sAinv) = 1 := by
      calc B * (sAinv * hermFn hM_pd.1 (·⁻¹) * sAinv)
          = (sA * sAinv) * B * (sAinv * hermFn hM_pd.1 (·⁻¹) * sAinv) := by
            rw [hsA_inv1, Matrix.one_mul]
        _ = sA * ((sAinv * B * sAinv) * hermFn hM_pd.1 (·⁻¹)) * sAinv := by
            simp only [Matrix.mul_assoc]
        _ = sA * 1 * sAinv := by rw [hermFn_inv_mul hM_pd]
        _ = 1 := by rw [Matrix.mul_one, hsA_inv1]
    calc sAinv * hermFn hM_pd.1 (·⁻¹) * sAinv
        = (hermFn hB.1 (·⁻¹) * B) * (sAinv * hermFn hM_pd.1 (·⁻¹) * sAinv) := by
          rw [mul_hermFn_inv hB, Matrix.one_mul]
      _ = hermFn hB.1 (·⁻¹) * (B * (sAinv * hermFn hM_pd.1 (·⁻¹) * sAinv)) := by
          simp only [Matrix.mul_assoc]
      _ = hermFn hB.1 (·⁻¹) := by rw [hprod, Matrix.mul_one]
  rw [Matrix.le_iff]
  have hsAinv_sq : sAinv * sAinv = hermFn hA.1 (·⁻¹) := by
    rw [hermFn_mul]
    unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      have hpos := hA.eigenvalues_pos i
      congr 1
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hpos)]
    · rfl
  have hfinal : hermFn hA.1 (·⁻¹) - hermFn hB.1 (·⁻¹) =
      sAinvᴴ * (1 - hermFn hM_pd.1 (·⁻¹)) * sAinv := by
    rw [hsAinv_h.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hMinv_eq, hsAinv_sq]
  rw [hfinal]
  exact (Matrix.le_iff.mp hMinv_le_one).conjTranspose_mul_mul_same sAinv

omit [DecidableEq m] in
/-- Conjugating a positive definite matrix by an isometry preserves positive definiteness. -/
lemma posDef_conj_isometry {A : Matrix m m ℂ} (hA : A.PosDef)
    {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) : (Vᴴ * A * V).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · change (Vᴴ * A * V)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.1.eq, Matrix.mul_assoc]
  · intro x hx
    have hVx : V *ᵥ x ≠ 0 := by
      intro h0; apply hx
      calc x = (Vᴴ * V) *ᵥ x := by rw [hV, Matrix.one_mulVec]
        _ = Vᴴ *ᵥ (V *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hdot : star x ⬝ᵥ ((Vᴴ * A * V) *ᵥ x) = star (V *ᵥ x) ⬝ᵥ (A *ᵥ (V *ᵥ x)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [hdot]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hVx

/-- Isometry compression inequality for inverse (Schur complement):
if `V : Matrix m n ℂ` is an isometry (`Vᴴ * V = 1`) and `A : Matrix m m ℂ` is `PosDef`,
then `(Vᴴ * A * V)⁻¹ ≤ Vᴴ * A⁻¹ * V`. -/
theorem isometry_inv_le {A : Matrix m m ℂ} (hA : A.PosDef)
    {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) :
    hermFn (posDef_conj_isometry hA hV).1 (·⁻¹) ≤ Vᴴ * hermFn hA.1 (·⁻¹) * V := by
  have hVAV : (Vᴴ * A * V).PosDef := posDef_conj_isometry hA hV
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : (Vᴴ * hermFn hA.1 (·⁻¹) * V - hermFn hVAV.1 (·⁻¹)).IsHermitian := by
    apply Matrix.IsHermitian.sub
    · change (Vᴴ * hermFn hA.1 (·⁻¹) * V)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (hermFn_isHermitian hA.1 _).eq, Matrix.mul_assoc]
    · exact hermFn_isHermitian hVAV.1 _
  refine ⟨hH, ?_⟩
  intro x
  let sA := hermFn hA.1 Real.sqrt
  let sAinv := hermFn hA.1 (fun t => (Real.sqrt t)⁻¹)
  let Binv := hermFn hVAV.1 (·⁻¹)
  let y := Binv *ᵥ x
  let w : m → ℂ := sA *ᵥ (V *ᵥ y) - sAinv *ᵥ (V *ᵥ x)
  have hsA_h : sA.IsHermitian := hermFn_isHermitian hA.1 _
  have hsAinv_h : sAinv.IsHermitian := hermFn_isHermitian hA.1 _
  have hsA_sq : sA * sA = A := by
    rw [hermFn_mul]
    have hEq : hermFn hA.1 (fun t => Real.sqrt t * Real.sqrt t) = hermFn hA.1 id := by
      unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij; simp [Real.mul_self_sqrt (le_of_lt (hA.eigenvalues_pos i))]
      · rfl
    rw [hEq, hermFn_eq_spectral]
  have hsAinv_sq : sAinv * sAinv = hermFn hA.1 (·⁻¹) := by
    rw [hermFn_mul]; unfold hermFn; congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      congr 1
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (hA.eigenvalues_pos i))]
    · rfl
  have hne : ∀ i, Real.sqrt (hA.1.eigenvalues i) ≠ 0 := fun i =>
    ne_of_gt (Real.sqrt_pos.mpr (hA.eigenvalues_pos i))
  have hsA_sAinv : sA * sAinv = 1 := by
    rw [hermFn_mul]; exact hermFn_eq_one_of_forall hA.1 (fun i => mul_inv_cancel₀ (hne i))
  have hsAinv_sA : sAinv * sA = 1 := by
    rw [hermFn_mul]; exact hermFn_eq_one_of_forall hA.1 (fun i => inv_mul_cancel₀ (hne i))
  have hw_nonneg : 0 ≤ star w ⬝ᵥ w := by
    simp only [dotProduct, Pi.star_apply]
    exact Finset.sum_nonneg (fun i _ => by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _))
  have hconj_dot : ∀ (M : Matrix m m ℂ) (u₁ u₂ : n → ℂ),
      star (V *ᵥ u₁) ⬝ᵥ (M *ᵥ (V *ᵥ u₂)) = star u₁ ⬝ᵥ ((Vᴴ * M * V) *ᵥ u₂) := by
    intro M u₁ u₂
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec (star u₁), ← Matrix.star_mulVec]
  have hexpand : star w ⬝ᵥ w =
      star x ⬝ᵥ ((Vᴴ * hermFn hA.1 (·⁻¹) * V - Binv) *ᵥ x) := by
    have hdot1 : star (sA *ᵥ (V *ᵥ y)) ⬝ᵥ (sA *ᵥ (V *ᵥ y)) = star x ⬝ᵥ (Binv *ᵥ x) := by
      calc star (sA *ᵥ (V *ᵥ y)) ⬝ᵥ (sA *ᵥ (V *ᵥ y))
          = (star (V *ᵥ y) ᵥ* sA) ⬝ᵥ (sA *ᵥ (V *ᵥ y)) := by rw [Matrix.star_mulVec, hsA_h.eq]
        _ = star (V *ᵥ y) ⬝ᵥ (sA *ᵥ (sA *ᵥ (V *ᵥ y))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star (V *ᵥ y) ⬝ᵥ ((sA * sA) *ᵥ (V *ᵥ y)) := by rw [Matrix.mulVec_mulVec (M := sA)]
        _ = star (V *ᵥ y) ⬝ᵥ (A *ᵥ (V *ᵥ y)) := by rw [hsA_sq]
        _ = star y ⬝ᵥ ((Vᴴ * A * V) *ᵥ y) := hconj_dot A y y
        _ = star y ⬝ᵥ (((Vᴴ * A * V) * Binv) *ᵥ x) := by
            change star y ⬝ᵥ ((Vᴴ * A * V) *ᵥ (Binv *ᵥ x)) = _
            rw [Matrix.mulVec_mulVec]
        _ = star y ⬝ᵥ x := by rw [hermFn_inv_mul hVAV, Matrix.one_mulVec]
        _ = (star x ᵥ* Binv) ⬝ᵥ x := by
            change star (Binv *ᵥ x) ⬝ᵥ x = _
            rw [Matrix.star_mulVec, (hermFn_isHermitian hVAV.1 _).eq]
        _ = star x ⬝ᵥ (Binv *ᵥ x) := (Matrix.dotProduct_mulVec _ _ _).symm
    have hdot2 : star (sAinv *ᵥ (V *ᵥ x)) ⬝ᵥ (sAinv *ᵥ (V *ᵥ x)) =
        star x ⬝ᵥ ((Vᴴ * hermFn hA.1 (·⁻¹) * V) *ᵥ x) := by
      calc star (sAinv *ᵥ (V *ᵥ x)) ⬝ᵥ (sAinv *ᵥ (V *ᵥ x))
          = (star (V *ᵥ x) ᵥ* sAinv) ⬝ᵥ (sAinv *ᵥ (V *ᵥ x)) := by
            rw [Matrix.star_mulVec, hsAinv_h.eq]
        _ = star (V *ᵥ x) ⬝ᵥ (sAinv *ᵥ (sAinv *ᵥ (V *ᵥ x))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star (V *ᵥ x) ⬝ᵥ ((sAinv * sAinv) *ᵥ (V *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
        _ = star (V *ᵥ x) ⬝ᵥ (hermFn hA.1 (·⁻¹) *ᵥ (V *ᵥ x)) := by rw [hsAinv_sq]
        _ = star x ⬝ᵥ ((Vᴴ * hermFn hA.1 (·⁻¹) * V) *ᵥ x) := hconj_dot _ x x
    have hdot3 : star (sA *ᵥ (V *ᵥ y)) ⬝ᵥ (sAinv *ᵥ (V *ᵥ x)) = star x ⬝ᵥ (Binv *ᵥ x) := by
      calc star (sA *ᵥ (V *ᵥ y)) ⬝ᵥ (sAinv *ᵥ (V *ᵥ x))
          = (star (V *ᵥ y) ᵥ* sA) ⬝ᵥ (sAinv *ᵥ (V *ᵥ x)) := by rw [Matrix.star_mulVec, hsA_h.eq]
        _ = star (V *ᵥ y) ⬝ᵥ (sA *ᵥ (sAinv *ᵥ (V *ᵥ x))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star (V *ᵥ y) ⬝ᵥ ((sA * sAinv) *ᵥ (V *ᵥ x)) := by rw [Matrix.mulVec_mulVec (M := sA)]
        _ = (star y ᵥ* Vᴴ) ⬝ᵥ (V *ᵥ x) := by
            rw [hsA_sAinv, Matrix.one_mulVec, Matrix.star_mulVec]
        _ = star y ⬝ᵥ (Vᴴ *ᵥ (V *ᵥ x)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star y ⬝ᵥ ((Vᴴ * V) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = star (Binv *ᵥ x) ⬝ᵥ x := by rw [hV, Matrix.one_mulVec]
        _ = (star x ᵥ* Binv) ⬝ᵥ x := by
            rw [Matrix.star_mulVec, (hermFn_isHermitian hVAV.1 _).eq]
        _ = star x ⬝ᵥ (Binv *ᵥ x) := (Matrix.dotProduct_mulVec _ _ _).symm
    have hdot4 : star (sAinv *ᵥ (V *ᵥ x)) ⬝ᵥ (sA *ᵥ (V *ᵥ y)) = star x ⬝ᵥ (Binv *ᵥ x) := by
      calc star (sAinv *ᵥ (V *ᵥ x)) ⬝ᵥ (sA *ᵥ (V *ᵥ y))
          = (star (V *ᵥ x) ᵥ* sAinv) ⬝ᵥ (sA *ᵥ (V *ᵥ y)) := by rw [Matrix.star_mulVec, hsAinv_h.eq]
        _ = star (V *ᵥ x) ⬝ᵥ (sAinv *ᵥ (sA *ᵥ (V *ᵥ y))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star (V *ᵥ x) ⬝ᵥ ((sAinv * sA) *ᵥ (V *ᵥ y)) := by rw [Matrix.mulVec_mulVec]
        _ = (star x ᵥ* Vᴴ) ⬝ᵥ (V *ᵥ y) := by
            rw [hsAinv_sA, Matrix.one_mulVec, Matrix.star_mulVec]
        _ = star x ⬝ᵥ (Vᴴ *ᵥ (V *ᵥ y)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star x ⬝ᵥ ((Vᴴ * V) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = star x ⬝ᵥ (Binv *ᵥ x) := by rw [hV, Matrix.one_mulVec]
    simp only [w, star_sub, sub_dotProduct, dotProduct_sub, hdot1, hdot2, hdot3, hdot4,
      Matrix.sub_mulVec]
    ring
  rw [← hexpand]
  exact hw_nonneg

omit [DecidableEq n] [DecidableEq m] in
lemma posDef_fromBlocks_zero {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · change (Matrix.fromBlocks A 0 0 B)ᴴ = _
    simp [Matrix.fromBlocks_conjTranspose, hA.1.eq, hB.1.eq]
  · intro x hx
    let x₁ : n → ℂ := fun i => x (Sum.inl i)
    let x₂ : m → ℂ := fun j => x (Sum.inr j)
    have hdot : star x ⬝ᵥ ((Matrix.fromBlocks A 0 0 B) *ᵥ x) =
        star x₁ ⬝ᵥ (A *ᵥ x₁) + star x₂ ⬝ᵥ (B *ᵥ x₂) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        zero_add, x₁, x₂]
    rw [hdot]
    have hne : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
      by_contra h
      push Not at h
      apply hx; funext s
      cases s with
      | inl i => exact congrFun h.1 i
      | inr j => exact congrFun h.2 j
    rcases hne with h1 | h2
    · exact add_pos_of_pos_of_nonneg ((Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 h1)
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB.posSemidef).2 x₂)
    · exact add_pos_of_nonneg_of_pos
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 x₁)
        ((Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 h2)

omit [DecidableEq n] in
lemma posDef_smul_real {A : Matrix n n ℂ} (hA : A.PosDef) {t : ℝ} (ht : 0 < t) :
    ((t : ℂ) • A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · change ((t : ℂ) • A)ᴴ = _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.1.eq]
  · intro x hx
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (Complex.zero_lt_real.mpr ht) ((Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx)

omit [DecidableEq n] in
/-- Convex combination of positive definite matrices is positive definite. -/
lemma posDef_convex_comb {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (((1 - t : ℝ) : ℂ) • A + (t : ℂ) • B).PosDef := by
  by_cases h0 : t = 0
  · subst h0; simpa using hA
  · by_cases h1 : t = 1
    · subst h1; simpa using hB
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
      have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 h1)
      exact (posDef_smul_real hA h1t_pos).add (posDef_smul_real hB ht_pos)

/-- Operator convexity of inversion: for `A, B` positive definite and `t ∈ [0, 1]`,
`((1 - t) A + t B)⁻¹ ≤ (1 - t) A⁻¹ + t B⁻¹`. -/
theorem op_convex_inv {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    hermFn (posDef_convex_comb hA hB ht0 ht1).1 (·⁻¹) ≤
      ((1 - t : ℝ) : ℂ) • hermFn hA.1 (·⁻¹) + (t : ℂ) • hermFn hB.1 (·⁻¹) := by
  have hC := posDef_convex_comb hA hB ht0 ht1
  let M : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks A 0 0 B
  have hM : M.PosDef := posDef_fromBlocks_zero hA hB
  let V : Matrix (n ⊕ n) n ℂ :=
    Matrix.of fun i j => match i with
      | Sum.inl k => if k = j then (Real.sqrt (1 - t) : ℂ) else 0
      | Sum.inr k => if k = j then (Real.sqrt t : ℂ) else 0
  have hV : Vᴴ * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have h1 : ∑ k : n, Vᴴ i (Sum.inl k) * V (Sum.inl k) j =
        if i = j then ((1 - t : ℝ) : ℂ) else 0 := by
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.conjTranspose_apply, V, Matrix.of_apply, ite_true]
        split_ifs with hij
        · simp [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith : 0 ≤ 1 - t)]
        · simp
      · intro k _ hki; simp [Matrix.conjTranspose_apply, V, hki]
      · intro habs; exact absurd (Finset.mem_univ i) habs
    have h2 : ∑ k : n, Vᴴ i (Sum.inr k) * V (Sum.inr k) j =
        if i = j then (t : ℂ) else 0 := by
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.conjTranspose_apply, V, Matrix.of_apply, ite_true]
        split_ifs with hij
        · simp [← Complex.ofReal_mul, Real.mul_self_sqrt ht0]
        · simp
      · intro k _ hki; simp [Matrix.conjTranspose_apply, V, hki]
      · intro habs; exact absurd (Finset.mem_univ i) habs
    rw [h1, h2]
    split_ifs <;> simp
  have hconj_blocks : ∀ (P Q : Matrix n n ℂ),
      Vᴴ * Matrix.fromBlocks P 0 0 Q * V = ((1 - t : ℝ) : ℂ) • P + (t : ℂ) • Q := by
    intro P Q
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have hL : ∑ x : n, (Vᴴ * Matrix.fromBlocks P 0 0 Q) i (Sum.inl x) * V (Sum.inl x) j =
        ((1 - t : ℝ) : ℂ) * P i j := by
      rw [Finset.sum_eq_single j]
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single i]
        · simp only [Matrix.conjTranspose_apply, V, Matrix.of_apply, ite_true, Complex.star_def,
            Complex.conj_ofReal]
          rw [mul_comm _ (P i j), mul_assoc, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (by linarith : 0 ≤ 1 - t), mul_comm]
        · intro y _ hyi; simp [Matrix.conjTranspose_apply, V, hyi]
        · intro habs; exact absurd (Finset.mem_univ i) habs
      · intro x _ hxj; simp [V, hxj]
      · intro habs; exact absurd (Finset.mem_univ j) habs
    have hR : ∑ x : n, (Vᴴ * Matrix.fromBlocks P 0 0 Q) i (Sum.inr x) * V (Sum.inr x) j =
        (t : ℂ) * Q i j := by
      rw [Finset.sum_eq_single j]
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single i]
        · simp only [Matrix.conjTranspose_apply, V, Matrix.of_apply, ite_true, Complex.star_def,
            Complex.conj_ofReal]
          rw [mul_comm _ (Q i j), mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ht0, mul_comm]
        · intro y _ hyi; simp [Matrix.conjTranspose_apply, V, hyi]
        · intro habs; exact absurd (Finset.mem_univ i) habs
      · intro x _ hxj; simp [V, hxj]
      · intro habs; exact absurd (Finset.mem_univ j) habs
    rw [hL, hR]
  have hVMV : Vᴴ * M * V = ((1 - t : ℝ) : ℂ) • A + (t : ℂ) • B := hconj_blocks A B
  have hMinv : hermFn hM.1 (·⁻¹) = Matrix.fromBlocks (hermFn hA.1 (·⁻¹)) 0 0 (hermFn hB.1 (·⁻¹)) := by
    have hprod : M * Matrix.fromBlocks (hermFn hA.1 (·⁻¹)) 0 0 (hermFn hB.1 (·⁻¹)) = 1 := by
      simp only [M, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        hermFn_inv_mul hA, hermFn_inv_mul hB, Matrix.fromBlocks_one]
    calc hermFn hM.1 (·⁻¹)
        = hermFn hM.1 (·⁻¹) * (M * Matrix.fromBlocks (hermFn hA.1 (·⁻¹)) 0 0 (hermFn hB.1 (·⁻¹))) := by
          rw [hprod, Matrix.mul_one]
      _ = (hermFn hM.1 (·⁻¹) * M) * Matrix.fromBlocks (hermFn hA.1 (·⁻¹)) 0 0 (hermFn hB.1 (·⁻¹)) := by
          rw [Matrix.mul_assoc]
      _ = Matrix.fromBlocks (hermFn hA.1 (·⁻¹)) 0 0 (hermFn hB.1 (·⁻¹)) := by
          rw [mul_hermFn_inv hM, Matrix.one_mul]
  have hcomp := isometry_inv_le hM hV
  rw [hMinv, hconj_blocks (hermFn hA.1 (·⁻¹)) (hermFn hB.1 (·⁻¹))] at hcomp
  have hinv_eq : ∀ {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef), P = Q →
      hermFn hP.1 (·⁻¹) = hermFn hQ.1 (·⁻¹) := by
    intro P Q hP hQ hPQ; subst hPQ; rfl
  rwa [hinv_eq (posDef_conj_isometry hM hV) hC hVMV] at hcomp

end CkgGap
