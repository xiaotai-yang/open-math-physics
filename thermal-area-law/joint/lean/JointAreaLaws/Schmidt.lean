import Gibbs.Reference.Schatten
import Gibbs.Quantum.Tensor
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Rectangular Schmidt decompositions. The right and left operator spaces need
not have equal dimensions. We take the adjoint of the coefficient matrix so
that its Gram matrix is the density on the left doubled subsystem.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs CkgGap Matrix Finset Real
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A rectangular polar witness, also when the kernel is nontrivial. -/
theorem polar_witness (A : Matrix m n ℂ) :
    ∃ U : Matrix m n ℂ, opNorm U ≤ 1 ∧ Uᴴ * A = matAbs A := by
  let h := posSemidef_conjTranspose_mul_self A
  let B := hermFn h.1 (fun x => (√x)⁻¹)
  let U := A * B
  have he : Uᴴ * A = matAbs A := by
    have hf : B * (Aᴴ * A) = B * hermFn h.1 id := by rw [hermFn_eq_spectral]
    rw [show U = A * B from rfl, conjTranspose_mul, Matrix.mul_assoc,
      (hermFn_isHermitian h.1 _).eq, hf]
    unfold B matAbs
    rw [hermFn_mul]
    unfold hermFn
    congr 2
    apply congrArg diagonal
    funext i
    have hp := h.eigenvalues_nonneg i
    simp only [id_eq]
    congr 1
    by_cases hz : h.1.eigenvalues i = 0
    · simp [hz]
    · have hu := sqrt_ne_zero'.mpr (lt_of_le_of_ne hp (Ne.symm hz))
      field_simp
      exact (Real.sq_sqrt hp).symm
  refine ⟨U,?_,he⟩
  have hn : opNorm (Uᴴ * U) ≤ 1 := by
    change opNorm (Uᴴ * (A * B)) ≤ 1
    rw [← Matrix.mul_assoc, he]
    unfold matAbs B
    rw [hermFn_mul, hermFn_opNorm]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    by_cases hz : √(h.1.eigenvalues i) = 0
    · simp [hz]
    · simp [mul_inv_cancel₀ hz]
  rw [opNorm_conjTranspose_mul_self] at hn
  nlinarith

omit [DecidableEq m] in
/-- Columns of A in the right singular basis have lengths sᵢ. -/
theorem singular_columns (A : Matrix m n ℂ) :
    ∃ V : Op n, V ∈ Matrix.unitaryGroup n ℂ ∧
    ∀ i, ∑ j, ‖(A * V) j i‖ ^ 2 = singVals A i ^ 2 := by
  let h := posSemidef_conjTranspose_mul_self A
  let V : Op n := h.1.eigenvectorUnitary
  have hv : V ∈ Matrix.unitaryGroup n ℂ := h.1.eigenvectorUnitary.2
  refine ⟨V,hv,fun i => ?_⟩
  have he : (A * V)ᴴ * (A * V) =
      diagonal (fun i => (h.1.eigenvalues i : ℂ)) := by
    have e : Aᴴ * A = V * diagonal (fun i => (h.1.eigenvalues i : ℂ)) * Vᴴ :=
      (hermFn_eq_spectral h.1).symm
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ]
    conv_lhs => rw [e]
    simp only [Matrix.mul_assoc, unitaryGroup_conjTranspose_mul hv, mul_one]
    rw [← Matrix.mul_assoc, unitaryGroup_conjTranspose_mul hv, one_mul]
  have key := congrArg (fun M : Op n => (M i i).re) he
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    diagonal_apply_eq] at key
  rw [singVals, Real.sq_sqrt (h.eigenvalues_nonneg i)]
  exact key

variable {ι κ : Type}

def flatten (X : Op (ι × κ)) : Matrix (κ × κ) (ι × ι) ℂ :=
  Matrix.of fun b a => star (X (a.1,b.1) (a.2,b.2))

def unflatten (M : Matrix (κ × κ) (ι × ι) ℂ) : Op (ι × κ) :=
  Matrix.of fun i j => star (M (i.2,j.2) (i.1,j.1))

@[simp] theorem flatten_unflatten (M : Matrix (κ × κ) (ι × ι) ℂ) :
    flatten (unflatten M) = M := by ext; simp [flatten, unflatten]

@[simp] theorem unflatten_flatten (X : Op (ι × κ)) : unflatten (flatten X) = X := by
  ext; simp [flatten, unflatten]

theorem flatten_sub (X Y : Op (ι × κ)) : flatten (X - Y) = flatten X - flatten Y := by
  ext; simp [flatten]

theorem flatten_sum {α : Type} (s : Finset α) (X : α → Op (ι × κ)) :
    flatten (∑ j ∈ s, X j) = ∑ j ∈ s, flatten (X j) := by
  ext; simp [flatten, Matrix.sum_apply]

variable [Fintype ι] [Fintype κ]

theorem flatten_hs (X : Op (ι × κ)) : matHsNorm (flatten X) = matHsNorm X := by
  unfold matHsNorm
  rw [matHsNormSq_eq_sum, matHsNormSq_eq_sum]
  simp only [Fintype.sum_prod_type, flatten, of_apply, norm_star]
  congr 1
  rw [show (∑ b : κ, ∑ d : κ, ∑ a : ι, ∑ c : ι, ‖X (a,b) (c,d)‖ ^ 2) =
    ∑ b : κ, ∑ a : ι, ∑ c : ι, ∑ d : κ, ‖X (a,b) (c,d)‖ ^ 2 by
      apply sum_congr rfl; intro b _
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro a _
      rw [Finset.sum_comm]]
  rw [Finset.sum_comm]

variable [DecidableEq ι] [DecidableEq κ]

def schmidtSum (X : Op (ι × κ)) := trNorm (flatten X)
def osr (X : Op (ι × κ)) := (flatten X).rank

/-- Projective cost with the same norm on both local factors. -/
def costs (p : ℝ) (X : Op (ι × κ)) : Set ℝ :=
  {c | ∃ (α : Type) (_ : Fintype α) (L : α → Op ι) (R : α → Op κ),
    X = ∑ i, L i ⊗ₖ R i ∧ c = ∑ i, schattenNorm p (L i) * schattenNorm p (R i)}

def projective (p : ℝ) (X : Op (ι × κ)) := sInf (costs p X)

theorem costs_bddBelow (p : ℝ) (X : Op (ι × κ)) : BddBelow (costs p X) := by
  refine ⟨0,?_⟩
  rintro c ⟨α,inst,L,R,_,rfl⟩
  exact sum_nonneg fun _ _ => mul_nonneg (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _)

theorem rankOne_pair (L : Op ι) (R : Op κ) (U : Matrix (κ × κ) (ι × ι) ℂ)
    (hu : opNorm U ≤ 1) :
    ‖trace (Uᴴ * flatten (L ⊗ₖ R))‖ ≤ matHsNorm L * matHsNorm R := by
  let v : Matrix (κ × κ) Unit ℂ := Matrix.of fun b _ => star (R b.1 b.2)
  let w : Matrix Unit (ι × ι) ℂ := Matrix.of fun _ a => star (L a.1 a.2)
  have e : flatten (L ⊗ₖ R) = v * w := by
    ext b a
    simp [flatten, v, w, Matrix.mul_apply, kroneckerMap_apply, mul_comm]
  have ev : matHsNorm v = matHsNorm R := by
    simp [matHsNorm, matHsNormSq_eq_sum, Fintype.sum_prod_type, v]
  have ew : matHsNorm w = matHsNorm L := by
    simp [matHsNorm, matHsNormSq_eq_sum, Fintype.sum_prod_type, w]
  rw [e, ← Matrix.mul_assoc, trace_mul_comm]
  refine (norm_trace_mul_le_hsNorm _ _).trans ?_
  rw [ew]
  apply mul_le_mul_of_nonneg_left _ (matHsNorm_nonneg _)
  refine (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans ?_
  rw [opNorm_conjTranspose, ev]
  exact mul_le_of_le_one_left (matHsNorm_nonneg _) hu

theorem schmidt_le_cost (X : Op (ι × κ)) {c : ℝ} (hc : c ∈ costs 2 X) :
    schmidtSum X ≤ c := by
  obtain ⟨α,inst,L,R,hX,rfl⟩ := hc
  obtain ⟨U,hu,he⟩ := polar_witness (flatten X)
  have h : schmidtSum X = ‖trace (Uᴴ * flatten X)‖ := by
    rw [he, ← trNorm_eq_trace_matAbs, Complex.norm_real,
      Real.norm_of_nonneg (trNorm_nonneg _)]
    rfl
  rw [h, hX, flatten_sum, Matrix.mul_sum, trace_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [schattenNorm_two, schattenNorm_two]
  exact rankOne_pair _ _ U hu

omit [DecidableEq κ] in
/-- An attaining decomposition, without completing a rectangular partial
isometry to a unitary. A zero singular value contributes a zero factor. -/
theorem schmidt_decomposition (X : Op (ι × κ)) :
    ∃ (L : ι × ι → Op ι) (R : ι × ι → Op κ), X = ∑ i, L i ⊗ₖ R i ∧
      (∀ i, matHsNorm (L i) = 1) ∧ (∀ i, matHsNorm (R i) = singVals (flatten X) i) := by
  obtain ⟨V,hv,hcol⟩ := singular_columns (flatten X)
  let L (i : ι × ι) : Op ι := Matrix.of fun a c => V (a,c) i
  let R (i : ι × ι) : Op κ := Matrix.of fun b d => star ((flatten X * V) (b,d) i)
  refine ⟨L,R,?_,?_,?_⟩
  · apply_fun flatten using (Function.LeftInverse.injective (g := unflatten) unflatten_flatten)
    rw [flatten_sum]
    conv_lhs => rw [← Matrix.mul_one (flatten X), ← unitaryGroup_mul_conjTranspose hv,
      ← Matrix.mul_assoc]
    ext b a
    simp [Matrix.mul_apply, Matrix.sum_apply, flatten, L, R, kroneckerMap_apply, mul_comm]
  · intro i
    have h := Gibbs.sum_col_unitary V hv i
    rw [Fintype.sum_prod_type] at h
    simp [L, matHsNorm, matHsNormSq_eq_sum, h]
  · intro i
    have h := hcol i
    rw [Fintype.sum_prod_type] at h
    simp only [R, matHsNorm, matHsNormSq_eq_sum, of_apply, norm_star, h,
      sqrt_sq (singVals_nonneg _ _)]

theorem schmidt_mem_costs (X : Op (ι × κ)) : schmidtSum X ∈ costs 2 X := by
  obtain ⟨L,R,e,hl,hr⟩ := schmidt_decomposition X
  refine ⟨ι × ι,inferInstance,L,R,e,?_⟩
  simp only [schattenNorm_two, hl, hr, one_mul]
  rfl

theorem projective_two (X : Op (ι × κ)) : projective 2 X = schmidtSum X :=
  le_antisymm (csInf_le (costs_bddBelow _ _) (schmidt_mem_costs X))
    (le_csInf ⟨_,schmidt_mem_costs X⟩ fun _ hc => schmidt_le_cost X hc)

end JointAreaLaws
