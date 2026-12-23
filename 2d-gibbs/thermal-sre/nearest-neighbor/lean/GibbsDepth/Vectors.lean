import Gibbs.Reference.Schatten

/-!
# Vectors and rank-one matrices

Vectors are functions on the index type. `vnorm` is their Euclidean norm, and `ket v` is the
rank-one matrix `|v⟩⟨v|` (with no normalization built in).
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Euclidean norm of a vector. -/
def vnorm (v : n → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖

/-- The rank-one matrix `|v⟩⟨v|`. -/
def ket (v : n → ℂ) : Matrix n n ℂ := vecMulVec v (star v)

theorem vnorm_nonneg (v : n → ℂ) : 0 ≤ vnorm v := norm_nonneg _

theorem vnorm_sq (v : n → ℂ) : vnorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [vnorm, EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

theorem vnorm_zero : vnorm (0 : n → ℂ) = 0 := by simp [vnorm]

theorem vnorm_eq_zero {v : n → ℂ} : vnorm v = 0 ↔ v = 0 := by
  rw [vnorm, norm_eq_zero]
  constructor
  · intro h; exact (WithLp.toLp_injective 2) (by simpa using h)
  · rintro rfl; rfl

theorem vnorm_smul (c : ℂ) (v : n → ℂ) : vnorm (c • v) = ‖c‖ * vnorm v := by
  rw [vnorm, WithLp.toLp_smul, norm_smul, vnorm]

theorem vnorm_neg (v : n → ℂ) : vnorm (-v) = vnorm v := by
  rw [vnorm, WithLp.toLp_neg, norm_neg, vnorm]

theorem vnorm_add_le (u v : n → ℂ) : vnorm (u + v) ≤ vnorm u + vnorm v := by
  rw [vnorm, WithLp.toLp_add]; exact norm_add_le _ _

theorem vnorm_sub_le (u v : n → ℂ) : vnorm (u - v) ≤ vnorm u + vnorm v := by
  rw [vnorm, WithLp.toLp_sub]; exact norm_sub_le _ _

theorem vnorm_sub_comm (u v : n → ℂ) : vnorm (u - v) = vnorm (v - u) := by
  rw [vnorm, WithLp.toLp_sub, norm_sub_rev, ← WithLp.toLp_sub, vnorm]

theorem abs_vnorm_sub_vnorm_le (u v : n → ℂ) : |vnorm u - vnorm v| ≤ vnorm (u - v) := by
  rw [vnorm, vnorm, vnorm, WithLp.toLp_sub]; exact abs_norm_sub_norm_le _ _

theorem vnorm_mulVec_le [DecidableEq n] (A : Matrix m n ℂ) (v : n → ℂ) :
    vnorm (A *ᵥ v) ≤ ‖A‖ * vnorm v :=
  A.l2_opNorm_mulVec (WithLp.toLp 2 v)

/-- Unitary matrices preserve the norm. -/
theorem vnorm_unitary_mulVec [DecidableEq n] {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ))
    (v : n → ℂ) : vnorm (U *ᵥ v) = vnorm v := by
  have hle : ∀ {W : Matrix n n ℂ}, W ∈ unitary (Matrix n n ℂ) → ∀ w : n → ℂ,
      vnorm (W *ᵥ w) ≤ vnorm w := by
    intro W hW w
    refine (vnorm_mulVec_le W w).trans ?_
    have : ‖W‖ ≤ 1 := by
      rcases isEmpty_or_nonempty n with h | h
      · have : W = 0 := by ext i; exact h.elim i
        simp [this]
      · exact (CStarRing.norm_of_mem_unitary hW).le
    exact (mul_le_mul_of_nonneg_right this (vnorm_nonneg _)).trans_eq (one_mul _)
  apply le_antisymm (hle hU v)
  have h := hle (Unitary.star_mem hU) (U *ᵥ v)
  rwa [mulVec_mulVec, Unitary.star_mul_self_of_mem hU, one_mulVec] at h

omit [Fintype n] in
theorem ket_smul (c : ℂ) (v : n → ℂ) : ket (c • v) = ((‖c‖ ^ 2 : ℝ) : ℂ) • ket v := by
  ext i j
  simp only [ket, vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul',
    Matrix.smul_apply]
  have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← this]; ring

omit [Fintype n] in
theorem ket_phase {c : ℂ} (hc : ‖c‖ = 1) (v : n → ℂ) : ket (c • v) = ket v := by
  rw [ket_smul, hc]; simp

omit [Fintype m] in
theorem mul_ket_mul (A : Matrix m n ℂ) (v : n → ℂ) : A * ket v * Aᴴ = ket (A *ᵥ v) := by
  rw [ket, ket, mul_vecMulVec, vecMulVec_mul, star_mulVec]

theorem ket_posSemidef (v : n → ℂ) : (ket v).PosSemidef := posSemidef_vecMulVec_self_star v

theorem trace_ket (v : n → ℂ) : (ket v).trace = ((vnorm v ^ 2 : ℝ) : ℂ) := by
  rw [ket, trace_vecMulVec, vnorm_sq, dotProduct]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

variable [DecidableEq n]

/-- A rank-one matrix has trace norm at most the product of the two vector norms. -/
theorem trNorm_vecMulVec_le (a b : n → ℂ) :
    trNorm (vecMulVec a (star b)) ≤ vnorm a * vnorm b := by
  apply trNorm_le_of_forall_unitary
  intro U hU
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 b : EuclideanSpace ℂ n)
    (WithLp.toLp 2 (U *ᵥ a))
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  refine h.trans ?_
  change vnorm b * vnorm (U *ᵥ a) ≤ _
  rw [vnorm_unitary_mulVec hU, mul_comm]

/-- The pure-state trace-distance inequality of Section 5.3, unhalved: for unit vectors the
trace norm of the difference of their projectors is at most twice their distance. -/
theorem trNorm_ket_sub_le {u v : n → ℂ} (hu : vnorm u = 1) (hv : vnorm v = 1) :
    trNorm (ket u - ket v) ≤ 2 * vnorm (u - v) := by
  have e : ket u - ket v = vecMulVec u (star (u - v)) + vecMulVec (u - v) (star v) := by
    ext i j
    simp only [ket, Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
      Pi.sub_apply, star_sub]
    ring
  rw [e]
  refine (trNorm_add_le _ _).trans ?_
  have h1 := trNorm_vecMulVec_le u (u - v)
  have h2 := trNorm_vecMulVec_le (u - v) v
  rw [hu, one_mul] at h1
  rw [hv, mul_one] at h2
  linarith

theorem trNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) :
    trNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, trNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(trNorm_eq_zero_iff (0 : Matrix n n ℂ)).mpr rfl]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (trNorm_add_le _ _).trans (add_le_add_right ih _)

theorem trNorm_smul (c : ℂ) (A : Matrix n n ℂ) : trNorm (c • A) = ‖c‖ * trNorm A := by
  rw [← schattenNorm_one, schattenNorm_smul one_pos, schattenNorm_one]

end GibbsDepth
