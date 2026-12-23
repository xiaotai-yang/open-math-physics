import GibbsDepth.Vectors
import Gibbs.Reference.Entropy

/-!
# Eigenvalue bounds for Hermitian matrices

Small lemmas on the real functional calculus `CkgGap.hermFn`, used throughout for square roots,
inverse square roots and logarithms of matrices close to the identity.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem norm_hermFn_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |f (hA.eigenvalues i)| ≤ c) : ‖hermFn hA f‖ ≤ c := by
  change opNorm (hermFn hA f) ≤ c
  rw [hermFn_opNorm, pi_norm_le_iff_of_nonneg hc]
  intro i
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact h i

theorem hermFn_sub {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFn hA (fun x => f x - g x) = hermFn hA f - hermFn hA g := by
  rw [eq_sub_iff_add_eq, ← hermFn_add]
  congr 1; funext x; ring

theorem hermFn_congr_eig {A : Matrix n n ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) : hermFn hA f = hermFn hA g := by
  unfold hermFn
  congr 2
  ext i j
  simp only [diagonal_apply]
  split_ifs with hij
  · rw [h i]
  · rfl

/-- The normalized eigenvector for the `i`-th eigenvalue. -/
def eigvec {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) : n → ℂ := (hA.eigenvectorBasis i).ofLp

theorem vnorm_eigvec {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) : vnorm (eigvec hA i) = 1 :=
  hA.eigenvectorBasis.orthonormal.1 i

theorem mulVec_eigvec {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    A *ᵥ eigvec hA i = (hA.eigenvalues i : ℂ) • eigvec hA i := by
  simpa [eigvec] using hA.mulVec_eigenvectorBasis i

/-- The quadratic form of a matrix, as a real number. -/
def quad (A : Matrix n n ℂ) (v : n → ℂ) : ℝ := (star v ⬝ᵥ (A *ᵥ v)).re

theorem star_dotProduct_self (v : n → ℂ) : star v ⬝ᵥ v = ((vnorm v ^ 2 : ℝ) : ℂ) := by
  rw [← trace_ket, ket, trace_vecMulVec, dotProduct_comm]

theorem quad_eigvec {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    quad A (eigvec hA i) = hA.eigenvalues i := by
  rw [quad, mulVec_eigvec, dotProduct_smul, star_dotProduct_self, vnorm_eigvec]
  simp

@[simp] theorem quad_one (v : n → ℂ) : quad 1 v = vnorm v ^ 2 := by
  rw [quad, one_mulVec, star_dotProduct_self, Complex.ofReal_re]

theorem quad_add (A B : Matrix n n ℂ) (v : n → ℂ) : quad (A + B) v = quad A v + quad B v := by
  rw [quad, add_mulVec, dotProduct_add, Complex.add_re, quad, quad]

theorem quad_sub (A B : Matrix n n ℂ) (v : n → ℂ) : quad (A - B) v = quad A v - quad B v := by
  rw [quad, sub_mulVec, dotProduct_sub, Complex.sub_re, quad, quad]

theorem quad_real_smul (c : ℝ) (A : Matrix n n ℂ) (v : n → ℂ) :
    quad ((c : ℂ) • A) v = c * quad A v := by
  rw [quad, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, quad]

theorem abs_inner_le (u v : n → ℂ) : ‖star u ⬝ᵥ v‖ ≤ vnorm u * vnorm v := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ n) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  exact h

theorem abs_quad_le (A : Matrix n n ℂ) (v : n → ℂ) : |quad A v| ≤ ‖A‖ * vnorm v ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((abs_inner_le _ _).trans ?_)
  have := mul_le_mul_of_nonneg_left (vnorm_mulVec_le A v) (vnorm_nonneg v)
  nlinarith

theorem quad_conj {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix n n ℂ) (D : Matrix n m ℂ)
    (v : m → ℂ) : quad (Dᴴ * A * D) v = quad A (D *ᵥ v) := by
  rw [quad, quad, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

theorem quad_gram {m : Type*} [Fintype m] [DecidableEq m] (D : Matrix n m ℂ)
    (v : m → ℂ) : quad (Dᴴ * D) v = vnorm (D *ᵥ v) ^ 2 := by
  have := quad_conj (1 : Matrix n n ℂ) D v
  rwa [Matrix.mul_one, quad_one] at this

theorem abs_eigenvalue_sub_one_le {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    |hA.eigenvalues i - 1| ≤ ‖A - 1‖ := by
  have h := abs_quad_le (A - 1) (eigvec hA i)
  rw [quad_sub, quad_one, quad_eigvec, vnorm_eigvec] at h
  simpa using h

/-- The norm of a Hermitian matrix is bounded by a bound on its quadratic form. -/
theorem norm_le_of_quad {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, |quad A v| ≤ c * vnorm v ^ 2) : ‖A‖ ≤ c := by
  rw [← hermFn_eq_spectral hA]
  refine norm_hermFn_le hA hc fun i => ?_
  have := h (eigvec hA i)
  rwa [quad_eigvec, vnorm_eigvec, one_pow, mul_one] at this

/-- Square root and inverse square root of a Hermitian matrix with spectrum in `[1/4, 4]`. The two
factors are inverse to each other and both are close to the identity if the matrix is. -/
theorem sqrt_pair {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hspec : ∀ i, 1 / 4 ≤ hQ.eigenvalues i ∧ hQ.eigenvalues i ≤ 4) :
    ∃ S T : Matrix n n ℂ, Sᴴ = S ∧ Tᴴ = T ∧ S * T = 1 ∧ T * S = 1 ∧ S * S = Q ∧
      ‖S - 1‖ ≤ ‖Q - 1‖ ∧ ‖T - 1‖ ≤ 2 * ‖Q - 1‖ := by
  have hpos : ∀ i, 0 < hQ.eigenvalues i := fun i => by linarith [(hspec i).1]
  have hs : ∀ i, 1 / 2 ≤ √(hQ.eigenvalues i) := fun i => by
    rw [show (1 : ℝ) / 2 = √(1 / 4) by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (hspec i).1
  refine ⟨hermFn hQ Real.sqrt, hermFn hQ (fun x => (√x)⁻¹), (hermFn_isHermitian hQ _).eq,
    (hermFn_isHermitian hQ _).eq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hermFn_mul]
    exact hermFn_eq_one_of_forall hQ fun i => mul_inv_cancel₀ (by linarith [hs i])
  · rw [hermFn_mul]
    exact hermFn_eq_one_of_forall hQ fun i => inv_mul_cancel₀ (by linarith [hs i])
  · rw [hermFn_mul]
    conv_rhs => rw [← hermFn_eq_spectral hQ]
    exact hermFn_congr_eig hQ fun i => Real.mul_self_sqrt (hpos i).le
  · rw [← hermFn_one hQ, ← hermFn_sub]
    refine norm_hermFn_le hQ (norm_nonneg _) fun i => ?_
    rw [hermFn_one]
    refine le_trans ?_ (abs_eigenvalue_sub_one_le hQ i)
    have h2 := Real.mul_self_sqrt (hpos i).le
    have e : hQ.eigenvalues i - 1 = (√(hQ.eigenvalues i) - 1) * (√(hQ.eigenvalues i) + 1) := by
      nlinarith
    rw [e, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _)
      (by rw [abs_of_pos (by linarith [hs i])]; linarith [hs i])
  · rw [← hermFn_one hQ, ← hermFn_sub]
    refine norm_hermFn_le hQ (by positivity) fun i => ?_
    rw [hermFn_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (abs_eigenvalue_sub_one_le hQ i) (by norm_num))
    have h2 := Real.mul_self_sqrt (hpos i).le
    have hs0 : 0 < √(hQ.eigenvalues i) := by linarith [hs i]
    have e : (√(hQ.eigenvalues i))⁻¹ - 1 =
        -(hQ.eigenvalues i - 1) * (√(hQ.eigenvalues i) * (√(hQ.eigenvalues i) + 1))⁻¹ := by
      field_simp
      nlinarith
    rw [e, abs_mul, abs_neg, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_pos (by positivity)]
    apply inv_le_of_inv_le₀ (by norm_num)
    nlinarith [hs i]

end GibbsDepth
