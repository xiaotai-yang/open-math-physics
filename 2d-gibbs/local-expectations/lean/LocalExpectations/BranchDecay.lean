import GibbsDepth.LocalProjection
import GibbsDepth.Amplify
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Lemma 4: decay of correlations in one branch

A branch of the decomposition is prepared by an ordered list of gates that act on a product vector. Some
gates are unitary and have a bounded range. All others are close to the identity: first changes in a fixed
number of layers, and then the corrections of Eq. (25), whose size decreases very fast with their length. The
Gibbs state can have long-range correlations. The vector of one branch cannot, and neither can the vector of
any part of the list. This file proves it.

* `vecMean φ B` and `vecCov φ A B` are the mean and the covariance in the state of the vector `φ`, which need
  not be normalized.
* `norm_vecCov_le_of_gap` is the general statement. Let a Hamiltonian have terms with exponentially small
  tails and a gap above a one-dimensional kernel. Then the correlations in the vector of the kernel decay
  exponentially.
* `BranchList` describes the list of gates of Eq. (37): at most `k` layers of unitary gates or changes of size
  at most `η` on sets of diameter at most `R`, and then the corrections with lengths at least `s`.
* `exists_branch_decay_torus` is **Lemma 4** in the form of the paper, for registers with positions on the
  torus. `exists_branch_decay` is the same for finite metric spaces whose balls grow polynomially. Both hold
  for all ordered sublists. The decay length `decayLength` is a constant times a fixed power of `R`.
* `exists_preparation_decay` is the version for the lists of the paper on the depth of Gibbs states
  (`PreparationList`), with the better rate `c₀ log ℓ`.

**The proof.** Let `F` be the ordered product of the gates, and let `Q_i` be the projection onto the wrong
letters at the site `i` for the initial word `w`. The vector `F |w⟩` spans the common kernel of the rows
`q_i = F Q_i F⁻¹`, so it is the ground state of `H = ∑_i q_i† q_i`. We follow the rows gate by gate. A unitary
gate changes no norm. A weak gate of size `ε` changes a row by at most `4 ε`, and only a row whose cone it
meets. Hence the commutators `[q_i, q_j†]` add up to at most `1/2`, which gives the gap `1/2`. The squares
`q_i† q_i` are sums of local terms with small tails, Eq. (39). A Lieb-Robinson bound and a filter in the
energy turn the gap into decay of correlations. The filter is `1/2` plus `halfErf`, half of the error
function. It is an average of the functions `sin (t x) / t`, so no principal value appears.

**Differences from the paper.** Unitary gates can stay in the list. Only the number of points of one of the
two sets is needed. The paper takes the size of the first changes smaller than an inverse power of their
range, and it uses `log m ≤ s^{1/20}` for the corrections. Here these are the two smallness conditions of the
theorem. The second one is needed since a ball of radius `R` can contain many short corrections.
-/

noncomputable section
open Matrix Finset GibbsDepth CkgGap MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations

/-! ### Means and covariances in the state of a vector -/

section Means
variable {n : Type*} [Fintype n]

/-- The mean `⟨φ, B φ⟩ / ⟨φ, φ⟩` of an operator in the state of the vector `φ`, normalized or not. -/
def vecMean (φ : n → ℂ) (B : Matrix n n ℂ) : ℂ := (star φ ⬝ᵥ (B *ᵥ φ)) / (star φ ⬝ᵥ φ)

/-- The covariance `⟨A B⟩ - ⟨A⟩ ⟨B⟩` in the state of the vector `φ`. -/
def vecCov (φ : n → ℂ) (A B : Matrix n n ℂ) : ℂ := vecMean φ (A * B) - vecMean φ A * vecMean φ B

theorem vecMean_smul {c : ℂ} (hc : c ≠ 0) (φ : n → ℂ) (B : Matrix n n ℂ) :
    vecMean (c • φ) B = vecMean φ B := by
  have h : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  simp only [vecMean, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ h]

theorem vecCov_smul {c : ℂ} (hc : c ≠ 0) (φ : n → ℂ) (A B : Matrix n n ℂ) :
    vecCov (c • φ) A B = vecCov φ A B := by simp only [vecCov, vecMean_smul hc]

theorem vecMean_of_unit [DecidableEq n] {ψ : n → ℂ} (hψ : vnorm ψ = 1) (B : Matrix n n ℂ) :
    vecMean ψ B = star ψ ⬝ᵥ (B *ᵥ ψ) := by
  rw [vecMean, star_dotProduct_self, hψ]; simp

end Means

section Cov
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem vecCov_eq {ψ : n → ℂ} (hψ : vnorm ψ = 1) (A B : Matrix n n ℂ) :
    vecCov ψ A B = star ψ ⬝ᵥ ((A * (1 - ket ψ) * B) *ᵥ ψ) := by
  have h1 : (A * (1 - ket ψ) * B) *ᵥ ψ = (A * B) *ᵥ ψ - (star ψ ⬝ᵥ (B *ᵥ ψ)) • (A *ᵥ ψ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, sub_mulVec, ← mulVec_mulVec ψ (A * ket ψ) B,
      ← mulVec_mulVec _ A (ket ψ), ket_mulVec, mulVec_smul]
  rw [vecCov, vecMean_of_unit hψ, vecMean_of_unit hψ, vecMean_of_unit hψ, h1, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  ring

theorem norm_one_sub_ket_le {ψ : n → ℂ} (hψ : vnorm ψ = 1) : ‖(1 : Matrix n n ℂ) - ket ψ‖ ≤ 1 := by
  have h := ket_isProj hψ
  refine IsProj.norm_le_one ⟨?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, h.sq, sub_self, sub_zero]
  · rw [conjTranspose_sub, conjTranspose_one, h.adj]

theorem norm_dot_mulVec_le {ψ : n → ℂ} (hψ : vnorm ψ = 1) (M : Matrix n n ℂ) :
    ‖star ψ ⬝ᵥ (M *ᵥ ψ)‖ ≤ ‖M‖ := by
  refine (abs_inner_le _ _).trans ?_
  rw [hψ, one_mul]
  simpa [hψ] using vnorm_mulVec_le M ψ

/-- A covariance is at most the product of the norms. -/
theorem norm_vecCov_le {ψ : n → ℂ} (hψ : vnorm ψ = 1) (A B : Matrix n n ℂ) :
    ‖vecCov ψ A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [vecCov_eq hψ]
  refine (norm_dot_mulVec_le hψ _).trans ((norm_mul_le _ _).trans ?_)
  refine mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_one_sub_ket_le hψ)

end Cov

namespace BranchDecay

/-! ### The filter -/

/-- Half of the error function, `∫₀ˣ √(u/π) e^{-u y²} dy`. -/
def halfErf (u x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, √(u / Real.pi) * Real.exp (-(u * y ^ 2))

theorem halfErf_zero (u : ℝ) : halfErf u 0 = 0 := intervalIntegral.integral_same

theorem integrable_density {u : ℝ} (hu : 0 < u) :
    Integrable fun y : ℝ => √(u / Real.pi) * Real.exp (-(u * y ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq hu).const_mul √(u / Real.pi)).congr (.of_forall fun y => ?_)
  simp only [neg_mul]

theorem integral_density {u : ℝ} (hu : 0 < u) :
    ∫ y : ℝ, √(u / Real.pi) * Real.exp (-(u * y ^ 2)) = 1 := by
  rw [integral_const_mul, show (fun y : ℝ => Real.exp (-(u * y ^ 2))) =
    fun y => Real.exp (-u * y ^ 2) by funext y; rw [neg_mul], integral_gaussian,
    ← Real.sqrt_mul (by positivity), show u / Real.pi * (Real.pi / u) = 1 by field_simp, Real.sqrt_one]

/-- Beyond the gap the filter is close to `1/2`. -/
theorem abs_halfErf_sub_le {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) :
    |halfErf u x - 1 / 2| ≤ Real.exp (-(u * x ^ 2)) := by
  have hi := integrable_density hu
  have h0 : ∫ y in Set.Ioi (0 : ℝ), √(u / Real.pi) * Real.exp (-(u * y ^ 2)) = 1 / 2 := by
    rw [integral_const_mul, show (fun y : ℝ => Real.exp (-(u * y ^ 2))) =
      fun y => Real.exp (-u * y ^ 2) by funext y; rw [neg_mul], integral_gaussian_Ioi, ← mul_div_assoc,
      ← Real.sqrt_mul (by positivity), show u / Real.pi * (Real.pi / u) = 1 by field_simp, Real.sqrt_one]
  have h1 := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := x) hi.integrableOn hi.integrableOn
  rw [h0] at h1
  have h2 : halfErf u x - 1 / 2 =
      -∫ y in Set.Ioi x, √(u / Real.pi) * Real.exp (-(u * y ^ 2)) := by
    rw [halfErf, ← h1]; ring
  have h3 : 0 ≤ ∫ y in Set.Ioi x, √(u / Real.pi) * Real.exp (-(u * y ^ 2)) :=
    integral_nonneg fun y => by positivity
  rw [h2, abs_neg, abs_of_nonneg h3]
  have hi' : Integrable fun y : ℝ => Real.exp (-(u * x ^ 2)) *
      (√(u / Real.pi) * Real.exp (-(u * (y - x) ^ 2))) := (hi.comp_sub_right x).const_mul _
  calc ∫ y in Set.Ioi x, √(u / Real.pi) * Real.exp (-(u * y ^ 2))
      ≤ ∫ y in Set.Ioi x, Real.exp (-(u * x ^ 2)) *
          (√(u / Real.pi) * Real.exp (-(u * (y - x) ^ 2))) := by
        refine setIntegral_mono_on hi.integrableOn hi'.integrableOn measurableSet_Ioi fun y hy => ?_
        rw [mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
        have hy : x < y := hy
        nlinarith [mul_nonneg hu.le (mul_nonneg hx (sub_nonneg.mpr hy.le))]
    _ ≤ ∫ y : ℝ, Real.exp (-(u * x ^ 2)) * (√(u / Real.pi) * Real.exp (-(u * (y - x) ^ 2))) :=
        setIntegral_le_integral hi' (.of_forall fun y => by positivity)
    _ = _ := by
        rw [integral_const_mul, integral_sub_right_eq_self
          (fun y => √(u / Real.pi) * Real.exp (-(u * y ^ 2))), integral_density hu, mul_one]

theorem integral_cos_mul (t x : ℝ) : ∫ y in (0 : ℝ)..x, Real.cos (t * y) = x * Real.sinc (t * x) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [intervalIntegral.integral_comp_mul_left _ ht, integral_cos, mul_zero, Real.sin_zero, sub_zero,
    Real.sinc_of_ne_zero (mul_ne_zero ht hx), smul_eq_mul]
  field_simp

theorem integral_gauss_mul_cos {u : ℝ} (hu : 0 < u) (y : ℝ) :
    ∫ t : ℝ, Real.exp (-(t ^ 2 / (4 * u))) * Real.cos (t * y) =
      √(4 * Real.pi * u) * Real.exp (-(u * y ^ 2)) := by
  have h := congrArg Complex.re (LocalProjection.integral_gauss_mul_exp hu y)
  rw [Complex.ofReal_re] at h
  rw [← h]
  have hi : Integrable fun t : ℝ =>
      (Real.exp (-(t ^ 2 / (4 * u))) : ℂ) * Complex.exp (Complex.I * t * y) := by
    refine (LocalProjection.integrable_gauss hu).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show Complex.I * t * y = ((t * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 := Complex.reCLM.integral_comp_comm hi
  simp only [Complex.reCLM_apply] at h2
  rw [← h2]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  rw [Complex.re_ofReal_mul, show Complex.I * t * y = ((t * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- The filter is an average of the functions `sin (t x) / t`. -/
theorem halfErf_eq_integral {u : ℝ} (hu : 0 < u) (x : ℝ) :
    halfErf u x = (2 * Real.pi)⁻¹ *
      ∫ t : ℝ, Real.exp (-(t ^ 2 / (4 * u))) * (x * Real.sinc (t * x)) := by
  have hc : (2 * Real.pi)⁻¹ * √(4 * Real.pi * u) = √(u / Real.pi) := by
    have hp := Real.pi_pos
    rw [show 4 * Real.pi * u = (2 * Real.pi) ^ 2 * (u / Real.pi) by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
  have h1 : ∀ y : ℝ, √(u / Real.pi) * Real.exp (-(u * y ^ 2)) =
      (2 * Real.pi)⁻¹ * ∫ t : ℝ, Real.exp (-(t ^ 2 / (4 * u))) * Real.cos (t * y) := fun y => by
    rw [integral_gauss_mul_cos hu, ← mul_assoc, hc]
  have hint : Integrable (Function.uncurry fun y t : ℝ =>
      Real.exp (-(t ^ 2 / (4 * u))) * Real.cos (t * y))
      ((volume.restrict (Set.uIoc 0 x)).prod volume) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.uIoc 0 x)) := by unfold Set.uIoc; infer_instance
    have h2 : Integrable (fun z : ℝ × ℝ => (1 : ℝ) * Real.exp (-(z.2 ^ 2 / (4 * u))))
        ((volume.restrict (Set.uIoc 0 x)).prod volume) :=
      Integrable.mul_prod (integrable_const 1) (LocalProjection.integrable_gauss hu)
    refine h2.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun z => ?_)
    rw [Function.uncurry, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  rw [halfErf]
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_integral_swap hint]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  rw [intervalIntegral.integral_const_mul, integral_cos_mul]

section Filter
variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-- The product of the components of two vectors along the `j`-th eigenvector. -/
def specWeight (hH : H.IsHermitian) (a b : n → ℂ) (j : n) : ℂ :=
  (star a ᵥ* (hH.eigenvectorUnitary : Matrix n n ℂ)) j *
    ((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ b) j

theorem dot_diagonal (hH : H.IsHermitian) (g : n → ℂ) (a b : n → ℂ) :
    star a ⬝ᵥ (((hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal g *
      (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *ᵥ b) = ∑ j, g j * specWeight hH a b j := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, dotProduct]
  refine sum_congr rfl fun j _ => ?_
  rw [mulVec_diagonal, specWeight]
  ring

theorem dot_hermFn (hH : H.IsHermitian) (f : ℝ → ℝ) (a b : n → ℂ) :
    star a ⬝ᵥ (hermFn hH f *ᵥ b) = ∑ j, (f (hH.eigenvalues j) : ℂ) * specWeight hH a b j :=
  dot_diagonal hH _ a b

theorem dot_exp (hH : H.IsHermitian) (c : ℂ) (a b : n → ℂ) :
    star a ⬝ᵥ (NormedSpace.exp (c • H) *ᵥ b) =
      ∑ j, Complex.exp (c * hH.eigenvalues j) * specWeight hH a b j := by
  rw [exp_smul_eig hH]
  exact dot_diagonal hH _ a b

/-- The exponential fixes a vector annihilated by its generator. -/
theorem exp_mulVec_of_kernel {ψ : n → ℂ} (h0 : H *ᵥ ψ = 0) (c : ℂ) :
    NormedSpace.exp (c • H) *ᵥ ψ = ψ := by
  have h1 : (c • H) * vecMulVec ψ (star ψ) = 0 := by
    rw [Matrix.smul_mul, mul_vecMulVec, h0, zero_vecMulVec, smul_zero]
  have h2 := LocalProjection.exp_mul_of_mul_eq_zero h1
  rw [mul_vecMulVec] at h2
  by_cases hψ : ψ = 0
  · rw [hψ, mulVec_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hψ
  funext j
  have h3 := congrFun (congrFun h2 j) i
  rw [vecMulVec_apply, vecMulVec_apply] at h3
  exact mul_right_cancel₀ (star_ne_zero.mpr hi) h3

theorem dot_exp_left {ψ : n → ℂ} (hH : H.IsHermitian) (h0 : H *ᵥ ψ = 0) (t : ℝ) (v : n → ℂ) :
    star ψ ⬝ᵥ (NormedSpace.exp ((Complex.I * t) • H) *ᵥ v) = star ψ ⬝ᵥ v := by
  have h1 : (NormedSpace.exp (-(Complex.I * t) • H))ᴴ = NormedSpace.exp ((Complex.I * t) • H) := by
    rw [← EvoAux.conjTranspose_exp_I hH, conjTranspose_conjTranspose]
  rw [dotProduct_mulVec, ← h1, ← star_mulVec, exp_mulVec_of_kernel h0]

theorem evo_mulVec_of_kernel {ψ : n → ℂ} (h0 : H *ᵥ ψ = 0) (t : ℝ) (B : Matrix n n ℂ) :
    evo H t B *ᵥ ψ = NormedSpace.exp ((Complex.I * t) • H) *ᵥ (B *ᵥ ψ) := by
  rw [evo, ← mulVec_mulVec, exp_mulVec_of_kernel h0, ← mulVec_mulVec]

/-- **The commutator form of the filter.** If `ψ` spans a zero energy state of `H`, the mean of
`A Θ(H) B + B Θ(H) A` with the filter `Θ = halfErf u` is an average of commutators of `A` with `B` at
different times. An exponential bound for the commutators gives this estimate. -/
theorem norm_filter_le (hH : H.IsHermitian) {ψ : n → ℂ} (hψ : vnorm ψ = 1) (h0 : H *ᵥ ψ = 0)
    {A B : Matrix n n ℂ} {a b u : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hbn : 0 ≤ b)
    (hb : ∀ t : ℝ, ‖evo H t B * A - A * evo H t B‖ ≤ b * (Real.exp (a * |t|) - 1)) :
    ‖star ψ ⬝ᵥ ((A * hermFn hH (halfErf u) * B) *ᵥ ψ) +
      star ψ ⬝ᵥ ((B * hermFn hH (halfErf u) * A) *ᵥ ψ)‖ ≤ 3 / 2 * b * Real.exp (2 * a ^ 2 * u) := by
  set E := hH.eigenvalues with hE
  set d : n → ℂ := fun j => specWeight hH (Aᴴ *ᵥ ψ) (B *ᵥ ψ) j + specWeight hH (Bᴴ *ᵥ ψ) (A *ᵥ ψ) j
    with hd
  have hleft : ∀ (C M : Matrix n n ℂ) (v : n → ℂ), star ψ ⬝ᵥ ((C * M) *ᵥ v) = star (Cᴴ *ᵥ ψ) ⬝ᵥ (M *ᵥ v) :=
    fun C M v => by
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec]
  -- the mean as a spectral sum
  have h1 : star ψ ⬝ᵥ ((A * hermFn hH (halfErf u) * B) *ᵥ ψ) +
      star ψ ⬝ᵥ ((B * hermFn hH (halfErf u) * A) *ᵥ ψ) = ∑ j, (halfErf u (E j) : ℂ) * d j := by
    rw [Matrix.mul_assoc A, Matrix.mul_assoc B, hleft A, hleft B, ← mulVec_mulVec, ← mulVec_mulVec,
      dot_hermFn, dot_hermFn, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [hd, mul_add]
  -- the commutators as spectral sums
  have h2 : ∀ t : ℝ, ∑ j, Complex.exp (Complex.I * t * E j) * d j =
      star ψ ⬝ᵥ ((A * evo H t B) *ᵥ ψ) + star ψ ⬝ᵥ ((evo H (-t) B * A) *ᵥ ψ) := fun t => by
    have e1 : ∑ j, Complex.exp (Complex.I * t * E j) * d j =
        star (Aᴴ *ᵥ ψ) ⬝ᵥ (NormedSpace.exp ((Complex.I * t) • H) *ᵥ (B *ᵥ ψ)) +
        star (Bᴴ *ᵥ ψ) ⬝ᵥ (NormedSpace.exp ((Complex.I * t) • H) *ᵥ (A *ᵥ ψ)) := by
      rw [dot_exp hH, dot_exp hH, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [hd, mul_add]
    have e2 : evo H (-t) B = NormedSpace.exp ((Complex.I * (-t : ℝ)) • H) * B *
        NormedSpace.exp ((Complex.I * t) • H) := by
      rw [evo]; congr 3; push_cast; ring
    have e3 : star ψ ⬝ᵥ ((evo H (-t) B * A) *ᵥ ψ) =
        star (Bᴴ *ᵥ ψ) ⬝ᵥ (NormedSpace.exp ((Complex.I * t) • H) *ᵥ (A *ᵥ ψ)) := by
      rw [e2, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dot_exp_left hH h0, mulVec_mulVec _ B,
        hleft B]
    rw [e1, e3, hleft A, evo_mulVec_of_kernel h0]
  have hdot : ∀ M : Matrix n n ℂ, ‖star ψ ⬝ᵥ (M *ᵥ ψ)‖ ≤ ‖M‖ := fun M => by
    refine (abs_inner_le _ _).trans ?_
    rw [hψ, one_mul]
    simpa [hψ] using vnorm_mulVec_le M ψ
  -- the integrand
  set f : ℝ → ℂ := fun t => ∑ j, ((Real.exp (-(t ^ 2 / (4 * u))) * (E j * Real.sinc (t * E j)) : ℝ) : ℂ) * d j
    with hf
  have h3 : ∀ t : ℝ, t ≠ 0 → ‖f t‖ ≤ Real.exp (-(t ^ 2 / (4 * u))) * (b * a * Real.exp (a * |t|)) := by
    intro t ht
    have e1 : ∀ x : ℝ, ((x * Real.sinc (t * x) : ℝ) : ℂ) =
        (2 * Complex.I * t)⁻¹ *
          (Complex.exp (Complex.I * t * x) - Complex.exp (Complex.I * (-t : ℝ) * x)) := by
      intro x
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      rw [Real.sinc_of_ne_zero (mul_ne_zero ht hx)]
      have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
      have e2 : Complex.sin (t * x) = (Complex.exp (Complex.I * t * x) -
          Complex.exp (Complex.I * (-t : ℝ) * x)) / (2 * Complex.I) := by
        rw [Complex.sin, show -(↑t * ↑x) * Complex.I = Complex.I * ((-t : ℝ) : ℂ) * x by push_cast; ring,
          show (↑t * ↑x) * Complex.I = Complex.I * (t : ℂ) * x by ring,
          eq_div_iff (by simp), div_mul_eq_mul_div, div_eq_iff two_ne_zero]
        linear_combination (Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * x) -
          Complex.exp (Complex.I * t * x)) * 2 * Complex.I_sq
      push_cast at e2 ⊢
      rw [e2]
      field_simp
    have e3 : f t = ((Real.exp (-(t ^ 2 / (4 * u))) : ℝ) : ℂ) * ((2 * Complex.I * t)⁻¹ *
        (star ψ ⬝ᵥ ((evo H (-t) B * A - A * evo H (-t) B) *ᵥ ψ) -
          star ψ ⬝ᵥ ((evo H t B * A - A * evo H t B) *ᵥ ψ))) := by
      have e4 : star ψ ⬝ᵥ ((evo H (-t) B * A - A * evo H (-t) B) *ᵥ ψ) -
          star ψ ⬝ᵥ ((evo H t B * A - A * evo H t B) *ᵥ ψ) =
          ∑ j, (Complex.exp (Complex.I * t * E j) - Complex.exp (Complex.I * (-t : ℝ) * E j)) * d j := by
        simp only [sub_mul, sum_sub_distrib]
        rw [h2 t, h2 (-t), neg_neg, sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub]
        ring
      rw [e4, mul_sum, mul_sum, hf]
      refine sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_mul, e1]
      ring
    have hq := Real.add_one_le_exp (-(a * |t|))
    have h4 : Real.exp (a * |t|) - 1 ≤ a * |t| * Real.exp (a * |t|) := by
      have : Real.exp (-(a * |t|)) * Real.exp (a * |t|) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (a * |t|)]
    have htpos : 0 < |t| := abs_pos.mpr ht
    rw [e3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat, mul_one]
    have h6 := (norm_sub_le (star ψ ⬝ᵥ ((evo H (-t) B * A - A * evo H (-t) B) *ᵥ ψ))
      (star ψ ⬝ᵥ ((evo H t B * A - A * evo H t B) *ᵥ ψ))).trans
      (add_le_add ((hdot _).trans (hb (-t))) ((hdot _).trans (hb t)))
    rw [abs_neg] at h6
    calc (2 * |t|)⁻¹ * _ ≤ (2 * |t|)⁻¹ * (b * (Real.exp (a * |t|) - 1) + b * (Real.exp (a * |t|) - 1)) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = b * ((Real.exp (a * |t|) - 1) / |t|) := by field_simp; ring
      _ ≤ b * (a * Real.exp (a * |t|)) := by
          refine mul_le_mul_of_nonneg_left ?_ hbn
          rw [div_le_iff₀ htpos]
          linarith
      _ = _ := by ring
  have hi : ∀ j, Integrable fun t : ℝ =>
      Real.exp (-(t ^ 2 / (4 * u))) * (E j * Real.sinc (t * E j)) := fun j => by
    refine ((LocalProjection.integrable_gauss hu).mul_const |E j|).mono'
      (Continuous.aestronglyMeasurable (by have := Real.continuous_sinc; fun_prop)) (.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _))
      (Real.exp_pos _).le
  have h4 : ∑ j, (halfErf u (E j) : ℂ) * d j = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t, f t := by
    have e1 : ∫ t, f t = ∑ j, ((∫ t : ℝ, Real.exp (-(t ^ 2 / (4 * u))) *
        (E j * Real.sinc (t * E j)) : ℝ) : ℂ) * d j := by
      rw [hf, integral_finset_sum _ fun j _ => (hi j).ofReal.mul_const _]
      refine sum_congr rfl fun j _ => ?_
      refine (integral_mul_const (d j) fun t : ℝ => ((Real.exp (-(t ^ 2 / (4 * u))) *
        (E j * Real.sinc (t * E j)) : ℝ) : ℂ)).trans ?_
      exact congrArg (· * d j) integral_complex_ofReal
    rw [e1, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [halfErf_eq_integral hu, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  obtain ⟨hint, hle⟩ := LocalProjection.integral_gauss_mul_le (a := a) (b := b * a) hu
    (f := fun t => b * a * Real.exp (a * |t|)) (by fun_prop) (fun t => by positivity) (fun t => le_rfl)
  have h5 : ‖∫ t, f t‖ ≤ ∫ t : ℝ, Real.exp (-(t ^ 2 / (4 * u))) * (b * a * Real.exp (a * |t|)) :=
    norm_integral_le_of_norm_le hint ((Measure.ae_ne volume (0 : ℝ)).mono h3)
  have hp := Real.pi_gt_three
  have hs4 : 0 < √(4 * Real.pi * u) := by positivity
  rw [inv_mul_le_iff₀ hs4] at hle
  have h6 : (2 * Real.pi)⁻¹ * √(4 * Real.pi * u) ≤ 3 / 4 * √u := by
    rw [inv_mul_le_iff₀ (by positivity), show 4 * Real.pi * u = (2 : ℝ) ^ 2 * (Real.pi * u) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_mul (by positivity)]
    have h7 : √Real.pi ≤ 3 / 4 * Real.pi := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg u]
  have h8 : a * √u ≤ Real.exp (a ^ 2 * u) := by
    have h9 := Real.add_one_le_exp (a ^ 2 * u)
    have h10 : (a * √u) ^ 2 = a ^ 2 * u := by rw [mul_pow, Real.sq_sqrt hu.le]
    nlinarith [sq_nonneg (a * √u - 1)]
  rw [h1, h4, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (2 * Real.pi)⁻¹ * ‖∫ t, f t‖
      ≤ (2 * Real.pi)⁻¹ * (√(4 * Real.pi * u) * (2 * (b * a) * Real.exp (a ^ 2 * u))) :=
        mul_le_mul_of_nonneg_left (h5.trans hle) (by positivity)
    _ = ((2 * Real.pi)⁻¹ * √(4 * Real.pi * u)) * (2 * (b * a) * Real.exp (a ^ 2 * u)) := by ring
    _ ≤ (3 / 4 * √u) * (2 * (b * a) * Real.exp (a ^ 2 * u)) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = 3 / 2 * b * (a * √u) * Real.exp (a ^ 2 * u) := by ring
    _ ≤ 3 / 2 * b * Real.exp (a ^ 2 * u) * Real.exp (a ^ 2 * u) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end Filter

/-! ### A gap implies decay of correlations -/

section Gap
variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

theorem norm_filter_sub_le (hH : H.IsHermitian) {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    (hgap : ∀ k, hH.eigenvalues k = 0 ∨ γ ≤ hH.eigenvalues k) :
    ‖(1 / 2 : ℂ) • (1 - kerProj hH) - hermFn hH (halfErf u)‖ ≤ Real.exp (-(u * γ ^ 2)) := by
  have h1 : (1 / 2 : ℂ) • (1 - kerProj hH) =
      hermFn hH (fun x => (1 / 2 : ℝ) * (1 - if x = 0 then 1 else 0)) := by
    rw [hermFn_const_mul, hermFn_sub, hermFn_one, kerProj]
    norm_num
  rw [h1, ← hermFn_sub]
  refine norm_hermFn_le hH (Real.exp_pos _).le fun k => ?_
  rcases hgap k with h | h
  · rw [h, if_pos rfl, halfErf_zero]
    simp [(Real.exp_pos _).le]
  by_cases h0 : hH.eigenvalues k = 0
  · rw [h0, if_pos rfl, halfErf_zero]
    simp [(Real.exp_pos _).le]
  rw [if_neg h0, sub_zero, mul_one, abs_sub_comm]
  refine (abs_halfErf_sub_le hu (hγ.trans h)).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ h 2) hu.le

/-- **A gap and small commutators give a small covariance.** The Hermitian matrix `H` has the unit vector
`ψ` as its only zero energy state, and all other energies are at least `γ`. If the commutator of `A` with
`B` at the time `t` is at most `b (e^{a |t|} - 1)`, the covariance in the state `ψ` is at most
`2 ‖A‖ ‖B‖ e^{-u γ²} + (3/2) b e^{2 a² u}`, for every `u > 0`. -/
theorem norm_vecCov_le_of_commutators (hH : H.IsHermitian) {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : ∀ k, hH.eigenvalues k = 0 ∨ γ ≤ hH.eigenvalues k) {ψ : n → ℂ} (hψ : vnorm ψ = 1)
    (h0 : H *ᵥ ψ = 0) (hs : ∀ v, H *ᵥ v = 0 → ∃ c : ℂ, v = c • ψ) {A B : Matrix n n ℂ}
    {a b u : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hbn : 0 ≤ b)
    (hb : ∀ t : ℝ, ‖evo H t B * A - A * evo H t B‖ ≤ b * (Real.exp (a * |t|) - 1)) :
    ‖vecCov ψ A B‖ ≤
      2 * ‖A‖ * ‖B‖ * Real.exp (-(u * γ ^ 2)) + 3 / 2 * b * Real.exp (2 * a ^ 2 * u) := by
  have hAB : A * B = B * A := by
    have h1 := hb 0
    rw [evo_zero, abs_zero, mul_zero, Real.exp_zero, sub_self, mul_zero] at h1
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h1)).symm
  have hP := kerProj_eq_ket hH hψ h0 hs
  have hsym : vecCov ψ B A = vecCov ψ A B := by rw [vecCov, vecCov, hAB]; ring
  set Θ := hermFn hH (halfErf u) with hΘ
  set Δ := (1 / 2 : ℂ) • (1 - kerProj hH) - Θ with hΔ
  have hΔ1 : ‖Δ‖ ≤ Real.exp (-(u * γ ^ 2)) := norm_filter_sub_le hH hγ hu hgap
  have h1 : ∀ C C' : Matrix n n ℂ, star ψ ⬝ᵥ ((C * (1 - ket ψ) * C') *ᵥ ψ) =
      2 * (star ψ ⬝ᵥ ((C * Θ * C') *ᵥ ψ) + star ψ ⬝ᵥ ((C * Δ * C') *ᵥ ψ)) := fun C C' => by
    have e : (1 - ket ψ : Matrix n n ℂ) = (2 : ℂ) • (Θ + Δ) := by
      rw [hΔ, add_sub_cancel, smul_smul, hP]; norm_num
    rw [e, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, dotProduct_smul, Matrix.mul_add, Matrix.add_mul,
      add_mulVec, dotProduct_add, smul_eq_mul]
  have h2 : vecCov ψ A B = (star ψ ⬝ᵥ ((A * Θ * B) *ᵥ ψ) + star ψ ⬝ᵥ ((B * Θ * A) *ᵥ ψ)) +
      (star ψ ⬝ᵥ ((A * Δ * B) *ᵥ ψ) + star ψ ⬝ᵥ ((B * Δ * A) *ᵥ ψ)) := by
    have e1 := (vecCov_eq hψ A B).trans (h1 A B)
    have e2 := (vecCov_eq hψ B A).trans (h1 B A)
    rw [hsym] at e2
    linear_combination (e1 + e2) / 2
  have h3 : ∀ C C' : Matrix n n ℂ, ‖star ψ ⬝ᵥ ((C * Δ * C') *ᵥ ψ)‖ ≤
      ‖C‖ * ‖C'‖ * Real.exp (-(u * γ ^ 2)) := fun C C' => by
    refine (norm_dot_mulVec_le hψ _).trans ((norm_mul_le _ _).trans ?_)
    calc ‖C * Δ‖ * ‖C'‖ ≤ ‖C‖ * ‖Δ‖ * ‖C'‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖C‖ * Real.exp (-(u * γ ^ 2)) * ‖C'‖ := by gcongr
      _ = _ := by ring
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  have h4 := norm_filter_le hH hψ h0 hu ha hbn hb
  have h5 := (norm_add_le _ _).trans (add_le_add (h3 A B) (h3 B A))
  linarith

end Gap

end BranchDecay

open BranchDecay in
/-- **Decay of correlations from a gap.** The Hamiltonian is a sum of Hermitian terms `h a` on sets `S a`
of diameter at most `δ a`, with `∑_{a : y ∈ S a} |S a| ‖h a‖ e^{μ δ a} ≤ C₁` at every site `y`. The unit
vector `ψ` spans its kernel, and all other energies are at least `γ > 0`. Then the covariance of two
operators on sets `X` and `Y` at a distance at least `l` is at most
`(2 + 3 |Y|) ‖A‖ ‖B‖ e^{-c l}` with the rate `c = μ γ² / (8 C₁² + γ²)`. -/
theorem norm_vecCov_le_of_gap {V I : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {J : Finset I}
    {h : I → Op V q} {S : I → Finset V} {δ : I → ℝ} {dist : V → V → ℕ} (hd : IsDist dist) {μ C₁ γ : ℝ}
    (hμ : 0 ≤ μ) (hC₁ : 0 ≤ C₁) (hγ : 0 < γ) (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hS : ∀ a ∈ J, SupportedOn (S a) (h a))
    (hδ : ∀ a ∈ J, ∀ x ∈ S a, ∀ y ∈ S a, (dist x y : ℝ) ≤ δ a)
    (hC : ∀ y, ∑ a ∈ J with y ∈ S a, (#(S a) : ℝ) * ‖h a‖ * Real.exp (μ * δ a) ≤ C₁)
    (hH : (∑ a ∈ J, h a).IsHermitian) (hgap : ∀ k, hH.eigenvalues k = 0 ∨ γ ≤ hH.eigenvalues k)
    {ψ : Word V q → ℂ} (hψ : vnorm ψ = 1) (h0 : (∑ a ∈ J, h a) *ᵥ ψ = 0)
    (hs : ∀ v, (∑ a ∈ J, h a) *ᵥ v = 0 → ∃ c : ℂ, v = c • ψ) {X Y : Finset V} {A B : Op V q}
    (hA : SupportedOn X A) (hB : SupportedOn Y B) {l : ℕ} (hl : ∀ x ∈ X, ∀ y ∈ Y, l ≤ dist x y) :
    ‖vecCov ψ A B‖ ≤ (2 + 3 * #Y) * ‖A‖ * ‖B‖ *
      Real.exp (-(μ * γ ^ 2 / (8 * C₁ ^ 2 + γ ^ 2) * l)) := by
  have hD : 0 < 8 * C₁ ^ 2 + γ ^ 2 := by positivity
  rcases (mul_nonneg hμ (Nat.cast_nonneg (α := ℝ) l)).eq_or_lt with h1 | h1
  · -- no decay to prove
    have h2 : μ * γ ^ 2 / (8 * C₁ ^ 2 + γ ^ 2) * l = 0 := by
      rw [show μ * γ ^ 2 / (8 * C₁ ^ 2 + γ ^ 2) * l = μ * l * (γ ^ 2 / (8 * C₁ ^ 2 + γ ^ 2)) by ring, ← h1,
        zero_mul]
    rw [h2, neg_zero, Real.exp_zero, mul_one, mul_assoc]
    refine (norm_vecCov_le hψ A B).trans (le_mul_of_one_le_left (by positivity) ?_)
    have : (0 : ℝ) ≤ #Y := Nat.cast_nonneg _
    linarith
  have hl0 : 0 < l := by
    rcases Nat.eq_zero_or_pos l with rfl | h
    · simp at h1
    · exact h
  have hl' : ∀ y ∈ Y, ∀ x ∈ X, l ≤ dist y x := fun y hy x hx => hd.comm x y ▸ hl x hx y hy
  have hlr := lieb_robinson_exp_tails hd hμ hh hS hδ hC hB hA (hd.disjoint hl0 hl') hl'
  set u := μ * l / (8 * C₁ ^ 2 + γ ^ 2) with hu
  have hu0 : 0 < u := by positivity
  have h2 := norm_vecCov_le_of_commutators hH hγ.le hgap hψ h0 hs (A := A) (B := B) (a := 2 * C₁)
    (b := 2 * ‖B‖ * ‖A‖ * (#Y * Real.exp (-(μ * l)))) hu0 (by positivity) (by positivity)
    fun t => (hlr t).trans_eq (by ring)
  have e1 : u * (8 * C₁ ^ 2 + γ ^ 2) = μ * l := by rw [hu]; field_simp
  have e2 : μ * γ ^ 2 / (8 * C₁ ^ 2 + γ ^ 2) * l = u * γ ^ 2 := by rw [hu]; ring
  have e3 : Real.exp (-(μ * l)) * Real.exp (2 * (2 * C₁) ^ 2 * u) = Real.exp (-(u * γ ^ 2)) := by
    rw [← Real.exp_add]; congr 1; linarith
  rw [e2]
  refine h2.trans_eq ?_
  calc _ = 2 * ‖A‖ * ‖B‖ * Real.exp (-(u * γ ^ 2)) + 3 * ‖A‖ * ‖B‖ * #Y *
        (Real.exp (-(μ * l)) * Real.exp (2 * (2 * C₁) ^ 2 * u)) := by ring
    _ = _ := by rw [e3]; ring

namespace BranchDecay

/-! ### The cone of a set in a list of gates -/

section Reach
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {g : Gate V q} {l l' : List (Gate V q)}
  {Z Z' : Finset V} {A : Op V q}

/-- The support reached from `Z` by a list of gates. The last gate of the list acts first. -/
def reach : List (Gate V q) → Finset V → Finset V
  | [], Z => Z
  | g :: l, Z => if Disjoint g.supp (reach l Z) then reach l Z else reach l Z ∪ g.supp

theorem reach_subset_cons (g : Gate V q) (l : List (Gate V q)) (Z : Finset V) :
    reach l Z ⊆ reach (g :: l) Z := by
  rw [reach]; split_ifs
  exacts [Subset.rfl, subset_union_left]

theorem subset_reach (l : List (Gate V q)) (Z : Finset V) : Z ⊆ reach l Z := by
  induction l with
  | nil => exact Subset.rfl
  | cons g l ih => exact ih.trans (reach_subset_cons g l Z)

theorem supp_subset_reach (h : ¬ Disjoint g.supp (reach l Z)) : g.supp ⊆ reach (g :: l) Z := by
  rw [reach, if_neg h]; exact subset_union_right

theorem reach_mono (h : l'.Sublist l) (hZ : Z' ⊆ Z) : reach l' Z' ⊆ reach l Z := by
  induction h with
  | slnil => exact hZ
  | cons g _ ih => exact ih.trans (reach_subset_cons _ _ _)
  | cons₂ g _ ih =>
    rw [reach]
    split_ifs with h1
    · exact ih.trans (reach_subset_cons _ _ _)
    · refine union_subset (ih.trans (reach_subset_cons _ _ _)) (supp_subset_reach fun h2 => h1 ?_)
      exact h2.mono_right ih

theorem conj_cons (g : Gate V q) (l : List (Gate V q)) (A : Op V q) :
    gprod (g :: l) * A * ginv (g :: l) = g.op * (gprod l * A * ginv l) * g.inv := by
  have h1 : gprod (g :: l) = g.op * gprod l := by simp [gprod]
  have h2 : ginv (g :: l) = ginv l * g.inv := by simp [ginv]
  rw [h1, h2]
  simp only [Matrix.mul_assoc]

theorem gate_conj_of_disjoint (hA : SupportedOn Z A) (h : Disjoint g.supp Z) :
    g.op * A * g.inv = A := by
  rw [(g.supp_op.commute hA h).eq, Matrix.mul_assoc, g.op_inv, Matrix.mul_one]

theorem supportedOn_reach (l : List (Gate V q)) (hA : SupportedOn Z A) :
    SupportedOn (reach l Z) (gprod l * A * ginv l) := by
  induction l with
  | nil => simpa [gprod, ginv] using hA
  | cons g l ih =>
    rw [conj_cons, reach]
    split_ifs with h
    · rwa [gate_conj_of_disjoint ih h]
    · exact ((g.supp_op.mono subset_union_right).mul (ih.mono subset_union_left)).mul
        (g.supp_inv.mono subset_union_right)

theorem conj_cons_of_disjoint (hA : SupportedOn Z A) (h : Disjoint g.supp (reach l Z)) :
    gprod (g :: l) * A * ginv (g :: l) = gprod l * A * ginv l := by
  rw [conj_cons, gate_conj_of_disjoint (supportedOn_reach l hA) h]

end Reach

/-! ### One gate -/

section OneGate
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {g : Gate V q} {Q R : Op V q}

/-- A weak gate changes an operator a little. -/
theorem norm_gate_conj_sub_le (h : g.size ≤ 1) (Q : Op V q) :
    ‖g.op * Q * g.inv - Q‖ ≤ 2 * g.size * ‖Q‖ := by
  have e : g.op * Q * g.inv - Q = (g.op - 1) * Q * g.inv + Q * (g.inv - 1) := by noncomm_ring
  have h1 : 0 ≤ ‖g.op - 1‖ := norm_nonneg _
  have h2 : 0 ≤ ‖g.inv - 1‖ := norm_nonneg _
  have h3 : ‖g.op - 1‖ + ‖g.inv - 1‖ ≤ 1 := h
  have h4 : ‖g.inv‖ ≤ 2 := by
    have h5 : ‖(1 : Op V q)‖ ≤ 1 := LocalProjection.norm_unitary_le_one (one_mem _)
    calc ‖g.inv‖ = ‖(g.inv - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖g.inv - 1‖ + ‖(1 : Op V q)‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have h5 : 0 ≤ ‖Q‖ := norm_nonneg _
  rw [e]
  calc _ ≤ ‖(g.op - 1) * Q * g.inv‖ + ‖Q * (g.inv - 1)‖ := norm_add_le _ _
    _ ≤ ‖g.op - 1‖ * ‖Q‖ * ‖g.inv‖ + ‖Q‖ * ‖g.inv - 1‖ :=
        add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
          (norm_nonneg _))) (norm_mul_le _ _)
    _ ≤ ‖g.op - 1‖ * ‖Q‖ * 2 + ‖Q‖ * ‖g.inv - 1‖ := by gcongr
    _ ≤ _ := by rw [Gate.size]; nlinarith

theorem norm_gate_conj_of_isUnitary (h : g.IsUnitary) (Q : Op V q) : ‖g.op * Q * g.inv‖ = ‖Q‖ := by
  have := norm_conj_reverse_of_isUnitary (l := [g]) (by simpa using h) Q
  simpa [gprod, ginv] using this

theorem norm_gate_conj_le (h : g.IsUnitary ∨ g.size ≤ 1) (Q : Op V q) :
    ‖g.op * Q * g.inv‖ ≤ Real.exp (2 * g.cost) * ‖Q‖ := by
  by_cases hu : g.IsUnitary
  · rw [norm_gate_conj_of_isUnitary hu, hu.cost_eq]; simp
  · have h1 := norm_gate_conj_sub_le (h.resolve_left hu) Q
    rw [Gate.cost, if_neg hu]
    have h2 := Real.add_one_le_exp (2 * g.size)
    calc ‖g.op * Q * g.inv‖ = ‖(g.op * Q * g.inv - Q) + Q‖ := by rw [sub_add_cancel]
      _ ≤ 2 * g.size * ‖Q‖ + ‖Q‖ := (norm_add_le _ _).trans (add_le_add_left h1 _)
      _ = (2 * g.size + 1) * ‖Q‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- One gate changes the commutator of a row with the adjoint of another row by at most `32` times its
size. A unitary gate does not change the norm of the commutator. -/
theorem norm_gate_comm_le (h : g.IsUnitary ∨ g.size ≤ 1) (hQ : ‖Q‖ ≤ 2) (hR : ‖R‖ ≤ 2)
    (hR' : ‖g.op * R * g.inv‖ ≤ 2) :
    ‖(g.op * Q * g.inv) * (g.op * R * g.inv)ᴴ - (g.op * R * g.inv)ᴴ * (g.op * Q * g.inv)‖ ≤
      ‖Q * Rᴴ - Rᴴ * Q‖ + 32 * g.cost := by
  by_cases hu : g.IsUnitary
  · have hi : g.inv = g.opᴴ := hu.inv_eq
    have h1 : g.opᴴ * g.op = 1 := by rw [← hi, g.inv_op]
    have e : (g.op * Q * g.inv) * (g.op * R * g.inv)ᴴ - (g.op * R * g.inv)ᴴ * (g.op * Q * g.inv) =
        g.op * (Q * Rᴴ - Rᴴ * Q) * g.inv := by
      have h2 : ∀ C : Op V q, g.opᴴ * (g.op * C) = C := fun C => by
        rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [hi]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, h2, Matrix.mul_sub,
        Matrix.sub_mul]
    rw [e, norm_gate_conj_of_isUnitary hu, hu.cost_eq, mul_zero, add_zero]
  · have hw := h.resolve_left hu
    rw [Gate.cost, if_neg hu]
    set Q' := g.op * Q * g.inv with hQ'
    set R' := g.op * R * g.inv with hR''
    have h1 : ‖Q' - Q‖ ≤ 4 * g.size := (norm_gate_conj_sub_le hw Q).trans (by
      nlinarith [g.size_nonneg])
    have h2 : ‖R' - R‖ ≤ 4 * g.size := (norm_gate_conj_sub_le hw R).trans (by
      nlinarith [g.size_nonneg])
    have e : Q' * R'ᴴ - R'ᴴ * Q' = (Q * Rᴴ - Rᴴ * Q) + (((Q' - Q) * R'ᴴ - R'ᴴ * (Q' - Q)) +
        (Q * (R' - R)ᴴ - (R' - R)ᴴ * Q)) := by
      rw [conjTranspose_sub]; noncomm_ring
    have h3 : ∀ C C' : Op V q, ‖C * C'ᴴ - C'ᴴ * C‖ ≤ 2 * (‖C‖ * ‖C'‖) := fun C C' => by
      have h4 := norm_mul_le C C'ᴴ
      have h5 := norm_mul_le C'ᴴ C
      rw [l2_opNorm_conjTranspose] at h4 h5
      have := norm_sub_le (C * C'ᴴ) (C'ᴴ * C)
      linarith
    have h4 := (h3 (Q' - Q) R').trans (mul_le_mul_of_nonneg_left
      (mul_le_mul h1 hR' (norm_nonneg _) (by positivity [g.size_nonneg])) zero_le_two)
    have h5 := (h3 Q (R' - R)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hQ h2 (norm_nonneg _) zero_le_two) zero_le_two)
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans ?_) _)
    linarith

/-- One weak gate changes the square of a row by at most `16` times its size. -/
theorem norm_gate_sq_sub_le (h : g.size ≤ 1) (hQ : ‖Q‖ ≤ 2) (hQ' : ‖g.op * Q * g.inv‖ ≤ 2) :
    ‖(g.op * Q * g.inv)ᴴ * (g.op * Q * g.inv) - Qᴴ * Q‖ ≤ 16 * g.size := by
  set Q' := g.op * Q * g.inv with hQ1
  have h1 : ‖Q' - Q‖ ≤ 4 * g.size := (norm_gate_conj_sub_le h Q).trans (by nlinarith [g.size_nonneg])
  have e : Q'ᴴ * Q' - Qᴴ * Q = (Q' - Q)ᴴ * Q' + Qᴴ * (Q' - Q) := by
    rw [conjTranspose_sub]; noncomm_ring
  have h2 := norm_mul_le (Q' - Q)ᴴ Q'
  have h3 := norm_mul_le Qᴴ (Q' - Q)
  rw [l2_opNorm_conjTranspose] at h2 h3
  have h0 := g.size_nonneg
  have h4 : ‖Q' - Q‖ * ‖Q'‖ ≤ 4 * g.size * 2 := mul_le_mul h1 hQ' (norm_nonneg _) (by linarith)
  have h5 : ‖Q‖ * ‖Q' - Q‖ ≤ 2 * (4 * g.size) := mul_le_mul hQ h1 (norm_nonneg _) zero_le_two
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

end OneGate

/-! ### Lists of unitary and weak gates with radii -/

section Lists
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {β : ℕ → ℝ} {μ : ℝ}
  {l : List (ℕ × Gate V q)} {p : ℕ × Gate V q} {b : Gate V q → ℝ}

/-- An increasing bound for the numbers of points of the balls. -/
structure BallBound (dist : V → V → ℕ) (β : ℕ → ℝ) : Prop where
  mono : Monotone β
  card_le : ∀ x r, (#(distBall dist x r) : ℝ) ≤ β r

/-- The weight of a gate of radius `p.1`, seen from the site `y`. It vanishes if the gate does not meet the
ball of radius `3 p.1`. The number `b g` is a bound for the size of the gate `g`. -/
def load (dist : V → V → ℕ) (β : ℕ → ℝ) (μ : ℝ) (b : Gate V q → ℝ) (y : V) (p : ℕ × Gate V q) : ℝ :=
  if Disjoint p.2.supp (distBall dist y (3 * p.1)) then 0 else
    β (2 * p.1) ^ 2 * b p.2 * Real.exp (2 * μ * p.1)

/-- **Unitary and weak gates with radii.** The last gate of the list acts first. When the gate `p.2` acts, the
cone of every site has the radius at most `p.1`. The weights of the gates that are not unitary add up to at
most `1/64` at every site. -/
structure WeakList (dist : V → V → ℕ) (β : ℕ → ℝ) (μ : ℝ) (l : List (ℕ × Gate V q)) : Prop where
  reach_subset : ∀ l₁ p l₂, l = l₁ ++ p :: l₂ → ∀ i,
    reach ((p :: l₂).map Prod.snd) {i} ⊆ distBall dist i p.1
  gates : ∀ p ∈ l, p.2.IsUnitary ∨ p.2.size ≤ 1
  load_le : ∀ y, (l.map (load dist β μ Gate.cost y)).sum ≤ 1 / 64

theorem load_nonneg (hb : ∀ g, 0 ≤ b g) (y : V) (p : ℕ × Gate V q) : 0 ≤ load dist β μ b y p := by
  unfold load; split_ifs
  · exact le_rfl
  · have := hb p.2; positivity

theorem sum_load_nonneg (hb : ∀ g, 0 ≤ b g) (y : V) (l : List (ℕ × Gate V q)) :
    0 ≤ (l.map (load dist β μ b y)).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact load_nonneg hb y p

theorem WeakList.tail (h : WeakList dist β μ (p :: l)) : WeakList dist β μ l where
  reach_subset l₁ p' l₂ e i := h.reach_subset (p :: l₁) p' l₂ (by rw [e]; rfl) i
  gates p' hp' := h.gates p' (List.mem_cons_of_mem _ hp')
  load_le y := by
    have h1 := h.load_le y
    rw [List.map_cons, List.sum_cons] at h1
    have := load_nonneg (dist := dist) (β := β) (μ := μ) Gate.cost_nonneg y p
    linarith

omit [DecidableEq V] in
theorem BallBound.one_le (hβ : BallBound dist β) (hd : IsDist dist) (x : V) (r : ℕ) : 1 ≤ β r := by
  refine le_trans ?_ (hβ.card_le x r)
  exact_mod_cast card_pos.mpr ⟨x, mem_distBall.mpr (by rw [hd.self]; exact Nat.zero_le _)⟩

theorem le_load (hβ : BallBound dist β) (hd : IsDist dist) (hμ : 0 ≤ μ) (hb : ∀ g, 0 ≤ b g) {y : V}
    (h : ¬ Disjoint p.2.supp (distBall dist y (3 * p.1))) :
    β (2 * p.1) * b p.2 ≤ load dist β μ b y p ∧ b p.2 ≤ load dist β μ b y p := by
  have h1 := hβ.one_le hd y (2 * p.1)
  have h2 : 1 ≤ Real.exp (2 * μ * p.1) := Real.one_le_exp (by positivity)
  have h3 := hb p.2
  rw [load, if_neg h]
  have h4 : β (2 * p.1) * b p.2 ≤ β (2 * p.1) ^ 2 * b p.2 * Real.exp (2 * μ * p.1) := by
    calc β (2 * p.1) * b p.2 ≤ β (2 * p.1) * (β (2 * p.1) * b p.2) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h3 h1) (by linarith)
      _ = β (2 * p.1) ^ 2 * b p.2 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h2
  exact ⟨h4, (le_mul_of_one_le_left h3 h1).trans h4⟩

omit [DecidableEq V] in
theorem not_disjoint_ball (hd : IsDist dist) {i y : V} {r : ℕ} {Z S : Finset V} (hS : ¬ Disjoint Z S)
    (hZ : Z ⊆ distBall dist i r) (hy : dist i y ≤ 2 * r) : ¬ Disjoint Z (distBall dist y (3 * r)) := by
  obtain ⟨x, hx, -⟩ := Finset.not_disjoint_iff.mp hS
  refine Finset.not_disjoint_iff.mpr ⟨x, hx, mem_distBall.mpr ?_⟩
  have h1 := mem_distBall.mp (hZ hx)
  have h2 := hd.triangle y i x
  rw [hd.comm y i] at h2
  omega

variable (w : Word V q)

theorem gateRow_cons (g : Gate V q) (l : List (Gate V q)) (i : V) :
    gateRow (g :: l) w i = g.op * gateRow l w i * g.inv := conj_cons g l _

theorem supportedOn_gateRow (l : List (Gate V q)) (i : V) :
    SupportedOn (reach l {i}) (gateRow l w i) := supportedOn_reach l (supportedOn_wrongLetter w i)

theorem gateRow_cons_of_disjoint {g : Gate V q} {l : List (Gate V q)} {i : V}
    (h : Disjoint g.supp (reach l {i})) : gateRow (g :: l) w i = gateRow l w i :=
  conj_cons_of_disjoint (supportedOn_wrongLetter w i) h

/-- The rows are bounded. -/
theorem WeakList.norm_gateRow_le (h : WeakList dist β μ l) (hβ : BallBound dist β) (hd : IsDist dist)
    (hμ : 0 ≤ μ) (i : V) : ‖gateRow (l.map Prod.snd) w i‖ ≤
      Real.exp (2 * (l.map (load dist β μ Gate.cost i)).sum) := by
  induction l with
  | nil => simpa [gateRow, gprod, ginv] using LocalProjection.norm_wrongLetter_le w i
  | cons p l ih =>
    have ih := ih h.tail
    have h0 := load_nonneg (dist := dist) (β := β) (μ := μ) Gate.cost_nonneg i p
    rw [List.map_cons, List.map_cons, List.sum_cons]
    by_cases hdis : Disjoint p.2.supp (reach (l.map Prod.snd) {i})
    · rw [gateRow_cons_of_disjoint w hdis]
      exact ih.trans (Real.exp_le_exp.mpr (by linarith))
    · have h1 := (supp_subset_reach hdis).trans (h.reach_subset [] p l rfl i)
      have h2 := (le_load hβ hd hμ Gate.cost_nonneg (not_disjoint_ball hd hdis h1
        (by rw [hd.self]; exact Nat.zero_le _))).2
      rw [gateRow_cons]
      refine (norm_gate_conj_le (h.gates p List.mem_cons_self) _).trans ?_
      calc _ ≤ Real.exp (2 * p.2.cost) * Real.exp (2 * (l.map (load dist β μ Gate.cost i)).sum) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

theorem WeakList.norm_gateRow_le_two (h : WeakList dist β μ l) (hβ : BallBound dist β) (hd : IsDist dist)
    (hμ : 0 ≤ μ) (i : V) : ‖gateRow (l.map Prod.snd) w i‖ ≤ 2 := by
  refine (h.norm_gateRow_le w hβ hd hμ i).trans ?_
  have h1 := h.load_le i
  calc Real.exp (2 * (l.map (load dist β μ Gate.cost i)).sum) ≤ Real.exp (1 / 2) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ 2 := by
        have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 := Real.exp_one_lt_d9
        nlinarith [Real.exp_pos (1 / 2)]

/-- **Eq. (39), first part.** The commutators of a row with the adjoints of the others. -/
theorem WeakList.sum_comm_le (h : WeakList dist β μ l) (hβ : BallBound dist β) (hd : IsDist dist)
    (hμ : 0 ≤ μ) (i : V) :
    ∑ j ∈ univ.erase i, ‖gateRow (l.map Prod.snd) w i * (gateRow (l.map Prod.snd) w j)ᴴ -
      (gateRow (l.map Prod.snd) w j)ᴴ * gateRow (l.map Prod.snd) w i‖ ≤
      32 * (l.map (load dist β μ Gate.cost i)).sum := by
  induction l with
  | nil =>
    refine (sum_eq_zero fun j _ => ?_).le.trans (by simp)
    have e : ∀ j, gateRow (([] : List (ℕ × Gate V q)).map Prod.snd) w j = wrongLetter w j := fun j => by
      simp [gateRow, gprod, ginv]
    rw [e, e, (wrongLetter_isProj w j).adj, wrongLetter_comm, sub_self, norm_zero]
  | cons p l ih =>
    have ih := ih h.tail
    have hN := h.tail.norm_gateRow_le_two w hβ hd hμ
    have hN' := h.norm_gateRow_le_two w hβ hd hμ
    have hR := h.reach_subset [] p l rfl
    set l₀ := l.map Prod.snd with hl₀
    rw [List.map_cons] at hN' hR ⊢
    have hstep : ∀ j, ‖gateRow (p.2 :: l₀) w i * (gateRow (p.2 :: l₀) w j)ᴴ -
        (gateRow (p.2 :: l₀) w j)ᴴ * gateRow (p.2 :: l₀) w i‖ ≤
        ‖gateRow l₀ w i * (gateRow l₀ w j)ᴴ - (gateRow l₀ w j)ᴴ * gateRow l₀ w i‖ +
        if j ∈ distBall dist i (2 * p.1) ∧ ¬ Disjoint p.2.supp (distBall dist i (3 * p.1)) then
          32 * p.2.cost else 0 := fun j => by
      have h0 : (0 : ℝ) ≤ if j ∈ distBall dist i (2 * p.1) ∧
          ¬ Disjoint p.2.supp (distBall dist i (3 * p.1)) then 32 * p.2.cost else 0 := by
        split_ifs
        exacts [by have := p.2.cost_nonneg; positivity, le_rfl]
      by_cases hij : Disjoint p.2.supp (reach l₀ {i}) ∧ Disjoint p.2.supp (reach l₀ {j})
      · rw [gateRow_cons_of_disjoint w hij.1, gateRow_cons_of_disjoint w hij.2]
        exact le_add_of_nonneg_right h0
      by_cases hdis : Disjoint (reach (p.2 :: l₀) {i}) (reach (p.2 :: l₀) {j})
      · rw [((supportedOn_gateRow w (p.2 :: l₀) i).commute
          (supportedOn_gateRow w (p.2 :: l₀) j).conjTranspose hdis).eq, sub_self, norm_zero]
        positivity
      obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hdis
      have h1 := mem_distBall.mp (hR i hz1)
      have h2 := mem_distBall.mp (hR j hz2)
      have h3 : dist i j ≤ 2 * p.1 := by
        have := hd.triangle i z j
        rw [hd.comm z j] at this
        omega
      have h4 : ¬ Disjoint p.2.supp (distBall dist i (3 * p.1)) := by
        rcases not_and_or.mp hij with hi | hj
        · exact not_disjoint_ball hd hi ((supp_subset_reach hi).trans (hR i))
            (by rw [hd.self]; exact Nat.zero_le _)
        · exact not_disjoint_ball hd hj ((supp_subset_reach hj).trans (hR j)) (by rwa [hd.comm])
      rw [if_pos ⟨mem_distBall.mpr h3, h4⟩]
      have h5 := hN' j
      rw [gateRow_cons] at h5
      rw [gateRow_cons, gateRow_cons]
      exact norm_gate_comm_le (h.gates p List.mem_cons_self) (hN i) (hN j) h5
    rw [List.map_cons, List.sum_cons, mul_add, add_comm]
    refine (sum_le_sum fun j _ => hstep j).trans ?_
    rw [sum_add_distrib]
    refine add_le_add ih ?_
    by_cases hm : Disjoint p.2.supp (distBall dist i (3 * p.1))
    · simp only [hm, not_true_eq_false, and_false, if_false, sum_const_zero]
      exact mul_nonneg (by norm_num) (load_nonneg Gate.cost_nonneg i p)
    · simp only [hm, not_false_eq_true, and_true]
      have hc := p.2.cost_nonneg
      calc ∑ j ∈ univ.erase i, (if j ∈ distBall dist i (2 * p.1) then 32 * p.2.cost else 0)
          ≤ ∑ j, (if j ∈ distBall dist i (2 * p.1) then 32 * p.2.cost else 0) :=
            sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => by split_ifs <;> positivity
        _ = #(distBall dist i (2 * p.1)) * (32 * p.2.cost) := by
            rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
        _ ≤ β (2 * p.1) * (32 * p.2.cost) := by gcongr; exact hβ.card_le _ _
        _ = 32 * (β (2 * p.1) * p.2.cost) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_load hβ hd hμ Gate.cost_nonneg hm).1 (by norm_num)

end Lists

section Decomposition
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {β : ℕ → ℝ} {μ : ℝ}

omit [DecidableEq V] in
theorem sum_index {M : Type*} [AddCommMonoid M] (n : ℕ) (F : V × ℕ → M) :
    ∑ a ∈ (univ : Finset V) ×ˢ range (n + 1), F a =
      ∑ a ∈ (univ : Finset V) ×ˢ range n, F a + ∑ i, F (i, n) := by
  rw [sum_product, sum_product, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_range_succ _ _

/-- The square `q_i† q_i` of a row. -/
def sqRow (l : List (Gate V q)) (w : Word V q) (i : V) : Op V q := (gateRow l w i)ᴴ * gateRow l w i

theorem sqRow_isHermitian (l : List (Gate V q)) (w : Word V q) (i : V) : (sqRow l w i).IsHermitian :=
  isHermitian_conjTranspose_mul_self _

theorem supportedOn_sqRow (l : List (Gate V q)) (w : Word V q) (i : V) :
    SupportedOn (reach l {i}) (sqRow l w i) :=
  (supportedOn_gateRow w l i).conjTranspose.mul (supportedOn_gateRow w l i)

/-- **Eq. (39), second part.** The list `B` acts first, and every cone in it has a radius at most `ρ`. The
gates of the list `T` are weak. The square of every row is the sum of one term for the list `B` and of one
term for every gate of `T`. The weighted sum of the norms of the terms at a site is bounded. -/
theorem exists_decomposition (hβ : BallBound dist β) (hd : IsDist dist) (hμ : 0 ≤ μ) (w : Word V q)
    {B : List (ℕ × Gate V q)} {ρ : ℕ} (hB : ∀ i, reach (B.map Prod.snd) {i} ⊆ distBall dist i ρ)
    (T : List (ℕ × Gate V q)) (h : WeakList dist β μ (T ++ B)) (hT : ∀ p ∈ T, p.2.size ≤ 1) :
    ∃ (v : V × ℕ → Op V q) (S : V × ℕ → Finset V) (δ : V × ℕ → ℝ), (∀ a, (v a).IsHermitian) ∧
      (∀ a, SupportedOn (S a) (v a)) ∧
      (∀ i, sqRow ((T ++ B).map Prod.snd) w i =
        ∑ a ∈ (univ : Finset V) ×ˢ range (T.length + 1) with a.1 = i, v a) ∧
      (∀ a, ∀ x ∈ S a, ∀ y ∈ S a, (dist x y : ℝ) ≤ δ a) ∧
      ∀ y, ∑ a ∈ (univ : Finset V) ×ˢ range (T.length + 1) with y ∈ S a,
        (#(S a) : ℝ) * ‖v a‖ * Real.exp (μ * δ a) ≤
          4 * β ρ ^ 2 * Real.exp (2 * μ * ρ) + 16 * (T.map (load dist β μ Gate.size y)).sum := by
  have hdiam : ∀ (i : V) (r : ℕ), ∀ x ∈ distBall dist i r, ∀ y ∈ distBall dist i r,
      (dist x y : ℝ) ≤ 2 * (r : ℝ) := fun i r x hx y hy => by
    have h1 := mem_distBall.mp hx
    have h2 := mem_distBall.mp hy
    have h3 := hd.triangle x i y
    rw [hd.comm x i] at h3
    exact_mod_cast (by omega : dist x y ≤ 2 * r)
  have hnorm : ∀ {l : List (ℕ × Gate V q)}, WeakList dist β μ l → ∀ i,
      ‖sqRow (l.map Prod.snd) w i‖ ≤ 4 := fun {l} hl i => by
    have h1 := hl.norm_gateRow_le_two w hβ hd hμ i
    rw [sqRow, l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg (gateRow (l.map Prod.snd) w i)]
  induction T with
  | nil =>
    refine ⟨fun a => sqRow (B.map Prod.snd) w a.1, fun a => reach (B.map Prod.snd) {a.1},
      fun _ => 2 * ρ, fun a => sqRow_isHermitian _ w _, fun a => supportedOn_sqRow _ w _, fun i => ?_,
      fun a x hx y hy => hdiam a.1 ρ x (hB _ hx) y (hB _ hy), fun y => ?_⟩
    · rw [sum_filter, List.length_nil, sum_index]
      simp
    · rw [sum_filter, List.length_nil, sum_index]
      simp only [range_zero, product_empty, sum_empty, zero_add, List.map_nil, List.sum_nil, mul_zero,
        add_zero]
      have hE : Real.exp (μ * (2 * ρ)) = Real.exp (2 * μ * ρ) := by congr 1; ring
      have h1 : ∀ i, (if y ∈ reach (B.map Prod.snd) {i} then (#(reach (B.map Prod.snd) {i}) : ℝ) *
          ‖sqRow (B.map Prod.snd) w i‖ * Real.exp (μ * (2 * ρ)) else 0) ≤
          if i ∈ distBall dist y ρ then β ρ * 4 * Real.exp (2 * μ * ρ) else 0 := fun i => by
        have hβ0 := (zero_le_one.trans (hβ.one_le hd i ρ))
        split_ifs with h2 h3 h3
        · rw [hE]
          have h4 : (#(reach (B.map Prod.snd) {i}) : ℝ) ≤ β ρ :=
            (by exact_mod_cast card_le_card (hB i) : (_ : ℝ) ≤ #(distBall dist i ρ)).trans (hβ.card_le i ρ)
          have h5 := hnorm h i
          simp only [List.nil_append] at h5
          gcongr
        · refine absurd (mem_distBall.mpr ?_) h3
          rw [hd.comm]; exact mem_distBall.mp (hB i h2)
        · positivity
        · exact le_rfl
      refine (sum_le_sum fun i _ => h1 i).trans ?_
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      have hβ0 := (zero_le_one.trans (hβ.one_le hd y ρ))
      calc (#(distBall dist y ρ) : ℝ) * (β ρ * 4 * Real.exp (2 * μ * ρ))
          ≤ β ρ * (β ρ * 4 * Real.exp (2 * μ * ρ)) := by gcongr; exact hβ.card_le y ρ
        _ = _ := by ring
  | cons p T ih =>
    have h' : WeakList dist β μ (T ++ B) := h.tail
    obtain ⟨v, S, δ, h1, h2, h3, h4, h5⟩ := ih h' fun p' hp' => hT p' (List.mem_cons_of_mem _ hp')
    have hR := h.reach_subset [] p (T ++ B) rfl
    have hs := hT p List.mem_cons_self
    have hN := h'.norm_gateRow_le_two w hβ hd hμ
    have hN' := h.norm_gateRow_le_two w hβ hd hμ
    set l₀ := (T ++ B).map Prod.snd with hl₀
    have hl : (p :: T ++ B).map Prod.snd = p.2 :: l₀ := rfl
    have hR : ∀ i, reach (p.2 :: l₀) {i} ⊆ distBall dist i p.1 := hR
    rw [hl] at hN' ⊢
    set n := T.length + 1 with hn
    -- the new terms
    set v' : V → Op V q := fun i => sqRow (p.2 :: l₀) w i - sqRow l₀ w i with hv'
    set S' : V → Finset V := fun i => if Disjoint p.2.supp (reach l₀ {i}) then ∅ else
      reach (p.2 :: l₀) {i} with hS'
    have hzero : ∀ i, Disjoint p.2.supp (reach l₀ {i}) → v' i = 0 := fun i hi => by
      simp only [hv', sqRow, gateRow_cons_of_disjoint w hi, sub_self]
    refine ⟨fun a => if a.2 = n then v' a.1 else v a, fun a => if a.2 = n then S' a.1 else S a,
      fun a => if a.2 = n then 2 * (p.1 : ℝ) else δ a, fun a => ?_, fun a => ?_, fun i => ?_, fun a => ?_,
      fun y => ?_⟩
    · beta_reduce; split_ifs
      exacts [(sqRow_isHermitian _ w _).sub (sqRow_isHermitian _ w _), h1 a]
    · beta_reduce
      split_ifs with ha
      · by_cases hi : Disjoint p.2.supp (reach l₀ {a.1})
        · rw [hzero _ hi]; exact supportedOn_zero _
        · simp only [hS', if_neg hi]
          exact (supportedOn_sqRow _ w _).sub ((supportedOn_sqRow _ w _).mono (reach_subset_cons _ _ _))
      · exact h2 a
    · rw [List.length_cons, sum_filter, sum_index]
      have e1 : ∑ a ∈ (univ : Finset V) ×ˢ range n, (if a.1 = i then (if a.2 = n then v' a.1 else v a)
          else 0) = sqRow l₀ w i := by
        rw [h3 i, sum_filter]
        refine sum_congr rfl fun a ha => ?_
        have h6 : a.2 ≠ n := (mem_range.mp (mem_product.mp ha).2).ne
        rw [if_neg h6]
      have e2 : ∑ j, (if j = i then (if n = n then v' j else v (j, n)) else 0) = v' i := by
        simp
      rw [e1]
      refine Eq.trans ?_ (congrArg (sqRow l₀ w i + ·) e2.symm)
      simp only [hv', add_sub_cancel]
    · beta_reduce
      split_ifs with ha
      · intro x hx y hy
        by_cases hi : Disjoint p.2.supp (reach l₀ {a.1})
        · simp [hS', if_pos hi] at hx
        · simp only [hS', if_neg hi] at hx hy
          exact hdiam a.1 p.1 x (hR _ hx) y (hR _ hy)
      · exact h4 a
    · rw [List.length_cons, sum_filter, sum_index, List.map_cons, List.sum_cons]
      have e1 : ∑ a ∈ (univ : Finset V) ×ˢ range n, (if y ∈ (if a.2 = n then S' a.1 else S a) then
          (#(if a.2 = n then S' a.1 else S a) : ℝ) * ‖if a.2 = n then v' a.1 else v a‖ *
            Real.exp (μ * if a.2 = n then 2 * (p.1 : ℝ) else δ a) else 0) ≤
          4 * β ρ ^ 2 * Real.exp (2 * μ * ρ) + 16 * (T.map (load dist β μ Gate.size y)).sum := by
        refine le_trans (le_of_eq ?_) (h5 y)
        rw [sum_filter]
        refine sum_congr rfl fun a ha => ?_
        have h6 : a.2 ≠ n := (mem_range.mp (mem_product.mp ha).2).ne
        simp only [if_neg h6]
      have e2 : ∑ j, (if y ∈ S' j then (#(S' j) : ℝ) * ‖v' j‖ * Real.exp (μ * (2 * p.1)) else 0) ≤
          16 * load dist β μ Gate.size y p := by
        have hE : Real.exp (μ * (2 * p.1)) = Real.exp (2 * μ * p.1) := by congr 1; ring
        have hs0 := p.2.size_nonneg
        by_cases hm : Disjoint p.2.supp (distBall dist y (3 * p.1))
        · refine (sum_eq_zero fun j _ => if_neg fun hy => ?_).le.trans
            (mul_nonneg (by norm_num) (load_nonneg Gate.size_nonneg y p))
          by_cases hj : Disjoint p.2.supp (reach l₀ {j})
          · simp [hS', if_pos hj] at hy
          · simp only [hS', if_neg hj] at hy
            refine not_disjoint_ball hd hj ((supp_subset_reach hj).trans (hR j)) ?_ hm
            have := mem_distBall.mp (hR j hy)
            omega
        have h7 : ∀ j, (if y ∈ S' j then (#(S' j) : ℝ) * ‖v' j‖ * Real.exp (μ * (2 * p.1)) else 0) ≤
            if j ∈ distBall dist y p.1 then β (2 * p.1) * (16 * p.2.size) * Real.exp (2 * μ * p.1)
              else 0 := fun j => by
          have hβ0 := (zero_le_one.trans (hβ.one_le hd j (2 * p.1)))
          by_cases hj : Disjoint p.2.supp (reach l₀ {j})
          · simp only [hS', if_pos hj, notMem_empty, if_false]
            split_ifs <;> positivity
          simp only [hS', if_neg hj]
          split_ifs with h8 h9 h9
          · rw [hE]
            have h10 : (#(reach (p.2 :: l₀) {j}) : ℝ) ≤ β (2 * p.1) :=
              ((by exact_mod_cast card_le_card (hR j) : (_ : ℝ) ≤ #(distBall dist j p.1)).trans
                (hβ.card_le j p.1)).trans (hβ.mono (by omega))
            have h11 : ‖v' j‖ ≤ 16 * p.2.size := by
              have h12 := hN' j
              rw [gateRow_cons] at h12
              have := norm_gate_sq_sub_le hs (hN j) h12
              rwa [← gateRow_cons] at this
            gcongr
          · refine absurd (mem_distBall.mpr ?_) h9
            rw [hd.comm]; exact mem_distBall.mp (hR j h8)
          · positivity
          · exact le_rfl
        refine (sum_le_sum fun j _ => h7 j).trans ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, load, if_neg hm]
        have hβ0 := (zero_le_one.trans (hβ.one_le hd y (2 * p.1)))
        calc (#(distBall dist y p.1) : ℝ) * (β (2 * p.1) * (16 * p.2.size) * Real.exp (2 * μ * p.1))
            ≤ β (2 * p.1) * (β (2 * p.1) * (16 * p.2.size) * Real.exp (2 * μ * p.1)) := by
              gcongr
              exact (hβ.card_le y p.1).trans (hβ.mono (by omega))
          _ = _ := by ring
      have e3 : ∑ j, (if y ∈ (if n = n then S' j else S (j, n)) then
          (#(if n = n then S' j else S (j, n)) : ℝ) * ‖if n = n then v' j else v (j, n)‖ *
            Real.exp (μ * if n = n then 2 * (p.1 : ℝ) else δ (j, n)) else 0) ≤
          16 * load dist β μ Gate.size y p := by simpa only [if_true] using e2
      linarith [add_le_add e1 e3]

/-- **Lemma 4, the auxiliary Hamiltonian.** The rows of the list `T ++ B` satisfy the hypotheses of Lemma 38
of the paper on the depth of Gibbs states: small commutators, hence a gap `1/2`, and local terms with small
tails. -/
theorem exists_localRows_of_weakList (hβ : BallBound dist β) (hd : IsDist dist) (hμ : 0 ≤ μ) (w : Word V q)
    {B T : List (ℕ × Gate V q)} {ρ : ℕ} (hB : ∀ i, reach (B.map Prod.snd) {i} ⊆ distBall dist i ρ)
    (h : WeakList dist β μ (T ++ B)) (hT : ∀ p ∈ T, p.2.size ≤ 1)
    (hTl : ∀ y, (T.map (load dist β μ Gate.size y)).sum ≤ 1 / 64) :
    ∃ (v : V × ℕ → Op V q) (S : V × ℕ → Finset V) (δ : V × ℕ → ℝ),
      LocalRows dist μ (4 * β ρ ^ 2 * Real.exp (2 * μ * ρ) + 1) (gateRow ((T ++ B).map Prod.snd) w)
        ((univ : Finset V) ×ˢ range (T.length + 1)) Prod.fst v S δ := by
  obtain ⟨v, S, δ, h1, h2, h3, h4, h5⟩ := exists_decomposition hβ hd hμ w hB T h hT
  refine ⟨v, S, δ, gateRow_mul_self _ w, gateRow_comm _ w, fun i => ?_, fun a _ => h1 a, fun a _ => h2 a, h3,
    fun a _ => h4 a, fun y => (h5 y).trans ?_⟩
  · refine (h.sum_comm_le w hβ hd hμ i).trans ?_
    linarith [h.load_le i]
  · linarith [hTl y]

end Decomposition

/-- **Lemma 38 setting implies decay of correlations.** The unit vector `ψ` spans the common kernel of the
rows. -/
theorem norm_vecCov_le_of_localRows {V ι α : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] {q : ℕ} {dist : V → V → ℕ} {μ C₁ : ℝ} {Q : ι → Op V q} {T : Finset α} {row : α → ι}
    {v : α → Op V q} {S : α → Finset V} {δ : α → ℝ} (h : LocalRows dist μ C₁ Q T row v S δ)
    (hd : IsDist dist) (hμ : 0 ≤ μ) (hC₁ : 0 ≤ C₁) {ψ : Word V q → ℂ} (hψ : vnorm ψ = 1)
    (h0 : ∀ i, Q i *ᵥ ψ = 0) (hs : ∀ u, (∀ i, Q i *ᵥ u = 0) → ∃ c : ℂ, u = c • ψ) {X Y : Finset V}
    {A B : Op V q} (hA : SupportedOn X A) (hB : SupportedOn Y B) {l : ℕ}
    (hl : ∀ x ∈ X, ∀ y ∈ Y, l ≤ dist x y) :
    ‖vecCov ψ A B‖ ≤ (2 + 3 * #Y) * ‖A‖ * ‖B‖ * Real.exp (-(μ / (32 * C₁ ^ 2 + 1) * l)) := by
  have e1 : rowHam Q univ = ∑ a ∈ T, v a := by
    rw [h.rowHam_eq, filter_true_of_mem fun a _ => mem_univ _]
  have hH := rowHam_isHermitian Q univ
  have hgap : ∀ (hH : (rowHam Q univ).IsHermitian) (k : Word V q), hH.eigenvalues k = 0 ∨
      1 / 2 ≤ hH.eigenvalues k := fun _ k => h.gap univ k
  have h2 : ∀ {u : Word V q → ℂ}, rowHam Q univ *ᵥ u = 0 ↔ ∀ i, Q i *ᵥ u = 0 := fun {u} =>
    rowHam_mulVec_eq_zero.trans ⟨fun h i => h i (mem_univ i), fun h i _ => h i⟩
  have h3 := h2.mpr h0
  have h4 : ∀ u, rowHam Q univ *ᵥ u = 0 → ∃ c : ℂ, u = c • ψ := fun u hu => hs u (h2.mp hu)
  rw [e1] at hH hgap h3 h4
  refine (norm_vecCov_le_of_gap hd hμ hC₁ (by norm_num : (0 : ℝ) < 1 / 2) h.herm h.supp h.diam h.weight hH
    (hgap hH) hψ h3 h4 hA hB hl).trans_eq ?_
  congr 3
  field_simp
  ring

/-! ### Layers of disjoint gates -/

section Layers
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {β : ℕ → ℝ} {μ : ℝ}
  {m l : List (Gate V q)} {Z : Finset V} {x i : V} {b : Gate V q → ℝ}

/-- In one layer only the gates that meet the cone before the layer enlarge it. -/
theorem mem_reach_layer (hm : DisjointLayer m) (hx : x ∈ reach (m ++ l) Z) :
    x ∈ reach l Z ∨ ∃ g ∈ m, x ∈ g.supp ∧ ¬ Disjoint g.supp (reach l Z) := by
  induction m generalizing x with
  | nil => exact Or.inl hx
  | cons g m ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hm
    have lift : ∀ {y}, y ∈ reach (m ++ l) Z →
        y ∈ reach l Z ∨ ∃ g' ∈ g :: m, y ∈ g'.supp ∧ ¬ Disjoint g'.supp (reach l Z) := fun hy =>
      (ih h2 hy).imp id fun ⟨g', hg', h⟩ => ⟨g', List.mem_cons_of_mem _ hg', h⟩
    rw [List.cons_append, reach] at hx
    split_ifs at hx with hd
    · exact lift hx
    rcases mem_union.mp hx with hx | hx
    · exact lift hx
    refine Or.inr ⟨g, List.mem_cons_self, hx, ?_⟩
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hd
    rcases ih h2 hz2 with h3 | ⟨g', hg', h3, -⟩
    · exact Finset.not_disjoint_iff.mpr ⟨z, hz1, h3⟩
    · exact absurd h3 (Finset.disjoint_left.mp (h1 g' hg') hz1)

theorem reach_layer_subset (hd : IsDist dist) (hm : DisjointLayer m) {d r : ℕ}
    (hdiam : ∀ g ∈ m, ∀ x ∈ g.supp, ∀ y ∈ g.supp, dist x y ≤ d)
    (h : reach l {i} ⊆ distBall dist i r) : reach (m ++ l) {i} ⊆ distBall dist i (r + d) := by
  intro x hx
  rw [mem_distBall]
  rcases mem_reach_layer hm hx with h1 | ⟨g, hg, h1, h2⟩
  · exact (mem_distBall.mp (h h1)).trans (Nat.le_add_right _ _)
  · obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp h2
    exact (hd.triangle i z x).trans (add_le_add (mem_distBall.mp (h hz2)) (hdiam g hg z hz1 x h1))

/-- The gates of one layer with a common radius. -/
def tag (r : ℕ) (m : List (Gate V q)) : List (ℕ × Gate V q) := m.map fun g => (r, g)

theorem map_snd_tag (r : ℕ) (m : List (Gate V q)) : (tag r m).map Prod.snd = m := by
  rw [tag, List.map_map]; exact List.map_id _

/-- The radii bound the cones. -/
def Radii (dist : V → V → ℕ) : List (ℕ × Gate V q) → Prop
  | [] => True
  | p :: l => (∀ i, reach ((p :: l).map Prod.snd) {i} ⊆ distBall dist i p.1) ∧ Radii dist l

theorem Radii.split {l : List (ℕ × Gate V q)} (h : Radii dist l) :
    ∀ l₁ p l₂, l = l₁ ++ p :: l₂ → ∀ i, reach ((p :: l₂).map Prod.snd) {i} ⊆ distBall dist i p.1 := by
  intro l₁
  induction l₁ generalizing l with
  | nil => intro p l₂ e; rw [e] at h; exact h.1
  | cons p' l₁ ih => intro p l₂ e; rw [e] at h; exact ih h.2 p l₂ rfl

theorem radii_tag_append {l : List (ℕ × Gate V q)} {r : ℕ} (hl : Radii dist l)
    (h : ∀ i, reach (m ++ l.map Prod.snd) {i} ⊆ distBall dist i r) : Radii dist (tag r m ++ l) := by
  induction m with
  | nil => exact hl
  | cons g m ih =>
    refine ⟨fun i => ?_, ih fun i => (reach_subset_cons g _ _).trans (h i)⟩
    have e : ((r, g) :: (tag r m ++ l)).map Prod.snd = (g :: m) ++ l.map Prod.snd := by
      rw [List.map_cons, List.map_append, map_snd_tag]; rfl
    exact (congrArg (reach · {i}) e).trans_subset (h i)

/-- The weights of one layer: at most as many gates count as there are points in the ball. -/
theorem sum_load_layer_le (hβ : BallBound dist β) (hm : DisjointLayer m) {η : ℝ} (hη : 0 ≤ η)
    (hb : ∀ g ∈ m, b g ≤ η) (r : ℕ) (y : V) :
    ((tag r m).map (load dist β μ b y)).sum ≤ β (3 * r) * (β (2 * r) ^ 2 * η * Real.exp (2 * μ * r)) := by
  have e : ∀ m : List (Gate V q), ((tag r m).map (load dist β μ b y)).sum =
      ((m.filter fun g => decide (¬ Disjoint g.supp (distBall dist y (3 * r)))).map
        fun g => β (2 * r) ^ 2 * b g * Real.exp (2 * μ * r)).sum := fun m => by
    induction m with
    | nil => rfl
    | cons g m ih =>
      have h1 : (tag r (g :: m)) = (r, g) :: tag r m := rfl
      rw [h1, List.map_cons, List.sum_cons, ih, List.filter_cons, load]
      by_cases hg : Disjoint g.supp (distBall dist y (3 * r))
      · simp [hg]
      · simp [hg]
  rw [e]
  set F := m.filter fun g => decide (¬ Disjoint g.supp (distBall dist y (3 * r))) with hF
  have h1 : F.length ≤ #(distBall dist y (3 * r)) :=
    length_le_card_of_pairwise_disjoint (S := Gate.supp) (hm.filter _) fun g hg => by
      simpa using (List.mem_filter.mp hg).2
  have h2 := List.sum_le_card_nsmul (F.map fun g => β (2 * r) ^ 2 * b g * Real.exp (2 * μ * r))
    (β (2 * r) ^ 2 * η * Real.exp (2 * μ * r)) fun s hs => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
      have := hb g (List.mem_filter.mp hg).1
      gcongr
  rw [List.length_map, nsmul_eq_mul] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (by exact_mod_cast h1 : (F.length : ℝ) ≤ #(distBall dist y (3 * r))).trans (hβ.card_le y _)

/-- A sum over a list of lengths, in which every length occurs at most `M` times. -/
theorem sum_map_le_of_count {l : List ℕ} {F : ℕ → ℝ} (hF : ∀ r, 0 ≤ F r) {M s N : ℕ}
    (hl : ∀ r ∈ l, s ≤ r ∧ r < N) (hc : ∀ r ∈ l, (l.filter fun t => decide (t = r)).length ≤ M) :
    (l.map F).sum ≤ M * ∑ r ∈ Ico s N, F r := by
  rw [Finset.sum_list_map_count, mul_sum]
  refine (sum_le_sum fun r hr => ?_).trans (sum_le_sum_of_subset_of_nonneg (s := l.toFinset)
    (fun r hr => mem_Ico.mpr (hl r (List.mem_toFinset.mp hr))) fun r _ _ =>
      mul_nonneg (Nat.cast_nonneg M) (hF r))
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hF r)
  have h1 := hc r (List.mem_toFinset.mp hr)
  have h2 : l.count r = (l.filter fun t => decide (t = r)).length := by
    rw [List.count, List.countP_eq_length_filter]
    congr 1
  rw [h2]
  exact_mod_cast h1

end Layers

/-! ### Numerical estimates -/

/-- The series over the lengths of the corrections. -/
theorem exists_tail_le (dim : ℕ) {c : ℝ} (hc : 0 < c) : ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ s, s₀ ≤ s → ∀ N,
    ∑ r ∈ Ico s N, (1 + r : ℝ) ^ (3 * dim) * Real.exp (r - c * (r * Real.log r)) ≤
      Real.exp (-(c / 2 * (s * Real.log s))) := by
  obtain ⟨ℓ₀, h1, h2⟩ := LocalProjection.exists_radiusTail_le 1 0 (3 * dim) (half_pos hc)
  refine ⟨max ℓ₀ ⌈Real.exp (4 / c)⌉₊, h1.trans (le_max_left _ _), fun s hs N => ?_⟩
  have h3 : ∀ r ∈ Ico s N, (1 + r : ℝ) ^ (3 * dim) * Real.exp (r - c * (r * Real.log r)) ≤
      Real.exp (-(c / 2 * (s * Real.log s))) * LocalProjection.radiusTail 1 0 (3 * dim) (c / 2) r := by
    intro r hr
    have hsr := (mem_Ico.mp hr).1
    have hr0 : Real.exp (4 / c) ≤ r :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hs).trans hsr)
    have hrpos : (0 : ℝ) < r := (Real.exp_pos _).trans_le hr0
    have hlog : 4 / c ≤ Real.log r := (Real.le_log_iff_exp_le hrpos).mpr hr0
    have hspos : 1 ≤ s := (h1.trans (le_max_left _ _)).trans hs
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hspos
    have hsr' : (s : ℝ) ≤ r := by exact_mod_cast hsr
    have h4 : (s : ℝ) * Real.log s ≤ r * Real.log r :=
      mul_le_mul hsr' (Real.log_le_log (by linarith) hsr') (Real.log_nonneg hs') hrpos.le
    have h5 : (r : ℝ) ≤ c / 4 * (r * Real.log r) := by
      rw [div_le_iff₀ hc] at hlog
      nlinarith
    have h6 : (1 + r : ℝ) ^ (3 * dim) ≤ (1 + 2 * (1 : ℕ) * r) ^ (2 * (3 * dim)) := by
      have h7 : (1 : ℝ) ≤ 1 + 2 * (1 : ℕ) * r := by push_cast; linarith
      exact (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _).trans
        (pow_le_pow_right₀ h7 (by omega))
    calc (1 + r : ℝ) ^ (3 * dim) * Real.exp (r - c * (r * Real.log r))
        ≤ (1 + 2 * (1 : ℕ) * r) ^ (2 * (3 * dim)) * (Real.exp (-(c / 2 * (s * Real.log s))) *
            Real.exp (-(c / 2 / 2 * (r * Real.log r)))) := by
          rw [← Real.exp_add]
          refine mul_le_mul h6 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
          nlinarith
      _ ≤ 256 * ((1 + 2 * (1 : ℕ) * r) ^ (2 * (3 * dim)) * (Real.exp (-(c / 2 * (s * Real.log s))) *
            Real.exp (-(c / 2 / 2 * (r * Real.log r))))) :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
      _ = _ := by rw [LocalProjection.radiusTail]; push_cast; ring
  refine (sum_le_sum h3).trans ?_
  rw [← mul_sum]
  have := h2 s ((le_max_left _ _).trans hs) N
  nlinarith [Real.exp_pos (-(c / 2 * (s * Real.log s)))]

end BranchDecay

/-! ### The list of gates of a branch -/

/-- **The list of gates of one branch**, Eq. (37). The first gate of a list acts last.

* `Bs` are the layers that prepare the sources and apply the operations of the two passes. There are at
  most `k` layers of disjoint gates on sets of diameter at most `R`. A gate is unitary or it has size at
  most `η`.
* `Ts` are the corrections of Eq. (25), which act after `Bs`. An entry `(r, l)` is a layer `l` of the
  length `r ≥ s`. Its gates act on disjoint sets of diameter at most `K r`, and they have size at most
  `e^{-c r log r}`. The lengths increase in the order of the action, and the lengths up to `r` add up to at
  most `M r`. -/
structure BranchList {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (dist : V → V → ℕ) (K M k s R : ℕ)
    (c η : ℝ) (Ts : List (ℕ × List (Gate V q))) (Bs : List (List (Gate V q))) : Prop where
  corrections : PreparationList dist K M s c Ts
  weak : ∀ p ∈ Ts, ∀ g ∈ p.2, g.size ≤ Real.exp (-(c * (p.1 * Real.log p.1)))
  length_le : Bs.length ≤ k
  disjoint : ∀ l ∈ Bs, DisjointLayer l
  diam : ∀ l ∈ Bs, ∀ g ∈ l, ∀ x ∈ g.supp, ∀ y ∈ g.supp, dist x y ≤ R
  gates : ∀ l ∈ Bs, ∀ g ∈ l, g.IsUnitary ∨ g.size ≤ η

/-- All gates of a branch in one list. -/
def branchGates {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (Ts : List (ℕ × List (Gate V q)))
    (Bs : List (List (Gate V q))) : List (Gate V q) := (Ts.map Prod.snd).flatten ++ Bs.flatten

/-- **Sublists.** Gates can be deleted. Every layer stays in its place, possibly as an empty one. -/
theorem BranchList.sublist {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ}
    {K M k s R : ℕ} {c η : ℝ} {Ts Ts' : List (ℕ × List (Gate V q))} {Bs Bs' : List (List (Gate V q))}
    (h : BranchList dist K M k s R c η Ts Bs)
    (hT : List.Forall₂ (fun p' p => p'.1 = p.1 ∧ p'.2.Sublist p.2) Ts' Ts)
    (hB : List.Forall₂ List.Sublist Bs' Bs) : BranchList dist K M k s R c η Ts' Bs' := by
  have h1 : ∀ p' ∈ Ts', ∃ p ∈ Ts, p'.1 = p.1 ∧ p'.2.Sublist p.2 := by
    clear h hB
    induction hT with
    | nil => simp
    | @cons p' p _ _ h _ ih =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨p, List.mem_cons_self, h⟩
      · obtain ⟨p₁, h3, h4⟩ := ih r hr
        exact ⟨p₁, List.mem_cons_of_mem _ h3, h4⟩
  have h2 : ∀ l' ∈ Bs', ∃ l ∈ Bs, l'.Sublist l := by
    clear h hT h1
    induction hB with
    | nil => simp
    | @cons l' l _ _ h _ ih =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨l, List.mem_cons_self, h⟩
      · obtain ⟨p₁, h3, h4⟩ := ih r hr
        exact ⟨p₁, List.mem_cons_of_mem _ h3, h4⟩
  refine ⟨h.corrections.sublist hT, fun p' hp' g hg => ?_, hB.length_eq.trans_le h.length_le,
    fun l' hl' => ?_, fun l' hl' g hg => ?_, fun l' hl' g hg => ?_⟩
  · obtain ⟨p, hp, h3, h4⟩ := h1 p' hp'
    rw [h3]; exact h.weak p hp g (h4.subset hg)
  · obtain ⟨l, hl, h3⟩ := h2 l' hl'
    exact (h.disjoint l hl).sublist h3
  · obtain ⟨l, hl, h3⟩ := h2 l' hl'
    exact h.diam l hl g (h3.subset hg)
  · obtain ⟨l, hl, h3⟩ := h2 l' hl'
    exact h.gates l hl g (h3.subset hg)

namespace BranchDecay

section Verify
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {β : ℕ → ℝ} {μ : ℝ}
  {K M k s R : ℕ} {c η : ℝ} {Ts : List (ℕ × List (Gate V q))} {Bs : List (List (Gate V q))}

theorem reach_base_subset (hd : IsDist dist) (h1 : ∀ l ∈ Bs, DisjointLayer l)
    (h2 : ∀ l ∈ Bs, ∀ g ∈ l, ∀ x ∈ g.supp, ∀ y ∈ g.supp, dist x y ≤ R) (i : V) :
    reach Bs.flatten {i} ⊆ distBall dist i (Bs.length * R) := by
  induction Bs with
  | nil =>
    intro x hx
    obtain rfl : x = i := by simpa [reach] using hx
    rw [mem_distBall, hd.self]; exact Nat.zero_le _
  | cons l Bs ih =>
    rw [List.flatten_cons, List.length_cons, add_mul, one_mul]
    exact reach_layer_subset hd (h1 l List.mem_cons_self) (h2 l List.mem_cons_self)
      (ih (fun l' h => h1 l' (List.mem_cons_of_mem _ h)) fun l' h => h2 l' (List.mem_cons_of_mem _ h))

/-- The corrections with their radii. The number `ρ` is the radius of the cones in the first layers. -/
def tagged (K M ρ : ℕ) (Ts : List (ℕ × List (Gate V q))) : List (ℕ × Gate V q) :=
  (Ts.map fun p => tag (ρ + K * M * p.1) p.2).flatten

theorem map_snd_tagged (K M ρ : ℕ) (Ts : List (ℕ × List (Gate V q))) :
    (tagged K M ρ Ts).map Prod.snd = (Ts.map Prod.snd).flatten := by
  induction Ts with
  | nil => rfl
  | cons p Ts ih =>
    rw [tagged] at ih ⊢
    rw [List.map_cons, List.flatten_cons, List.map_append, map_snd_tag, ih, List.map_cons, List.flatten_cons]

theorem reach_corrections_subset (hd : IsDist dist) {ρ : ℕ} {B : List (Gate V q)}
    (hB : ∀ i, reach B {i} ⊆ distBall dist i ρ) (h1 : ∀ p ∈ Ts, DisjointLayer p.2)
    (h2 : ∀ p ∈ Ts, ∀ g ∈ p.2, ∀ x ∈ g.supp, ∀ y ∈ g.supp, dist x y ≤ K * p.1) (i : V) :
    reach ((Ts.map Prod.snd).flatten ++ B) {i} ⊆ distBall dist i (ρ + K * (Ts.map Prod.fst).sum) := by
  induction Ts with
  | nil => simpa using hB i
  | cons p Ts ih =>
    rw [List.map_cons, List.flatten_cons, List.append_assoc, List.map_cons, List.sum_cons,
      show ρ + K * (p.1 + (Ts.map Prod.fst).sum) = ρ + K * (Ts.map Prod.fst).sum + K * p.1 by ring]
    exact reach_layer_subset hd (h1 p List.mem_cons_self) (h2 p List.mem_cons_self)
      (ih (fun l' h => h1 l' (List.mem_cons_of_mem _ h)) fun l' h => h2 l' (List.mem_cons_of_mem _ h))

omit [DecidableEq V] in
theorem distBall_mono {i : V} {r r' : ℕ} (h : r ≤ r') : distBall dist i r ⊆ distBall dist i r' :=
  fun _ hx => mem_distBall.mpr ((mem_distBall.mp hx).trans h)

/-- The radii of the corrections bound the cones. -/
theorem radii_tagged (hd : IsDist dist) {ρ : ℕ} {B : List (ℕ × Gate V q)} (hBr : Radii dist B)
    (hB : ∀ i, reach (B.map Prod.snd) {i} ⊆ distBall dist i ρ) (h : PreparationList dist K M s c Ts) :
    Radii dist (tagged K M ρ Ts ++ B) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  induction Ts with
  | nil => exact hBr
  | cons p Ts ih =>
    have hsub : ∀ p' ∈ Ts, p' ∈ p :: Ts := fun p' hp' => List.mem_cons_of_mem _ hp'
    obtain ⟨h6, h7⟩ := List.pairwise_cons.mp h4
    have ih := ih (fun p' hp' => h1 p' (hsub p' hp')) (fun p' hp' => h2 p' (hsub p' hp'))
      (fun p' hp' => h3 p' (hsub p' hp')) h7 fun r hr => by
        refine le_trans (List.Sublist.sum_le_sum (List.Sublist.filter _ ?_) fun _ _ => Nat.zero_le _)
          (h5 r hr)
        rw [List.map_cons]; exact List.sublist_cons_self _ _
    have e : tagged K M ρ (p :: Ts) ++ B = tag (ρ + K * M * p.1) p.2 ++ (tagged K M ρ Ts ++ B) := by
      simp only [tagged, List.map_cons, List.flatten_cons, List.append_assoc]
    rw [e]
    refine radii_tag_append ih fun i => ?_
    rw [List.map_append, map_snd_tagged]
    have h8 := reach_corrections_subset hd hB h1 h3 i
    rw [List.map_cons, List.flatten_cons, List.append_assoc] at h8
    refine h8.trans (distBall_mono (Nat.add_le_add_left ?_ _))
    rw [mul_assoc]
    refine Nat.mul_le_mul_left K (le_trans (le_of_eq ?_) (h5 p.1 (h2 p List.mem_cons_self)))
    congr 1
    symm
    refine List.filter_eq_self.mpr fun t ht => ?_
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp ht
    rcases List.mem_cons.mp hp' with rfl | hp'
    · simp
    · simpa using h6 p' hp'

/-- The weights of the first layers. -/
theorem sum_load_base_le (hβ : BallBound dist β) (hη : 0 ≤ η) (h1 : ∀ l ∈ Bs, DisjointLayer l)
    (h2 : ∀ l ∈ Bs, ∀ g ∈ l, g.IsUnitary ∨ g.size ≤ η) (ρ : ℕ) (y : V) :
    ((tag ρ Bs.flatten).map (load dist β μ Gate.cost y)).sum ≤
      Bs.length * (β (3 * ρ) * (β (2 * ρ) ^ 2 * η * Real.exp (2 * μ * ρ))) := by
  induction Bs with
  | nil => simp [tag]
  | cons l Bs ih =>
    have e : tag ρ (l :: Bs).flatten = tag ρ l ++ tag ρ Bs.flatten := by simp [tag]
    rw [e, List.map_append, List.sum_append, List.length_cons]
    have h3 := sum_load_layer_le (μ := μ) (b := Gate.cost) hβ (h1 l List.mem_cons_self) hη
      (fun g hg => (h2 l List.mem_cons_self g hg).elim (fun h => by rw [h.cost_eq]; exact hη)
        fun h => g.cost_le_size.trans h) ρ y
    have h4 := ih (fun l' h => h1 l' (List.mem_cons_of_mem _ h)) fun l' h => h2 l' (List.mem_cons_of_mem _ h)
    push_cast
    linarith

/-- The weights of the corrections. -/
theorem sum_load_corrections_le (hβ : BallBound dist β) (hβ0 : ∀ r, 0 ≤ β r) (hs : 1 ≤ s)
    (h : PreparationList dist K M s c Ts)
    (hw : ∀ p ∈ Ts, ∀ g ∈ p.2, g.size ≤ Real.exp (-(c * (p.1 * Real.log p.1)))) (ρ : ℕ) :
    ∃ N, ∀ y, ((tagged K M ρ Ts).map (load dist β μ Gate.size y)).sum ≤
      M * ∑ r ∈ Ico s N, β (3 * (ρ + K * M * r)) * (β (2 * (ρ + K * M * r)) ^ 2 *
        Real.exp (-(c * (r * Real.log r))) * Real.exp (2 * μ * (ρ + K * M * r : ℕ))) := by
  set F : ℕ → ℝ := fun r => β (3 * (ρ + K * M * r)) * (β (2 * (ρ + K * M * r)) ^ 2 *
    Real.exp (-(c * (r * Real.log r))) * Real.exp (2 * μ * (ρ + K * M * r : ℕ))) with hF
  have hF0 : ∀ r, 0 ≤ F r := fun r => by have := hβ0 (3 * (ρ + K * M * r)); positivity
  obtain ⟨N, -, hN⟩ := LocalProjection.exists_radius_bound id (Ts.map Prod.fst) s
  refine ⟨N, fun y => ?_⟩
  have h1 : ((tagged K M ρ Ts).map (load dist β μ Gate.size y)).sum ≤ ((Ts.map Prod.fst).map F).sum := by
    have h2 := h.disjoint
    clear h hN
    induction Ts with
    | nil => simp [tagged]
    | cons p Ts ih =>
      have e : tagged K M ρ (p :: Ts) = tag (ρ + K * M * p.1) p.2 ++ tagged K M ρ Ts := by
        simp only [tagged, List.map_cons, List.flatten_cons]
      rw [e, List.map_append, List.sum_append, List.map_cons, List.map_cons, List.sum_cons]
      exact add_le_add (sum_load_layer_le hβ (h2 p List.mem_cons_self) (Real.exp_pos _).le
        (hw p List.mem_cons_self) _ y) (ih (fun p' hp' => hw p' (List.mem_cons_of_mem _ hp'))
          fun p' hp' => h2 p' (List.mem_cons_of_mem _ hp'))
  refine h1.trans (sum_map_le_of_count hF0 (fun r hr => ⟨?_, hN r hr⟩) fun r hr => ?_)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact h.le_len p hp
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have h3 := h.le_len p hp
    exact LocalProjection.count_len_le (hs.trans h3) (h.sum_len p.1 h3)

end Verify
end BranchDecay

namespace BranchDecay

section Sublists
variable {E : Type*}

/-- A sublist of a list of layers is a list of sublists of the layers. -/
theorem exists_layers_of_sublist {L : List (List E)} {l : List E} (h : l.Sublist L.flatten) :
    ∃ L' : List (List E), List.Forall₂ List.Sublist L' L ∧ L'.flatten = l := by
  induction L generalizing l with
  | nil =>
    have h1 : l = [] := by simpa using h
    exact ⟨[], .nil, by simp [h1]⟩
  | cons m L ih =>
    rw [List.flatten_cons] at h
    obtain ⟨l₁, l₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp h
    obtain ⟨L', h3, rfl⟩ := ih h2
    exact ⟨l₁ :: L', .cons h1 h3, rfl⟩

theorem exists_corrections_of_sublist {L : List (ℕ × List E)} {l : List E}
    (h : l.Sublist (L.map Prod.snd).flatten) : ∃ L' : List (ℕ × List E),
      List.Forall₂ (fun p' p => p'.1 = p.1 ∧ p'.2.Sublist p.2) L' L ∧ (L'.map Prod.snd).flatten = l := by
  induction L generalizing l with
  | nil =>
    have h1 : l = [] := by simpa using h
    exact ⟨[], .nil, by simp [h1]⟩
  | cons p L ih =>
    rw [List.map_cons, List.flatten_cons] at h
    obtain ⟨l₁, l₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp h
    obtain ⟨L', h3, rfl⟩ := ih h2
    exact ⟨(p.1, l₁) :: L', .cons ⟨rfl, h1⟩ h3, rfl⟩

end Sublists

end BranchDecay

open BranchDecay in
/-- **Every ordered sublist** of the gates of a branch is the list of gates of a branch with the same
constants. -/
theorem BranchList.exists_of_sublist {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ}
    {K M k s R : ℕ} {c η : ℝ} {Ts : List (ℕ × List (Gate V q))} {Bs : List (List (Gate V q))}
    (h : BranchList dist K M k s R c η Ts Bs) {l : List (Gate V q)} (hl : l.Sublist (branchGates Ts Bs)) :
    ∃ Ts' Bs', BranchList dist K M k s R c η Ts' Bs' ∧ branchGates Ts' Bs' = l := by
  obtain ⟨l₁, l₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp hl
  obtain ⟨Ts', h3, rfl⟩ := exists_corrections_of_sublist h1
  obtain ⟨Bs', h4, rfl⟩ := exists_layers_of_sublist h2
  exact ⟨Ts', Bs', h.sublist h3 h4, rfl⟩

namespace BranchDecay

/-- The vector of a branch does not vanish. -/
theorem gprod_mulVec_ne_zero {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (l : List (Gate V q))
    (w : Word V q) : gprod l *ᵥ Pi.single w 1 ≠ 0 := fun h => by
  have h1 := congrArg (ginv l *ᵥ ·) h
  simp only [mulVec_mulVec, ginv_mul_gprod, one_mulVec, mulVec_zero] at h1
  simpa using congrFun h1 w

section Final
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {β : ℕ → ℝ} {μ : ℝ}

theorem sum_load_mono {b b' : Gate V q → ℝ} (h : ∀ g, b g ≤ b' g) (y : V) (l : List (ℕ × Gate V q)) :
    (l.map (load dist β μ b y)).sum ≤ (l.map (load dist β μ b' y)).sum := by
  refine List.sum_le_sum fun p _ => ?_
  unfold load
  split_ifs
  · exact le_rfl
  · have := h p.2
    gcongr

/-- **Decay of correlations for a list whose rows have a gap and small tails.** -/
theorem norm_vecCov_gprod_le {α : Type*} {C₁ : ℝ} {l : List (Gate V q)} {w : Word V q} {T : Finset α}
    {row : α → V} {v : α → Op V q} {S : α → Finset V} {δ : α → ℝ}
    (h : LocalRows dist μ C₁ (gateRow l w) T row v S δ) (hd : IsDist dist) (hμ : 0 ≤ μ) (hC₁ : 0 ≤ C₁)
    {X Y : Finset V} {A B : Op V q} (hA : SupportedOn X A) (hB : SupportedOn Y B) {r : ℕ}
    (hr : ∀ x ∈ X, ∀ y ∈ Y, r ≤ dist x y) :
    ‖vecCov (gprod l *ᵥ Pi.single w 1) A B‖ ≤
      (2 + 3 * #Y) * ‖A‖ * ‖B‖ * Real.exp (-(μ / (32 * C₁ ^ 2 + 1) * r)) := by
  set φ := gprod l *ᵥ Pi.single w 1 with hφ
  have hφ0 : vnorm φ ≠ 0 := fun h0 => gprod_mulVec_ne_zero _ w (vnorm_eq_zero.mp h0)
  have hc : (((vnorm φ)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero hφ0
  have hψ : vnorm ((((vnorm φ)⁻¹ : ℝ) : ℂ) • φ) = 1 := by
    rw [vnorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (vnorm_nonneg φ)),
      inv_mul_cancel₀ hφ0]
  rw [← vecCov_smul hc]
  refine norm_vecCov_le_of_localRows h hd hμ hC₁ hψ ((gateRow_kernel _ w).mpr ⟨_, rfl⟩) (fun u hu => ?_)
    hA hB hr
  obtain ⟨a, ha⟩ := (gateRow_kernel _ w).mp hu
  exact ⟨a * (((vnorm φ)⁻¹ : ℝ) : ℂ)⁻¹, by rw [ha, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩

end Final

/-! ### The constants -/

section Constants
variable {K M k D dim R : ℕ}

/-- The bound `(D + 1) (1 + r)^dim` for the number of points of a ball. -/
def ballFn (D dim r : ℕ) : ℝ := ((D : ℝ) + 1) * (1 + r) ^ dim

/-- The number `1 + 3 (k + K M)`. The cones have radii at most `(1 + 3 (k + K M)) R (1 + r)`. -/
def rangeConst (K M k : ℕ) : ℕ := 1 + 3 * (k + K * M)

/-- The bound for the balls that belong to the first layers. -/
def topConst (K M k D dim R : ℕ) : ℝ := ((D : ℝ) + 1) * (rangeConst K M k * R) ^ dim

/-- The rate of the exponential weights. -/
def weightRate (K M k R : ℕ) : ℝ := 1 / (2 * (k * R + K * M + 1))

/-- The constant of Lemma 4. -/
def branchConst (K M k D dim : ℕ) : ℕ :=
  384 * (k + M + 1) * (D + 1) ^ 3 * rangeConst K M k ^ (3 * dim) +
    10818 * (D + 1) ^ 4 * rangeConst K M k ^ (4 * dim + 1)

theorem ballFn_nonneg (r : ℕ) : 0 ≤ ballFn D dim r := by unfold ballFn; positivity

theorem weightRate_pos : 0 < weightRate K M k R := by unfold weightRate; positivity

theorem one_le_rangeConst : (1 : ℝ) ≤ rangeConst K M k := by
  have : 1 ≤ rangeConst K M k := by unfold rangeConst; omega
  exact_mod_cast this

theorem one_le_branchConst : 1 ≤ branchConst K M k D dim := by
  have h1 : 0 < rangeConst K M k := by unfold rangeConst; omega
  have h2 : 0 < 10818 * (D + 1) ^ 4 * rangeConst K M k ^ (4 * dim + 1) := by positivity
  unfold branchConst; omega

theorem ballBound_ballFn {V : Type*} [Fintype V] {dist : V → V → ℕ}
    (h : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) : BallBound dist (ballFn D dim) := by
  refine ⟨fun r r' hr => ?_, fun x r => ?_⟩
  · have : (r : ℝ) ≤ r' := by exact_mod_cast hr
    simp only [ballFn]; gcongr
  · have h1 : (#(distBall dist x r) : ℝ) ≤ D * (1 + r) ^ dim := by exact_mod_cast h x r
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem one_le_topConst (hR : 1 ≤ R) : 1 ≤ topConst K M k D dim R := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : (1 : ℝ) ≤ (rangeConst K M k * R) ^ dim :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le one_le_rangeConst hR')
  have h2 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  calc (1 : ℝ) = 1 * 1 := by norm_num
    _ ≤ _ := mul_le_mul (by linarith) h1 zero_le_one (by linarith)

theorem ballFn_le (hR : 1 ≤ R) {j : ℕ} (hj : j ≤ 3) (r : ℕ) :
    ballFn D dim (j * (k * R + K * M * r)) ≤ topConst K M k D dim R * (1 + r) ^ dim := by
  have h1 : (1 + ((j * (k * R + K * M * r) : ℕ) : ℝ)) ≤ rangeConst K M k * R * (1 + r) := by
    have h2 : 1 + j * (k * R + K * M * r) ≤ rangeConst K M k * R * (1 + r) := by
      have h3 : j * (k * R + K * M * r) ≤ 3 * (k * R + K * M * r) := Nat.mul_le_mul_right _ hj
      have h4 : rangeConst K M k * R * (1 + r) = R + R * r + 3 * (k * R) + 3 * (k * R * r) +
          3 * (K * M * R) + 3 * (K * M * R * r) := by rw [rangeConst]; ring
      have h5 : K * M * r ≤ K * M * R * r := by
        calc K * M * r = K * M * 1 * r := by ring
          _ ≤ K * M * R * r := by gcongr
      have h6 : 3 * (k * R + K * M * r) = 3 * (k * R) + 3 * (K * M * r) := by ring
      rw [h4]
      omega
    exact_mod_cast h2
  calc ballFn D dim (j * (k * R + K * M * r)) ≤ ((D : ℝ) + 1) * (rangeConst K M k * R * (1 + r)) ^ dim := by
        simp only [ballFn]; gcongr
    _ = _ := by rw [mul_pow, topConst]; ring

theorem exp_weightRate_le (r : ℕ) :
    Real.exp (2 * weightRate K M k R * (k * R + K * M * r : ℕ)) ≤ 3 * Real.exp r := by
  have h1 : 2 * weightRate K M k R * ((k * R + K * M * r : ℕ) : ℝ) ≤ 1 + r := by
    have h2 : 2 * weightRate K M k R * ((k * R + K * M * r : ℕ) : ℝ) =
        (k * R + K * M * r) / (k * R + K * M + 1) := by
      rw [weightRate]; push_cast; field_simp
    rw [h2, div_le_iff₀ (by positivity)]
    have h3 : (0 : ℝ) ≤ k * R := by positivity
    have h4 : (0 : ℝ) ≤ K * M := by positivity
    have h5 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [mul_nonneg h3 h5]
  calc _ ≤ Real.exp (1 + r) := Real.exp_le_exp.mpr h1
    _ = Real.exp 1 * Real.exp r := Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le

theorem topConst_cube_le (hR : 1 ≤ R) : 384 * ((k : ℝ) + M + 1) * topConst K M k D dim R ^ 3 ≤
    branchConst K M k D dim * (R : ℝ) ^ (4 * dim + 1) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : topConst K M k D dim R ^ 3 =
      ((D : ℝ) + 1) ^ 3 * rangeConst K M k ^ (3 * dim) * R ^ (3 * dim) := by
    rw [topConst, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm dim 3]; ring
  have h2 : (R : ℝ) ^ (3 * dim) ≤ R ^ (4 * dim + 1) := pow_le_pow_right₀ hR' (by omega)
  have h3 : (384 * ((k : ℝ) + M + 1) * (D + 1) ^ 3 * rangeConst K M k ^ (3 * dim)) ≤
      branchConst K M k D dim := by
    rw [branchConst]; push_cast
    exact le_add_of_nonneg_right (by positivity)
  calc 384 * ((k : ℝ) + M + 1) * topConst K M k D dim R ^ 3
      = 384 * ((k : ℝ) + M + 1) * (D + 1) ^ 3 * rangeConst K M k ^ (3 * dim) * R ^ (3 * dim) := by
        rw [h1]; ring
    _ ≤ _ := mul_le_mul h3 h2 (by positivity) (Nat.cast_nonneg _)

/-- The smallness conditions of Lemma 4 in the form in which they are used. -/
theorem small_le (hR : 1 ≤ R) {n ε : ℝ} (hn : n ≤ k + M + 1) (hε : 0 ≤ ε)
    (h : branchConst K M k D dim * (R : ℝ) ^ (4 * dim + 1) * ε ≤ 1) :
    3 * n * topConst K M k D dim R ^ 3 * ε ≤ 1 / 128 := by
  have h1 := one_le_topConst (K := K) (M := M) (k := k) (D := D) (dim := dim) hR
  have h2 : 384 * n * topConst K M k D dim R ^ 3 * ε ≤
      branchConst K M k D dim * (R : ℝ) ^ (4 * dim + 1) * ε :=
    mul_le_mul_of_nonneg_right (le_trans (by gcongr) (topConst_cube_le hR)) hε
  linarith

theorem one_le_branchConst_mul (hR : 1 ≤ R) :
    (1 : ℝ) ≤ branchConst K M k D dim * (R : ℝ) ^ (4 * dim + 1) :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast one_le_branchConst)
    (one_le_pow₀ (by exact_mod_cast hR))

/-- The rate of the decay. -/
theorem inv_le_rate (hR : 1 ≤ R) : (branchConst K M k D dim * (R : ℝ) ^ (4 * dim + 1))⁻¹ ≤
    weightRate K M k R / (32 * (4 * ballFn D dim (k * R) ^ 2 *
      Real.exp (2 * weightRate K M k R * (k * R : ℕ)) + 1) ^ 2 + 1) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hb1 := one_le_topConst (K := K) (M := M) (k := k) (D := D) (dim := dim) hR
  set b₀ := topConst K M k D dim R with hb₀
  have hE : Real.exp (2 * weightRate K M k R * (k * R : ℕ)) ≤ 3 := by
    simpa using exp_weightRate_le (K := K) (M := M) (k := k) (R := R) 0
  have h1 : 4 * ballFn D dim (k * R) ^ 2 * Real.exp (2 * weightRate K M k R * (k * R : ℕ)) + 1 ≤
      13 * b₀ ^ 2 := by
    have h2 : ballFn D dim (k * R) ≤ b₀ := by
      simpa using ballFn_le (K := K) (M := M) (k := k) (D := D) (dim := dim) hR (j := 1) (by norm_num) 0
    have h3 : ballFn D dim (k * R) ^ 2 ≤ b₀ ^ 2 := pow_le_pow_left₀ (ballFn_nonneg _) h2 2
    have h4 : 1 ≤ b₀ ^ 2 := one_le_pow₀ hb1
    have h5 := mul_le_mul h3 hE (Real.exp_pos _).le (by positivity)
    linarith
  have h2 : 32 * (4 * ballFn D dim (k * R) ^ 2 * Real.exp (2 * weightRate K M k R * (k * R : ℕ)) + 1) ^ 2 +
      1 ≤ 5409 * b₀ ^ 4 := by
    have h3 := pow_le_pow_left₀ (by positivity) h1 2
    have h4 : 1 ≤ b₀ ^ 4 := one_le_pow₀ hb1
    nlinarith
  have h3 : 2 * ((k : ℝ) * R + K * M + 1) ≤ 2 * (rangeConst K M k * R) := by
    have h4 : (rangeConst K M k : ℝ) * R = R + 3 * (k * R) + 3 * (K * M * R) := by
      rw [rangeConst]; push_cast; ring
    have h5 : (K : ℝ) * M ≤ K * M * R := le_mul_of_one_le_right (by positivity) hR'
    have h6 : (0 : ℝ) ≤ k * R := by positivity
    have h7 : (0 : ℝ) ≤ K * M := by positivity
    rw [h4]; linarith
  have h4 : 2 * ((rangeConst K M k : ℝ) * R) * (5409 * b₀ ^ 4) ≤
      branchConst K M k D dim * (R : ℝ) ^ (4 * dim + 1) := by
    have h5 : b₀ ^ 4 = ((D : ℝ) + 1) ^ 4 * rangeConst K M k ^ (4 * dim) * R ^ (4 * dim) := by
      rw [hb₀, topConst, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm dim 4]; ring
    have h6 : (10818 * ((D : ℝ) + 1) ^ 4 * rangeConst K M k ^ (4 * dim + 1)) ≤
        branchConst K M k D dim := by
      rw [branchConst]; push_cast
      exact le_add_of_nonneg_left (by positivity)
    calc 2 * ((rangeConst K M k : ℝ) * R) * (5409 * b₀ ^ 4)
        = 10818 * ((D : ℝ) + 1) ^ 4 * rangeConst K M k ^ (4 * dim + 1) * R ^ (4 * dim + 1) := by
          rw [h5]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 (by positivity)
  rw [weightRate, div_div, one_div]
  exact inv_anti₀ (by positivity) ((mul_le_mul h3 h2 (by positivity) (by positivity)).trans h4)

end Constants

/-! ### Lemma 4 for the list of gates of a branch -/

section Branch
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {K M k D dim s R : ℕ}
  {c η : ℝ} {Ts : List (ℕ × List (Gate V q))} {Bs : List (List (Gate V q))}

theorem size_tagged_le (hc : 0 ≤ c)
    (hw : ∀ p ∈ Ts, ∀ g ∈ p.2, g.size ≤ Real.exp (-(c * (p.1 * Real.log p.1)))) {ρ : ℕ} :
    ∀ p ∈ tagged K M ρ Ts, p.2.size ≤ 1 := fun p hp => by
  obtain ⟨m, hm, hp⟩ := List.mem_flatten.mp hp
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hm
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
  refine (hw p' hp' g hg).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
  exact mul_nonneg hc (LocalProjection.mul_log_nonneg _)

/-- The corrections have a small total weight at every site. -/
theorem corrections_small (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) (hs : 1 ≤ s)
    (hR : 1 ≤ R) (h : BranchList dist K M k s R c η Ts Bs)
    (ht : ∀ N, ∑ r ∈ Ico s N, (1 + r : ℝ) ^ (3 * dim) * Real.exp (r - c * (r * Real.log r)) ≤
      Real.exp (-(c / 2 * (s * Real.log s))))
    (hsm : branchConst K M k D dim * (R : ℝ) ^ (4 * dim + 1) *
      Real.exp (-(c / 2 * (s * Real.log s))) ≤ 1) (y : V) :
    ((tagged K M (k * R) Ts).map (load dist (ballFn D dim) (weightRate K M k R) Gate.size y)).sum ≤
      1 / 128 := by
  obtain ⟨N, hN⟩ := sum_load_corrections_le (μ := weightRate K M k R) (ballBound_ballFn hball)
    ballFn_nonneg hs h.corrections h.weak (k * R)
  refine (hN y).trans ?_
  set b₀ := topConst K M k D dim R with hb₀
  have hb0 : 0 ≤ b₀ := zero_le_one.trans (one_le_topConst hR)
  have h1 : ∀ r ∈ Ico s N, ballFn D dim (3 * (k * R + K * M * r)) *
      (ballFn D dim (2 * (k * R + K * M * r)) ^ 2 * Real.exp (-(c * (r * Real.log r))) *
        Real.exp (2 * weightRate K M k R * (k * R + K * M * r : ℕ))) ≤
      3 * b₀ ^ 3 * ((1 + r : ℝ) ^ (3 * dim) * Real.exp (r - c * (r * Real.log r))) := fun r _ => by
    have h2 := ballFn_le (K := K) (M := M) (k := k) (D := D) (dim := dim) hR (j := 3) le_rfl r
    have h3 := ballFn_le (K := K) (M := M) (k := k) (D := D) (dim := dim) hR (j := 2) (by norm_num) r
    have h4 := exp_weightRate_le (K := K) (M := M) (k := k) (R := R) r
    have h5 := ballFn_nonneg (D := D) (dim := dim) (2 * (k * R + K * M * r))
    calc _ ≤ (b₀ * (1 + r) ^ dim) * ((b₀ * (1 + r) ^ dim) ^ 2 *
          Real.exp (-(c * (r * Real.log r))) * (3 * Real.exp r)) := by gcongr
      _ = 3 * b₀ ^ 3 * ((1 + r : ℝ) ^ (3 * dim) *
          (Real.exp r * Real.exp (-(c * (r * Real.log r))))) := by
            rw [mul_comm 3 dim, pow_mul]; ring
      _ = _ := by rw [← Real.exp_add]; rfl
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc _ ≤ M * (3 * b₀ ^ 3 * Real.exp (-(c / 2 * (s * Real.log s)))) := by
        refine mul_le_mul_of_nonneg_left ((sum_le_sum h1).trans ?_) hM
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (ht N) (by positivity)
    _ = 3 * M * b₀ ^ 3 * Real.exp (-(c / 2 * (s * Real.log s))) := by ring
    _ ≤ _ := small_le hR (by linarith) (Real.exp_pos _).le hsm

/-- The first layers have a small total weight at every site. -/
theorem base_small (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) (hR : 1 ≤ R) (hη : 0 ≤ η)
    (h : BranchList dist K M k s R c η Ts Bs)
    (hsm : branchConst K M k D dim * (R : ℝ) ^ (4 * dim + 1) * η ≤ 1) (y : V) :
    ((tag (k * R) Bs.flatten).map (load dist (ballFn D dim) (weightRate K M k R) Gate.cost y)).sum ≤
      1 / 128 := by
  refine (sum_load_base_le (ballBound_ballFn hball) hη h.disjoint h.gates (k * R) y).trans ?_
  set b₀ := topConst K M k D dim R with hb₀
  have hb0 : 0 ≤ b₀ := zero_le_one.trans (one_le_topConst hR)
  have h1 : (Bs.length : ℝ) ≤ k := by exact_mod_cast h.length_le
  have h2 : ballFn D dim (3 * (k * R)) ≤ b₀ := by
    simpa using ballFn_le (K := K) (M := M) (k := k) (D := D) (dim := dim) hR (j := 3) le_rfl 0
  have h3 : ballFn D dim (2 * (k * R)) ≤ b₀ := by
    simpa using ballFn_le (K := K) (M := M) (k := k) (D := D) (dim := dim) hR (j := 2) (by norm_num) 0
  have h4 := ballFn_nonneg (D := D) (dim := dim) (2 * (k * R))
  have h6 := ballFn_nonneg (D := D) (dim := dim) (3 * (k * R))
  have h5 : Real.exp (2 * weightRate K M k R * (k * R : ℕ)) ≤ 3 := by
    simpa using exp_weightRate_le (K := K) (M := M) (k := k) (R := R) 0
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc _ ≤ (k : ℝ) * (b₀ * (b₀ ^ 2 * η * 3)) := by gcongr
    _ = 3 * k * b₀ ^ 3 * η := by ring
    _ ≤ _ := small_le hR (by linarith) hη hsm

/-- **The list of a branch with its radii** satisfies the hypotheses of the general estimate. -/
theorem weakList_branch (hd : IsDist dist) (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim)
    (hc : 0 ≤ c) (hs : 1 ≤ s) (hR : 1 ≤ R) (hη : 0 ≤ η) (h : BranchList dist K M k s R c η Ts Bs)
    (ht : ∀ N, ∑ r ∈ Ico s N, (1 + r : ℝ) ^ (3 * dim) * Real.exp (r - c * (r * Real.log r)) ≤
      Real.exp (-(c / 2 * (s * Real.log s))))
    (h1 : branchConst K M k D dim * (R : ℝ) ^ (4 * dim + 1) * η ≤ 1)
    (h2 : branchConst K M k D dim * (R : ℝ) ^ (4 * dim + 1) *
      Real.exp (-(c / 2 * (s * Real.log s))) ≤ 1) :
    (∀ i, reach ((tag (k * R) Bs.flatten).map Prod.snd) {i} ⊆ distBall dist i (k * R)) ∧
      WeakList dist (ballFn D dim) (weightRate K M k R)
        (tagged K M (k * R) Ts ++ tag (k * R) Bs.flatten) := by
  have hlen : ∀ i, reach ((tag (k * R) Bs.flatten).map Prod.snd) {i} ⊆ distBall dist i (k * R) :=
    fun i => by
      rw [map_snd_tag]
      exact (reach_base_subset hd h.disjoint h.diam i).trans
        (distBall_mono (Nat.mul_le_mul_right R h.length_le))
  have hBr : Radii dist (tag (k * R) Bs.flatten) := by
    have h3 := radii_tag_append (dist := dist) (m := Bs.flatten) (r := k * R) (l := []) trivial
      (by simpa [map_snd_tag] using hlen)
    simpa using h3
  refine ⟨hlen, (radii_tagged hd hBr hlen h.corrections).split, fun p hp => ?_, fun y => ?_⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact Or.inr (size_tagged_le hc h.weak p hp)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
      obtain ⟨m, hm, hg⟩ := List.mem_flatten.mp hg
      have h3 := one_le_branchConst_mul (K := K) (M := M) (k := k) (D := D) (dim := dim) hR
      exact (h.gates m hm g hg).imp id fun h4 => h4.trans ((le_mul_of_one_le_left hη h3).trans h1)
  · rw [List.map_append, List.sum_append]
    have h3 := (sum_load_mono (dist := dist) (β := ballFn D dim) (μ := weightRate K M k R)
      Gate.cost_le_size y (tagged K M (k * R) Ts)).trans (corrections_small hball hs hR h ht h2 y)
    linarith [base_small hball hR hη h h1 y]

end Branch

end BranchDecay

namespace BranchDecay

section Frame
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem vecMean_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (φ : n → ℂ)
    (A : Matrix n n ℂ) : vecMean (U *ᵥ φ) A = vecMean φ (Uᴴ * A * U) := by
  have h1 : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have h2 : ∀ M : Matrix n n ℂ, star (U *ᵥ φ) ⬝ᵥ (M *ᵥ (U *ᵥ φ)) =
      star φ ⬝ᵥ ((Uᴴ * M * U) *ᵥ φ) := fun M => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have h3 := h2 1
  rw [Matrix.mul_one, h1, one_mulVec, one_mulVec] at h3
  rw [vecMean, vecMean, h2, h3]

theorem vecCov_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (φ : n → ℂ)
    (A B : Matrix n n ℂ) : vecCov (U *ᵥ φ) A B = vecCov φ (Uᴴ * A * U) (Uᴴ * B * U) := by
  have h1 : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have e : Uᴴ * A * U * (Uᴴ * B * U) = Uᴴ * (A * B) * U := by
    calc _ = Uᴴ * A * (U * Uᴴ) * B * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [vecCov, vecCov, vecMean_unitary hU, vecMean_unitary hU, vecMean_unitary hU, e]

/-- An operator without support has no correlations. -/
theorem vecCov_of_empty {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {φ : Word V q → ℂ} (hφ : φ ≠ 0)
    {A B : Op V q} (h : SupportedOn ∅ A ∨ SupportedOn ∅ B) : vecCov φ A B = 0 := by
  have h0 : star φ ⬝ᵥ φ ≠ 0 := by
    rw [star_dotProduct_self]
    have h1 : vnorm φ ≠ 0 := fun h => hφ (vnorm_eq_zero.mp h)
    exact_mod_cast pow_ne_zero 2 h1
  have h1 : ∀ a : ℂ, vecMean φ (a • (1 : Op V q)) = a := fun a => by
    rw [vecMean, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc, div_self h0, mul_one]
  have h2 : ∀ (a : ℂ) (M : Op V q), vecMean φ (a • M) = a * vecMean φ M := fun a M => by
    rw [vecMean, vecMean, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]
  rcases h with h | h
  · rw [h.eq_smul_one, vecCov, h1, Matrix.smul_mul, Matrix.one_mul, h2, sub_self]
  · rw [h.eq_smul_one, vecCov, h1, Matrix.mul_smul, Matrix.mul_one, h2, mul_comm, sub_self]

end Frame

end BranchDecay

/-! ### Lemma 4 -/

open BranchDecay in
/-- **The decay length** of Lemma 4: a constant times the power `4 dim + 1` of the range `R` of the first
layers. The constant depends on the number `k` of these layers, on the constants `K`, `M` of the corrections
and on the growth `D (1 + r)^dim` of the balls. -/
def decayLength (K M k D dim R : ℕ) : ℕ := branchConst K M k D dim * R ^ (4 * dim + 1)

open BranchDecay in
/-- **Lemma 4** on a finite metric space whose balls have at most `D (1 + r)^dim` points. Let the
corrections begin at a length `s ≥ s₀`, where `s₀` depends only on `dim` and on the rate `c` of the
corrections. Let the size `η` of the first changes and the number `e^{-(c/2) s log s}` be at most the inverse
of the decay length `ξ`. Then for every ordered sublist `gs` of the gates of the branch, and for operators
on sets `X`, `Y` at a distance at least `l`, `|⟨A B⟩ - ⟨A⟩ ⟨B⟩| ≤ (2 + 3 |Y|) ‖A‖ ‖B‖ e^{-l / ξ}`. -/
theorem exists_branch_decay (dim : ℕ) {c : ℝ} (hc : 0 < c) : ∃ s₀ : ℕ, 1 ≤ s₀ ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {K M k D s R : ℕ} {η : ℝ}
      {Ts : List (ℕ × List (Gate V q))} {Bs : List (List (Gate V q))}, IsDist dist →
      (∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) → s₀ ≤ s → 1 ≤ R → 0 ≤ η →
      BranchList dist K M k s R c η Ts Bs → decayLength K M k D dim R * η ≤ 1 →
      decayLength K M k D dim R * Real.exp (-(c / 2 * (s * Real.log s))) ≤ 1 →
      ∀ {gs : List (Gate V q)}, gs.Sublist (branchGates Ts Bs) →
      ∀ (w : Word V q) {X Y : Finset V} {A B : Op V q} {l : ℕ}, SupportedOn X A → SupportedOn Y B →
        (∀ x ∈ X, ∀ y ∈ Y, l ≤ dist x y) →
        ‖vecCov (gprod gs *ᵥ Pi.single w 1) A B‖ ≤
          (2 + 3 * #Y) * ‖A‖ * ‖B‖ * Real.exp (-(l / decayLength K M k D dim R)) := by
  obtain ⟨s₀, hs1, hs2⟩ := exists_tail_le dim hc
  refine ⟨s₀, hs1, fun {V} _ _ {q dist K M k D s R η Ts Bs} hd hball hs hR hη h h1 h2 gs hgs w {X Y A B l}
    hA hB hl => ?_⟩
  have e : ((decayLength K M k D dim R : ℕ) : ℝ) = branchConst K M k D dim * (R : ℝ) ^ (4 * dim + 1) := by
    rw [decayLength]; push_cast; ring
  rw [e] at h1 h2 ⊢
  obtain ⟨Ts', Bs', h, rfl⟩ := h.exists_of_sublist hgs
  obtain ⟨hlen, hW⟩ := weakList_branch hd hball hc.le (hs1.trans hs) hR hη h (hs2 s hs) h1 h2
  obtain ⟨v, S, δ, hrows⟩ := exists_localRows_of_weakList (ballBound_ballFn hball) hd weightRate_pos.le w hlen
    hW (size_tagged_le hc.le h.weak)
    fun y => (corrections_small hball (hs1.trans hs) hR h (hs2 s hs) h2 y).trans (by norm_num)
  have h3 := norm_vecCov_gprod_le hrows hd weightRate_pos.le (by positivity) hA hB hl
  rw [List.map_append, map_snd_tagged, map_snd_tag] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity))
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_le_rate hR) (Nat.cast_nonneg l)

/-- The distance of the positions of two registers. -/
def posDist {V : Type*} {L : ℕ} (pos : V → Site L) (x y : V) : ℕ := Site.dist (pos x) (pos y)

theorem isDist_posDist {V : Type*} {L : ℕ} (pos : V → Site L) : IsDist (posDist pos) :=
  ⟨fun _ => Site.isDist.self _, fun _ _ => Site.isDist.comm _ _, fun _ _ _ => Site.isDist.triangle _ _ _⟩

theorem card_distBall_posDist_le {V : Type*} [Fintype V] {L : ℕ} [NeZero L] {pos : V → Site L} {N₀ : ℕ}
    (h : ∀ x, #{v | pos v = x} ≤ N₀) (x : V) (r : ℕ) :
    #(distBall (posDist pos) x r) ≤ 4 * N₀ * (1 + r) ^ 2 := by
  have h1 : #(distBall (posDist pos) x r) ≤ N₀ * #(distBall Site.dist (pos x) r) := by
    refine card_le_mul_card_image_of_maps_to (f := pos) (fun v hv => ?_) N₀ fun y _ => ?_
    · have h2 : posDist pos x v ≤ r := mem_distBall.mp hv
      exact mem_distBall.mpr h2
    · refine (card_le_card fun v hv => ?_).trans (h y)
      exact mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
  calc _ ≤ N₀ * (4 * (1 + r) ^ 2) := h1.trans (Nat.mul_le_mul_left _ (card_distBall_site_le (pos x) r))
    _ = _ := by ring

open BranchDecay in
/-- **Lemma 4** (decay of correlations in one branch), Eq. (38). The registers have positions on the torus,
with at most `N₀` registers at every site. Let the corrections begin at a length `s ≥ s₀`, where `s₀` depends
only on their rate `c`. Let the size `η` of the first changes and the number `e^{-(c/2) s log s}` be at most
the inverse of the decay length `ξ = decayLength K M k (4 N₀) 2 R`, which is a constant times `R⁹`. Then for
every ordered sublist `gs` of the gates of the branch, and for operators on sets `X`, `Y` at a distance at
least `l`, `|⟨A B⟩ - ⟨A⟩ ⟨B⟩| ≤ 5 |X| |Y| ‖A‖ ‖B‖ e^{-l / ξ}`. -/
theorem exists_branch_decay_torus {c : ℝ} (hc : 0 < c) : ∃ s₀ : ℕ, 1 ≤ s₀ ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {L q : ℕ} [NeZero L] {pos : V → Site L}
      {K M k N₀ s R : ℕ} {η : ℝ} {Ts : List (ℕ × List (Gate V q))} {Bs : List (List (Gate V q))},
      (∀ x, #{v | pos v = x} ≤ N₀) → s₀ ≤ s → 1 ≤ R → 0 ≤ η →
      BranchList (posDist pos) K M k s R c η Ts Bs → decayLength K M k (4 * N₀) 2 R * η ≤ 1 →
      decayLength K M k (4 * N₀) 2 R * Real.exp (-(c / 2 * (s * Real.log s))) ≤ 1 →
      ∀ {gs : List (Gate V q)}, gs.Sublist (branchGates Ts Bs) →
      ∀ (w : Word V q) {X Y : Finset V} {A B : Op V q} {l : ℕ}, SupportedOn X A → SupportedOn Y B →
        (∀ x ∈ X, ∀ y ∈ Y, l ≤ Site.dist (pos x) (pos y)) →
        ‖vecCov (gprod gs *ᵥ Pi.single w 1) A B‖ ≤
          5 * #X * #Y * ‖A‖ * ‖B‖ * Real.exp (-(l / decayLength K M k (4 * N₀) 2 R)) := by
  obtain ⟨s₀, h1, h2⟩ := exists_branch_decay 2 hc
  refine ⟨s₀, h1, fun {V} _ _ {L q} _ {pos K M k N₀ s R η Ts Bs} hpos hs hR hη h h3 h4 gs hgs w {X Y A B l}
    hA hB hl => ?_⟩
  have h5 : 0 ≤ 5 * (#X : ℝ) * #Y * ‖A‖ * ‖B‖ * Real.exp (-(l / decayLength K M k (4 * N₀) 2 R)) := by
    positivity
  rcases X.eq_empty_or_nonempty with rfl | hX
  · rw [vecCov_of_empty (gprod_mulVec_ne_zero _ w) (Or.inl hA), norm_zero]; exact h5
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · rw [vecCov_of_empty (gprod_mulVec_ne_zero _ w) (Or.inr hB), norm_zero]; exact h5
  refine (h2 (isDist_posDist pos) (card_distBall_posDist_le hpos) hs hR hη h h3 h4 hgs w hA hB hl).trans ?_
  have hX' : (1 : ℝ) ≤ #X := by exact_mod_cast hX.card_pos
  have hY' : (1 : ℝ) ≤ #Y := by exact_mod_cast hY.card_pos
  have h6 : 2 + 3 * (#Y : ℝ) ≤ 5 * #X * #Y := by nlinarith
  gcongr

/-! ### The lists of the paper on the depth of Gibbs states -/

open BranchDecay in
/-- **Decay of correlations for a `PreparationList`**: layers with increasing lengths, unitary or weak at the
first length `ℓ`, and weak later. For given constants there are a length `ℓ₀` and a number `c₀ > 0`, such
that for `ℓ ≥ ℓ₀` the correlations decay with the rate `c₀ log ℓ`, up to the range `K M ℓ` of the unitary
gates. This holds for every ordered sublist `gs` of the gates. -/
theorem exists_preparation_decay (K M D dim : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (ℓ₀ : ℕ) (c₀ : ℝ), 1 ≤ ℓ₀ ∧ 0 < c₀ ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {ℓ : ℕ}
      {Ls : List (ℕ × List (Gate V q))}, ℓ₀ ≤ ℓ → IsDist dist →
      (∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) → PreparationList dist K M ℓ c Ls →
      ∀ {gs : List (Gate V q)}, gs.Sublist (Ls.map Prod.snd).flatten →
      ∀ (w : Word V q) {X Y : Finset V} {A B : Op V q} {l : ℕ}, SupportedOn X A → SupportedOn Y B →
        (∀ x ∈ X, ∀ y ∈ Y, l + 2 * (K * M * ℓ) ≤ dist x y) →
        ‖vecCov (gprod gs *ᵥ Pi.single w 1) A B‖ ≤
          (2 + 3 * (D * (1 + K * M * ℓ) ^ dim * #Y)) * ‖A‖ * ‖B‖ * Real.exp (-(c₀ * (l * Real.log ℓ))) := by
  set C := (K + 2 * (K * M)) * M + 1 with hC
  obtain ⟨ℓ₁, h1, h2⟩ := exists_localRows C D dim (half_pos hc)
  obtain ⟨ℓ₂, -, h4⟩ := LocalProjection.exists_radiusTail_le (C + K * M) (M * D) dim hc
  refine ⟨max ℓ₁ ℓ₂, c / 2 / (4 * C) / 129, h1.trans (le_max_left _ _), by positivity,
    fun {V} _ _ {q dist ℓ Ls} hℓ hd hball h gs hgs w {X Y A B l} hA hB hl => ?_⟩
  obtain ⟨Ls', hs, rfl⟩ := exists_corrections_of_sublist hgs
  replace h := h.sublist hs
  have hℓ1 := (le_max_left _ _).trans hℓ
  have hW := LocalProjection.weakLayers_framedLayers hd h (h1.trans hℓ1) hball
    (Nat.le_succ _ : _ ≤ C) (h4 ℓ ((le_max_right _ _).trans hℓ))
  obtain ⟨N, hN⟩ := h2 hℓ1 hd hball hW w
  set us := LocalProjection.frameGates ℓ Ls' with hus
  have hU : ∀ g ∈ us, g.IsUnitary := fun g hg => LocalProjection.isUnitary_of_mem_frameGates hg
  set l' := (radiusLayers (LocalProjection.framedLayers ℓ Ls')).flatten.map Prod.snd with hl'
  have e1 : l' = ((LocalProjection.framedLayers ℓ Ls').map Prod.snd).flatten :=
    map_snd_flatten_radiusLayers _
  have e2 : gprod (Ls'.map Prod.snd).flatten = gprod us * gprod l' := by
    rw [e1, ← gprod_append]; exact LocalProjection.gprod_eq_frame_mul h.disjoint
  have hcone : ∀ {Z : Finset V}, ∀ y ∈ cone us Z, ∃ x ∈ Z, dist x y ≤ K * M * ℓ := fun y hy =>
    LocalProjection.exists_dist_le_of_mem_cone hd h (List.Sublist.refl Ls') hy
  have hi := ginv_eq_conjTranspose hU
  rw [e2, ← mulVec_mulVec, vecCov_unitary (gprod_mem_unitary hU), ← hi]
  have h5 := norm_vecCov_gprod_le hN hd (rowRate_nonneg C (half_pos hc).le ℓ) zero_le_two
    (supportedOn_conj us hA) (supportedOn_conj us hB) (r := l) fun x hx y hy => by
      obtain ⟨x', hx', h6⟩ := hcone x hx
      obtain ⟨y', hy', h7⟩ := hcone y hy
      have h8 := hl x' hx' y' hy'
      have h9 := hd.triangle x' x y'
      have h10 := hd.triangle x y y'
      rw [hd.comm y y'] at h10
      omega
  rw [norm_conj_of_isUnitary hU, norm_conj_of_isUnitary hU] at h5
  refine h5.trans ?_
  have h6 : (#(cone us Y) : ℝ) ≤ D * (1 + K * M * ℓ) ^ dim * #Y := by
    have h7 : #(cone us Y) ≤ #Y * (D * (1 + K * M * ℓ) ^ dim) := by
      refine (card_le_card fun y hy => ?_).trans
        (card_biUnion_le_card_mul Y (fun x => distBall dist x (K * M * ℓ)) _ fun x _ => hball x _)
      obtain ⟨x, hx, h6⟩ := hcone y hy
      exact mem_biUnion.mpr ⟨x, hx, mem_distBall.mpr h6⟩
    rw [mul_comm]
    exact_mod_cast h7
  have e3 : rowRate C (c / 2) ℓ / (32 * 2 ^ 2 + 1) * l = c / 2 / (4 * C) / 129 * (l * Real.log ℓ) := by
    rw [rowRate]; norm_num; ring
  rw [e3]
  gcongr

end LocalExpectations
