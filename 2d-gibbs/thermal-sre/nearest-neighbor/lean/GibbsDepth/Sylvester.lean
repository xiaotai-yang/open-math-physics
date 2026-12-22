import GibbsDepth.ExactFlow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 12.3: matrix integrals and relative estimates

* `sylvester_bound`: the splitting estimate behind Eq. (263). If `A' X + X A = Q` and
  `‖e^{-tA'} Q e^{-tA}‖ ≤ q min(b, 1/t)`, then `‖X‖ ≤ 2 q (1 + log(b/a))`.
* `lyapunov_bound`: Eq. (263).
* `norm_root_conj_le`, `norm_relative_commutator_le`: Eqs. (254) and (255) for a unital completely
  positive map given by Kraus matrices.
* `norm_root_conj_sub_le`: Eq. (264), from a commutator with `N` to one with its square root.
* `polar_stable`: Eq. (265). The paper differentiates the polar decomposition. Here the two absolute
  values are compared directly through a Sylvester equation.
-/

noncomputable section
open Matrix Finset MeasureTheory CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Real exponentials of Hermitian matrices -/

/-- `e^{-tD}`. -/
def decay (D : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ := NormedSpace.exp ((-(t : ℂ)) • D)

theorem decay_eq_hermFn {D : Matrix n n ℂ} (hD : D.IsHermitian) (t : ℝ) :
    decay D t = hermFn hD (fun x => Real.exp (-(t * x))) := by
  rw [decay, exp_smul_eig hD, hermFn]
  congr 3
  funext i
  push_cast
  ring_nf

theorem norm_decay_le {D : Matrix n n ℂ} (hD : D.IsHermitian) {a : ℝ}
    (ha : ∀ i, a ≤ hD.eigenvalues i) {t : ℝ} (ht : 0 ≤ t) : ‖decay D t‖ ≤ Real.exp (-(a * t)) := by
  rw [decay_eq_hermFn hD]
  refine norm_hermFn_le hD (Real.exp_pos _).le fun i => ?_
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right (ha i) ht
  linarith

theorem mul_decay_eq_hermFn {D : Matrix n n ℂ} (hD : D.IsHermitian) (t : ℝ) :
    D * decay D t = hermFn hD (fun x => x * Real.exp (-(t * x))) := by
  rw [decay_eq_hermFn hD]
  conv_lhs => rw [show ∀ M : Matrix n n ℂ, D * M = hermFn hD id * M from
    fun M => by rw [hermFn_eq_spectral]]
  rw [hermFn_mul]
  rfl

theorem mul_exp_neg_le {x b t : ℝ} (h0 : 0 ≤ x) (hb : x ≤ b) (ht : 0 < t) :
    x * Real.exp (-(t * x)) ≤ min b (1 / t) := by
  refine le_min ?_ ?_
  · have : Real.exp (-(t * x)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := mul_nonneg ht.le h0; linarith
    nlinarith
  · rw [le_div_iff₀ ht, Real.exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
      div_le_one (Real.exp_pos _)]
    have := Real.add_one_le_exp (t * x)
    linarith

theorem norm_mul_decay_le {D : Matrix n n ℂ} (hD : D.IsHermitian) {b : ℝ}
    (h0 : ∀ i, 0 ≤ hD.eigenvalues i) (hb : ∀ i, hD.eigenvalues i ≤ b) (hb0 : 0 ≤ b) {t : ℝ}
    (ht : 0 < t) : ‖D * decay D t‖ ≤ min b (1 / t) := by
  rw [mul_decay_eq_hermFn hD]
  refine norm_hermFn_le hD (le_min hb0 (by positivity)) fun i => ?_
  rw [abs_of_nonneg (mul_nonneg (h0 i) (Real.exp_pos _).le)]
  exact mul_exp_neg_le (h0 i) (hb i) ht

theorem hasDerivAt_decay (D : Matrix n n ℂ) (t : ℝ) : HasDerivAt (decay D) (-(decay D t * D)) t :=
  hasDerivAt_exp_neg_smul D t

theorem decay_comm (D : Matrix n n ℂ) (t : ℝ) : decay D t * D = D * decay D t := commute_exp_smul D _

theorem decay_zero (D : Matrix n n ℂ) : decay D 0 = 1 := by simp [decay]

theorem continuous_decay (D : Matrix n n ℂ) : Continuous (decay D) :=
  continuous_exp_smul D (by fun_prop)

/-! ### The Sylvester estimate -/

theorem integral_min_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in (0 : ℝ)..(1 / a), min b (1 / t) ≤ 1 + Real.log (b / a) := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hab
  have hb' : 0 < 1 / b := by positivity
  -- the integrand is `b` up to `1/b` and `1/t` afterwards
  have e1 : Set.EqOn (fun t : ℝ => min b (1 / t)) (fun _ => b) (Set.uIoc 0 (1 / b)) := by
    intro t ht
    rw [Set.uIoc_of_le hb'.le] at ht
    exact min_eq_left (by rw [le_div_iff₀ ht.1]; calc b * t ≤ b * (1 / b) := by gcongr; exact ht.2
                          _ = 1 := by field_simp)
  have e2 : Set.EqOn (fun t : ℝ => min b (1 / t)) (fun t => t⁻¹) (Set.uIcc (1 / b) (1 / a)) := by
    intro t ht
    rw [Set.uIcc_of_le h1] at ht
    have ht0 : 0 < t := hb'.trans_le ht.1
    simp only [one_div]
    exact min_eq_right (by rw [inv_le_comm₀ ht0 hb, ← one_div]; exact ht.1)
  have i1 : IntervalIntegrable (fun t : ℝ => min b (1 / t)) volume 0 (1 / b) :=
    (intervalIntegrable_const (c := b)).congr fun t ht => (e1 ht).symm
  have i2 : IntervalIntegrable (fun t : ℝ => min b (1 / t)) volume (1 / b) (1 / a) := by
    have h3 : IntervalIntegrable (fun t : ℝ => t⁻¹) volume (1 / b) (1 / a) := by
      refine (continuousOn_inv₀.mono fun t ht => ?_).intervalIntegrable
      rw [Set.uIcc_of_le h1] at ht
      exact (hb'.trans_le ht.1).ne'
    exact h3.congr fun t ht => (e2 (Set.uIoc_subset_uIcc ht)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => e1 ht),
    intervalIntegral.integral_congr e2, intervalIntegral.integral_const, integral_inv_of_pos hb'
      (by positivity)]
  have e3 : (1 / b - 0) • b = 1 := by rw [smul_eq_mul, sub_zero]; field_simp
  have e4 : 1 / a / (1 / b) = b / a := by field_simp
  rw [e3, e4]

/-- The splitting estimate behind Eq. (263), for two possibly different positive matrices. -/
theorem sylvester_bound {A' A X Q : Matrix n n ℂ} (hA' : A'.IsHermitian) (hA : A.IsHermitian)
    {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b) (h1 : ∀ i, a ≤ hA'.eigenvalues i)
    (h2 : ∀ i, a ≤ hA.eigenvalues i) (hX : A' * X + X * A = Q)
    (hq : ∀ t : ℝ, 0 < t → ‖decay A' t * Q * decay A t‖ ≤ q * min b (1 / t)) :
    ‖X‖ ≤ 2 * (q * (1 + Real.log (b / a))) := by
  have hb : 0 < b := ha.trans_le hab
  set T : ℝ := 1 / a with hT
  have hT0 : 0 < T := by positivity
  have hd : ∀ t : ℝ, HasDerivAt (fun t => decay A' t * X * decay A t)
      (-(decay A' t * Q * decay A t)) t := by
    intro t
    have h := ((hasDerivAt_decay A' t).mul_const X).mul (hasDerivAt_decay A t)
    have e : -(decay A' t * A') * X * decay A t + decay A' t * X * -(decay A t * A) =
        -(decay A' t * Q * decay A t) := by
      rw [decay_comm A t, ← hX]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      abel
    rwa [e] at h
  have hc : Continuous fun t => decay A' t * Q * decay A t :=
    ((continuous_decay A').mul continuous_const).mul (continuous_decay A)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun t _ => hd t)
    (hc.neg.intervalIntegrable 0 T)
  rw [decay_zero, decay_zero, Matrix.one_mul, Matrix.mul_one, intervalIntegral.integral_neg] at hint
  have hXe : X = (∫ t in (0 : ℝ)..T, decay A' t * Q * decay A t) + decay A' T * X * decay A T := by
    have := neg_eq_iff_eq_neg.mp hint
    rw [this]; abel
  have hq0 : 0 ≤ q := by
    have h3 := (norm_nonneg _).trans (hq 1 one_pos)
    exact nonneg_of_mul_nonneg_left h3 (lt_min hb (by norm_num))
  have hmin : IntervalIntegrable (fun t : ℝ => q * min b (1 / t)) volume 0 T := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ => min b (1 / t)) (volume.restrict (Set.uIoc 0 T)) :=
      (measurable_const.min (measurable_const.div measurable_id)).aestronglyMeasurable
    refine IntervalIntegrable.const_mul ?_ q
    refine (intervalIntegrable_const (c := b)).mono_fun hmeas ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le hT0.le] at ht
    change ‖min b (1 / t)‖ ≤ ‖b‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_min hb.le (by have := ht.1; positivity)),
      abs_of_pos hb]
    exact min_le_left _ _
  have hI : ‖∫ t in (0 : ℝ)..T, decay A' t * Q * decay A t‖ ≤ q * (1 + Real.log (b / a)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hT0.le
      (Filter.Eventually.of_forall fun t ht => hq t ht.1) hmin).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_min_le ha hab) hq0
  have hrem : ‖decay A' T * X * decay A T‖ ≤ ‖X‖ / 2 := by
    have e1 := norm_decay_le hA' h1 hT0.le
    have e2 := norm_decay_le hA h2 hT0.le
    have e3 : a * T = 1 := by rw [hT]; field_simp
    rw [e3] at e1 e2
    have e4 : Real.exp (-1) * Real.exp (-1) ≤ 1 / 2 := by
      rw [← Real.exp_add, show (-1 : ℝ) + -1 = -(2) by norm_num, Real.exp_neg]
      have := Real.add_one_le_exp (2 : ℝ)
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    calc ‖decay A' T * X * decay A T‖ ≤ ‖decay A' T‖ * ‖X‖ * ‖decay A T‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp (-1) * ‖X‖ * Real.exp (-1) := by gcongr
      _ = Real.exp (-1) * Real.exp (-1) * ‖X‖ := by ring
      _ ≤ 1 / 2 * ‖X‖ := mul_le_mul_of_nonneg_right e4 (norm_nonneg _)
      _ = ‖X‖ / 2 := by ring
  have hfin : ‖X‖ ≤ q * (1 + Real.log (b / a)) + ‖X‖ / 2 := by
    calc ‖X‖ = ‖(∫ t in (0 : ℝ)..T, decay A' t * Q * decay A t) + decay A' T * X * decay A T‖ := by
          rw [← hXe]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hI hrem)
  linarith

/-- **Eq. (263).** If `D` has spectrum in `[a, b]` and `D X + X D = B D`, then
`‖X‖ ≤ 2 (1 + log(b/a)) ‖B‖`. -/
theorem lyapunov_bound {D X B : Matrix n n ℂ} (hD : D.IsHermitian) {a b : ℝ} (ha : 0 < a)
    (h1 : ∀ i, a ≤ hD.eigenvalues i) (h2 : ∀ i, hD.eigenvalues i ≤ b) (hab : a ≤ b)
    (hX : D * X + X * D = B * D) : ‖X‖ ≤ 2 * (‖B‖ * (1 + Real.log (b / a))) := by
  refine sylvester_bound hD hD ha hab h1 h1 hX fun t ht => ?_
  have e1 : ‖decay D t‖ ≤ 1 := by
    refine (norm_decay_le hD h1 ht.le).trans ?_
    rw [Real.exp_le_one_iff]; have := mul_pos ha ht; linarith
  have e2 := norm_mul_decay_le hD (fun i => ha.le.trans (h1 i)) h2 (ha.le.trans hab) ht
  calc ‖decay D t * (B * D) * decay D t‖ = ‖decay D t * B * (D * decay D t)‖ := by
        simp only [Matrix.mul_assoc]
    _ ≤ ‖decay D t‖ * ‖B‖ * ‖D * decay D t‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖B‖ * min b (1 / t) := by gcongr
    _ = ‖B‖ * min b (1 / t) := by ring

/-! ### Relative order under a unital completely positive map -/

section Relative
variable {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ]

/-- The completely positive map `X ↦ ∑ K_a† X K_a`. It is unital when `∑ K_a† K_a = 1`. -/
def unitalMap (K : κ → Matrix n m ℂ) (X : Matrix n n ℂ) : Matrix m m ℂ := ∑ a, (K a)ᴴ * X * K a

/-- A map with `∑ B_a† B_a = 1` is a contraction. -/
theorem norm_unitalMap_le {B : κ → Matrix n m ℂ} (hB : ∑ a, (B a)ᴴ * B a = 1) (X : Matrix n n ℂ) :
    ‖unitalMap B X‖ ≤ ‖X‖ := by
  -- test the matrix between two vectors
  have hsq : ∀ v : m → ℂ, ∑ a, vnorm (B a *ᵥ v) ^ 2 = vnorm v ^ 2 := by
    intro v
    have h := congrArg (fun M => quad M v) hB
    simp only [quad_one] at h
    rw [← h]
    have : ∀ s : Finset κ, quad (∑ a ∈ s, (B a)ᴴ * B a) v = ∑ a ∈ s, vnorm (B a *ᵥ v) ^ 2 := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp [quad]
      | insert a s ha ih => rw [sum_insert ha, sum_insert ha, quad_add, ih, quad_gram]
    exact (this univ).symm
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun v => ?_
  change vnorm (unitalMap B X *ᵥ v.ofLp) ≤ ‖X‖ * vnorm v.ofLp
  set w := unitalMap B X *ᵥ v.ofLp with hw
  have h1 : vnorm w ^ 2 ≤ ‖X‖ * vnorm v.ofLp * vnorm w := by
    have e : ((vnorm w ^ 2 : ℝ) : ℂ) = ∑ a, star (B a *ᵥ w) ⬝ᵥ (X *ᵥ (B a *ᵥ v.ofLp)) := by
      have hwe : ∑ a, ((B a)ᴴ * X * B a) *ᵥ v.ofLp = w := by rw [hw, unitalMap, sum_mulVec]
      rw [← star_dotProduct_self]
      calc star w ⬝ᵥ w = star w ⬝ᵥ ∑ a, ((B a)ᴴ * X * B a) *ᵥ v.ofLp := by rw [hwe]
        _ = _ := by
          rw [dotProduct_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    have h2 : vnorm w ^ 2 ≤ ∑ a, vnorm (B a *ᵥ w) * (‖X‖ * vnorm (B a *ᵥ v.ofLp)) := by
      have h3 := congrArg norm e
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h3
      rw [h3]
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => (abs_inner_le _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (vnorm_mulVec_le _ _) (vnorm_nonneg _)
    have h4 : ∑ a, vnorm (B a *ᵥ w) * vnorm (B a *ᵥ v.ofLp) ≤ vnorm w * vnorm v.ofLp := by
      have h5 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun a => vnorm (B a *ᵥ w))
        (fun a => vnorm (B a *ᵥ v.ofLp))
      rw [hsq, hsq, ← mul_pow] at h5
      exact le_of_sq_le_sq h5 (mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _))
    calc vnorm w ^ 2 ≤ ∑ a, vnorm (B a *ᵥ w) * (‖X‖ * vnorm (B a *ᵥ v.ofLp)) := h2
      _ = ‖X‖ * ∑ a, vnorm (B a *ᵥ w) * vnorm (B a *ᵥ v.ofLp) := by
          rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
      _ ≤ ‖X‖ * (vnorm w * vnorm v.ofLp) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
      _ = ‖X‖ * vnorm v.ofLp * vnorm w := by ring
  by_contra hlt
  push Not at hlt
  have : 0 < vnorm w := lt_of_le_of_lt (mul_nonneg (norm_nonneg _) (vnorm_nonneg _)) hlt
  nlinarith

variable {K : κ → Matrix n m ℂ} {G Ginv : Matrix n n ℂ} {R Rinv : Matrix m m ℂ}

/-- The contraction (256), `X ↦ N^{-1/2} E(G X G†) N^{-1/2}` with `R² = N = E(G G†)`. -/
theorem norm_relative_map_le (hR : Rᴴ = R) (hRi : Rinv * R = 1)
    (hN : R * R = unitalMap K (G * Gᴴ)) (X : Matrix n n ℂ) :
    ‖Rinv * unitalMap K (G * X * Gᴴ) * Rinv‖ ≤ ‖X‖ := by
  have hRi' : R * Rinv = 1 := mul_eq_one_comm.mp hRi
  have hRih : Rinvᴴ = Rinv := by
    have h1 : Rinvᴴ * R = 1 := by
      have := congrArg conjTranspose hRi'
      rwa [conjTranspose_mul, conjTranspose_one, hR] at this
    calc Rinvᴴ = Rinvᴴ * (R * Rinv) := by rw [hRi', Matrix.mul_one]
      _ = Rinv := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  set B : κ → Matrix n m ℂ := fun a => Gᴴ * K a * Rinv with hBdef
  have hBs : ∀ Y : Matrix n n ℂ, unitalMap B Y = Rinv * unitalMap K (G * Y * Gᴴ) * Rinv := by
    intro Y
    simp only [unitalMap, hBdef, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hRih]
    simp only [Matrix.mul_assoc]
  have hB1 : ∑ a, (B a)ᴴ * B a = 1 := by
    have h := hBs 1
    simp only [unitalMap, Matrix.mul_one] at h
    rw [h]
    change Rinv * unitalMap K (G * Gᴴ) * Rinv = 1
    rw [← hN, ← Matrix.mul_assoc, hRi, Matrix.one_mul, hRi']
  rw [← hBs]
  exact norm_unitalMap_le hB1 X

/-- **Eq. (255).** `O` acts on factors that the map leaves unchanged: `O K_a = K_a o` for the operator
`o` on the output, and the same for the adjoints. -/
theorem norm_relative_commutator_le (hR : Rᴴ = R) (hRi : Rinv * R = 1)
    (hN : R * R = unitalMap K (G * Gᴴ)) (hG : G * Ginv = 1) {O : Matrix n n ℂ} {o : Matrix m m ℂ}
    (h1 : ∀ a, O * K a = K a * o) (h2 : ∀ a, Oᴴ * K a = K a * oᴴ) :
    ‖Rinv * (o * (R * R) - R * R * o) * Rinv‖ ≤
      ‖Ginv * O * G - O‖ + ‖Ginv * Oᴴ * G - Oᴴ‖ := by
  have h1' : ∀ a, (K a)ᴴ * O = o * (K a)ᴴ := fun a => by
    have := congrArg conjTranspose (h2 a)
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose] at this
  have hGh : Ginvᴴ * Gᴴ = 1 := by rw [← conjTranspose_mul, hG, conjTranspose_one]
  set Y : Matrix n n ℂ := (Ginv * O * G - O) - (Ginv * Oᴴ * G - Oᴴ)ᴴ with hY
  have e : o * (R * R) - R * R * o = unitalMap K (G * Y * Gᴴ) := by
    have e1 : G * Y * Gᴴ = O * (G * Gᴴ) - (G * Gᴴ) * O := by
      have e2 : (Ginv * Oᴴ * G - Oᴴ)ᴴ = Gᴴ * O * Ginvᴴ - O := by
        rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      calc G * Y * Gᴴ = (G * Ginv) * O * (G * Gᴴ) - G * Gᴴ * O * (Ginvᴴ * Gᴴ) := by
            rw [hY, e2]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
            abel
        _ = _ := by rw [hG, hGh, Matrix.one_mul, Matrix.mul_one]
    rw [e1, hN]
    simp only [unitalMap, Matrix.mul_sum, Matrix.sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    calc o * ((K a)ᴴ * (G * Gᴴ) * K a) - (K a)ᴴ * (G * Gᴴ) * K a * o
        = (o * (K a)ᴴ) * (G * Gᴴ) * K a - (K a)ᴴ * (G * Gᴴ) * (K a * o) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← h1' a, ← h1 a]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [e]
  refine (norm_relative_map_le hR hRi hN Y).trans ?_
  rw [hY]
  exact (norm_sub_le _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose])

/-- **Eq. (254).** Conjugation by the square root of `N = E(G G†)` costs no more than conjugation by
`G`, for operators on the unchanged factors. -/
theorem norm_root_conj_le (hR : Rᴴ = R) (hRi : Rinv * R = 1)
    (hN : R * R = unitalMap K (G * Gᴴ)) (hG : G * Ginv = 1) {O : Matrix n n ℂ} {o : Matrix m m ℂ}
    (h1 : ∀ a, O * K a = K a * o) (h2 : ∀ a, Oᴴ * K a = K a * oᴴ) :
    ‖Rinv * o * R‖ ≤ ‖Ginv * O * G‖ := by
  have h1' : ∀ a, (K a)ᴴ * O = o * (K a)ᴴ := fun a => by
    have := congrArg conjTranspose (h2 a)
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose] at this
  have h2' : ∀ a, (K a)ᴴ * Oᴴ = oᴴ * (K a)ᴴ := fun a => by
    rw [← conjTranspose_mul, h1 a, conjTranspose_mul]
  have hRi' : R * Rinv = 1 := mul_eq_one_comm.mp hRi
  have hRih : Rinvᴴ = Rinv := by
    have h3 : Rinvᴴ * R = 1 := by
      have := congrArg conjTranspose hRi'
      rwa [conjTranspose_mul, conjTranspose_one, hR] at this
    calc Rinvᴴ = Rinvᴴ * (R * Rinv) := by rw [hRi', Matrix.mul_one]
      _ = Rinv := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  set Y : Matrix n n ℂ := Ginv * O * G with hY
  -- the squared norm is the norm of the image of `Y Y†`
  have e : (Rinv * o * R) * (Rinv * o * R)ᴴ = Rinv * unitalMap K (G * (Y * Yᴴ) * Gᴴ) * Rinv := by
    have e1 : G * (Y * Yᴴ) * Gᴴ = O * (G * Gᴴ) * Oᴴ := by
      have hGh : Ginvᴴ * Gᴴ = 1 := by rw [← conjTranspose_mul, hG, conjTranspose_one]
      calc G * (Y * Yᴴ) * Gᴴ = (G * Ginv) * O * (G * Gᴴ) * Oᴴ * (Ginvᴴ * Gᴴ) := by
            rw [hY, conjTranspose_mul, conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hG, hGh, Matrix.one_mul, Matrix.mul_one]
    have e2 : unitalMap K (O * (G * Gᴴ) * Oᴴ) = o * (R * R) * oᴴ := by
      rw [hN]
      simp only [unitalMap, Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun a _ => ?_
      calc (K a)ᴴ * (O * (G * Gᴴ) * Oᴴ) * K a = ((K a)ᴴ * O) * (G * Gᴴ) * (Oᴴ * K a) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1' a, h2 a]; simp only [Matrix.mul_assoc]
    rw [e1, e2, conjTranspose_mul, conjTranspose_mul, hR, hRih]
    simp only [Matrix.mul_assoc]
  have h3 : ‖Rinv * o * R‖ * ‖Rinv * o * R‖ ≤ ‖Y‖ * ‖Y‖ := by
    have e3 : ‖(Rinv * o * R) * (Rinv * o * R)ᴴ‖ = ‖Rinv * o * R‖ * ‖Rinv * o * R‖ := by
      have := Matrix.l2_opNorm_conjTranspose_mul_self ((Rinv * o * R)ᴴ)
      rwa [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at this
    rw [← e3, e]
    refine (norm_relative_map_le hR hRi hN _).trans ((norm_mul_le _ _).trans_eq ?_)
    rw [Matrix.l2_opNorm_conjTranspose]
  exact abs_le_of_sq_le_sq' (by simpa [sq] using h3) (norm_nonneg _) |>.2

end Relative

/-- **Eq. (264).** If the relative commutator of `O` with `N = D²` is small, then conjugation by the
square root `D` barely moves `O`. The loss is logarithmic in the condition number of `D`. -/
theorem norm_root_conj_sub_le {D Dinv O : Matrix n n ℂ} (hD : D.IsHermitian) (hDi : Dinv * D = 1)
    {a b : ℝ} (ha : 0 < a) (h1 : ∀ i, a ≤ hD.eigenvalues i) (h2 : ∀ i, hD.eigenvalues i ≤ b)
    (hab : a ≤ b) : ‖Dinv * O * D - O‖ ≤
      2 * (‖Dinv * (O * (D * D) - D * D * O) * Dinv‖ * (1 + Real.log (b / a))) := by
  have hDi' : D * Dinv = 1 := mul_eq_one_comm.mp hDi
  refine lyapunov_bound hD ha h1 h2 hab ?_
  calc D * (Dinv * O * D - O) + (Dinv * O * D - O) * D
      = (D * Dinv) * O * D - D * O + Dinv * O * D * D - O * D := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    _ = Dinv * O * D * D - D * O := by rw [hDi', Matrix.one_mul]; abel
    _ = Dinv * O * D * D * (Dinv * D) - (Dinv * D) * D * O * (Dinv * D) := by
        rw [hDi, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    _ = Dinv * (O * (D * D) - D * D * O) * Dinv * D := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-! ### Stability of the polar isometry -/

section Polar
variable {m : Type*} [Fintype m] [DecidableEq m]

theorem norm_le_of_vnorm {A : Matrix m n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, vnorm (A *ᵥ v) ≤ c * vnorm v) : ‖A‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun v => h v.ofLp

/-- If `D² = M M†` for a Hermitian `D`, then `‖D w‖ = ‖M† w‖`. -/
theorem vnorm_root {M : Matrix m n ℂ} {D : Matrix m m ℂ} (hD : D.IsHermitian) (h : D * D = M * Mᴴ)
    (w : m → ℂ) : vnorm (D *ᵥ w) = vnorm (Mᴴ *ᵥ w) := by
  have h1 : quad (Dᴴ * D) w = vnorm (D *ᵥ w) ^ 2 := quad_gram D w
  have h2 : quad ((Mᴴ)ᴴ * Mᴴ) w = vnorm (Mᴴ *ᵥ w) ^ 2 := quad_gram Mᴴ w
  rw [hD.eq, h] at h1
  rw [conjTranspose_conjTranspose] at h2
  have h3 : vnorm (D *ᵥ w) ^ 2 = vnorm (Mᴴ *ᵥ w) ^ 2 := h1.symm.trans h2
  exact (sq_eq_sq₀ (vnorm_nonneg _) (vnorm_nonneg _)).mp h3

/-- The polar isometry `M† (M M†)^{-1/2}` of Eq. (252) does not increase norms. -/
theorem norm_polar_le {M : Matrix m n ℂ} {D Di : Matrix m m ℂ} (hD : D.IsHermitian)
    (h : D * D = M * Mᴴ) (hi : D * Di = 1) : ‖Mᴴ * Di‖ ≤ 1 := by
  refine norm_le_of_vnorm zero_le_one fun v => ?_
  rw [← mulVec_mulVec, ← vnorm_root hD h, mulVec_mulVec, hi, one_mulVec, one_mul]

/-- `‖w‖ ≤ 2 ‖(1 + H†) w‖` for `‖H‖ ≤ 1/2`. -/
theorem vnorm_le_two_mul {H : Matrix n n ℂ} (hH : ‖H‖ ≤ 1 / 2) (w : n → ℂ) :
    vnorm w ≤ 2 * vnorm ((1 + H)ᴴ *ᵥ w) := by
  have h1 : w = (1 + H)ᴴ *ᵥ w - Hᴴ *ᵥ w := by
    rw [conjTranspose_add, conjTranspose_one, add_mulVec, one_mulVec, add_sub_cancel_right]
  have h2 : vnorm (Hᴴ *ᵥ w) ≤ 1 / 2 * vnorm w := by
    refine (vnorm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (vnorm_nonneg _))
    rwa [Matrix.l2_opNorm_conjTranspose]
  have h3 : vnorm w ≤ vnorm ((1 + H)ᴴ *ᵥ w) + vnorm (Hᴴ *ᵥ w) := by
    conv_lhs => rw [h1]
    exact vnorm_sub_le _ _
  linarith

/-- **Eq. (265).** The polar isometry of the adjoint of `M` moves by at most
`20 (1 + log(σ_max/σ_min)) ‖H‖` when `M` is replaced by `M (1 + H)`. Here `D` and `D'` are the positive
square roots of `M M†` and of its perturbed version. -/
theorem polar_stable {M : Matrix m n ℂ} {H : Matrix n n ℂ} {D D' Di Di' : Matrix m m ℂ}
    (hD : D.IsHermitian) (hD' : D'.IsHermitian) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h1 : ∀ i, a ≤ hD.eigenvalues i) (h2 : ∀ i, hD.eigenvalues i ≤ b)
    (hpos : ∀ i, 0 ≤ hD'.eigenvalues i) (hDD : D * D = M * Mᴴ)
    (hDD' : D' * D' = M * (1 + H) * (M * (1 + H))ᴴ) (hi : D * Di = 1) (hi' : D' * Di' = 1)
    (hH : ‖H‖ ≤ 1 / 2) :
    ‖(M * (1 + H))ᴴ * Di' - Mᴴ * Di‖ ≤ 20 * (‖H‖ * (1 + Real.log (b / a))) := by
  have hj : Di * D = 1 := mul_eq_one_comm.mp hi
  have hj' : Di' * D' = 1 := mul_eq_one_comm.mp hi'
  have hherm : ∀ {A B : Matrix m m ℂ}, A.IsHermitian → A * B = 1 → B * A = 1 → Bᴴ = B := by
    intro A B hA h3 h4
    have h5 : Bᴴ * A = 1 := by
      have := congrArg conjTranspose h3
      rwa [conjTranspose_mul, conjTranspose_one, hA.eq] at this
    calc Bᴴ = Bᴴ * (A * B) := by rw [h3, Matrix.mul_one]
      _ = B := by rw [← Matrix.mul_assoc, h5, Matrix.one_mul]
  have hDi : Diᴴ = Di := hherm hD hi hj
  have hDi' : Di'ᴴ = Di' := hherm hD' hi' hj'
  have hM : Mᴴ = Mᴴ * Di * D := by rw [Matrix.mul_assoc, hj, Matrix.mul_one]
  have hM' : M = D * Di * M := by rw [hi, Matrix.one_mul]
  have hY : ‖Mᴴ * Di‖ ≤ 1 := norm_polar_le hD hDD hi
  have hY' : ‖(M * (1 + H))ᴴ * Di'‖ ≤ 1 := norm_polar_le hD' hDD' hi'
  -- `‖M† D'⁻¹‖ ≤ 2` and hence `‖D D'⁻¹‖ ≤ 2`
  have hv : ∀ v, vnorm ((Mᴴ * Di') *ᵥ v) ≤ 2 * vnorm v := by
    intro v
    refine (vnorm_le_two_mul hH _).trans ?_
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← conjTranspose_mul]
    have h3 := (vnorm_mulVec_le ((M * (1 + H))ᴴ * Di') v).trans
      (mul_le_mul_of_nonneg_right hY' (vnorm_nonneg v))
    linarith
  have hMD : ‖Mᴴ * Di'‖ ≤ 2 := norm_le_of_vnorm zero_le_two hv
  have hDD2 : ‖D * Di'‖ ≤ 2 := norm_le_of_vnorm zero_le_two fun v => by
    rw [← mulVec_mulVec, vnorm_root hD hDD, mulVec_mulVec]; exact hv v
  have hDD3 : ‖Di' * D‖ ≤ 2 := by
    rw [← Matrix.l2_opNorm_conjTranspose, conjTranspose_mul, hDi', hD.eq]; exact hDD2
  -- the smallest eigenvalue drops by at most a factor of two
  have hlow : ∀ i, a / 2 ≤ hD'.eigenvalues i := by
    intro i
    have h3 : vnorm (D' *ᵥ eigvec hD' i) = hD'.eigenvalues i := by
      rw [mulVec_eigvec, vnorm_smul, vnorm_eigvec, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hpos i)]
    have h4 : vnorm (D' *ᵥ eigvec hD' i) = vnorm ((1 + H)ᴴ *ᵥ (Mᴴ *ᵥ eigvec hD' i)) := by
      rw [vnorm_root hD' hDD', conjTranspose_mul, mulVec_mulVec]
    have h5 := vnorm_le_two_mul hH (Mᴴ *ᵥ eigvec hD' i)
    have h6 : a ≤ vnorm (Mᴴ *ᵥ eigvec hD' i) := by
      rw [← vnorm_root hD hDD]
      have h7 : vnorm (eigvec hD' i) ≤ a⁻¹ * vnorm (D *ᵥ eigvec hD' i) := by
        have h8 : ‖Di‖ ≤ a⁻¹ := by
          have e : Di = hermFn hD (fun x => x⁻¹) := by
            have h9 : D * hermFn hD (fun x => x⁻¹) = 1 := by
              have : D * hermFn hD (fun x => x⁻¹) = hermFn hD id * hermFn hD (fun x => x⁻¹) := by
                rw [hermFn_eq_spectral]
              rw [this, hermFn_mul]
              exact hermFn_eq_one_of_forall hD fun j => mul_inv_cancel₀ (ha.trans_le (h1 j)).ne'
            calc Di = Di * (D * hermFn hD (fun x => x⁻¹)) := by rw [h9, Matrix.mul_one]
              _ = _ := by rw [← Matrix.mul_assoc, hj, Matrix.one_mul]
          rw [e]
          refine norm_hermFn_le hD (inv_nonneg.mpr ha.le) fun j => ?_
          rw [abs_of_pos (inv_pos.mpr (ha.trans_le (h1 j)))]
          exact inv_anti₀ ha (h1 j)
        calc vnorm (eigvec hD' i) = vnorm (Di *ᵥ (D *ᵥ eigvec hD' i)) := by
              rw [mulVec_mulVec, hj, one_mulVec]
          _ ≤ ‖Di‖ * vnorm (D *ᵥ eigvec hD' i) := vnorm_mulVec_le _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right h8 (vnorm_nonneg _)
      rw [vnorm_eigvec, inv_mul_eq_div, le_div_iff₀ ha, one_mul] at h7
      exact h7
    rw [← h3, h4]
    linarith
  -- the Sylvester equation for `X = 1 - D'⁻¹ D`
  set E : Matrix n n ℂ := H + Hᴴ + H * Hᴴ with hE
  have hEn : ‖E‖ ≤ 5 / 2 * ‖H‖ := by
    have h3 : ‖H * Hᴴ‖ ≤ ‖H‖ * ‖H‖ :=
      (norm_mul_le _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose])
    have h4 : ‖H + Hᴴ‖ ≤ ‖H‖ + ‖H‖ :=
      (norm_add_le _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose])
    have h5 := norm_add_le (H + Hᴴ) (H * Hᴴ)
    have h6 := norm_nonneg H
    nlinarith
  have hsq : D' * D' - D * D = M * E * Mᴴ := by
    rw [hDD', hDD, conjTranspose_mul, conjTranspose_add, conjTranspose_one, hE]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    abel
  set Q : Matrix m m ℂ := Di' * D * ((Mᴴ * Di)ᴴ * E * (Mᴴ * Di)) * D with hQ
  have hXeq : D' * (1 - Di' * D) + (1 - Di' * D) * D = Q := by
    have e1 : Q = Di' * (M * E * Mᴴ) := by
      have e2 : D * (Mᴴ * Di)ᴴ = M := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose, hDi, ← Matrix.mul_assoc, hi, Matrix.one_mul]
      calc Q = Di' * ((D * (Mᴴ * Di)ᴴ) * E * (Mᴴ * Di * D)) := by
            rw [hQ]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [e2, ← hM]
    rw [e1, ← hsq]
    calc D' * (1 - Di' * D) + (1 - Di' * D) * D
        = D' - (D' * Di') * D + (D - Di' * (D * D)) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      _ = D' - Di' * (D * D) := by rw [hi', Matrix.one_mul]; abel
      _ = (Di' * D') * D' - Di' * (D * D) := by rw [hj', Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_sub, Matrix.mul_assoc]
  have hL : 0 ≤ Real.log (b / a) := Real.log_nonneg (by rwa [le_div_iff₀ ha, one_mul])
  have hX := sylvester_bound hD' hD (a := a / 2) (b := b) (q := 5 * ‖H‖) (by positivity) (by linarith)
    hlow (fun i => by linarith [h1 i]) hXeq (fun t ht => by
      have e1 : ‖decay D' t‖ ≤ 1 := by
        refine (norm_decay_le hD' hlow ht.le).trans ?_
        rw [Real.exp_le_one_iff]; have := mul_pos (half_pos ha) ht; linarith
      have e2 := norm_mul_decay_le hD (fun i => ha.le.trans (h1 i)) h2 (ha.le.trans hab) ht
      have e3 : ‖(Mᴴ * Di)ᴴ * E * (Mᴴ * Di)‖ ≤ 5 / 2 * ‖H‖ := by
        calc ‖(Mᴴ * Di)ᴴ * E * (Mᴴ * Di)‖ ≤ ‖(Mᴴ * Di)ᴴ‖ * ‖E‖ * ‖Mᴴ * Di‖ :=
              (Matrix.l2_opNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
          _ ≤ 1 * (5 / 2 * ‖H‖) * 1 := by
              rw [Matrix.l2_opNorm_conjTranspose]; gcongr
          _ = _ := by ring
      calc ‖decay D' t * Q * decay D t‖
          = ‖decay D' t * (Di' * D) * ((Mᴴ * Di)ᴴ * E * (Mᴴ * Di)) * (D * decay D t)‖ := by
            rw [hQ]; simp only [Matrix.mul_assoc]
        _ ≤ ‖decay D' t‖ * ‖Di' * D‖ * ‖(Mᴴ * Di)ᴴ * E * (Mᴴ * Di)‖ * ‖D * decay D t‖ := by
            refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * 2 * (5 / 2 * ‖H‖) * min b (1 / t) := by
            have : 0 ≤ min b (1 / t) := le_min (ha.le.trans hab) (by positivity)
            gcongr
        _ = 5 * ‖H‖ * min b (1 / t) := by ring)
  have hlog : Real.log (b / (a / 2)) ≤ 7 / 10 + Real.log (b / a) := by
    rw [show b / (a / 2) = 2 * (b / a) by field_simp, Real.log_mul two_ne_zero
      (div_pos (ha.trans_le hab) ha).ne']
    linarith [Real.log_two_lt_d9]
  have hfin : (M * (1 + H))ᴴ * Di' - Mᴴ * Di =
      Hᴴ * (Mᴴ * Di') - (Mᴴ * Di) * (1 - Di' * D)ᴴ := by
    have e1 : (1 - Di' * D)ᴴ = 1 - D * Di' := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hDi', hD.eq]
    have e2 : Mᴴ * Di * (D * Di') = Mᴴ * Di' := by
      rw [← Matrix.mul_assoc, ← hM]
    rw [e1, Matrix.mul_sub, Matrix.mul_one, e2, conjTranspose_mul, conjTranspose_add, conjTranspose_one]
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel
  rw [hfin]
  have h3 : ‖Hᴴ * (Mᴴ * Di')‖ ≤ ‖H‖ * 2 := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    gcongr
  have h4 : ‖(Mᴴ * Di) * (1 - Di' * D)ᴴ‖ ≤ 1 * ‖1 - Di' * D‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    gcongr
  have h5 := norm_sub_le (Hᴴ * (Mᴴ * Di')) ((Mᴴ * Di) * (1 - Di' * D)ᴴ)
  have h6 := norm_nonneg H
  have h7 : ‖H‖ * Real.log (b / (a / 2)) ≤ ‖H‖ * (7 / 10 + Real.log (b / a)) :=
    mul_le_mul_of_nonneg_left hlog h6
  have h8 : 0 ≤ ‖H‖ * Real.log (b / a) := mul_nonneg h6 hL
  nlinarith

end Polar

end GibbsDepth
