import GibbsDepth.StripContour
import GibbsDepth.Sylvester
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Lemma 18: locality of the polar factor and the logarithm

Let `S = e^{-K/2}`, let `R` be the positive square root of a test `N`, and write `S N S = e^J`. The
polar decomposition `S R = e^{J/2} W` defines a unitary `W`. If `P` commutes with `R` and the real-time
evolution of `P` under `K` nearly commutes with `N` in the relative sense for times up to `T`, then `W`
and `J + K` nearly commute with `P`.

The function `f(z) = e^{-izJ} e^{-izK} P e^{izK} e^{izJ}` is entire. On the lines `Im z = ± 1/2` it is a
unitary conjugate of `R P_t R⁻¹` and `R⁻¹ P_t R`. The two contour identities of StripContour.lean are
applied to `χ (f - P)` with the damping factor `χ(z) = exp(-η (cosh z - 1))`, which absorbs the crude
bound on `f` beyond time `T`.
-/

noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace PolarLog

theorem abs_eig_le {X : Matrix n n ℂ} (hX : X.IsHermitian) (i : n) : |hX.eigenvalues i| ≤ ‖X‖ := by
  have h := abs_quad_le X (eigvec hX i)
  rwa [quad_eigvec, vnorm_eigvec, one_pow, mul_one] at h

/-- `e^{c X}`. -/
def ex (c : ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ := NormedSpace.exp (c • X)

theorem ex_add (c d : ℂ) (X : Matrix n n ℂ) : ex (c + d) X = ex c X * ex d X := by
  rw [ex, ex, ex, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left c).smul_right d)

theorem ex_zero (X : Matrix n n ℂ) : ex 0 X = 1 := by rw [ex, zero_smul, NormedSpace.exp_zero]

theorem ex_mul_neg (c : ℂ) (X : Matrix n n ℂ) : ex c X * ex (-c) X = 1 := by
  rw [← ex_add, add_neg_cancel, ex_zero]

theorem ex_neg_mul (c : ℂ) (X : Matrix n n ℂ) : ex (-c) X * ex c X = 1 := by
  rw [← ex_add, neg_add_cancel, ex_zero]

theorem ex_conjTranspose (c : ℂ) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (ex c X)ᴴ = ex (starRingEnd ℂ c) X := by
  rw [ex, ex, ← Matrix.exp_conjTranspose, conjTranspose_smul, hX.eq]; rfl

theorem norm_ex_le {X : Matrix n n ℂ} (hX : X.IsHermitian) (c : ℂ) :
    ‖ex c X‖ ≤ Real.exp (|c.re| * ‖X‖) := by
  have h1 : c = ((c.re : ℝ) : ℂ) + Complex.I * ((c.im : ℝ) : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im c, mul_comm (c.im : ℂ)]
  have h2 : ex c X = ex ((c.re : ℝ) : ℂ) X * NormedSpace.exp ((Complex.I * (c.im : ℝ)) • X) := by
    conv_lhs => rw [h1, ex_add]
    rfl
  have h3 : ‖NormedSpace.exp ((Complex.I * (c.im : ℝ)) • X)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty n with h | h
    · have : NormedSpace.exp ((Complex.I * (c.im : ℝ)) • X) = 0 := by ext i; exact h.elim i
      rw [this, norm_zero]; exact zero_le_one
    · exact (CStarRing.norm_of_mem_unitary (exp_I_smul_mem_unitary hX c.im)).le
  have h4 : ‖ex ((c.re : ℝ) : ℂ) X‖ ≤ Real.exp (|c.re| * ‖X‖) := by
    have h5 : ex ((c.re : ℝ) : ℂ) X = decay X (-c.re) := by
      rw [ex, decay]; push_cast; rw [neg_neg]
    rw [h5, decay_eq_hermFn hX]
    refine norm_hermFn_le hX (Real.exp_pos _).le fun i => ?_
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h6 : |hX.eigenvalues i| ≤ ‖X‖ := abs_eig_le hX i
    calc -(-c.re * hX.eigenvalues i) = c.re * hX.eigenvalues i := by ring
      _ ≤ |c.re * hX.eigenvalues i| := le_abs_self _
      _ = |c.re| * |hX.eigenvalues i| := abs_mul _ _
      _ ≤ |c.re| * ‖X‖ := mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
  rw [h2]
  calc _ ≤ ‖ex ((c.re : ℝ) : ℂ) X‖ * ‖NormedSpace.exp ((Complex.I * (c.im : ℝ)) • X)‖ := norm_mul_le _ _
    _ ≤ Real.exp (|c.re| * ‖X‖) * 1 := mul_le_mul h4 h3 (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := mul_one _

theorem hasDerivAt_ex (X : Matrix n n ℂ) (a z : ℂ) :
    HasDerivAt (fun z : ℂ => ex (a * z) X) (a • (X * ex (a * z) X)) z := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (a • X) z)
  have e : ∀ w : ℂ, w • (a • X) = (a * w) • X := fun w => by rw [smul_smul, mul_comm]
  simp only [e] at h
  rwa [Matrix.smul_mul] at h

/-- `f(z) = e^{-izJ} e^{-izK} P e^{izK} e^{izJ}`, Eq. (258). -/
def path (J K P : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  ex (-Complex.I * z) J * ex (-Complex.I * z) K * P * ex (Complex.I * z) K * ex (Complex.I * z) J

theorem hasDerivAt_path (J K P : Matrix n n ℂ) (z : ℂ) : HasDerivAt (path J K P)
    ((((-Complex.I • (J * ex (-Complex.I * z) J) * ex (-Complex.I * z) K +
      ex (-Complex.I * z) J * (-Complex.I • (K * ex (-Complex.I * z) K))) * P) * ex (Complex.I * z) K +
      ex (-Complex.I * z) J * ex (-Complex.I * z) K * P * (Complex.I • (K * ex (Complex.I * z) K))) *
      ex (Complex.I * z) J + ex (-Complex.I * z) J * ex (-Complex.I * z) K * P * ex (Complex.I * z) K *
      (Complex.I • (J * ex (Complex.I * z) J))) z := by
  have h1 := hasDerivAt_ex J (-Complex.I) z
  have h2 := hasDerivAt_ex K (-Complex.I) z
  have h3 := hasDerivAt_ex K Complex.I z
  have h4 := hasDerivAt_ex J Complex.I z
  exact (((h1.mul h2).mul_const P).mul h3).mul h4

theorem differentiable_path (J K P : Matrix n n ℂ) : Differentiable ℂ (path J K P) :=
  fun z => (hasDerivAt_path J K P z).differentiableAt

theorem path_zero (J K P : Matrix n n ℂ) : path J K P 0 = P := by
  simp [path, ex_zero]

theorem deriv_path_zero (J K P : Matrix n n ℂ) :
    deriv (path J K P) 0 = -Complex.I • ((J + K) * P - P * (J + K)) := by
  rw [(hasDerivAt_path J K P 0).deriv]
  simp only [mul_zero, ex_zero, Matrix.mul_one, Matrix.one_mul]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_sub, smul_add, neg_smul, neg_mul]
  abel

theorem norm_path_le {J K P : Matrix n n ℂ} (hJ : J.IsHermitian) (hK : K.IsHermitian) {y : ℝ}
    (hy : |y| ≤ 1 / 2) (x : ℝ) :
    ‖path J K P (x + y * Complex.I)‖ ≤ Real.exp (‖J‖ + ‖K‖) * ‖P‖ := by
  have r1 : ∀ s : ℂ, s = Complex.I ∨ s = -Complex.I → |(s * ((x : ℂ) + y * Complex.I)).re| ≤ 1 / 2 := by
    rintro s (rfl | rfl) <;> simpa using hy
  have b : ∀ (X : Matrix n n ℂ), X.IsHermitian → ∀ s : ℂ, s = Complex.I ∨ s = -Complex.I →
      ‖ex (s * ((x : ℂ) + y * Complex.I)) X‖ ≤ Real.exp (1 / 2 * ‖X‖) := fun X hX s hs =>
    (norm_ex_le hX _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (r1 s hs) (norm_nonneg _)))
  have b1 := b J hJ (-Complex.I) (Or.inr rfl)
  have b2 := b K hK (-Complex.I) (Or.inr rfl)
  have b3 := b K hK Complex.I (Or.inl rfl)
  have b4 := b J hJ Complex.I (Or.inl rfl)
  set z := ((x : ℂ) + y * Complex.I)
  calc ‖path J K P z‖ ≤ ‖ex (-Complex.I * z) J‖ * ‖ex (-Complex.I * z) K‖ * ‖P‖ *
        ‖ex (Complex.I * z) K‖ * ‖ex (Complex.I * z) J‖ := by
        rw [path]
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact norm_mul_le _ _
    _ ≤ Real.exp (1 / 2 * ‖J‖) * Real.exp (1 / 2 * ‖K‖) * ‖P‖ * Real.exp (1 / 2 * ‖K‖) *
        Real.exp (1 / 2 * ‖J‖) := by gcongr
    _ = _ := by
        have : Real.exp (‖J‖ + ‖K‖) = Real.exp (1 / 2 * ‖J‖) * Real.exp (1 / 2 * ‖K‖) *
            (Real.exp (1 / 2 * ‖K‖) * Real.exp (1 / 2 * ‖J‖)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [this]; ring

/-! ### The polar unitary and the values on the two edges -/

/-- `W = e^{-J/2} e^{-K/2} R`, the unitary of the polar decomposition (257). -/
def polarU (J K R : Matrix n n ℂ) : Matrix n n ℂ := ex (-(1 / 2)) J * ex (-(1 / 2)) K * R

theorem conj_half : (starRingEnd ℂ) (-(1 / 2 : ℂ)) = -(1 / 2) := by
  rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]

section Unitary
variable {J K R Ri : Matrix n n ℂ} (hJ : J.IsHermitian) (hK : K.IsHermitian) (hR : Rᴴ = R)
  (hRi : R * Ri = 1) (hJK : ex 1 J = ex (-(1 / 2)) K * (R * R) * ex (-(1 / 2)) K)

include hJ hK hR in
theorem polarU_adj : (polarU J K R)ᴴ = R * (ex (-(1 / 2)) K * ex (-(1 / 2)) J) := by
  rw [polarU, conjTranspose_mul, conjTranspose_mul, hR, ex_conjTranspose _ hJ, ex_conjTranspose _ hK,
    conj_half]

include hJ hK hR hJK in
theorem polarU_mul_adj : polarU J K R * (polarU J K R)ᴴ = 1 := by
  rw [polarU_adj hJ hK hR, polarU]
  calc ex (-(1 / 2)) J * ex (-(1 / 2)) K * R * (R * (ex (-(1 / 2)) K * ex (-(1 / 2)) J))
      = ex (-(1 / 2)) J * (ex (-(1 / 2)) K * (R * R) * ex (-(1 / 2)) K) * ex (-(1 / 2)) J := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [← hJK, ← ex_add, ← ex_add]
        norm_num [ex_zero]

include hJ hK hR hJK in
theorem polarU_mem_unitary : polarU J K R ∈ unitary (Matrix n n ℂ) := by
  have h := polarU_mul_adj hJ hK hR hJK
  exact Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp h, h⟩

include hRi hJK in
theorem polarU_eq : ex (1 / 2) J * ex (1 / 2) K = polarU J K R * R := by
  have h1 : ex (1 / 2) J = ex (-(1 / 2)) J * ex 1 J := by rw [← ex_add]; norm_num
  have h2 : ex (-(1 / 2)) K * ex (1 / 2) K = 1 := ex_neg_mul _ _
  rw [h1, hJK, polarU]
  calc ex (-(1 / 2)) J * (ex (-(1 / 2)) K * (R * R) * ex (-(1 / 2)) K) * ex (1 / 2) K
      = ex (-(1 / 2)) J * ex (-(1 / 2)) K * R * R * (ex (-(1 / 2)) K * ex (1 / 2) K) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2, Matrix.mul_one]

include hRi in
theorem polarU_eq' : ex (-(1 / 2)) J * ex (-(1 / 2)) K = polarU J K R * Ri := by
  rw [polarU, Matrix.mul_assoc _ R Ri, hRi, Matrix.mul_one]

include hJ hK hR hRi in
theorem adj_eq : ex (-(1 / 2)) K * ex (-(1 / 2)) J = Ri * (polarU J K R)ᴴ := by
  rw [polarU_adj hJ hK hR, ← Matrix.mul_assoc, mul_eq_one_comm.mp hRi, Matrix.one_mul]

include hJ hK hR hRi hJK in
theorem adj_eq' : ex (1 / 2) K * ex (1 / 2) J = R * (polarU J K R)ᴴ := by
  have h := congrArg conjTranspose (polarU_eq hRi hJK)
  have hc : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  rwa [conjTranspose_mul, conjTranspose_mul, ex_conjTranspose _ hJ, ex_conjTranspose _ hK, hR, hc] at h

/-- The rotation by `J` at time `t`. -/
def rot (J : Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ex (-Complex.I * t) J * X * ex (Complex.I * t) J

include hJ in
theorem norm_rot_le (t : ℝ) (X : Matrix n n ℂ) : ‖rot J t X‖ ≤ ‖X‖ := by
  have b1 : ‖ex (-Complex.I * t) J‖ ≤ 1 := by simpa using norm_ex_le hJ (-Complex.I * t)
  have b2 : ‖ex (Complex.I * t) J‖ ≤ 1 := by simpa using norm_ex_le hJ (Complex.I * t)
  calc ‖rot J t X‖ ≤ ‖ex (-Complex.I * t) J‖ * ‖X‖ * ‖ex (Complex.I * t) J‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := by ring

theorem evo_neg_eq (K P : Matrix n n ℂ) (t : ℝ) :
    evo K (-t) P = ex (-Complex.I * t) K * P * ex (Complex.I * t) K := by
  rw [evo, ex, ex]
  congr 3
  · push_cast; ring
  · push_cast; ring

include hJ hK hR hRi hJK in
theorem path_upper (P : Matrix n n ℂ) (t : ℝ) :
    path J K P (t + (1 / 2 : ℝ) * Complex.I) =
      rot J t (polarU J K R * (R * evo K (-t) P * Ri) * (polarU J K R)ᴴ) := by
  have e1 : -Complex.I * ((t : ℂ) + (1 / 2 : ℝ) * Complex.I) = -Complex.I * t + 1 / 2 := by
    push_cast; linear_combination (-(1 / 2 : ℂ)) * Complex.I_mul_I
  have e2 : Complex.I * ((t : ℂ) + (1 / 2 : ℝ) * Complex.I) = Complex.I * t + -(1 / 2) := by
    push_cast; linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
  rw [path, e1, e2, ex_add, add_comm (-Complex.I * (t : ℂ)) (1 / 2), ex_add (1 / 2), ex_add,
    add_comm (Complex.I * (t : ℂ)) (-(1 / 2)), ex_add (-(1 / 2)), rot, evo_neg_eq]
  calc ex (-Complex.I * t) J * ex (1 / 2) J * (ex (1 / 2) K * ex (-Complex.I * t) K) * P *
        (ex (Complex.I * t) K * ex (-(1 / 2)) K) * (ex (-(1 / 2)) J * ex (Complex.I * t) J)
      = ex (-Complex.I * t) J * ((ex (1 / 2) J * ex (1 / 2) K) *
          (ex (-Complex.I * t) K * P * ex (Complex.I * t) K) *
          (ex (-(1 / 2)) K * ex (-(1 / 2)) J)) * ex (Complex.I * t) J := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [polarU_eq hRi hJK, adj_eq hJ hK hR hRi]; simp only [Matrix.mul_assoc]

include hJ hK hR hRi hJK in
theorem path_lower (P : Matrix n n ℂ) (t : ℝ) :
    path J K P (t + (-(1 / 2) : ℝ) * Complex.I) =
      rot J t (polarU J K R * (Ri * evo K (-t) P * R) * (polarU J K R)ᴴ) := by
  have e1 : -Complex.I * ((t : ℂ) + (-(1 / 2) : ℝ) * Complex.I) = -Complex.I * t + -(1 / 2) := by
    push_cast; linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
  have e2 : Complex.I * ((t : ℂ) + (-(1 / 2) : ℝ) * Complex.I) = Complex.I * t + 1 / 2 := by
    push_cast; linear_combination (-(1 / 2 : ℂ)) * Complex.I_mul_I
  rw [path, e1, e2, ex_add, add_comm (-Complex.I * (t : ℂ)) (-(1 / 2)), ex_add (-(1 / 2)), ex_add,
    add_comm (Complex.I * (t : ℂ)) (1 / 2), ex_add (1 / 2), rot, evo_neg_eq]
  calc ex (-Complex.I * t) J * ex (-(1 / 2)) J * (ex (-(1 / 2)) K * ex (-Complex.I * t) K) * P *
        (ex (Complex.I * t) K * ex (1 / 2) K) * (ex (1 / 2) J * ex (Complex.I * t) J)
      = ex (-Complex.I * t) J * ((ex (-(1 / 2)) J * ex (-(1 / 2)) K) *
          (ex (-Complex.I * t) K * P * ex (Complex.I * t) K) *
          (ex (1 / 2) K * ex (1 / 2) J)) * ex (Complex.I * t) J := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [polarU_eq' hRi, adj_eq' hJ hK hR hRi hJK]; simp only [Matrix.mul_assoc]

end Unitary

/-! ### Scalar bounds -/

theorem integrable_comp_abs {f : ℝ → ℝ} (h : IntegrableOn f (Set.Ioi 0)) :
    Integrable fun t => f |t| := by
  have h1 : IntegrableOn (fun t => f |t|) (Set.Ioi 0) :=
    h.congr_fun (fun t ht => by have h0 : 0 < t := ht; simp only [abs_of_pos h0]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t => f (-t)) (Set.Iic 0) := by
    have h3 : IntegrableOn f (Set.Ici (-0)) := by
      rw [neg_zero]; exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h
    exact h3.comp_neg_Iic
  have h4 : IntegrableOn (fun t => f |t|) (Set.Iic 0) :=
    h2.congr_fun (fun t ht => by have h0 : t ≤ 0 := ht; simp only [abs_of_nonpos h0]) measurableSet_Iic
  have h5 := h4.union h1
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at h5

/-- `∫ |t|^{θ-1} e^{-|t|} dt = 2 Γ(θ) ≤ 2/θ` for `0 < θ ≤ 1`. -/
theorem abs_rpow_integral {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    Integrable (fun t : ℝ => Real.exp (-|t|) * |t| ^ (θ - 1)) ∧
      ∫ t : ℝ, Real.exp (-|t|) * |t| ^ (θ - 1) ≤ 2 / θ := by
  have hi := Real.GammaIntegral_convergent h0
  refine ⟨integrable_comp_abs hi, ?_⟩
  have h2 := integral_comp_abs (f := fun x : ℝ => Real.exp (-x) * x ^ (θ - 1))
  rw [h2, ← Real.Gamma_eq_integral h0]
  have h3 : Real.Gamma (θ + 1) ≤ 1 := by
    have m1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr one_pos
    have m2 : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr two_pos
    have ha : 0 ≤ 1 - θ := by linarith
    have hab : 1 - θ + θ = 1 := by ring
    have hc := Real.convexOn_Gamma.2 m1 m2 ha h0.le hab
    have hg2 : Real.Gamma 2 = 1 := by
      have := Real.Gamma_add_one (s := 1) one_ne_zero
      rw [Real.Gamma_one, one_mul] at this
      rw [← this]; norm_num
    simp only [smul_eq_mul, Real.Gamma_one, hg2, mul_one] at hc
    calc Real.Gamma (θ + 1) = Real.Gamma (1 - θ + θ * 2) := by congr 1; ring
      _ ≤ 1 - θ + θ := hc
      _ = 1 := by ring
  rw [Real.Gamma_add_one h0.ne'] at h3
  rw [le_div_iff₀ h0]
  linarith

theorem integral_exp_abs : ∫ t : ℝ, Real.exp (-|t|) = 2 := by
  have h := integral_comp_abs (f := fun x : ℝ => Real.exp (-x))
  rw [h, integral_exp_neg_Ioi_zero, mul_one]

/-- The smaller of a constant and a linear function, against a small power. -/
theorem min_le_rpow {δ Λ₁ L₀ s : ℝ} (hδ : 0 < δ) (hL : 1 ≤ L₀) (h : Λ₁ ≤ δ * Real.exp L₀) (hs : 0 < s)
    {x : ℝ} (h1 : x ≤ δ) (h2 : x ≤ Λ₁ * s) : x ≤ Real.exp 1 * δ * s ^ (1 / L₀) := by
  have hL0 : 0 < L₀ := by linarith
  have hθ : L₀ * (1 / L₀) = 1 := by field_simp
  rcases le_or_gt (Real.exp (-L₀)) s with hc | hc
  · have h3 : Real.exp (-1) ≤ s ^ (1 / L₀) := by
      calc Real.exp (-1) = (Real.exp (-L₀)) ^ (1 / L₀) := by
            rw [← Real.exp_mul, neg_mul, hθ]
        _ ≤ s ^ (1 / L₀) := Real.rpow_le_rpow (Real.exp_pos _).le hc (by positivity)
    calc x ≤ δ := h1
      _ = Real.exp 1 * δ * Real.exp (-1) := by
          rw [mul_assoc, mul_comm δ, ← mul_assoc, ← Real.exp_add]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  · have h3 : s ^ (1 - 1 / L₀) ≤ Real.exp (-L₀ + 1) := by
      have h4 : 0 ≤ 1 - 1 / L₀ := by
        rw [sub_nonneg, div_le_one hL0]; exact hL
      calc s ^ (1 - 1 / L₀) ≤ (Real.exp (-L₀)) ^ (1 - 1 / L₀) := Real.rpow_le_rpow hs.le hc.le h4
        _ = Real.exp (-L₀ + 1) := by
            rw [← Real.exp_mul]; congr 1
            calc -L₀ * (1 - 1 / L₀) = -L₀ + L₀ * (1 / L₀) := by ring
              _ = _ := by rw [hθ]
    have h5 : s = s ^ (1 - 1 / L₀) * s ^ (1 / L₀) := by
      rw [← Real.rpow_add hs]; norm_num
    have hsp : 0 < s ^ (1 / L₀) := Real.rpow_pos_of_pos hs _
    calc x ≤ Λ₁ * s := h2
      _ ≤ δ * Real.exp L₀ * s := mul_le_mul_of_nonneg_right h hs.le
      _ = δ * Real.exp L₀ * (s ^ (1 - 1 / L₀) * s ^ (1 / L₀)) := by rw [← h5]
      _ ≤ δ * Real.exp L₀ * (Real.exp (-L₀ + 1) * s ^ (1 / L₀)) := by gcongr
      _ = (Real.exp L₀ * Real.exp (-L₀ + 1)) * δ * s ^ (1 / L₀) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 3; ring

/-- `2|t| e^{2|t|} ≤ |sinh(2πt)|`. -/
theorem two_mul_exp_le_abs_sinh (t : ℝ) :
    2 * |t| * Real.exp (2 * |t|) ≤ |Real.sinh (2 * Real.pi * t)| := by
  rw [Real.abs_sinh, abs_mul, abs_of_pos Real.two_pi_pos]
  refine (Strip.mul_exp_le_sinh (by positivity)).trans (Real.sinh_le_sinh.mpr ?_)
  have := Real.pi_gt_three
  nlinarith [abs_nonneg t]

/-! ### The damping factor -/

/-- `χ(z) = exp(-η (cosh z - 1))`. -/
def damp (η : ℝ) (z : ℂ) : ℂ := Complex.exp (-(η : ℂ) * (Complex.cosh z - 1))

theorem differentiable_damp (η : ℝ) : Differentiable ℂ (damp η) := by
  unfold damp; fun_prop

theorem damp_zero (η : ℝ) : damp η 0 = 1 := by simp [damp]

theorem cosh_line (x y : ℝ) : Complex.cosh ((x : ℂ) + y * Complex.I) =
    ((Real.cosh x * Real.cos y : ℝ) : ℂ) + ((Real.sinh x * Real.sin y : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

theorem damp_line (η x y : ℝ) : damp η (x + y * Complex.I) =
    ((Real.exp (-η * (Real.cosh x * Real.cos y - 1)) : ℝ) : ℂ) *
      Complex.exp (((-η * (Real.sinh x * Real.sin y) : ℝ) : ℂ) * Complex.I) := by
  rw [damp, cosh_line, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; ring

theorem norm_damp_line (η x y : ℝ) : ‖damp η (x + y * Complex.I)‖ =
    Real.exp (-η * (Real.cosh x * Real.cos y - 1)) := by
  rw [damp_line, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

theorem norm_damp_le {η : ℝ} (hη : 0 ≤ η) (x : ℝ) {y : ℝ} (hy : |y| ≤ 1 / 2) :
    ‖damp η (x + y * Complex.I)‖ ≤ Real.exp (η - 4 / 5 * (η * Real.cosh x)) := by
  rw [norm_damp_line]
  apply Real.exp_le_exp.mpr
  have h1 := Kernel.cos_ge hy
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hη (Real.cosh_pos x).le)
  nlinarith

theorem norm_damp_diff_le {η : ℝ} (hη : 0 ≤ η) (t : ℝ) :
    ‖damp η (t + (1 / 2 : ℝ) * Complex.I) - damp η (t + (-(1 / 2) : ℝ) * Complex.I)‖ ≤
      Real.exp (η - 4 / 5 * (η * Real.cosh t)) * (η * |Real.sinh t|) := by
  have hb := norm_damp_le hη t (y := 1 / 2) (by rw [abs_of_pos (by norm_num)])
  rw [norm_damp_line] at hb
  rw [damp_line, damp_line, Real.cos_neg, Real.sin_neg]
  set a := Real.exp (-η * (Real.cosh t * Real.cos (1 / 2) - 1))
  set θ := -η * (Real.sinh t * Real.sin (1 / 2)) with hθ
  have e : -η * (Real.sinh t * -Real.sin (1 / 2)) = -θ := by rw [hθ]; ring
  rw [e, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * |θ| := by
    have e2 : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [e2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
  have h2 : 2 * |θ| ≤ η * |Real.sinh t| := by
    have h3 : |Real.sin (1 / 2)| ≤ 1 / 2 := by
      have := Real.abs_sin_le_abs (x := (1 / 2 : ℝ))
      rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    rw [hθ, abs_mul, abs_mul, abs_neg, abs_of_nonneg hη]
    have h4 : 0 ≤ η * |Real.sinh t| := by positivity
    nlinarith
  exact mul_le_mul hb (h1.trans h2) (norm_nonneg _) (Real.exp_pos _).le

theorem damp_edge {η : ℝ} (hη : 0 ≤ η) {s : ℝ} (hs : s = 1 / 2 ∨ s = -(1 / 2)) :
    damp η (((0 : ℝ) : ℂ) + s * Complex.I) = ((Real.exp (η * (1 - Real.cos (1 / 2))) : ℝ) : ℂ) := by
  rw [damp_line, Real.sinh_zero, Real.cosh_zero, zero_mul, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, one_mul]
  congr 2
  rcases hs with rfl | rfl
  · ring
  · rw [Real.cos_neg]; ring

theorem deriv_damp_zero (η : ℝ) : deriv (damp η) 0 = 0 := by
  have h1 : HasDerivAt (fun z : ℂ => -(η : ℂ) * (Complex.cosh z - 1)) (-(η : ℂ) * 0) 0 := by
    have := ((Complex.hasDerivAt_cosh 0).sub_const 1).const_mul (-(η : ℂ))
    rwa [Complex.sinh_zero] at this
  have h2 := h1.cexp
  rw [mul_zero, mul_zero] at h2
  exact h2.deriv

/-! ### The damped path and its jump -/

/-- `χ(z) (f(z) - P)`. -/
def dpath (η : ℝ) (J K P : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ := damp η z • (path J K P z - P)

theorem differentiable_dpath (η : ℝ) (J K P : Matrix n n ℂ) : Differentiable ℂ (dpath η J K P) :=
  (differentiable_damp η).smul ((differentiable_path J K P).sub_const P)

theorem dpath_zero (η : ℝ) (J K P : Matrix n n ℂ) : dpath η J K P 0 = 0 := by
  rw [dpath, path_zero, sub_self, smul_zero]

theorem deriv_dpath_zero (η : ℝ) (J K P : Matrix n n ℂ) :
    deriv (dpath η J K P) 0 = -Complex.I • ((J + K) * P - P * (J + K)) := by
  have h1 := (differentiable_damp η 0).hasDerivAt
  have h2 := ((differentiable_path J K P 0).hasDerivAt).sub_const P
  have h3 := (h1.smul h2).deriv
  have h4 : deriv (dpath η J K P) 0 = damp η 0 • deriv (path J K P) 0 +
      deriv (damp η) 0 • (path J K P 0 - P) := h3
  rw [h4, damp_zero, one_smul, deriv_damp_zero, zero_smul, add_zero, deriv_path_zero]

end PolarLog

open PolarLog

/-- The hypotheses of Lemma 18. `R` is the square root of the test `N`, with inverse `Ri`, and
`e^J = e^{-K/2} N e^{-K/2}`. The operator `P` commutes with `N`, and its evolution for times up to `T`
nearly commutes with `N` in the relative sense, with error `δ`. The condition number of `R` is at most
`e^Λ`. -/
structure PolarTest (J K R Ri P : Matrix n n ℂ) (T δ Λ : ℝ) : Prop where
  hermJ : J.IsHermitian
  hermK : K.IsHermitian
  hermR : Rᴴ = R
  inv : R * Ri = 1
  rel : NormedSpace.exp J = gibbsRoot K * (R * R) * gibbsRoot K
  comm : P * R = R * P
  norm : ‖P‖ ≤ 1
  time : 1 ≤ T
  pos : 0 ≤ Λ
  cost : ‖R‖ * ‖Ri‖ ≤ Real.exp Λ
  edge₁ : ∀ t, |t| ≤ T → ‖R * evo K t P * Ri‖ ≤ 2
  edge₂ : ∀ t, |t| ≤ T → ‖Ri * evo K t P * R‖ ≤ 2
  small : ∀ t, |t| ≤ T → ‖R * evo K t P * Ri - Ri * evo K t P * R‖ ≤ δ

namespace PolarTest
variable {J K R Ri P : Matrix n n ℂ} {T δ Λ : ℝ}

theorem rel' (h : PolarTest J K R Ri P T δ Λ) :
    ex 1 J = ex (-(1 / 2)) K * (R * R) * ex (-(1 / 2)) K := by
  rw [ex, one_smul]; exact h.rel

theorem mem_unitary (h : PolarTest J K R Ri P T δ Λ) : polarU J K R ∈ unitary (Matrix n n ℂ) :=
  polarU_mem_unitary h.hermJ h.hermK h.hermR h.rel'

theorem norm_conj_le {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    ‖U * X * Uᴴ‖ ≤ ‖X‖ := by
  have b1 : ‖U‖ ≤ 1 := by
    rcases isEmpty_or_nonempty n with h | h
    · have : U = 0 := by ext i; exact h.elim i
      rw [this, norm_zero]; exact zero_le_one
    · exact (CStarRing.norm_of_mem_unitary hU).le
  calc ‖U * X * Uᴴ‖ ≤ ‖U‖ * ‖X‖ * ‖Uᴴ‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖X‖ * 1 := by rw [Matrix.l2_opNorm_conjTranspose]; gcongr
    _ = ‖X‖ := by ring

theorem upper_le (h : PolarTest J K R Ri P T δ Λ) (t : ℝ) :
    ‖path J K P (t + (1 / 2 : ℝ) * Complex.I)‖ ≤ ‖R * evo K (-t) P * Ri‖ := by
  rw [path_upper h.hermJ h.hermK h.hermR h.inv h.rel']
  exact (norm_rot_le h.hermJ t _).trans (norm_conj_le h.mem_unitary _)

theorem lower_le (h : PolarTest J K R Ri P T δ Λ) (t : ℝ) :
    ‖path J K P (t + (-(1 / 2) : ℝ) * Complex.I)‖ ≤ ‖Ri * evo K (-t) P * R‖ := by
  rw [path_lower h.hermJ h.hermK h.hermR h.inv h.rel']
  exact (norm_rot_le h.hermJ t _).trans (norm_conj_le h.mem_unitary _)

theorem diff_le (h : PolarTest J K R Ri P T δ Λ) (t : ℝ) :
    ‖path J K P (t + (1 / 2 : ℝ) * Complex.I) - path J K P (t + (-(1 / 2) : ℝ) * Complex.I)‖ ≤
      ‖R * evo K (-t) P * Ri - Ri * evo K (-t) P * R‖ := by
  rw [path_upper h.hermJ h.hermK h.hermR h.inv h.rel', path_lower h.hermJ h.hermK h.hermR h.inv h.rel']
  have e : rot J t (polarU J K R * (R * evo K (-t) P * Ri) * (polarU J K R)ᴴ) -
      rot J t (polarU J K R * (Ri * evo K (-t) P * R) * (polarU J K R)ᴴ) =
      rot J t (polarU J K R * (R * evo K (-t) P * Ri - Ri * evo K (-t) P * R) * (polarU J K R)ᴴ) := by
    simp only [rot, Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  exact (norm_rot_le h.hermJ t _).trans (norm_conj_le h.mem_unitary _)

theorem global_le (h : PolarTest J K R Ri P T δ Λ) (t : ℝ) :
    ‖R * evo K t P * Ri‖ ≤ Real.exp Λ ∧ ‖Ri * evo K t P * R‖ ≤ Real.exp Λ := by
  have b1 : ‖evo K t P‖ ≤ 1 := by rw [norm_evo h.hermK]; exact h.norm
  constructor
  · calc ‖R * evo K t P * Ri‖ ≤ ‖R‖ * ‖evo K t P‖ * ‖Ri‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖R‖ * 1 * ‖Ri‖ := by gcongr
      _ = ‖R‖ * ‖Ri‖ := by ring
      _ ≤ _ := h.cost
  · calc ‖Ri * evo K t P * R‖ ≤ ‖Ri‖ * ‖evo K t P‖ * ‖R‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖Ri‖ * 1 * ‖R‖ := by gcongr
      _ = ‖R‖ * ‖Ri‖ := by ring
      _ ≤ _ := h.cost

theorem conj_fixed (h : PolarTest J K R Ri P T δ Λ) : R * P * Ri = P ∧ Ri * P * R = P := by
  have hi : Ri * R = 1 := mul_eq_one_comm.mp h.inv
  constructor
  · rw [← h.comm, Matrix.mul_assoc, h.inv, Matrix.mul_one]
  · rw [Matrix.mul_assoc, h.comm, ← Matrix.mul_assoc, hi, Matrix.one_mul]

theorem small_time (h : PolarTest J K R Ri P T δ Λ) (t : ℝ) :
    ‖R * evo K t P * Ri - Ri * evo K t P * R‖ ≤ 4 * Real.exp Λ * ‖K‖ * |t| := by
  obtain ⟨c1, c2⟩ := h.conj_fixed
  have b1 : ‖evo K t P - P‖ ≤ 2 * |t| * ‖K‖ := by
    have h1 := norm_evo_sub_evo_le_mul 0 P h.hermK (isHermitian_zero) t
    rw [evo_zero_ham, sub_zero] at h1
    refine h1.trans ?_
    calc 2 * |t| * ‖K‖ * ‖P‖ ≤ 2 * |t| * ‖K‖ * 1 :=
          mul_le_mul_of_nonneg_left h.norm (by positivity)
      _ = _ := mul_one _
  have e : R * evo K t P * Ri - Ri * evo K t P * R =
      R * (evo K t P - P) * Ri - Ri * (evo K t P - P) * R := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; rw [c1, c2]; abel
  have b2 : ∀ A B : Matrix n n ℂ, ‖A‖ * ‖B‖ ≤ Real.exp Λ →
      ‖A * (evo K t P - P) * B‖ ≤ Real.exp Λ * (2 * |t| * ‖K‖) := by
    intro A B hAB
    calc ‖A * (evo K t P - P) * B‖ ≤ ‖A‖ * ‖evo K t P - P‖ * ‖B‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖A‖ * ‖B‖ * ‖evo K t P - P‖ := by ring
      _ ≤ _ := mul_le_mul hAB b1 (norm_nonneg _) (Real.exp_pos _).le
  rw [e]
  calc _ ≤ ‖R * (evo K t P - P) * Ri‖ + ‖Ri * (evo K t P - P) * R‖ := norm_sub_le _ _
    _ ≤ Real.exp Λ * (2 * |t| * ‖K‖) + Real.exp Λ * (2 * |t| * ‖K‖) :=
        add_le_add (b2 R Ri h.cost) (b2 Ri R (by rw [mul_comm]; exact h.cost))
    _ = _ := by ring

/-- Bounds on the jump of the damped path across the strip. -/
theorem jump_le (h : PolarTest J K R Ri P T δ Λ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (h2 : Λ ≤ 4 / 5 * (η * Real.cosh T)) (t : ℝ) :
    (|t| ≤ T → ‖dpath η J K P (t + (1 / 2 : ℝ) * Complex.I) -
        dpath η J K P (t + (-(1 / 2) : ℝ) * Complex.I)‖ ≤
      3 * ‖R * evo K (-t) P * Ri - Ri * evo K (-t) P * R‖ + 9 * (η * |Real.sinh t|)) ∧
    (T < |t| → ‖dpath η J K P (t + (1 / 2 : ℝ) * Complex.I) -
        dpath η J K P (t + (-(1 / 2) : ℝ) * Complex.I)‖ ≤ 12) := by
  have hy1 : |(1 / 2 : ℝ)| ≤ 1 / 2 := by rw [abs_of_pos (by norm_num)]
  have hy2 : |(-(1 / 2) : ℝ)| ≤ 1 / 2 := by rw [abs_neg, abs_of_pos (by norm_num)]
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have d1 := norm_damp_le h0 t hy1
  have d2 := norm_damp_le h0 t hy2
  have d3 := norm_damp_diff_le h0 t
  set zp := (t : ℂ) + (1 / 2 : ℝ) * Complex.I
  set zm := (t : ℂ) + (-(1 / 2) : ℝ) * Complex.I
  have hE : Real.exp (η - 4 / 5 * (η * Real.cosh t)) ≤ 3 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) he3
    have : 0 ≤ η * Real.cosh t := by positivity
    linarith
  constructor
  · intro ht
    have ht' : |-t| ≤ T := by rwa [abs_neg]
    have b1 := h.diff_le t
    have b2 : ‖path J K P zm - P‖ ≤ 3 := by
      have := (h.lower_le t).trans (h.edge₂ (-t) ht')
      calc _ ≤ ‖path J K P zm‖ + ‖P‖ := norm_sub_le _ _
        _ ≤ 2 + 1 := add_le_add this h.norm
        _ = 3 := by norm_num
    have e : dpath η J K P zp - dpath η J K P zm =
        damp η zp • (path J K P zp - path J K P zm) + (damp η zp - damp η zm) • (path J K P zm - P) := by
      simp only [dpath, smul_sub, sub_smul]; abel
    rw [e]
    have hs : 0 ≤ η * |Real.sinh t| := by positivity
    calc _ ≤ ‖damp η zp‖ * ‖path J K P zp - path J K P zm‖ +
          ‖damp η zp - damp η zm‖ * ‖path J K P zm - P‖ := by
          refine (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) (norm_smul_le _ _))
      _ ≤ 3 * ‖R * evo K (-t) P * Ri - Ri * evo K (-t) P * R‖ + 3 * (η * |Real.sinh t|) * 3 := by
          refine add_le_add (mul_le_mul (d1.trans hE) b1 (norm_nonneg _) (by norm_num))
            (mul_le_mul (d3.trans (mul_le_mul_of_nonneg_right hE hs)) b2 (norm_nonneg _) (by positivity))
      _ = _ := by ring
  · intro ht
    have hΛ1 : 1 ≤ Real.exp Λ := Real.one_le_exp h.pos
    have b1 : ∀ z, ‖path J K P z‖ ≤ Real.exp Λ → ‖path J K P z - P‖ ≤ 2 * Real.exp Λ := by
      intro z hz
      calc _ ≤ ‖path J K P z‖ + ‖P‖ := norm_sub_le _ _
        _ ≤ Real.exp Λ + 1 := add_le_add hz h.norm
        _ ≤ _ := by linarith
    have b2 := b1 zp ((h.upper_le t).trans (h.global_le (-t)).1)
    have b3 := b1 zm ((h.lower_le t).trans (h.global_le (-t)).2)
    have hF : Real.exp (η - 4 / 5 * (η * Real.cosh t)) * Real.exp Λ ≤ 3 := by
      rw [← Real.exp_add]
      refine le_trans (Real.exp_le_exp.mpr ?_) he3
      have h3 : Real.cosh T ≤ Real.cosh t := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith [h.time])]; exact ht.le
      have h4 := mul_le_mul_of_nonneg_left h3 h0
      linarith
    calc _ ≤ ‖dpath η J K P zp‖ + ‖dpath η J K P zm‖ := norm_sub_le _ _
      _ ≤ Real.exp (η - 4 / 5 * (η * Real.cosh t)) * (2 * Real.exp Λ) +
          Real.exp (η - 4 / 5 * (η * Real.cosh t)) * (2 * Real.exp Λ) := by
          refine add_le_add ?_ ?_
          · exact (norm_smul_le _ _).trans (mul_le_mul d1 b2 (norm_nonneg _) (Real.exp_pos _).le)
          · exact (norm_smul_le _ _).trans (mul_le_mul d2 b3 (norm_nonneg _) (Real.exp_pos _).le)
      _ = 4 * (Real.exp (η - 4 / 5 * (η * Real.cosh t)) * Real.exp Λ) := by ring
      _ ≤ 4 * 3 := mul_le_mul_of_nonneg_left hF (by norm_num)
      _ = 12 := by norm_num

end PolarTest

/-- The absolute constant of `polar_log_local`. -/
def polarConst : ℝ := 36 * ‖Strip.valueConst‖⁻¹ + 200 * ‖Strip.slopeConst‖⁻¹

theorem polarConst_pos : 0 < polarConst := by
  have h1 : 0 < ‖Strip.valueConst‖ := norm_pos_iff.mpr Strip.valueConst_ne_zero
  have h2 : 0 < ‖Strip.slopeConst‖ := norm_pos_iff.mpr Strip.slopeConst_ne_zero
  unfold polarConst; positivity

/-- **Lemma 18 (Locality of the polar factor and the logarithm).** The unitary `W` of the polar
decomposition `e^{-K/2} R = e^{J/2} W` and the pressure correction `J + K = log(S N S) + K` nearly
commute with `P`. Here `L₀ ≥ 1` is any number with `4 e^Λ ‖K‖ ≤ δ e^{L₀}`, so `L₀` is of the order of
`Λ + |log δ|`. -/
theorem polar_log_local {J K R Ri P : Matrix n n ℂ} {T δ Λ : ℝ} (h : PolarTest J K R Ri P T δ Λ)
    (hδ : 0 < δ) (hT : 2 * Λ ≤ Real.cosh T) {L₀ : ℝ} (hL : 1 ≤ L₀)
    (hL' : 4 * Real.exp Λ * ‖K‖ ≤ δ * Real.exp L₀) :
    ‖polarU J K R * P * (polarU J K R)ᴴ - P‖ ≤
        polarConst * (δ * L₀ + Λ / Real.cosh T + Real.exp (-T)) ∧
      ‖(J + K) * P - P * (J + K)‖ ≤ polarConst * (δ + Λ / Real.cosh T + Real.exp (-T)) := by
  have hcT : 0 < Real.cosh T := Real.cosh_pos T
  set η : ℝ := 2 * Λ / Real.cosh T with hη
  have hη0 : 0 ≤ η := div_nonneg (by linarith [h.pos]) hcT.le
  have hη1 : η ≤ 1 := (div_le_one hcT).mpr hT
  have hηT : Λ ≤ 4 / 5 * (η * Real.cosh T) := by
    rw [hη, div_mul_cancel₀ _ hcT.ne']; linarith [h.pos]
  have hηΛ : η = 2 * (Λ / Real.cosh T) := by rw [hη]; ring
  set g := dpath η J K P with hg
  have hgd : Differentiable ℂ g := differentiable_dpath η J K P
  have hg0 : g 0 = 0 := dpath_zero η J K P
  have hgb : ∀ x y : ℝ, |y| ≤ 1 / 2 → ‖g (x + y * Complex.I)‖ ≤
      Real.exp 1 * (Real.exp (‖J‖ + ‖K‖) * ‖P‖ + ‖P‖) := by
    intro x y hy
    refine (norm_smul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_pos _).le)
    · refine (norm_damp_le hη0 x hy).trans (Real.exp_le_exp.mpr ?_)
      have : 0 ≤ η * Real.cosh x := mul_nonneg hη0 (Real.cosh_pos x).le
      linarith
    · exact (norm_sub_le _ _).trans (add_le_add (norm_path_le h.hermJ h.hermK hy x) le_rfl)
  set W := polarU J K R with hW
  set a : ℝ := Real.exp (η * (1 - Real.cos (1 / 2))) with ha
  have ha1 : 1 ≤ a := Real.one_le_exp (mul_nonneg hη0 (by linarith [Strip.cos_half_lt_one]))
  have hrot0 : ∀ X, rot J 0 X = X := fun X => by simp [rot, ex_zero]
  have hv1 : g ((0 : ℝ) + (1 / 2 : ℝ) * Complex.I) = (a : ℂ) • (W * P * Wᴴ - P) := by
    rw [hg, dpath, damp_edge hη0 (Or.inl rfl), path_upper h.hermJ h.hermK h.hermR h.inv h.rel' P 0,
      hrot0, neg_zero, evo_zero, h.conj_fixed.1]
  have hv2 : g ((0 : ℝ) + (-(1 / 2) : ℝ) * Complex.I) = (a : ℂ) • (W * P * Wᴴ - P) := by
    rw [hg, dpath, damp_edge hη0 (Or.inr rfl), path_lower h.hermJ h.hermK h.hermR h.inv h.rel' P 0,
      hrot0, neg_zero, evo_zero, h.conj_fixed.2]
  have hLT : 0 < L₀ := by linarith
  have hTpos : 0 < T := by linarith [h.time]
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  constructor
  · -- the value at the edge
    have hid := Strip.value_identity hgd hgb hg0 hv1 hv2
    obtain ⟨hi1, hi2⟩ := abs_rpow_integral (θ := 1 / L₀) (by positivity) ((div_le_one hLT).mpr hL)
    have hi3 := Strip.integrable_exp_abs
    have hbound : ∀ᵐ t : ℝ, ‖((Real.sinh (2 * Real.pi * t) : ℝ) : ℂ)⁻¹ •
        (g (t + (1 / 2 : ℝ) * Complex.I) - g (t + (-(1 / 2) : ℝ) * Complex.I))‖ ≤
        9 * δ * (Real.exp (-|t|) * |t| ^ (1 / L₀ - 1)) +
          (9 * η + 12 * Real.exp (-T)) * Real.exp (-|t|) := by
      have hne : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht
      have hs : 0 < |t| := abs_pos.mpr ht
      obtain ⟨j1, j2⟩ := h.jump_le hη0 hη1 hηT t
      have q1 := Strip.mul_exp_le_abs_sinh t
      have q2 := Strip.abs_sinh_mul_exp_le t
      have q3 := two_mul_exp_le_abs_sinh t
      have hS : 0 < |Real.sinh (2 * Real.pi * t)| := lt_of_lt_of_le (by positivity) q1
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_mul_le_iff₀ hS]
      set A := |Real.sinh (2 * Real.pi * t)|
      have hEp := Real.exp_pos (-|t|)
      have hEE : Real.exp |t| * Real.exp (-|t|) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rcases le_or_gt |t| T with hc | hc
      · have m1 := min_le_rpow hδ hL hL' hs (h.small (-t) (by rwa [abs_neg]))
          (by have := h.small_time (-t); rwa [abs_neg] at this)
        have hrp : |t| ^ (1 / L₀) = |t| ^ (1 / L₀ - 1) * |t| := by
          rw [← Real.rpow_add_one hs.ne']; congr 1; ring
        have hrp0 : 0 ≤ |t| ^ (1 / L₀ - 1) := (Real.rpow_pos_of_pos hs _).le
        have k1 : 3 * ‖R * evo K (-t) P * Ri - Ri * evo K (-t) P * R‖ ≤
            A * (9 * δ * (Real.exp (-|t|) * |t| ^ (1 / L₀ - 1))) := by
          calc _ ≤ 3 * (Real.exp 1 * δ * |t| ^ (1 / L₀)) := by gcongr
            _ ≤ 3 * (3 * δ * |t| ^ (1 / L₀)) := by gcongr
            _ = 9 * δ * |t| ^ (1 / L₀ - 1) * (|t| * (Real.exp |t| * Real.exp (-|t|))) := by
                rw [hEE, hrp]; ring
            _ = 9 * δ * |t| ^ (1 / L₀ - 1) * Real.exp (-|t|) * (|t| * Real.exp |t|) := by ring
            _ ≤ 9 * δ * |t| ^ (1 / L₀ - 1) * Real.exp (-|t|) * A :=
                mul_le_mul_of_nonneg_left q1 (by positivity)
            _ = _ := by ring
        have k2 : 9 * (η * |Real.sinh t|) ≤ A * (9 * η * Real.exp (-|t|)) := by
          calc 9 * (η * |Real.sinh t|) = 9 * η * Real.exp (-|t|) * (|Real.sinh t| * Real.exp |t|) := by
                have : 9 * (η * |Real.sinh t|) =
                  9 * (η * |Real.sinh t|) * (Real.exp |t| * Real.exp (-|t|)) := by rw [hEE, mul_one]
                rw [this]; ring
            _ ≤ 9 * η * Real.exp (-|t|) * A := mul_le_mul_of_nonneg_left q2 (by positivity)
            _ = _ := by ring
        have k3 : 0 ≤ A * (12 * Real.exp (-T) * Real.exp (-|t|)) := by positivity
        calc _ ≤ _ := j1 hc
          _ ≤ _ := add_le_add k1 k2
          _ ≤ _ := by linarith
      · have k1 : (12 : ℝ) ≤ A * (12 * Real.exp (-T) * Real.exp (-|t|)) := by
          have hT1 := h.time
          have k2 : Real.exp T * Real.exp |t| ≤ A := by
            refine le_trans ?_ q3
            have k3 : Real.exp T * Real.exp |t| ≤ Real.exp (2 * |t|) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
            have k4 : 1 ≤ 2 * |t| := by linarith
            have k5 := Real.exp_pos (2 * |t|)
            nlinarith
          have k6 : Real.exp T * Real.exp |t| * (12 * Real.exp (-T) * Real.exp (-|t|)) = 12 := by
            have : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            calc _ = 12 * (Real.exp T * Real.exp (-T)) * (Real.exp |t| * Real.exp (-|t|)) := by ring
              _ = 12 := by rw [this, hEE]; norm_num
          calc (12 : ℝ) = Real.exp T * Real.exp |t| * (12 * Real.exp (-T) * Real.exp (-|t|)) := k6.symm
            _ ≤ _ := mul_le_mul_of_nonneg_right k2 (by positivity)
        have k7 : 0 ≤ A * (9 * δ * (Real.exp (-|t|) * |t| ^ (1 / L₀ - 1))) := by
          have := Real.rpow_pos_of_pos hs (1 / L₀ - 1); positivity
        have k8 : 0 ≤ A * (9 * η * Real.exp (-|t|)) := by positivity
        calc _ ≤ _ := j2 hc
          _ ≤ _ := k1
          _ ≤ _ := by linarith
    have hn := norm_integral_le_of_norm_le ((hi1.const_mul (9 * δ)).add
      (hi3.const_mul (9 * η + 12 * Real.exp (-T)))) hbound
    simp only [Pi.add_apply] at hn
    rw [hid, integral_add (hi1.const_mul _) (hi3.const_mul _), integral_const_mul, integral_const_mul,
      integral_exp_abs, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hn
    have h2L : 2 / (1 / L₀) = 2 * L₀ := by field_simp
    rw [h2L] at hi2
    have hvc : 0 < ‖Strip.valueConst‖ := norm_pos_iff.mpr Strip.valueConst_ne_zero
    set d := ‖W * P * Wᴴ - P‖
    have hd : 0 ≤ d := norm_nonneg _
    have h5 : ‖Strip.valueConst‖ * d ≤ 24 * (δ * L₀ + Λ / Real.cosh T + Real.exp (-T)) +
        12 * (Λ / Real.cosh T) := by
      calc ‖Strip.valueConst‖ * d ≤ ‖Strip.valueConst‖ * (a * d) := by
            refine mul_le_mul_of_nonneg_left ?_ hvc.le; nlinarith
        _ ≤ _ := hn
        _ ≤ 9 * δ * (2 * L₀) + (9 * η + 12 * Real.exp (-T)) * 2 := by gcongr
        _ ≤ _ := by
            rw [hηΛ]
            have : 0 ≤ δ * L₀ := by positivity
            linarith
    have hq : 0 ≤ Λ / Real.cosh T := div_nonneg h.pos hcT.le
    have hEp := Real.exp_pos (-T)
    set Q := δ * L₀ + Λ / Real.cosh T + Real.exp (-T) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have hqQ : Λ / Real.cosh T ≤ Q := by
      have : 0 ≤ δ * L₀ := by positivity
      rw [hQ]; linarith
    have h6 : d ≤ ‖Strip.valueConst‖⁻¹ * (36 * Q) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hvc, mul_comm]; linarith
    refine h6.trans ?_
    have h7 : 0 ≤ 200 * ‖Strip.slopeConst‖⁻¹ * Q := by positivity
    calc ‖Strip.valueConst‖⁻¹ * (36 * Q) ≤ ‖Strip.valueConst‖⁻¹ * (36 * Q) +
          200 * ‖Strip.slopeConst‖⁻¹ * Q := by linarith
      _ = polarConst * Q := by rw [polarConst]; ring
  · -- the slope at the origin
    have hid := Strip.slope_identity hgd hgb hg0
    rw [hg, deriv_dpath_zero, ← hg] at hid
    have hi3 := Strip.integrable_exp_abs
    have hbound : ∀ᵐ t : ℝ, ‖((Real.cosh (Real.pi * t) ^ 2 : ℝ) : ℂ)⁻¹ •
        (g (t + (1 / 2 : ℝ) * Complex.I) - g (t + (-(1 / 2) : ℝ) * Complex.I))‖ ≤
        (12 * δ + 36 * η + 96 * Real.exp (-T)) * Real.exp (-|t|) := by
      refine Eventually.of_forall fun t => ?_
      obtain ⟨j1, j2⟩ := h.jump_le hη0 hη1 hηT t
      have q1 := Strip.cosh_ratio_le t
      have hS : 0 < Real.cosh (Real.pi * t) ^ 2 := pow_pos (Real.cosh_pos _) 2
      have hEp := Real.exp_pos (-|t|)
      have hET := Real.exp_pos (-T)
      have hc1 := Real.one_le_cosh t
      have hc0 : 0 < Real.cosh t := by linarith
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hS.le]
      set A := (Real.cosh (Real.pi * t) ^ 2)⁻¹
      have hA : 0 ≤ A := inv_nonneg.mpr hS.le
      have key : ∀ c x : ℝ, 0 ≤ c → x ≤ c * Real.cosh t → A * x ≤ c * (4 * Real.exp (-|t|)) := by
        intro c x hc hx
        calc A * x ≤ A * (c * Real.cosh t) := mul_le_mul_of_nonneg_left hx hA
          _ = c * (A * Real.cosh t) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left q1 hc
      rcases le_or_gt |t| T with hc | hc
      · have m1 := h.small (-t) (by rwa [abs_neg])
        have m2 : |Real.sinh t| ≤ Real.cosh t := by
          rw [Real.abs_sinh, ← Real.cosh_abs]; exact (Real.sinh_lt_cosh _).le
        have k1 := key (3 * δ + 9 * η) _ (by positivity) ((j1 hc).trans (by
          have : η * |Real.sinh t| ≤ η * Real.cosh t := mul_le_mul_of_nonneg_left m2 hη0
          nlinarith))
        refine k1.trans ?_
        have : 0 ≤ 96 * Real.exp (-T) * Real.exp (-|t|) := by positivity
        linarith
      · have k1 := key (24 * Real.exp (-T)) _ (by positivity) ((j2 hc).trans (by
          have k2 : Real.exp T / 2 ≤ Real.cosh t := by
            have k3 := Strip.exp_le_cosh t
            have k4 : Real.exp T ≤ Real.exp |t| := Real.exp_le_exp.mpr hc.le
            linarith
          have k5 : Real.exp (-T) * Real.exp T = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          calc (12 : ℝ) = 24 * Real.exp (-T) * (Real.exp T / 2) := by linear_combination (-12 : ℝ) * k5
            _ ≤ _ := mul_le_mul_of_nonneg_left k2 (by positivity)))
        refine k1.trans ?_
        have : 0 ≤ (12 * δ + 36 * η) * Real.exp (-|t|) := by positivity
        linarith
    have hn := norm_integral_le_of_norm_le (hi3.const_mul _) hbound
    rw [hid, integral_const_mul, integral_exp_abs, norm_smul, norm_smul, norm_neg, Complex.norm_I,
      one_mul, hηΛ] at hn
    have hvc : 0 < ‖Strip.slopeConst‖ := norm_pos_iff.mpr Strip.slopeConst_ne_zero
    set d := ‖(J + K) * P - P * (J + K)‖
    have hq : 0 ≤ Λ / Real.cosh T := div_nonneg h.pos hcT.le
    have hEp := Real.exp_pos (-T)
    set Q := δ + Λ / Real.cosh T + Real.exp (-T) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have h6 : d ≤ ‖Strip.slopeConst‖⁻¹ * (200 * Q) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hvc, mul_comm]
      refine hn.trans ?_
      rw [hQ]; linarith
    refine h6.trans ?_
    have h7 : 0 ≤ 36 * ‖Strip.valueConst‖⁻¹ * Q := by positivity
    calc ‖Strip.slopeConst‖⁻¹ * (200 * Q) ≤ ‖Strip.slopeConst‖⁻¹ * (200 * Q) +
          36 * ‖Strip.valueConst‖⁻¹ * Q := by linarith
      _ = polarConst * Q := by rw [polarConst]; ring

end GibbsDepth
