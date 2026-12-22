import GibbsDepth.FlowKernel
import GibbsDepth.Evolution
import GibbsDepth.Propagator

/-!
# Section 7.2: an exact differential identity

Restore an interaction `P` linearly, `K(w) = K₀ + w P`, and let `S(w) = e^{-K(w)/2}`. The two real-time
integrals of Eq. (87),
`A = -i ∫ μ(u) ∫₀^u e^{itK} P e^{-itK} dt du` and the same integral `F` with `μ(u + i/2)`, satisfy
`S' = -A S + S F`. Hence the propagators `U' = U A`, `V' = V F` obey `U(w) S(w) = S(0) V(w)`, Eq. (89),
with `U` unitary.
-/

noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexOrder Topology

namespace GibbsDepth

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The generators -/

/-- `∫₀^u e^{itK} P e^{-itK} dt`. -/
def timeInt (K P : Matrix n n ℂ) (u : ℝ) : Matrix n n ℂ := ∫ t in (0 : ℝ)..u, evo K t P

/-- The generator `-i ∫ ν(u) ∫₀^u e^{itK} P e^{-itK} dt du` of Eq. (87) for a kernel `ν`. -/
def flowGen (ν : ℝ → ℂ) (K P : Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • ∫ u : ℝ, ν u • timeInt K P u

theorem continuous_timeInt (K P : Matrix n n ℂ) : Continuous (timeInt K P) :=
  intervalIntegral.continuous_primitive (fun a b => (continuous_evo K P).intervalIntegrable a b) 0

theorem norm_timeInt_le {K : Matrix n n ℂ} (hK : K.IsHermitian) (P : Matrix n n ℂ) (u : ℝ) :
    ‖timeInt K P u‖ ≤ ‖P‖ * |u| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
    (f := fun t => evo K t P) (C := ‖P‖) (fun t _ => (norm_evo hK t P).le)
  rwa [sub_zero] at h

/-- A kernel with an integrable first moment. -/
structure FlowKernel (ν : ℝ → ℂ) : Prop where
  cont : Continuous ν
  moment : Integrable fun u : ℝ => ‖ν u‖ * |u|

theorem exp_cosh_le_gauss (u : ℝ) :
    Real.exp (-(4 / 5) * Real.cosh u) ≤ Real.exp (-(1 / 5) * u ^ 2) := by
  apply Real.exp_le_exp.mpr
  have := Kernel.one_add_sq_le_cosh u
  nlinarith

theorem flowKernel_of_bound {ν : ℝ → ℂ} (hc : Continuous ν) {C : ℝ}
    (hb : ∀ u, ‖ν u‖ ≤ C * Real.exp (-(4 / 5) * Real.cosh u)) : FlowKernel ν where
  cont := hc
  moment := by
    have hC : 0 ≤ C := by
      have := (norm_nonneg _).trans (hb 0)
      exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
    refine (Kernel.integrable_dom.const_mul C).mono' (hc.norm.mul continuous_abs).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
    have h1 := (hb u).trans (mul_le_mul_of_nonneg_left (exp_cosh_le_gauss u) hC)
    calc ‖ν u‖ * |u| ≤ C * Real.exp (-(1 / 5) * u ^ 2) * (1 + |u|) :=
          mul_le_mul h1 (by linarith) (abs_nonneg _) (by positivity)
      _ = C * ((1 + |u|) * Real.exp (-(1 / 5) * u ^ 2)) := by ring

theorem flowKernel_A : FlowKernel Kernel.nuA := flowKernel_of_bound Kernel.continuous_nuA Kernel.norm_nuA_le
theorem flowKernel_F : FlowKernel Kernel.nuF := flowKernel_of_bound Kernel.continuous_nuF Kernel.norm_nuF_le

theorem integrable_flow {ν : ℝ → ℂ} (hν : FlowKernel ν) {K : Matrix n n ℂ} (hK : K.IsHermitian)
    (P : Matrix n n ℂ) : Integrable fun u : ℝ => ν u • timeInt K P u := by
  refine (hν.moment.const_mul ‖P‖).mono' (hν.cont.smul (continuous_timeInt K P)).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [norm_smul]
  calc ‖ν u‖ * ‖timeInt K P u‖ ≤ ‖ν u‖ * (‖P‖ * |u|) :=
        mul_le_mul_of_nonneg_left (norm_timeInt_le hK P u) (norm_nonneg _)
    _ = ‖P‖ * (‖ν u‖ * |u|) := by ring

/-- Both integrals have norm bounded by a constant times `‖P‖`. -/
theorem norm_flowGen_le {ν : ℝ → ℂ} (hν : FlowKernel ν) {K : Matrix n n ℂ} (hK : K.IsHermitian)
    (P : Matrix n n ℂ) : ‖flowGen ν K P‖ ≤ (∫ u : ℝ, ‖ν u‖ * |u|) * ‖P‖ := by
  rw [flowGen, norm_smul, norm_neg, Complex.norm_I, one_mul, mul_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hν.moment.const_mul _) (Eventually.of_forall fun u => ?_)
  rw [norm_smul]
  calc ‖ν u‖ * ‖timeInt K P u‖ ≤ ‖ν u‖ * (‖P‖ * |u|) :=
        mul_le_mul_of_nonneg_left (norm_timeInt_le hK P u) (norm_nonneg _)
    _ = ‖P‖ * (‖ν u‖ * |u|) := by ring

theorem conjTranspose_integral {f : ℝ → Matrix n n ℂ} (hf : Integrable f) :
    (∫ u, f u)ᴴ = ∫ u, (f u)ᴴ := by
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap ((Matrix.conjTransposeAddEquiv n n ℂ).toAddMonoidHom.toRealLinearMap
      (continuous_id.matrix_conjTranspose)).toLinearMap
  exact (L.integral_comp_comm hf).symm

/-- The generator with the real kernel is skew-adjoint. -/
theorem flowGen_A_skew {K P : Matrix n n ℂ} (hK : K.IsHermitian) (hP : P.IsHermitian) :
    (flowGen Kernel.nuA K P)ᴴ = -flowGen Kernel.nuA K P := by
  have hT : ∀ u, (timeInt K P u)ᴴ = timeInt K P u := by
    intro u
    let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
      LinearMap.toContinuousLinearMap ((Matrix.conjTransposeAddEquiv n n ℂ).toAddMonoidHom.toRealLinearMap
        (continuous_id.matrix_conjTranspose)).toLinearMap
    have hi : IntervalIntegrable (fun t => evo K t P) volume 0 u :=
      (continuous_evo K P).intervalIntegrable 0 u
    have h := L.intervalIntegral_comp_comm hi
    change L (timeInt K P u) = _
    rw [timeInt, ← h]
    exact intervalIntegral.integral_congr fun t _ => (evo_isHermitian hK t hP).eq
  have hr : ∀ u : ℝ, star (Kernel.nuA u) = Kernel.nuA u := by
    intro u
    rw [Kernel.nuA, Kernel.bump_real, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.star_def,
      Complex.conj_ofReal]
  rw [flowGen, conjTranspose_smul, conjTranspose_integral (integrable_flow flowKernel_A hK P)]
  have e : (fun u : ℝ => (Kernel.nuA u • timeInt K P u)ᴴ) = fun u => Kernel.nuA u • timeInt K P u := by
    funext u
    rw [conjTranspose_smul, hT, hr]
  rw [e, ← neg_smul]
  congr 1
  simp

/-! ### The spectral form -/

/-- Exponentials of a Hermitian matrix in its eigenbasis, with an arbitrary complex factor. -/
theorem exp_smul_eig {K : Matrix n n ℂ} (hK : K.IsHermitian) (c : ℂ) :
    NormedSpace.exp (c • K) = (hK.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => Complex.exp (c * hK.eigenvalues i)) *
      (hK.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  set U : Matrix n n ℂ := (hK.eigenvectorUnitary : Matrix n n ℂ) with hU
  have h1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hK.eigenvectorUnitary
  have h2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hK.eigenvectorUnitary
  let u : (Matrix n n ℂ)ˣ := ⟨U, Uᴴ, h2, h1⟩
  have hs : K = U * diagonal (fun i => (hK.eigenvalues i : ℂ)) * Uᴴ := by
    have := hK.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Function.comp_def] using this
  have e : c • K = (↑u : Matrix n n ℂ) * diagonal (fun i => c * (hK.eigenvalues i : ℂ)) * (↑u⁻¹ : Matrix n n ℂ) := by
    conv_lhs => rw [hs]
    change _ = U * diagonal (fun i => c * (hK.eigenvalues i : ℂ)) * Uᴴ
    rw [show diagonal (fun i => c * (hK.eigenvalues i : ℂ)) =
      c • diagonal (fun i => (hK.eigenvalues i : ℂ)) by ext i j; simp [diagonal_apply]]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [e, Matrix.exp_units_conj, Matrix.exp_diagonal]
  congr 3
  funext i
  simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- The matrix entry in the eigenbasis of `K`, as a continuous linear functional. -/
def eigEntry {K : Matrix n n ℂ} (hK : K.IsHermitian) (j k : n) : Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => ((hK.eigenvectorUnitary : Matrix n n ℂ)ᴴ * M *
        (hK.eigenvectorUnitary : Matrix n n ℂ)) j k
      map_add' := fun M N => by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun c M => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, RingHom.id_apply] }

theorem eigEntry_apply {K : Matrix n n ℂ} (hK : K.IsHermitian) (j k : n) (M : Matrix n n ℂ) :
    eigEntry hK j k M = ((hK.eigenvectorUnitary : Matrix n n ℂ)ᴴ * M *
        (hK.eigenvectorUnitary : Matrix n n ℂ)) j k := rfl

theorem eigEntry_ext {K : Matrix n n ℂ} (hK : K.IsHermitian) {M N : Matrix n n ℂ}
    (h : ∀ j k, eigEntry hK j k M = eigEntry hK j k N) : M = N := by
  set U : Matrix n n ℂ := (hK.eigenvectorUnitary : Matrix n n ℂ) with hU
  have h2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hK.eigenvectorUnitary
  have e : Uᴴ * M * U = Uᴴ * N * U := by ext j k; exact h j k
  have := congrArg (fun X => U * X * Uᴴ) e
  simp only [← Matrix.mul_assoc] at this
  simpa only [h2, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_one] using this

/-- Exponentials on the two sides multiply an entry by the corresponding eigenvalue factors. -/
theorem eigEntry_exp_mul_exp {K : Matrix n n ℂ} (hK : K.IsHermitian) (c d : ℂ) (M : Matrix n n ℂ)
    (j k : n) : eigEntry hK j k (NormedSpace.exp (c • K) * M * NormedSpace.exp (d • K)) =
      Complex.exp (c * hK.eigenvalues j + d * hK.eigenvalues k) * eigEntry hK j k M := by
  rw [eigEntry_apply, eigEntry_apply, exp_smul_eig hK c, exp_smul_eig hK d]
  set U : Matrix n n ℂ := (hK.eigenvectorUnitary : Matrix n n ℂ) with hU
  have h1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hK.eigenvectorUnitary
  have e : Uᴴ * (U * diagonal (fun i => Complex.exp (c * hK.eigenvalues i)) * Uᴴ * M *
      (U * diagonal (fun i => Complex.exp (d * hK.eigenvalues i)) * Uᴴ)) * U =
      diagonal (fun i => Complex.exp (c * hK.eigenvalues i)) * (Uᴴ * M * U) *
        diagonal (fun i => Complex.exp (d * hK.eigenvalues i)) := by
    calc _ = (Uᴴ * U) * diagonal (fun i => Complex.exp (c * hK.eigenvalues i)) * (Uᴴ * M * U) *
          diagonal (fun i => Complex.exp (d * hK.eigenvalues i)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  rw [e, mul_diagonal, diagonal_mul, Complex.exp_add]
  ring

theorem eigEntry_evo {K : Matrix n n ℂ} (hK : K.IsHermitian) (t : ℝ) (P : Matrix n n ℂ) (j k : n) :
    eigEntry hK j k (evo K t P) =
      Complex.exp (Complex.I * ((hK.eigenvalues j - hK.eigenvalues k : ℝ) : ℂ) * t) *
        eigEntry hK j k P := by
  rw [evo, eigEntry_exp_mul_exp]
  congr 2
  push_cast
  ring

theorem interval_mul_right (a b : ℝ) (r : ℂ) (f : ℝ → ℂ) :
    (∫ t in a..b, f t) * r = ∫ t in a..b, f t * r :=
  (intervalIntegral.integral_mul_const r f).symm

/-- The generator acts on an entry by the multiplier of its kernel. -/
theorem eigEntry_flowGen {ν : ℝ → ℂ} (hν : FlowKernel ν) {K : Matrix n n ℂ} (hK : K.IsHermitian)
    (P : Matrix n n ℂ) (j k : n) :
    eigEntry hK j k (flowGen ν K P) =
      Kernel.multiplier ν (hK.eigenvalues j - hK.eigenvalues k) * eigEntry hK j k P := by
  rw [flowGen, map_smul, ← (eigEntry hK j k).integral_comp_comm (integrable_flow hν hK P),
    Kernel.multiplier, smul_eq_mul, mul_assoc, Kernel.integral_mul_right']
  congr 2
  funext u
  rw [map_smul, smul_eq_mul, timeInt,
    ← (eigEntry hK j k).intervalIntegral_comp_comm ((continuous_evo K P).intervalIntegrable 0 u)]
  simp only [eigEntry_evo]
  rw [← interval_mul_right, Kernel.prim_real]
  ring

/-! ### The derivative of the Gibbs square root -/

/-- `S(w) = e^{-K/2}`. -/
def gibbsRoot (K : Matrix n n ℂ) : Matrix n n ℂ := NormedSpace.exp ((-(1 / 2) : ℂ) • K)

/-- `-∫₀^{1/2} e^{-sK'} P e^{-(1/2-s)K} ds`: the slope of the Gibbs square root. -/
def rootSlope (K' K P : Matrix n n ℂ) : Matrix n n ℂ :=
  -∫ s in (0 : ℝ)..(1 / 2), NormedSpace.exp ((-(s : ℂ)) • K') * P *
    NormedSpace.exp ((-((1 / 2 : ℂ) - s)) • K)

theorem continuous_matrix_exp : Continuous (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) := by
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous

theorem continuous_exp_smul (K : Matrix n n ℂ) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous fun s => NormedSpace.exp (f s • K) :=
  continuous_matrix_exp.comp (hf.smul continuous_const)

theorem commute_exp_smul (K : Matrix n n ℂ) (c : ℂ) : NormedSpace.exp (c • K) * K =
    K * NormedSpace.exp (c • K) :=
  ((Commute.refl K).smul_left c).exp_left.eq

theorem hasDerivAt_exp_neg_smul (K : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((-(s : ℂ)) • K))
      (-(NormedSpace.exp ((-(s : ℂ)) • K) * K)) s := by
  have h := EvoAux.hasDerivAt_exp_comp K (-1) (hasDerivAt_id s)
  simp only [id, neg_mul, one_mul, Complex.ofReal_one, neg_smul, one_smul] at h
  rw [commute_exp_smul]
  simpa only [neg_smul] using h

/-- The difference of two Gibbs square roots on a line of Hamiltonians. -/
theorem gibbsRoot_sub (K₀ P : Matrix n n ℂ) (w w₀ : ℝ) :
    gibbsRoot (K₀ + (w : ℂ) • P) - gibbsRoot (K₀ + (w₀ : ℂ) • P) =
      ((w - w₀ : ℝ) : ℂ) • rootSlope (K₀ + (w : ℂ) • P) (K₀ + (w₀ : ℂ) • P) P := by
  set K' := K₀ + (w : ℂ) • P
  set K := K₀ + (w₀ : ℂ) • P
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp ((-(s : ℂ)) • K') *
      NormedSpace.exp ((-((1 / 2 : ℂ) - s)) • K))
      (-(((w - w₀ : ℝ) : ℂ) • (NormedSpace.exp ((-(s : ℂ)) • K') * P *
        NormedSpace.exp ((-((1 / 2 : ℂ) - s)) • K)))) s := by
    intro s
    have h1 := hasDerivAt_exp_neg_smul K' s
    have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-((1 / 2 : ℂ) - s)) • K))
        (K * NormedSpace.exp ((-((1 / 2 : ℂ) - s)) • K)) s := by
      have h3 := EvoAux.hasDerivAt_exp_comp K (-1) ((hasDerivAt_id s).const_sub (1 / 2))
      have e1 : ∀ r : ℝ, (-1 * ((1 / 2 - r : ℝ) : ℂ)) • K = (-((1 / 2 : ℂ) - r)) • K := fun r => by
        push_cast; rw [neg_mul, one_mul]
      have e3 : (-1 : ℂ) * ((-1 : ℝ) : ℂ) = 1 := by push_cast; ring
      simp only [id, e1, e3, one_smul] at h3
      exact h3
    have h := h1.mul h2
    have hKK : K' - K = ((w - w₀ : ℝ) : ℂ) • P := by
      simp only [K', K]; push_cast; rw [sub_smul]; abel
    have e : -(NormedSpace.exp ((-(s : ℂ)) • K') * K') * NormedSpace.exp ((-((1 / 2 : ℂ) - s)) • K) +
        NormedSpace.exp ((-(s : ℂ)) • K') * (K * NormedSpace.exp ((-((1 / 2 : ℂ) - s)) • K)) =
        -(((w - w₀ : ℝ) : ℂ) • (NormedSpace.exp ((-(s : ℂ)) • K') * P *
          NormedSpace.exp ((-((1 / 2 : ℂ) - s)) • K))) := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hKK]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
      abel
    rwa [e] at h
  have hc : Continuous fun s : ℝ => NormedSpace.exp ((-(s : ℂ)) • K') * P *
      NormedSpace.exp ((-((1 / 2 : ℂ) - s)) • K) :=
    ((continuous_exp_smul K' (by fun_prop)).mul continuous_const).mul
      (continuous_exp_smul K (by fun_prop))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1 / 2) (fun s _ => hd s)
    ((hc.const_smul _).neg.intervalIntegrable 0 (1 / 2))
  have e1 : (-(((1 / 2 : ℝ)) : ℂ)) • K' = (-(1 / 2) : ℂ) • K' := by push_cast; rfl
  simp only [e1] at h
  have e2 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
  rw [e2, sub_self, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Complex.ofReal_zero,
    neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, sub_zero] at h
  rw [gibbsRoot, gibbsRoot, ← h, intervalIntegral.integral_neg, intervalIntegral.integral_smul,
    rootSlope, smul_neg]

theorem hasDerivAt_gibbsRoot (K₀ P : Matrix n n ℂ) (w₀ : ℝ) :
    HasDerivAt (fun w : ℝ => gibbsRoot (K₀ + (w : ℂ) • P))
      (rootSlope (K₀ + (w₀ : ℂ) • P) (K₀ + (w₀ : ℂ) • P) P) w₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : Continuous fun w : ℝ => rootSlope (K₀ + (w : ℂ) • P) (K₀ + (w₀ : ℂ) • P) P := by
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (1 / 2)).neg
    have hexp := continuous_matrix_exp (n := n)
    refine ((hexp.comp ?_).mul continuous_const).mul (hexp.comp ?_)
    · fun_prop
    · fun_prop
  have h := (hcont.tendsto w₀).mono_left (nhdsWithin_le_nhds (s := {w₀}ᶜ))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hne : w - w₀ ≠ 0 := sub_ne_zero.mpr hw
  rw [slope_def_module, gibbsRoot_sub]
  have hs : ∀ M : Matrix n n ℂ, ((w - w₀ : ℝ) : ℂ) • M = (w - w₀) • M := fun M => rfl
  rw [hs]
  exact (inv_smul_smul₀ hne _).symm

/-- **Eq. (88).** At every Hermitian `K`, the slope of `e^{-K/2}` in the direction `P` is
`-A S + S F`. -/
theorem rootSlope_eq {K P : Matrix n n ℂ} (hK : K.IsHermitian) :
    rootSlope K K P = -(flowGen Kernel.nuA K P * gibbsRoot K) + gibbsRoot K * flowGen Kernel.nuF K P := by
  refine eigEntry_ext hK fun j k => ?_
  set Ej := hK.eigenvalues j with hEj
  set Ek := hK.eigenvalues k with hEk
  have hc : Continuous fun s : ℝ => NormedSpace.exp ((-(s : ℂ)) • K) * P *
      NormedSpace.exp ((-((1 / 2 : ℂ) - s)) • K) :=
    ((continuous_exp_smul K (by fun_prop)).mul continuous_const).mul
      (continuous_exp_smul K (by fun_prop))
  have hL : eigEntry hK j k (rootSlope K K P) =
      -(∫ s in (0 : ℝ)..(1 / 2), Complex.exp (-(((Ej - Ek : ℝ) : ℂ) * s))) *
        (Complex.exp (-(Ek / 2)) * eigEntry hK j k P) := by
    rw [rootSlope, map_neg,
      ← (eigEntry hK j k).intervalIntegral_comp_comm (hc.intervalIntegrable 0 (1 / 2)), neg_mul,
      interval_mul_right]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    beta_reduce
    rw [eigEntry_exp_mul_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hA : eigEntry hK j k (flowGen Kernel.nuA K P * gibbsRoot K) =
      Kernel.multiplier Kernel.nuA (Ej - Ek) * (Complex.exp (-(Ek / 2)) * eigEntry hK j k P) := by
    have h := eigEntry_exp_mul_exp hK 0 (-(1 / 2) : ℂ) (flowGen Kernel.nuA K P) j k
    rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at h
    rw [gibbsRoot, h, eigEntry_flowGen flowKernel_A, show (0 : ℂ) * (Ej : ℂ) + -(1 / 2) * (Ek : ℂ) =
      -((Ek : ℂ) / 2) by ring]
    ring
  have hF : eigEntry hK j k (gibbsRoot K * flowGen Kernel.nuF K P) =
      Complex.exp (-(((Ej - Ek : ℝ) : ℂ) / 2)) * Kernel.multiplier Kernel.nuF (Ej - Ek) *
        (Complex.exp (-(Ek / 2)) * eigEntry hK j k P) := by
    have h := eigEntry_exp_mul_exp hK (-(1 / 2) : ℂ) 0 (flowGen Kernel.nuF K P) j k
    rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] at h
    rw [gibbsRoot, h, eigEntry_flowGen flowKernel_F, show -(1 / 2 : ℂ) * (Ej : ℂ) + 0 * (Ek : ℂ) =
      -(((Ej - Ek : ℝ) : ℂ) / 2) + -((Ek : ℂ) / 2) by push_cast; ring, Complex.exp_add]
    ring
  rw [map_add, map_neg, hL, hA, hF, ← Kernel.multiplier_identity]
  ring

/-! ### The flow relation -/

theorem isHermitian_path {K₀ P : Matrix n n ℂ} (hK : K₀.IsHermitian) (hP : P.IsHermitian) (w : ℝ) :
    (K₀ + (w : ℂ) • P).IsHermitian := by
  refine hK.add ?_
  rw [IsHermitian, conjTranspose_smul, hP.eq, Complex.star_def, Complex.conj_ofReal]

/-- The generators depend continuously on the restoration parameter. -/
theorem continuous_flowGen_path {ν : ℝ → ℂ} (hν : FlowKernel ν) {K₀ P : Matrix n n ℂ}
    (hK : K₀.IsHermitian) (hP : P.IsHermitian) :
    Continuous fun w : ℝ => flowGen ν (K₀ + (w : ℂ) • P) P := by
  refine Continuous.const_smul ?_ _
  refine continuous_of_dominated (bound := fun u => ‖P‖ * (‖ν u‖ * |u|))
    (fun w => (hν.cont.smul (continuous_timeInt _ P)).aestronglyMeasurable)
    (fun w => Eventually.of_forall fun u => ?_) (hν.moment.const_mul _)
    (Eventually.of_forall fun u => ?_)
  · rw [norm_smul]
    calc ‖ν u‖ * ‖timeInt (K₀ + (w : ℂ) • P) P u‖ ≤ ‖ν u‖ * (‖P‖ * |u|) :=
          mul_le_mul_of_nonneg_left (norm_timeInt_le (isHermitian_path hK hP w) P u) (norm_nonneg _)
      _ = ‖P‖ * (‖ν u‖ * |u|) := by ring
  · refine Continuous.const_smul ?_ _
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 u
    have hexp := continuous_matrix_exp (n := n)
    unfold evo
    refine ((hexp.comp ?_).mul continuous_const).mul (hexp.comp ?_)
    · fun_prop
    · fun_prop

/-- **Eq. (89), the exact flow relation.** Let `U' = U A` and `V' = V F` start at the identity, with the
generators (87) for the slope `P` at `K(w) = K₀ + w P`. Then `U(w)` is unitary and
`U(w) e^{-K(w)/2} = e^{-K₀/2} V(w)` for every `w`. -/
theorem exact_flow {K₀ P : Matrix n n ℂ} (hK : K₀.IsHermitian) (hP : P.IsHermitian) (w : ℝ) :
    let A := fun w : ℝ => flowGen Kernel.nuA (K₀ + (w : ℂ) • P) P
    let F := fun w : ℝ => flowGen Kernel.nuF (K₀ + (w : ℂ) • P) P
    prop A w ∈ unitary (Matrix n n ℂ) ∧
      prop A w * gibbsRoot (K₀ + (w : ℂ) • P) = gibbsRoot K₀ * prop F w := by
  intro A F
  have hA : Continuous A := continuous_flowGen_path flowKernel_A hK hP
  have hF : Continuous F := continuous_flowGen_path flowKernel_F hK hP
  refine ⟨prop_mem_unitary hA (fun s => flowGen_A_skew (isHermitian_path hK hP s) hP) w, ?_⟩
  have hX : ∀ s, HasDerivAt (fun s : ℝ => prop A s * gibbsRoot (K₀ + (s : ℂ) • P))
      ((prop A s * gibbsRoot (K₀ + (s : ℂ) • P)) * F s) s := by
    intro s
    have h := (hasDerivAt_prop hA s).mul (hasDerivAt_gibbsRoot K₀ P s)
    rw [rootSlope_eq (isHermitian_path hK hP s)] at h
    have e : prop A s * A s * gibbsRoot (K₀ + (s : ℂ) • P) +
        prop A s * (-(flowGen Kernel.nuA (K₀ + (s : ℂ) • P) P * gibbsRoot (K₀ + (s : ℂ) • P)) +
          gibbsRoot (K₀ + (s : ℂ) • P) * flowGen Kernel.nuF (K₀ + (s : ℂ) • P) P) =
        (prop A s * gibbsRoot (K₀ + (s : ℂ) • P)) * F s := by
      simp only [A, F, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]
      abel
    rwa [e] at h
  have h := prop_unique hF hX w
  simpa [prop_zero] using h

/-- The unitary disappears in the right Gram matrix: `e^{-K(w)} = V(w)† e^{-K₀} V(w)`. -/
theorem exact_flow_gram {K₀ P : Matrix n n ℂ} (hK : K₀.IsHermitian) (hP : P.IsHermitian) (w : ℝ) :
    (gibbsRoot (K₀ + (w : ℂ) • P))ᴴ * gibbsRoot (K₀ + (w : ℂ) • P) =
      (prop (fun w : ℝ => flowGen Kernel.nuF (K₀ + (w : ℂ) • P) P) w)ᴴ *
        ((gibbsRoot K₀)ᴴ * gibbsRoot K₀) *
        prop (fun w : ℝ => flowGen Kernel.nuF (K₀ + (w : ℂ) • P) P) w := by
  obtain ⟨hU, hrel⟩ := exact_flow hK hP w
  have hUU := hU.1
  set U := prop (fun w : ℝ => flowGen Kernel.nuA (K₀ + (w : ℂ) • P) P) w
  set V := prop (fun w : ℝ => flowGen Kernel.nuF (K₀ + (w : ℂ) • P) P) w
  set S := gibbsRoot (K₀ + (w : ℂ) • P)
  calc Sᴴ * S = Sᴴ * (star U * U) * S := by rw [hUU, Matrix.mul_one]
    _ = (U * S)ᴴ * (U * S) := by
        rw [conjTranspose_mul, star_eq_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hrel, conjTranspose_mul]; simp only [Matrix.mul_assoc]

end GibbsDepth
