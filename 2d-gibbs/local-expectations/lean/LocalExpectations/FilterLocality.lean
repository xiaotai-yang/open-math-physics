import LocalExpectations.ThermalForms
import GibbsDepth.WeightedEvolution
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Filtered operators for two energies that look alike near the operator

Section 6 of the paper uses two kinds of filtered operators. Both are averages of the real-time evolution
`e^{iuK} A e^{-iuK}` with a Gaussian weight:
* `jumpAt D A v` is the filtered jump `A_v` of Eq. (8). The weight contains the phase `e^{-ivu}`.
* `energyPart D h` is the filtered energy term of Eq. (47). The filtered terms sum to the energy
  (`sum_energyPart`).

This file contains the first step in the proof of Lemma 8. Suppose that the evolutions of `A` for two energies
`D`, `D'` differ by at most `η ‖A‖` at all times `t` with `t² ≤ τ` (`Near`). Then the filtered operators for
the two energies differ by at most `2 η + 4 e^{-τ/2}` in both norms (48), where every filter is taken with its
own conjugation `θ(X) = S⁻¹ X S`. See `jump_left_sub`, `jump_right_sub`, `energy_sub_le` and
`theta_energy_sub_le`.

**Proof.** In the energy basis a filter multiplies the entry `i j` by a function of the Bohr frequency
`E i - E j` (`mult`). This function is the Fourier transform of the weight (`mult_eq_integral`).
* For the energy terms this gives the first norm. The conjugation `θ` shifts the time by `i / 2`, which costs
  a factor `e^{1/4}` in the weight (`shiftedKer`).
* For the jumps, `∫ ‖A_v ψ‖² dv` equals an integral over the time with the weight `(2 / π)^{1/2} e^{-2t²}`
  (`plancherel`). This also holds for the difference of the filters of two energies, since only finitely many
  frequencies occur. The second norm equals the first one by Eq. (10) and the reflection `v ↦ -1 - v`
  (`leftSize_reflect`).

**Sizes.** `Size` collects what is used later about the two norms (48) and about the operator norm of a single
matrix: the triangle inequality, and the behavior under products with fixed matrices from both sides.
-/

noncomputable section
open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder NNReal InnerProductSpace ENNReal

namespace LocalExpectations

/-- **Eq. (47).** The filtered energy term `D_h = π^(-1/2) ∫ e^(-u²) e^(iuK) h e^(-iuK) du`, see
`energyPart_eq_integral`. In the energy basis the entry `i j` of `h` is multiplied by
`e^(-(E i - E j)²/4)`. -/
def energyPart {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Gibbs.Energy ι) (h : Gibbs.Op ι) : Gibbs.Op ι :=
  D.fromBasis (Matrix.of fun i j => (Real.exp (-(D.E i - D.E j) ^ 2 / 4) : ℂ) * D.toBasis h i j)

namespace LocalFilter

/-! ### Sizes of families of matrices -/

/-- **A size for families of matrices** `X v`, such as the operator norm of a single matrix or one of the two
norms (48). `bd X a` says that the size of `X` is at most `a`. -/
structure Size (𝒱 n : Type*) [Fintype n] [DecidableEq n] where
  bd : (𝒱 → Matrix n n ℂ) → ℝ → Prop
  nonneg : ∀ {X a}, bd X a → 0 ≤ a
  mono : ∀ {X a c}, bd X a → a ≤ c → bd X c
  add : ∀ {X Y a c}, bd X a → bd Y c → bd (fun v => X v + Y v) (a + c)
  conj : ∀ {X a} (A C : Matrix n n ℂ), bd X a → bd (fun v => A * X v * C) (‖A‖ * ‖C‖ * a)

theorem norm_le_of_sub_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n ℂ} {ε : ℝ}
    (h : ‖A - 1‖ ≤ ε) : ‖A‖ ≤ 1 + ε := by
  calc ‖A‖ = ‖1 + (A - 1)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_one]; linarith)

namespace Size
variable {𝒱 n : Type*} [Fintype n] [DecidableEq n] (N : Size 𝒱 n) {X Y : 𝒱 → Matrix n n ℂ} {a c : ℝ}

theorem congr (h : N.bd X a) (e : ∀ v, Y v = X v) : N.bd Y a := by rwa [funext e]

theorem conj_le (h : N.bd X a) {A C : Matrix n n ℂ} {α γ : ℝ} (hA : ‖A‖ ≤ α) (hC : ‖C‖ ≤ γ) :
    N.bd (fun v => A * X v * C) (α * γ * a) := by
  have ha := N.nonneg h
  have hα := (norm_nonneg _).trans hA
  exact N.mono (N.conj A C h) (by gcongr)

theorem neg [Nonempty n] (h : N.bd X a) : N.bd (fun v => -X v) a := by
  have h₁ := N.conj_le h (A := -1) (C := 1) (α := 1) (γ := 1) (by rw [norm_neg, norm_one]) norm_one.le
  rw [one_mul, one_mul] at h₁
  exact N.congr h₁ fun _ => by rw [Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul]

theorem sub [Nonempty n] (h : N.bd X a) (h' : N.bd Y c) : N.bd (fun v => X v - Y v) (a + c) :=
  N.congr (N.add h (N.neg h')) fun _ => sub_eq_add_neg _ _

/-- A similarity by a matrix close to the identity changes a family by little. -/
theorem near [Nonempty n] {T Ti : Matrix n n ℂ} {ε : ℝ} (h : N.bd X a) (hT : ‖T - 1‖ ≤ ε)
    (hTi : ‖Ti - 1‖ ≤ ε) (hε : ε ≤ 1) : N.bd (fun v => T * X v * Ti - X v) (3 * ε * a) := by
  have ha := N.nonneg h
  have hε0 := (norm_nonneg _).trans hT
  have h₁ := N.conj_le h hT (norm_le_of_sub_one hTi)
  have h₂ := N.conj_le h (A := 1) (α := 1) norm_one.le hTi
  refine N.congr (N.mono (N.add h₁ h₂) ?_) fun v => ?_
  · nlinarith [mul_nonneg hε0 ha, mul_nonneg (mul_nonneg hε0 ha) (sub_nonneg.mpr hε)]
  · rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
    abel

/-- A similarity by a unitary does not change a size. -/
theorem conj_unitary [Nonempty n] {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (h : N.bd X a) :
    N.bd (fun v => U * X v * Uᴴ) a := by
  have h₁ : ‖U‖ ≤ 1 := (CStarRing.norm_of_mem_unitary hU).le
  have h₂ : ‖Uᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  exact N.mono (N.conj_le h h₁ h₂) (le_of_eq (by ring))

end Size

/-! ### Multipliers in the energy basis -/

section Multipliers
variable {n : Type*} [Fintype n] [DecidableEq n] (D : Gibbs.Energy n)

/-- The entry `i j` of `A` in the energy basis is multiplied by `f (E i - E j)`. -/
def mult (f : ℝ → ℂ) (A : Gibbs.Op n) : Gibbs.Op n :=
  D.fromBasis (Matrix.of fun i j => f (D.E i - D.E j) * D.toBasis A i j)

/-- The component of `A` with the Bohr frequency of the pair `x`. -/
def component (A : Gibbs.Op n) (x : n × n) : Gibbs.Op n :=
  D.toBasis A x.1 x.2 • D.fromBasis (Matrix.single x.1 x.2 1)

/-- The Bohr frequency of a pair. -/
def bohr (x : n × n) : ℝ := D.E x.1 - D.E x.2

theorem mult_basis (f : ℝ → ℂ) (A : Gibbs.Op n) (i j : n) :
    D.toBasis (mult D f A) i j = f (D.E i - D.E j) * D.toBasis A i j := by
  rw [mult, D.to_from, of_apply]

theorem mult_eq_sum (f : ℝ → ℂ) (A : Gibbs.Op n) : mult D f A = ∑ x, f (bohr D x) • component D A x := by
  rw [ThermalForms.expand_basis D (mult D f A)]
  refine sum_congr rfl fun x _ => ?_
  rw [mult_basis, component, smul_smul, bohr]

theorem mult_mult (f g : ℝ → ℂ) (A : Gibbs.Op n) :
    mult D f (mult D g A) = mult D (fun ω => f ω * g ω) A :=
  ThermalForms.basis_ext D fun i j => by rw [mult_basis, mult_basis, mult_basis, mul_assoc]

theorem mult_one (A : Gibbs.Op n) : mult D (fun _ => 1) A = A :=
  ThermalForms.basis_ext D fun i j => by rw [mult_basis, one_mul]

theorem mult_smul (f : ℝ → ℂ) (c : ℂ) (A : Gibbs.Op n) : mult D (fun ω => c * f ω) A = c • mult D f A :=
  ThermalForms.basis_ext D fun i j => by
    rw [mult_basis, D.toBasis_smul, Matrix.smul_apply, mult_basis, smul_eq_mul, mul_assoc]

theorem jumpAt_eq_mult (P : Gibbs.Op n) (v : ℝ) :
    jumpAt D P v = mult D (fun ω => (gaussAmp (v - ω) : ℂ)) P := rfl

/-- The exponential of a multiple of the energy. -/
theorem exp_smul_mat (c : ℂ) :
    NormedSpace.exp (c • D.mat) = D.fromBasis (diagonal fun i => Complex.exp (c * D.E i)) := by
  let u : (Gibbs.Op n)ˣ := ⟨D.U, D.Uᴴ, D.U_mul_star, D.star_mul_U⟩
  have e : c • D.mat = (↑u : Gibbs.Op n) * diagonal (fun i => c * (D.E i : ℂ)) * ↑u⁻¹ := by
    change c • (D.U * diagonal (fun i => (D.E i : ℂ)) * D.Uᴴ) = D.U * _ * D.Uᴴ
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    rfl
  rw [e, Matrix.exp_units_conj, Matrix.exp_diagonal]
  change D.U * _ * D.Uᴴ = D.U * _ * D.Uᴴ
  congr 3
  funext i
  simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

theorem diagonal_conj (g h : n → ℂ) (A : Gibbs.Op n) :
    D.toBasis (D.fromBasis (diagonal g) * A * D.fromBasis (diagonal h)) =
      Matrix.of fun i j => g i * D.toBasis A i j * h j := by
  rw [D.toBasis_mul, D.toBasis_mul, D.to_from, D.to_from]
  ext i j
  rw [mul_diagonal, diagonal_mul, of_apply]

/-- The evolution multiplies the components by phases. -/
theorem evo_eq_mult (t : ℝ) (A : Gibbs.Op n) :
    GibbsDepth.evo D.mat t A = mult D (fun ω => Complex.exp (Complex.I * ω * t)) A := by
  refine ThermalForms.basis_ext D fun i j => ?_
  rw [GibbsDepth.evo, exp_smul_mat, exp_smul_mat, diagonal_conj, mult_basis, of_apply, mul_right_comm,
    ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- The similarity by `e^{-K/2}` multiplies the components by `e^{ω/2}`. -/
theorem root_conj_eq_mult (A : Gibbs.Op n) :
    GibbsDepth.gibbsRoot (-D.mat) * A * GibbsDepth.gibbsRoot D.mat =
      mult D (fun ω => (Real.exp (ω / 2) : ℂ)) A := by
  refine ThermalForms.basis_ext D fun i j => ?_
  rw [GibbsDepth.gibbsRoot, GibbsDepth.gibbsRoot, smul_neg, ← neg_smul, exp_smul_mat, exp_smul_mat,
    diagonal_conj, mult_basis, of_apply, mul_right_comm, ← Complex.exp_add, Complex.ofReal_exp]
  congr 2
  push_cast; ring

theorem theta_eq_mult [Nonempty n] (A : Gibbs.Op n) :
    theta D A = mult D (fun ω => (Real.exp (ω / 2) : ℂ)) A :=
  ThermalForms.basis_ext D fun i j => by rw [ThermalForms.theta_basis, mult_basis]

/-- `θ` is the similarity by the unnormalized root `e^{-K/2}`. -/
theorem theta_eq [Nonempty n] (A : Gibbs.Op n) :
    theta D A = GibbsDepth.gibbsRoot (-D.mat) * A * GibbsDepth.gibbsRoot D.mat := by
  rw [theta_eq_mult, root_conj_eq_mult]

/-! ### Filters as integrals over real time -/

variable {g : ℝ → ℂ}

theorem integrable_phase (hg : Integrable g) (ω : ℝ) :
    Integrable fun u : ℝ => g u * Complex.exp (Complex.I * ω * u) := by
  refine hg.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
  rw [show Complex.I * ω * u = ((ω * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- **A filter is an average of the evolution.** The multiplier is the Fourier transform of the weight. -/
theorem mult_eq_integral (hg : Integrable g) (A : Gibbs.Op n) :
    mult D (fun ω => ∫ u : ℝ, g u * Complex.exp (Complex.I * ω * u)) A =
        ∫ u : ℝ, g u • GibbsDepth.evo D.mat u A ∧
      Integrable fun u : ℝ => g u • GibbsDepth.evo D.mat u A := by
  have e : (fun u : ℝ => g u • GibbsDepth.evo D.mat u A) = fun u =>
      ∑ x, (g u * Complex.exp (Complex.I * bohr D x * u)) • component D A x := by
    funext u
    rw [evo_eq_mult, mult_eq_sum, smul_sum]
    exact sum_congr rfl fun x _ => smul_smul _ _ _
  have hi : ∀ x, Integrable fun u : ℝ => (g u * Complex.exp (Complex.I * bohr D x * u)) • component D A x :=
    fun x => (integrable_phase hg _).smul_const _
  rw [e]
  refine ⟨?_, integrable_finset_sum _ fun x _ => hi x⟩
  rw [integral_finset_sum _ fun x _ => hi x, mult_eq_sum]
  exact sum_congr rfl fun x _ => (integral_smul_const _ _).symm

/-- **Comparison of the filters of two energies.** -/
theorem norm_mult_sub_le (D' : Gibbs.Energy n) (hg : Integrable g) (A : Gibbs.Op n) {d : ℝ → ℝ}
    (hd : ∀ u, ‖GibbsDepth.evo D.mat u A - GibbsDepth.evo D'.mat u A‖ ≤ d u)
    (hi : Integrable fun u => ‖g u‖ * d u) :
    ‖mult D (fun ω => ∫ u : ℝ, g u * Complex.exp (Complex.I * ω * u)) A -
        mult D' (fun ω => ∫ u : ℝ, g u * Complex.exp (Complex.I * ω * u)) A‖ ≤ ∫ u, ‖g u‖ * d u := by
  obtain ⟨h₁, h₂⟩ := mult_eq_integral D hg A
  obtain ⟨h₃, h₄⟩ := mult_eq_integral D' hg A
  rw [h₁, h₃, ← integral_sub h₂ h₄]
  refine norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun u => ?_)
  rw [← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_left (hd u) (norm_nonneg _)

end Multipliers

/-! ### Gaussian integrals -/

section Gauss

/-- The weight of the filter of the energy terms. -/
def energyKer (u : ℝ) : ℂ := ((√Real.pi)⁻¹ * Real.exp (-u ^ 2) : ℝ)

/-- The weight after the shift of the time by `i / 2`. -/
def shiftedKer (u : ℝ) : ℂ :=
  ((√Real.pi)⁻¹ * Real.exp (1 / 4) * Real.exp (-u ^ 2) : ℝ) * Complex.exp (-Complex.I * u)

theorem integral_gauss_phase {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    ∫ u : ℝ, (Real.exp (-b * u ^ 2) : ℂ) * Complex.exp (Complex.I * ω * u) =
      ((√(Real.pi / b) * Real.exp (-ω ^ 2 / (4 * b)) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (b : ℂ)) (by simpa using hb) (ω : ℂ)
  have e : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = ((√(Real.pi / b) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [e] at h
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [mul_comm]

theorem sqrt_pi_ne : (√Real.pi : ℝ) ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'

theorem integrable_energyKer : Integrable energyKer := by
  have h := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (√Real.pi)⁻¹
  have e : (fun x : ℝ => (√Real.pi)⁻¹ * Real.exp (-1 * x ^ 2)) =
      fun u => (√Real.pi)⁻¹ * Real.exp (-u ^ 2) := by funext u; rw [neg_mul, one_mul]
  rw [e] at h
  exact h.ofReal

theorem energyKer_transform (ω : ℝ) :
    ∫ u : ℝ, energyKer u * Complex.exp (Complex.I * ω * u) = (Real.exp (-ω ^ 2 / 4) : ℂ) := by
  have h := integral_gauss_phase one_pos ω
  calc _ = ∫ u : ℝ, ((√Real.pi)⁻¹ : ℂ) * ((Real.exp (-1 * u ^ 2) : ℂ) * Complex.exp (Complex.I * ω * u)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        simp only [energyKer]
        push_cast; ring_nf
    _ = _ := by
        refine ((MeasureTheory.integral_const_mul (((√Real.pi)⁻¹ : ℂ)) _).trans (congrArg _ h)).trans ?_
        rw [div_one, mul_one, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          inv_mul_cancel_left₀ sqrt_pi_ne]

theorem norm_shiftedKer (u : ℝ) : ‖shiftedKer u‖ = Real.exp (1 / 4) * ‖energyKer u‖ := by
  rw [shiftedKer, energyKer, norm_mul, show -Complex.I * u = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  ring

theorem integrable_shiftedKer : Integrable shiftedKer := by
  refine Integrable.mono' (integrable_energyKer.norm.const_mul (Real.exp (1 / 4)))
    (by unfold shiftedKer; fun_prop) (Filter.Eventually.of_forall fun u => (norm_shiftedKer u).le)

theorem shiftedKer_transform (ω : ℝ) : ∫ u : ℝ, shiftedKer u * Complex.exp (Complex.I * ω * u) =
    (Real.exp (ω / 2) : ℂ) * (Real.exp (-ω ^ 2 / 4) : ℂ) := by
  have h := energyKer_transform (ω - 1)
  calc _ = ∫ u : ℝ, (Real.exp (1 / 4) : ℂ) *
        (energyKer u * Complex.exp (Complex.I * ((ω - 1 : ℝ) : ℂ) * u)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        simp only [energyKer, shiftedKer]
        rw [show Complex.I * ((ω - 1 : ℝ) : ℂ) * u = -Complex.I * u + Complex.I * ω * u by push_cast; ring,
          Complex.exp_add]
        push_cast; ring
    _ = _ := by
        refine ((MeasureTheory.integral_const_mul (Real.exp (1 / 4) : ℂ) _).trans (congrArg _ h)).trans ?_
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring

end Gauss

/-! ### Plancherel for finite sums of components -/

section Plancherel
variable {α E : Type*} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ω : α → ℝ) (c : α → E)

/-- The square of the norm of a linear combination. -/
theorem norm_sq_combination (z : α → ℂ) : ((‖∑ a, z a • c a‖ ^ 2 : ℝ) : ℂ) =
    ∑ a, ∑ a', (starRingEnd ℂ (z a) * z a') * ⟪c a, c a'⟫_ℂ := by
  rw [Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ a, z a • c a)).symm.trans ?_
  rw [sum_inner]
  refine sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun a' _ => ?_
  rw [inner_smul_left, inner_smul_right, mul_assoc]

/-- The square of the Gaussian weight in real time. -/
def timeWeight (t : ℝ) : ℝ := √(2 / Real.pi) * Real.exp (-2 * t ^ 2)

theorem timeWeight_nonneg (t : ℝ) : 0 ≤ timeWeight t := by unfold timeWeight; positivity

theorem integrable_timeWeight : Integrable timeWeight :=
  (integrable_exp_neg_mul_sq two_pos).const_mul _

theorem timeWeight_transform (ω : ℝ) :
    ∫ t : ℝ, (timeWeight t : ℂ) * Complex.exp (Complex.I * ω * t) = (Real.exp (-ω ^ 2 / 8) : ℂ) := by
  have h := integral_gauss_phase two_pos ω
  calc _ = ∫ t : ℝ, (√(2 / Real.pi) : ℂ) *
        ((Real.exp (-2 * t ^ 2) : ℂ) * Complex.exp (Complex.I * ω * t)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [timeWeight]
        push_cast; ring
    _ = _ := by
        refine ((MeasureTheory.integral_const_mul (√(2 / Real.pi) : ℂ) _).trans (congrArg _ h)).trans ?_
        rw [← Complex.ofReal_mul, ← mul_assoc, ← Real.sqrt_mul (by positivity),
          show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp, Real.sqrt_one, one_mul]
        congr 3; norm_num

omit [Fintype α] in
theorem gauss_pair (a a' : α) (v : ℝ) :
    starRingEnd ℂ (gaussAmp (v - ω a) : ℂ) * (gaussAmp (v - ω a') : ℂ) =
      ((gaussAmp (v - ω a) * gaussAmp (v - ω a') : ℝ) : ℂ) := by
  rw [Complex.conj_ofReal, Complex.ofReal_mul]

omit [Fintype α] in
theorem phase_pair (a a' : α) (t : ℝ) :
    (timeWeight t : ℂ) *
        (starRingEnd ℂ (Complex.exp (Complex.I * ω a * t)) * Complex.exp (Complex.I * ω a' * t)) =
      (timeWeight t : ℂ) * Complex.exp (Complex.I * (ω a' - ω a : ℝ) * t) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- **Plancherel.** The filter in the variable `v` and the evolution in the time `t` have the same square
norm, for the Gaussian weights. -/
theorem plancherel :
    Integrable (fun v => ‖∑ a, (gaussAmp (v - ω a) : ℂ) • c a‖ ^ 2) ∧
    Integrable (fun t : ℝ => timeWeight t * ‖∑ a, Complex.exp (Complex.I * ω a * t) • c a‖ ^ 2) ∧
    ∫ v, ‖∑ a, (gaussAmp (v - ω a) : ℂ) • c a‖ ^ 2 =
      ∫ t : ℝ, timeWeight t * ‖∑ a, Complex.exp (Complex.I * ω a * t) • c a‖ ^ 2 := by
  -- the two integrands as complex double sums
  have e₁ : (fun v => ((‖∑ a, (gaussAmp (v - ω a) : ℂ) • c a‖ ^ 2 : ℝ) : ℂ)) = fun v =>
      ∑ a, ∑ a', ((gaussAmp (v - ω a) * gaussAmp (v - ω a') : ℝ) : ℂ) * ⟪c a, c a'⟫_ℂ := by
    funext v
    rw [norm_sq_combination]
    exact sum_congr rfl fun a _ => sum_congr rfl fun a' _ => by rw [gauss_pair]
  have e₂ : (fun t : ℝ => ((timeWeight t * ‖∑ a, Complex.exp (Complex.I * ω a * t) • c a‖ ^ 2 : ℝ) : ℂ)) =
      fun t => ∑ a, ∑ a', ((timeWeight t : ℂ) * Complex.exp (Complex.I * (ω a' - ω a : ℝ) * t)) *
        ⟪c a, c a'⟫_ℂ := by
    funext t
    rw [Complex.ofReal_mul, norm_sq_combination, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a' _ => ?_
    rw [← phase_pair]; ring
  have i₁ : ∀ a a', Integrable fun v =>
      ((gaussAmp (v - ω a) * gaussAmp (v - ω a') : ℝ) : ℂ) * ⟪c a, c a'⟫_ℂ := fun a a' =>
    (ThermalForms.integrable_gauss_mul _ _).ofReal.mul_const _
  have i₂ : ∀ a a', Integrable fun t : ℝ =>
      ((timeWeight t : ℂ) * Complex.exp (Complex.I * (ω a' - ω a : ℝ) * t)) * ⟪c a, c a'⟫_ℂ :=
    fun a a' => (integrable_phase integrable_timeWeight.ofReal _).mul_const _
  have I₁ : Integrable fun v => ((‖∑ a, (gaussAmp (v - ω a) : ℂ) • c a‖ ^ 2 : ℝ) : ℂ) := by
    rw [e₁]; exact integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun a' _ => i₁ a a'
  have I₂ : Integrable fun t : ℝ =>
      ((timeWeight t * ‖∑ a, Complex.exp (Complex.I * ω a * t) • c a‖ ^ 2 : ℝ) : ℂ) := by
    rw [e₂]; exact integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun a' _ => i₂ a a'
  refine ⟨I₁.re.congr (Filter.Eventually.of_forall fun v => Complex.ofReal_re _),
    I₂.re.congr (Filter.Eventually.of_forall fun v => Complex.ofReal_re _), ?_⟩
  refine Complex.ofReal_injective ?_
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, e₁, e₂,
    integral_finset_sum _ fun a _ => integrable_finset_sum _ fun a' _ => i₁ a a',
    integral_finset_sum _ fun a _ => integrable_finset_sum _ fun a' _ => i₂ a a']
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finset_sum _ fun a' _ => i₁ a a', integral_finset_sum _ fun a' _ => i₂ a a']
  refine sum_congr rfl fun a' _ => ?_
  refine (integral_mul_const _ _).trans (Eq.trans ?_ (integral_mul_const _ _).symm)
  congr 1
  refine (integral_complex_ofReal.trans ?_).trans (timeWeight_transform (ω a' - ω a)).symm
  rw [ThermalForms.integral_gauss_mul, ThermalForms.gaussOverlap]
  congr 3; ring

end Plancherel

/-! ### The two norms (48) as sizes -/

section Sizes
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix as an operator on the Hilbert space. -/
def act (A : Matrix n n ℂ) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := toEuclideanCLM (𝕜 := ℂ) A

theorem act_add (A B : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) : act (A + B) ψ = act A ψ + act B ψ := by
  rw [act, map_add]; rfl

theorem act_sub (A B : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) : act (A - B) ψ = act A ψ - act B ψ := by
  rw [act, map_sub]; rfl

theorem act_smul (c : ℂ) (A : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) : act (c • A) ψ = c • act A ψ := by
  rw [act, map_smul]; rfl

theorem act_mul (A B : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) : act (A * B) ψ = act A (act B ψ) := by
  rw [act, map_mul]; rfl

theorem act_sum {α : Type*} (s : Finset α) (A : α → Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) :
    act (∑ a ∈ s, A a) ψ = ∑ a ∈ s, act (A a) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, act, map_zero]; rfl
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, act_add, ih]

theorem norm_act_le (A : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) : ‖act A ψ‖ ≤ ‖A‖ * ‖ψ‖ :=
  (act A).le_opNorm ψ

theorem continuous_act {X : ℝ → Matrix n n ℂ} (hX : Continuous X) (ψ : EuclideanSpace ℂ n) :
    Continuous fun v => act (X v) ψ := by
  have h : Continuous fun A : Matrix n n ℂ => act A ψ := by
    let F : Matrix n n ℂ →ₗ[ℂ] EuclideanSpace ℂ n :=
      { toFun := fun A => act A ψ
        map_add' := fun A B => act_add A B ψ
        map_smul' := fun c A => act_smul c A ψ }
    exact F.continuous_of_finiteDimensional
  exact h.comp hX

/-- The square of the norm of `A ψ` as a quadratic form of `A† A`. -/
theorem norm_act_sq (A : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) :
    ((‖act A ψ‖ ^ 2 : ℝ) : ℂ) = star (WithLp.ofLp ψ) ⬝ᵥ ((Aᴴ * A) *ᵥ WithLp.ofLp ψ) := by
  rw [Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (act A ψ)).symm.trans ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (A *ᵥ WithLp.ofLp ψ) ⬝ᵥ star (A *ᵥ WithLp.ofLp ψ) = _
  rw [star_mulVec, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec]

/-- The norm is at most the sum over the unit vectors. -/
theorem norm_sq_le_sum (A : Matrix n n ℂ) :
    ‖A‖ ^ 2 ≤ Fintype.card n * ∑ i, ‖act A (EuclideanSpace.single i 1)‖ ^ 2 := by
  have h : ‖A‖ ≤ ∑ i, ‖act A (EuclideanSpace.single i 1)‖ := by
    refine (act A).opNorm_le_bound (sum_nonneg fun _ _ => norm_nonneg _) fun ψ => ?_
    have e : ψ = ∑ i, WithLp.ofLp ψ i • EuclideanSpace.single i (1 : ℂ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have h₁ : act A ψ = ∑ i, WithLp.ofLp ψ i • act A (EuclideanSpace.single i 1) := by
      conv_lhs => rw [e]
      rw [map_sum]
      exact sum_congr rfl fun i _ => map_smul _ _ _
    rw [h₁, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ψ i) (norm_nonneg _)
  calc ‖A‖ ^ 2 ≤ (∑ i, ‖act A (EuclideanSpace.single i 1)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ _ := by
        have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset n))
          (f := fun i => ‖act A (EuclideanSpace.single i 1)‖)
        rwa [card_univ] at this

/-- The measure `γ(v) dv`. -/
def rateMeasure : Measure ℝ := volume.withDensity fun v => ((metroRate v).toNNReal : ℝ≥0∞)

theorem measurable_rate : Measurable fun v => (metroRate v).toNNReal :=
  ThermalForms.continuous_metroRate.measurable.real_toNNReal

theorem rateMeasure_le : rateMeasure ≤ volume := by
  have h : rateMeasure ≤ volume.withDensity 1 := withDensity_mono (Filter.Eventually.of_forall fun v => by
    rw [Pi.one_apply, ENNReal.coe_le_one_iff, Real.toNNReal_le_one]
    exact ThermalForms.metroRate_le_one v)
  rwa [withDensity_one] at h

variable (n) in
/-- **The first norm of (48)** as a size: `∫ γ(v) ‖X_v ψ‖² dv ≤ a² ‖ψ‖²` for all vectors `ψ`. -/
def leftSize : Size ℝ n where
  bd X a := 0 ≤ a ∧ Continuous X ∧ ∀ ψ : EuclideanSpace ℂ n,
    eLpNorm (fun v => act (X v) ψ) 2 rateMeasure ≤ ENNReal.ofReal (a * ‖ψ‖)
  nonneg h := h.1
  mono h hac := ⟨h.1.trans hac, h.2.1, fun ψ => (h.2.2 ψ).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hac (norm_nonneg _)))⟩
  add {X Y a c} h h' := ⟨add_nonneg h.1 h'.1, h.2.1.add h'.2.1, fun ψ => by
    have e : (fun v => act (X v + Y v) ψ) = (fun v => act (X v) ψ) + fun v => act (Y v) ψ := by
      funext v; exact act_add _ _ _
    rw [e, add_mul, ENNReal.ofReal_add (mul_nonneg h.1 (norm_nonneg _)) (mul_nonneg h'.1 (norm_nonneg _))]
    exact (eLpNorm_add_le (continuous_act h.2.1 ψ).aestronglyMeasurable
      (continuous_act h'.2.1 ψ).aestronglyMeasurable one_le_two).trans (add_le_add (h.2.2 ψ) (h'.2.2 ψ))⟩
  conj {X a} A C h := ⟨mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h.1,
    (continuous_const.mul h.2.1).mul continuous_const, fun ψ => by
      have h₁ : eLpNorm (fun v => act (A * X v * C) ψ) 2 rateMeasure ≤
          ENNReal.ofReal ‖A‖ * eLpNorm (fun v => act (X v) (act C ψ)) 2 rateMeasure :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Filter.Eventually.of_forall fun v => by
          rw [act_mul, act_mul]; exact norm_act_le A _) 2
      refine h₁.trans ((mul_le_mul_right (h.2.2 _) _).trans ?_)
      rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖A‖ * (a * ‖act C ψ‖) ≤ ‖A‖ * (a * (‖C‖ * ‖ψ‖)) := by
            have := h.1
            gcongr
            exact norm_act_le C ψ
        _ = _ := by ring⟩

variable (n) in
/-- **The second norm of (48)**, up to `θ`: the first norm of the adjoints. -/
def rightSize : Size ℝ n where
  bd X a := (leftSize n).bd (fun v => (X v)ᴴ) a
  nonneg h := (leftSize n).nonneg h
  mono h hac := (leftSize n).mono h hac
  add h h' := (leftSize n).congr ((leftSize n).add h h') fun v => conjTranspose_add _ _
  conj {X a} A C h := by
    have h₁ := (leftSize n).conj Cᴴ Aᴴ h
    rw [l2_opNorm_conjTranspose, l2_opNorm_conjTranspose, mul_comm ‖C‖] at h₁
    refine (leftSize n).congr h₁ fun v => ?_
    rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc]

variable (n) in
/-- The operator norm of a single matrix. -/
def opSize : Size Unit n where
  bd X a := ‖X ()‖ ≤ a
  nonneg h := (norm_nonneg _).trans h
  mono h hac := h.trans hac
  add h h' := (norm_add_le _ _).trans (add_le_add h h')
  conj {X a} A C h := by
    calc ‖A * X () * C‖ ≤ ‖A‖ * ‖X ()‖ * ‖C‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖A‖ * a * ‖C‖ := by gcongr
      _ = _ := by ring

/-- The first norm from an integral over all `v` without the weight `γ ≤ 1`. -/
theorem leftSize_of_integral {X : ℝ → Matrix n n ℂ} (hX : Continuous X) {a : ℝ} (ha : 0 ≤ a)
    (hi : ∀ ψ : EuclideanSpace ℂ n, Integrable fun v => ‖act (X v) ψ‖ ^ 2)
    (h : ∀ ψ : EuclideanSpace ℂ n, ∫ v, ‖act (X v) ψ‖ ^ 2 ≤ a ^ 2 * ‖ψ‖ ^ 2) : (leftSize n).bd X a := by
  refine ⟨ha, hX, fun ψ => (eLpNorm_mono_measure _ rateMeasure_le).trans ?_⟩
  have hm : MemLp (fun v => act (X v) ψ) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (continuous_act hX ψ).aestronglyMeasurable).mpr (hi ψ)
  rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg ha (norm_nonneg _), (h ψ).trans_eq (by ring)⟩

/-- **From the size to the matrix integral.** -/
theorem gram_of_leftSize {X : ℝ → Matrix n n ℂ} {a : ℝ} (h : (leftSize n).bd X a) :
    Integrable (fun v => (metroRate v : ℂ) • ((X v)ᴴ * X v)) ∧
      ‖∫ v, (metroRate v : ℂ) • ((X v)ᴴ * X v)‖ ≤ a ^ 2 := by
  obtain ⟨ha, hX, h⟩ := h
  -- the quadratic forms
  have key : ∀ ψ : EuclideanSpace ℂ n, Integrable (fun v => metroRate v * ‖act (X v) ψ‖ ^ 2) ∧
      ∫ v, metroRate v * ‖act (X v) ψ‖ ^ 2 ≤ a ^ 2 * ‖ψ‖ ^ 2 := fun ψ => by
    have hm : MemLp (fun v => act (X v) ψ) 2 rateMeasure :=
      ⟨(continuous_act hX ψ).aestronglyMeasurable, (h ψ).trans_lt ENNReal.ofReal_lt_top⟩
    have hi : Integrable (fun v => ‖act (X v) ψ‖ ^ 2) rateMeasure :=
      (memLp_two_iff_integrable_sq_norm (continuous_act hX ψ).aestronglyMeasurable).mp hm
    have e : ∀ v, (metroRate v).toNNReal • ‖act (X v) ψ‖ ^ 2 = metroRate v * ‖act (X v) ψ‖ ^ 2 := fun v => by
      rw [NNReal.smul_def, Real.coe_toNNReal _ (ThermalForms.metroRate_pos v).le, smul_eq_mul]
    have h₁ := h ψ
    rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha (norm_nonneg _))] at h₁
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h₁
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_le_iff] at h₁
    rw [rateMeasure] at hi h₁
    rw [integrable_withDensity_iff_integrable_smul measurable_rate] at hi
    rw [integral_withDensity_eq_integral_smul measurable_rate] at h₁
    simp only [e] at hi h₁
    exact ⟨hi, h₁.2.trans_eq (by ring)⟩
  have hc : Continuous fun v => (metroRate v : ℂ) • ((X v)ᴴ * X v) :=
    (Complex.continuous_ofReal.comp ThermalForms.continuous_metroRate).smul (hX.matrix_conjTranspose.mul hX)
  have hint : Integrable fun v => (metroRate v : ℂ) • ((X v)ᴴ * X v) := by
    -- the norm is bounded by the sum over the unit vectors
    have h₁ : Integrable fun v => Fintype.card n *
        ∑ i, metroRate v * ‖act (X v) (EuclideanSpace.single i 1)‖ ^ 2 :=
      (integrable_finset_sum _ fun i _ => (key _).1).const_mul _
    refine h₁.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    have h₂ := (ThermalForms.metroRate_pos v).le
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₂, l2_opNorm_conjTranspose_mul_self,
      ← sq, ← mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_sq_le_sum (X v)) h₂
  refine ⟨hint, ?_⟩
  set M := ∫ v, (metroRate v : ℂ) • ((X v)ᴴ * X v) with hM
  have hform : ∀ ψ : EuclideanSpace ℂ n, star (WithLp.ofLp ψ) ⬝ᵥ (M *ᵥ WithLp.ofLp ψ) =
      ((∫ v, metroRate v * ‖act (X v) ψ‖ ^ 2 : ℝ) : ℂ) := fun ψ => by
    let F : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun Z => star (WithLp.ofLp ψ) ⬝ᵥ (Z *ᵥ WithLp.ofLp ψ)
        map_add' := fun Z W => by rw [add_mulVec, dotProduct_add]
        map_smul' := fun c Z => by rw [smul_mulVec, dotProduct_smul]; rfl }
    have h₁ : F M = ∫ v, F ((metroRate v : ℂ) • ((X v)ᴴ * X v)) := (F.integral_comp_comm hint).symm
    refine h₁.trans (Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_))
      integral_complex_ofReal)
    change star (WithLp.ofLp ψ) ⬝ᵥ (((metroRate v : ℂ) • ((X v)ᴴ * X v)) *ᵥ WithLp.ofLp ψ) = _
    rw [smul_mulVec, dotProduct_smul, ← norm_act_sq, Complex.ofReal_mul]
    rfl
  have hMh : M.IsHermitian := by
    let S : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun Z => Zᴴ
        map_add' := conjTranspose_add
        map_smul' := fun r Z => by
          ext i j
          simp only [conjTranspose_apply, Matrix.smul_apply, RingHom.id_apply, star_smul, star_trivial] }
    have h₁ : S M = ∫ v, S ((metroRate v : ℂ) • ((X v)ᴴ * X v)) := (S.integral_comp_comm hint).symm
    refine h₁.trans (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_))
    change ((metroRate v : ℂ) • ((X v)ᴴ * X v))ᴴ = _
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_ofReal]
  have hpos : M.PosSemidef := .of_dotProduct_mulVec_nonneg hMh fun x => by
    have h₁ := hform (WithLp.toLp 2 x)
    rw [WithLp.ofLp_toLp] at h₁
    rw [h₁]
    exact Complex.zero_le_real.mpr (integral_nonneg fun v => mul_nonneg (ThermalForms.metroRate_pos v).le
      (sq_nonneg _))
  have hpos' : (((a ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - M).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · refine IsHermitian.sub ?_ hMh
      rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    · have h₁ := hform (WithLp.toLp 2 x)
      have h₂ := (key (WithLp.toLp 2 x)).2
      rw [WithLp.ofLp_toLp] at h₁
      rw [sub_mulVec, dotProduct_sub, h₁, smul_mulVec, one_mulVec, dotProduct_smul]
      have h₃ : star x ⬝ᵥ x = ((‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) := by
        have h₄ := norm_act_sq (1 : Matrix n n ℂ) (WithLp.toLp 2 x)
        have h₅ : act (1 : Matrix n n ℂ) (WithLp.toLp 2 x) = WithLp.toLp 2 x := by
          rw [act, map_one]; rfl
        rw [h₅, conjTranspose_one, Matrix.one_mul, one_mulVec] at h₄
        exact h₄.symm
      rw [h₃, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      exact Complex.zero_le_real.mpr (sub_nonneg.mpr h₂)
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim M 0, norm_zero]; exact sq_nonneg a
  · refine (Gibbs.psd_norm_mono hpos hpos').trans_eq ?_
    rw [norm_smul, CStarRing.norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg a)]

/-- **From the two sizes to the bounds (48).** -/
theorem filterBound_of_sizes [Nonempty n] {D : Gibbs.Energy n} {B : ℝ → Matrix n n ℂ} {η : ℝ}
    (h₁ : (leftSize n).bd B η) (h₂ : (rightSize n).bd (fun v => theta D (B v)) η) : FilterBound D B η := by
  obtain ⟨a₁, a₂⟩ := gram_of_leftSize h₁
  obtain ⟨b₁, b₂⟩ := gram_of_leftSize (X := fun v => (theta D (B v))ᴴ) h₂
  simp only [conjTranspose_conjTranspose] at b₁ b₂
  exact ⟨a₁, b₁, a₂, b₂⟩

end Sizes

/-! ### Filters of two energies with similar evolutions -/

section Compare
variable {n : Type*} [Fintype n] [DecidableEq n] (D D' : Gibbs.Energy n) (A : Matrix n n ℂ)

/-- **The hypothesis.** The two evolutions of `A` differ by at most `η ‖A‖`, except at times with `t² > τ`. -/
def Near (η τ : ℝ) : Prop := ∀ t : ℝ, ‖GibbsDepth.evo D.mat t A - GibbsDepth.evo D'.mat t A‖ ≤
  ‖A‖ * (η + 2 * Real.exp ((t ^ 2 - τ) / 2))

/-- The error of a filter. -/
def filterErr (η τ : ℝ) : ℝ := 2 * η + 4 * Real.exp (-τ / 2)

theorem norm_evo_mat (t : ℝ) : ‖GibbsDepth.evo D.mat t A‖ = ‖A‖ := GibbsDepth.norm_evo D.hermitian t A

/-! #### Weights -/

theorem integral_timeWeight : ∫ t, timeWeight t = 1 := by
  have h : ∫ t, timeWeight t = √(2 / Real.pi) * ∫ t : ℝ, Real.exp (-2 * t ^ 2) := integral_const_mul _ _
  rw [h, integral_gaussian, ← Real.sqrt_mul (by positivity),
    show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp, Real.sqrt_one]

theorem timeWeight_mul_exp (t τ : ℝ) :
    timeWeight t * Real.exp (t ^ 2 - τ) = √(2 / Real.pi) * Real.exp (-τ) * Real.exp (-1 * t ^ 2) := by
  rw [timeWeight, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem integrable_timeWeight_mul_exp (τ : ℝ) : Integrable fun t => timeWeight t * Real.exp (t ^ 2 - τ) := by
  simp only [timeWeight_mul_exp]
  exact (integrable_exp_neg_mul_sq one_pos).const_mul _

theorem integral_timeWeight_mul_exp (τ : ℝ) :
    ∫ t, timeWeight t * Real.exp (t ^ 2 - τ) = √2 * Real.exp (-τ) := by
  simp only [timeWeight_mul_exp]
  refine (integral_const_mul _ _).trans ?_
  rw [integral_gaussian, div_one, mul_right_comm, ← Real.sqrt_mul (by positivity),
    div_mul_cancel₀ _ Real.pi_pos.ne']

/-! #### The first norm for the jumps -/

variable {A D D'}

/-- **Plancherel for the filtered jumps of two energies.** -/
theorem integral_jump_sub (D D' : Gibbs.Energy n) (A A' : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) :
    Integrable (fun v => ‖act (jumpAt D A v - jumpAt D' A' v) ψ‖ ^ 2) ∧
      Integrable (fun t => timeWeight t *
        ‖act (GibbsDepth.evo D.mat t A - GibbsDepth.evo D'.mat t A') ψ‖ ^ 2) ∧
      ∫ v, ‖act (jumpAt D A v - jumpAt D' A' v) ψ‖ ^ 2 =
        ∫ t, timeWeight t * ‖act (GibbsDepth.evo D.mat t A - GibbsDepth.evo D'.mat t A') ψ‖ ^ 2 := by
  let ω : (n × n) ⊕ (n × n) → ℝ := Sum.elim (bohr D) (bohr D')
  let c : (n × n) ⊕ (n × n) → EuclideanSpace ℂ n :=
    Sum.elim (fun x => act (component D A x) ψ) fun x => -act (component D' A' x) ψ
  have e : ∀ f : ℝ → ℂ, act (mult D f A - mult D' f A') ψ = ∑ a, f (ω a) • c a := fun f => by
    rw [act_sub, mult_eq_sum, mult_eq_sum, act_sum, act_sum, Fintype.sum_sum_type, sub_eq_add_neg,
      ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun x _ => act_smul _ _ _
    · exact sum_congr rfl fun x _ => by rw [act_smul, ← smul_neg]; rfl
  have e₁ : ∀ v, act (jumpAt D A v - jumpAt D' A' v) ψ = ∑ a, (gaussAmp (v - ω a) : ℂ) • c a := fun v => by
    rw [jumpAt_eq_mult, jumpAt_eq_mult]; exact e fun ω => (gaussAmp (v - ω) : ℂ)
  have e₂ : ∀ t : ℝ, act (GibbsDepth.evo D.mat t A - GibbsDepth.evo D'.mat t A') ψ =
      ∑ a, Complex.exp (Complex.I * ω a * t) • c a := fun t => by
    rw [evo_eq_mult, evo_eq_mult]; exact e fun ω => Complex.exp (Complex.I * ω * t)
  simp only [e₁, e₂]
  exact plancherel ω c

theorem jump_left_sub (hA : ‖A‖ ≤ 1) {η τ : ℝ} (hη : 0 ≤ η) (h : Near D D' A η τ) :
    (leftSize n).bd (fun v => jumpAt D A v - jumpAt D' A v) (filterErr η τ) := by
  have hE := Real.exp_pos (-τ / 2)
  have hc : Continuous fun v => jumpAt D A v - jumpAt D' A v :=
    (ThermalForms.continuous_jumpAt D A).sub (ThermalForms.continuous_jumpAt D' A)
  refine leftSize_of_integral hc (by unfold filterErr; positivity) (fun ψ => (integral_jump_sub D D' A A ψ).1)
    fun ψ => ?_
  obtain ⟨-, h₁, h₂⟩ := integral_jump_sub D D' A A ψ
  rw [h₂]
  have hi : Integrable fun t => (2 * η ^ 2 * timeWeight t +
      8 * (timeWeight t * Real.exp (t ^ 2 - τ))) * ‖ψ‖ ^ 2 :=
    ((integrable_timeWeight.const_mul _).add ((integrable_timeWeight_mul_exp τ).const_mul _)).mul_const _
  refine (integral_mono h₁ hi fun t => ?_).trans ?_
  · -- the pointwise bound
    have h₃ : ‖act (GibbsDepth.evo D.mat t A - GibbsDepth.evo D'.mat t A) ψ‖ ≤
        (η + 2 * Real.exp ((t ^ 2 - τ) / 2)) * ‖ψ‖ := by
      refine (norm_act_le _ _).trans (mul_le_mul_of_nonneg_right ((h t).trans ?_) (norm_nonneg _))
      exact mul_le_of_le_one_left (by positivity) hA
    have h₄ : (η + 2 * Real.exp ((t ^ 2 - τ) / 2)) ^ 2 ≤ 2 * η ^ 2 + 8 * Real.exp (t ^ 2 - τ) := by
      have h₅ : Real.exp (t ^ 2 - τ) = Real.exp ((t ^ 2 - τ) / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h₅]
      nlinarith [sq_nonneg (η - 2 * Real.exp ((t ^ 2 - τ) / 2))]
    have h₅ := timeWeight_nonneg t
    calc timeWeight t * ‖act (GibbsDepth.evo D.mat t A - GibbsDepth.evo D'.mat t A) ψ‖ ^ 2
        ≤ timeWeight t * ((η + 2 * Real.exp ((t ^ 2 - τ) / 2)) * ‖ψ‖) ^ 2 := by gcongr
      _ = timeWeight t * ((η + 2 * Real.exp ((t ^ 2 - τ) / 2)) ^ 2 * ‖ψ‖ ^ 2) := by rw [mul_pow]
      _ ≤ timeWeight t * ((2 * η ^ 2 + 8 * Real.exp (t ^ 2 - τ)) * ‖ψ‖ ^ 2) := by gcongr
      _ = _ := by ring
  · rw [integral_mul_const, integral_add (integrable_timeWeight.const_mul _)
      ((integrable_timeWeight_mul_exp τ).const_mul _), integral_const_mul, integral_const_mul,
      integral_timeWeight, integral_timeWeight_mul_exp]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h₅ : Real.exp (-τ) = Real.exp (-τ / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h₆ : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [h₅, filterErr]
    nlinarith [mul_nonneg hη hE.le, mul_le_mul_of_nonneg_right h₆ (sq_nonneg (Real.exp (-τ / 2))),
      sq_nonneg η]

/-- The first norm of the filtered jumps. -/
theorem jump_left (D : Gibbs.Energy n) (hA : ‖A‖ ≤ 1) : (leftSize n).bd (jumpAt D A) 1 := by
  have e : ∀ v, jumpAt D A v - jumpAt D 0 v = jumpAt D A v := fun v => by
    have : jumpAt D (0 : Matrix n n ℂ) v = 0 := ThermalForms.basis_ext D fun i j => by
      rw [ThermalForms.jumpAt_basis, D.toBasis_zero, Matrix.zero_apply, mul_zero]
    rw [this, sub_zero]
  have key := integral_jump_sub D D A 0
  simp only [e, GibbsDepth.evo_map_zero, sub_zero] at key
  refine leftSize_of_integral (ThermalForms.continuous_jumpAt D A) zero_le_one (fun ψ => (key ψ).1)
    fun ψ => ?_
  obtain ⟨-, h₁, h₂⟩ := key ψ
  rw [h₂]
  refine (integral_mono h₁ (integrable_timeWeight.mul_const (‖ψ‖ ^ 2)) fun t => ?_).trans ?_
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (timeWeight_nonneg t)
    refine (norm_act_le _ _).trans ?_
    rw [norm_evo_mat]
    exact mul_le_of_le_one_left (norm_nonneg _) hA
  · rw [integral_mul_const, integral_timeWeight, one_pow]

/-! #### The second norm for the jumps -/

/-- **The reflection `v ↦ -1 - v`** in Eq. (10) preserves the first norm. -/
theorem leftSize_reflect {X : ℝ → Matrix n n ℂ} {a : ℝ} (h : (leftSize n).bd X a) :
    (leftSize n).bd (fun v => (Real.exp (v / 2 + 1 / 4) : ℂ) • X (-1 - v)) a := by
  obtain ⟨ha, hX, h⟩ := h
  have hc : Continuous fun v => (Real.exp (v / 2 + 1 / 4) : ℂ) • X (-1 - v) :=
    (Complex.continuous_ofReal.comp (by fun_prop)).smul (hX.comp (by fun_prop))
  refine ⟨ha, hc, fun ψ => (le_of_eq ?_).trans (h ψ)⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  have hm : ∀ Y : ℝ → Matrix n n ℂ, Continuous Y → Measurable fun v => ‖act (Y v) ψ‖ₑ ^ (2 : ℝ≥0∞).toReal :=
    fun Y hY => ((continuous_act hY ψ).enorm.measurable).pow_const _
  have hr : Measurable fun v => ((metroRate v).toNNReal : ℝ≥0∞) := measurable_rate.coe_nnreal_ennreal
  rw [rateMeasure, lintegral_withDensity_eq_lintegral_mul _ hr (hm _ hc),
    lintegral_withDensity_eq_lintegral_mul _ hr (hm _ hX),
    ← lintegral_sub_left_eq_self (fun v => ((fun v => ((metroRate v).toNNReal : ℝ≥0∞)) *
      fun v => ‖act (X v) ψ‖ₑ ^ (2 : ℝ≥0∞).toReal) v) (-1)]
  refine lintegral_congr fun v => ?_
  simp only [Pi.mul_apply, ENNReal.toReal_ofNat]
  rw [act_smul, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← mul_assoc]
  congr 1
  have h₁ : ‖((Real.exp (v / 2 + 1 / 4) : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (v + 1 / 2)) := by
    rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le zero_le_two, Real.rpow_two, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [h₁, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (ThermalForms.metroRate_pos _).le,
    Real.coe_toNNReal _ (ThermalForms.metroRate_pos _).le,
    ← ENNReal.ofReal_mul (ThermalForms.metroRate_pos _).le, metroRate_reflect]

variable [Nonempty n]

/-- **The second norm follows from the first one** by Eq. (10). -/
theorem jump_right_sub (hAh : A.IsHermitian) (hA : ‖A‖ ≤ 1) {η τ : ℝ} (hη : 0 ≤ η) (h : Near D D' A η τ) :
    (rightSize n).bd (fun v => theta D (jumpAt D A v) - theta D' (jumpAt D' A v)) (filterErr η τ) := by
  refine (leftSize n).congr (leftSize_reflect (jump_left_sub hA hη h)) fun v => ?_
  simp only
  rw [theta_jumpAt D hAh, theta_jumpAt D' hAh, ← smul_sub, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal]

theorem jump_right (D : Gibbs.Energy n) (hAh : A.IsHermitian) (hA : ‖A‖ ≤ 1) :
    (rightSize n).bd (fun v => theta D (jumpAt D A v)) 1 := by
  refine (leftSize n).congr (leftSize_reflect (jump_left D hA)) fun v => ?_
  beta_reduce
  rw [theta_jumpAt D hAh, conjTranspose_smul, conjTranspose_conjTranspose, Complex.star_def,
    Complex.conj_ofReal]

end Compare

section Energy
variable {n : Type*} [Fintype n] [DecidableEq n] (D D' : Gibbs.Energy n) (A : Matrix n n ℂ)

theorem energyPart_eq_mult :
    energyPart D A = mult D (fun ω => ∫ u : ℝ, energyKer u * Complex.exp (Complex.I * ω * u)) A := by
  simp only [energyKer_transform]; rfl

theorem theta_energyPart_eq_mult [Nonempty n] : theta D (energyPart D A) =
    mult D (fun ω => ∫ u : ℝ, shiftedKer u * Complex.exp (Complex.I * ω * u)) A := by
  simp only [shiftedKer_transform]
  rw [theta_eq_mult]
  exact mult_mult D (fun ω => (Real.exp (ω / 2) : ℂ)) (fun ω => (Real.exp (-ω ^ 2 / 4) : ℂ)) A

/-- The filtered terms sum to the energy, since the energy commutes with itself. -/
theorem sum_energyPart {κ : Type*} (s : Finset κ) (h : κ → Matrix n n ℂ) (hs : ∑ k ∈ s, h k = D.mat) :
    ∑ k ∈ s, energyPart D (h k) = D.mat := by
  have e : ∀ B : Matrix n n ℂ, energyPart D B = mult D (fun ω => (Real.exp (-ω ^ 2 / 4) : ℂ)) B :=
    fun _ => rfl
  have h₁ : ∑ k ∈ s, energyPart D (h k) = energyPart D D.mat := by
    rw [← hs]
    refine ThermalForms.basis_ext D fun i j => ?_
    have h₂ : ∀ f : κ → Matrix n n ℂ,
        D.toBasis (∑ k ∈ s, f k) i j = ∑ k ∈ s, D.toBasis (f k) i j := fun f => by
      change ThermalForms.entryL D i j _ = _
      rw [map_sum]; rfl
    rw [h₂, e, mult_basis, h₂, mul_sum]
    exact sum_congr rfl fun k _ => by rw [e, mult_basis]
  rw [h₁]
  have h₃ : D.toBasis D.mat = diagonal fun i => (D.E i : ℂ) := D.to_from _
  refine ThermalForms.basis_ext D fun i j => ?_
  rw [e, mult_basis, h₃]
  by_cases hij : i = j
  · subst hij
    rw [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, one_mul]
  · rw [diagonal_apply_ne _ hij, mul_zero]

theorem energyPart_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) : (energyPart D A).IsHermitian := by
  refine ThermalForms.basis_ext D fun i j => ?_
  have h := (D.toBasis_hermitian hA).apply i j
  rw [D.toBasis_star, conjTranspose_apply]
  change star (D.toBasis (mult D (fun ω => (Real.exp (-ω ^ 2 / 4) : ℂ)) A) j i) =
    D.toBasis (mult D (fun ω => (Real.exp (-ω ^ 2 / 4) : ℂ)) A) i j
  rw [mult_basis, mult_basis, StarMul.star_mul, h, mul_comm, Complex.star_def, Complex.conj_ofReal,
    ← neg_sub (D.E i), neg_sq]

/-! #### The norms -/

theorem norm_energyKer (u : ℝ) : ‖energyKer u‖ = (√Real.pi)⁻¹ * Real.exp (-1 * u ^ 2) := by
  rw [energyKer, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), neg_one_mul]

theorem integral_norm_energyKer : ∫ u, ‖energyKer u‖ = 1 := by
  simp only [norm_energyKer]
  refine (integral_const_mul _ _).trans ?_
  rw [integral_gaussian, div_one, inv_mul_cancel₀ sqrt_pi_ne]

theorem norm_energyKer_mul_exp (u τ : ℝ) : ‖energyKer u‖ * Real.exp ((u ^ 2 - τ) / 2) =
    (√Real.pi)⁻¹ * Real.exp (-τ / 2) * Real.exp (-(1 / 2) * u ^ 2) := by
  rw [norm_energyKer, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem integrable_norm_energyKer_mul_exp (τ : ℝ) :
    Integrable fun u => ‖energyKer u‖ * Real.exp ((u ^ 2 - τ) / 2) := by
  simp only [norm_energyKer_mul_exp]
  exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _

theorem integral_norm_energyKer_mul_exp (τ : ℝ) :
    ∫ u, ‖energyKer u‖ * Real.exp ((u ^ 2 - τ) / 2) = √2 * Real.exp (-τ / 2) := by
  simp only [norm_energyKer_mul_exp]
  refine (integral_const_mul _ _).trans ?_
  rw [integral_gaussian, show Real.pi / (1 / 2) = 2 * Real.pi by ring, Real.sqrt_mul zero_le_two]
  field_simp [sqrt_pi_ne]

theorem integral_energy_bound (c η τ : ℝ) :
    Integrable (fun u => ‖energyKer u‖ * (c * (η + 2 * Real.exp ((u ^ 2 - τ) / 2)))) ∧
      ∫ u, ‖energyKer u‖ * (c * (η + 2 * Real.exp ((u ^ 2 - τ) / 2))) =
        c * (η + 2 * (√2 * Real.exp (-τ / 2))) := by
  have e : (fun u => ‖energyKer u‖ * (c * (η + 2 * Real.exp ((u ^ 2 - τ) / 2)))) = fun u =>
      c * η * ‖energyKer u‖ + c * 2 * (‖energyKer u‖ * Real.exp ((u ^ 2 - τ) / 2)) := by funext u; ring
  have h₁ : Integrable fun u => c * η * ‖energyKer u‖ := integrable_energyKer.norm.const_mul _
  have h₂ : Integrable fun u => c * 2 * (‖energyKer u‖ * Real.exp ((u ^ 2 - τ) / 2)) :=
    (integrable_norm_energyKer_mul_exp τ).const_mul _
  rw [e]
  refine ⟨h₁.add h₂, ?_⟩
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, integral_norm_energyKer,
    integral_norm_energyKer_mul_exp]
  ring

variable {D D' A}

theorem energy_bound_le {c η τ : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η) :
    c * (η + 2 * (√2 * Real.exp (-τ / 2))) ≤ c * filterErr η τ := by
  have hE := Real.exp_pos (-τ / 2)
  have h₆ : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [filterErr]
  nlinarith [mul_le_mul_of_nonneg_right h₆ hE.le]

theorem energy_sub_le {η τ : ℝ} (hη : 0 ≤ η) (h : Near D D' A η τ) :
    ‖energyPart D A - energyPart D' A‖ ≤ ‖A‖ * filterErr η τ := by
  obtain ⟨h₁, h₂⟩ := integral_energy_bound ‖A‖ η τ
  rw [energyPart_eq_mult, energyPart_eq_mult]
  exact ((norm_mult_sub_le D D' integrable_energyKer A h h₁).trans h₂.le).trans
    (energy_bound_le (norm_nonneg _) hη)

theorem theta_energy_sub_le [Nonempty n] {η τ : ℝ} (hη : 0 ≤ η) (h : Near D D' A η τ) :
    ‖theta D (energyPart D A) - theta D' (energyPart D' A)‖ ≤ Real.exp (1 / 4) * (‖A‖ * filterErr η τ) := by
  obtain ⟨h₁, h₂⟩ := integral_energy_bound ‖A‖ η τ
  have e : (fun u => ‖shiftedKer u‖ * (‖A‖ * (η + 2 * Real.exp ((u ^ 2 - τ) / 2)))) = fun u =>
      Real.exp (1 / 4) * (‖energyKer u‖ * (‖A‖ * (η + 2 * Real.exp ((u ^ 2 - τ) / 2)))) := by
    funext u; rw [norm_shiftedKer]; ring
  have h₃ := norm_mult_sub_le D D' integrable_shiftedKer A h (by rw [e]; exact h₁.const_mul _)
  rw [e, integral_const_mul, h₂] at h₃
  rw [theta_energyPart_eq_mult, theta_energyPart_eq_mult]
  exact h₃.trans (mul_le_mul_of_nonneg_left (energy_bound_le (norm_nonneg _) hη) (Real.exp_pos _).le)

theorem norm_energyPart_le (D : Gibbs.Energy n) (A : Matrix n n ℂ) : ‖energyPart D A‖ ≤ ‖A‖ := by
  obtain ⟨h₁, h₂⟩ := mult_eq_integral D integrable_energyKer A
  rw [energyPart_eq_mult, h₁]
  refine (norm_integral_le_of_norm_le (integrable_energyKer.norm.mul_const ‖A‖)
    (Filter.Eventually.of_forall fun u => ?_)).trans_eq ?_
  · rw [norm_smul, norm_evo_mat]
  · rw [integral_mul_const, integral_norm_energyKer, one_mul]

theorem norm_theta_energyPart_le [Nonempty n] (D : Gibbs.Energy n) (A : Matrix n n ℂ) :
    ‖theta D (energyPart D A)‖ ≤ Real.exp (1 / 4) * ‖A‖ := by
  obtain ⟨h₁, h₂⟩ := mult_eq_integral D integrable_shiftedKer A
  rw [theta_energyPart_eq_mult, h₁]
  refine (norm_integral_le_of_norm_le (integrable_shiftedKer.norm.mul_const ‖A‖)
    (Filter.Eventually.of_forall fun u => ?_)).trans_eq ?_
  · rw [norm_smul, norm_evo_mat]
  · rw [integral_mul_const]
    simp only [norm_shiftedKer]
    rw [integral_const_mul, integral_norm_energyKer, mul_one]

end Energy

/-! ### Supports of filters -/

section Supports
open GibbsDepth
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {W : Finset V}

theorem supportedOn_integral {f : ℝ → Op V q} (hf : Integrable f) (h : ∀ u, SupportedOn W (f u)) :
    SupportedOn W (∫ u, f u) := by
  have e : ∀ i j, (∫ u, f u) i j = ∫ u, f u i j := fun i j => by
    let F : Op V q →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun Z => Z i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (F.integral_comp_comm hf).symm
  constructor
  · intro i j hij
    rw [e]
    simp only [(h _).zero i j hij, integral_zero]
  · intro i j i' j' h₁ h₂ h₃ h₄
    rw [e, e]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => (h u).same i j i' j' h₁ h₂ h₃ h₄)

variable {D : Gibbs.Energy (Word V q)} {A : Op V q}

theorem supportedOn_mult {g : ℝ → ℂ} (hg : Integrable g) (hD : SupportedOn W D.mat) (hA : SupportedOn W A) :
    SupportedOn W (mult D (fun ω => ∫ u : ℝ, g u * Complex.exp (Complex.I * ω * u)) A) := by
  obtain ⟨h₁, h₂⟩ := mult_eq_integral D hg A
  rw [h₁]
  exact supportedOn_integral h₂ fun u => (WeightedEvolution.supportedOn_evo hD hA u).smul _

/-- The weight of the filtered jump. -/
def jumpKer (v u : ℝ) : ℂ :=
  (((√(√(2 * Real.pi)))⁻¹ : ℝ) : ℂ) * (energyKer u * Complex.exp (-Complex.I * v * u))

theorem integrable_jumpKer (v : ℝ) : Integrable (jumpKer v) := by
  have h := (integrable_phase integrable_energyKer (-v)).const_mul (((√(√(2 * Real.pi)))⁻¹ : ℝ) : ℂ)
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [jumpKer]
  congr 3
  push_cast; ring

theorem jumpKer_transform (v ω : ℝ) :
    ∫ u : ℝ, jumpKer v u * Complex.exp (Complex.I * ω * u) = (gaussAmp (v - ω) : ℂ) := by
  have h := energyKer_transform (ω - v)
  calc _ = ∫ u : ℝ, (((√(√(2 * Real.pi)))⁻¹ : ℝ) : ℂ) *
        (energyKer u * Complex.exp (Complex.I * ((ω - v : ℝ) : ℂ) * u)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        simp only [jumpKer]
        rw [show Complex.I * ((ω - v : ℝ) : ℂ) * u = -Complex.I * v * u + Complex.I * ω * u by
          push_cast; ring, Complex.exp_add]
        ring
    _ = _ := by
        refine ((MeasureTheory.integral_const_mul (((√(√(2 * Real.pi)))⁻¹ : ℝ) : ℂ) _).trans
          (congrArg _ h)).trans ?_
        rw [← Complex.ofReal_mul, gaussAmp]
        congr 3; ring

theorem supportedOn_jumpAt (hD : SupportedOn W D.mat) (hA : SupportedOn W A) (v : ℝ) :
    SupportedOn W (jumpAt D A v) := by
  have h := supportedOn_mult (integrable_jumpKer v) hD hA
  simp only [jumpKer_transform] at h
  exact h

theorem supportedOn_theta_jumpAt [Nonempty (Word V q)] (hD : SupportedOn W D.mat) (hA : SupportedOn W A)
    (hAh : A.IsHermitian) (v : ℝ) : SupportedOn W (theta D (jumpAt D A v)) := by
  rw [theta_jumpAt D hAh]
  exact ((supportedOn_jumpAt hD hA _).conjTranspose).smul _

theorem supportedOn_energyPart (hD : SupportedOn W D.mat) (hA : SupportedOn W A) :
    SupportedOn W (energyPart D A) := by
  rw [energyPart_eq_mult]; exact supportedOn_mult integrable_energyKer hD hA

theorem supportedOn_theta_energyPart [Nonempty (Word V q)] (hD : SupportedOn W D.mat) (hA : SupportedOn W A) :
    SupportedOn W (theta D (energyPart D A)) := by
  rw [theta_energyPart_eq_mult]; exact supportedOn_mult integrable_shiftedKer hD hA

end Supports

end LocalFilter

open LocalFilter

section EnergyParts
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Eq. (47)**, the integral over real time. -/
theorem energyPart_eq_integral (D : Gibbs.Energy n) (h : Matrix n n ℂ) : energyPart D h =
    ∫ u : ℝ, (((√Real.pi)⁻¹ * Real.exp (-u ^ 2) : ℝ) : ℂ) • GibbsDepth.evo D.mat u h := by
  rw [energyPart_eq_mult]
  exact (mult_eq_integral D integrable_energyKer h).1

/-- A multiple of the identity is not changed by the filter or by the conjugation. -/
theorem energyPart_smul_one [Nonempty n] (D : Gibbs.Energy n) (z : ℂ) :
    energyPart D (z • (1 : Matrix n n ℂ)) = z • 1 ∧ theta D (z • (1 : Matrix n n ℂ)) = z • 1 := by
  constructor
  · refine ThermalForms.basis_ext D fun i j => ?_
    change D.toBasis (mult D (fun ω => (Real.exp (-ω ^ 2 / 4) : ℂ)) (z • 1)) i j = _
    rw [mult_basis, D.toBasis_smul, D.toBasis_one]
    by_cases hij : i = j
    · subst hij
      rw [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, one_mul]
    · rw [Matrix.smul_apply, one_apply_ne hij, smul_zero, mul_zero]
  · rw [theta, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      mul_eq_one_comm.mp (ThermalForms.root_mul_inv D)]

end EnergyParts

end LocalExpectations
