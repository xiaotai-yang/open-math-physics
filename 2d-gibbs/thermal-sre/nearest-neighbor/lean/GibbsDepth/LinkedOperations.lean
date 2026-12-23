import GibbsDepth.PressureMove
import GibbsDepth.Support
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Proposition 10: linked operations on the two sides of a cut

A cut separates an outside from an inside, so the Hilbert space has the index `o × ι`. Near the cut the
amplitude of the state is `R G`, with a product `R = L_o ⊗ M` and a ratio `G` that acts on both sides. The
outside only sees the weight `Q = Tr_in[(1 ⊗ M† M) G G†]`. The proposition gives invertible matrices `T` and
`D` near the cut with `T R √Q = R G D` exactly. The copy operation `D` is nearly unitary, and the physical
operation `T` is nearly isometric when the inside is in the state `M M†`.

All geometric input is stated as hypotheses. `LinkedData` lists the matrices, `LinkedData.Regular` the
algebraic assumptions and `LinkedBounds` the commutation relations and norm estimates.

The proof follows the paper.

* `LinkedData.Regular.narrow_identity`, Eq. (294): two polar decompositions solve the identity on the
  narrow band.
* `LinkedData.Regular.copy_formula`, Eq. (301): the solution is averaged over `W(t) = S^{-it} (S₀')^{it}`. A
  contour shift by `i` gives the copy operation as an average with the kernel `μ(t + i)`.
* `LinkedBounds.physical_step` and `LinkedBounds.copy_step`: both integrands are nearly constant up to the
  time `T₁`. The doubly exponential tail of the kernels absorbs all norms afterwards.
* `linked_operations`: Proposition 10. The error is `1000 ε (1 + Λ)`.
* `linked_gram`, `linked_weight`: Eqs. (235) and (236).
* `LinkedData.Regular.commute_linked`, `LinkedData.Regular.linked_local`: locality of `T` and `D`.

The last part derives the hypotheses from the estimates that are available in the application:
`quiet_Wo`, `quiet_Wi` for Eq. (302), `commute_narrow` for the two bands, `fixed_of_local`,
`commutator_Y₀_le` and `commutator_W₀_le` for the two polar unitaries, and `relative_weight` for Eq. (298).
-/

noncomputable section
open Matrix Finset MeasureTheory Filter CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

open PolarLog EvoAux

namespace LinkedOperations

/-! ### The kernel on the real line and on the line shifted by `i` -/

theorem cos_ge_half {y : ℝ} (h : |y| ≤ 1) : 1 / 2 ≤ Real.cos y := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := y)
  have h2 : y ^ 2 ≤ 1 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith

/-- The kernel still decays doubly exponentially after a shift by at most `i`, since `cos 1 > 0`. -/
theorem norm_bump_le_half (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    ‖Kernel.bump (x + y * Complex.I)‖ ≤ Real.exp (-(1 / 2) * Real.cosh x) := by
  rw [Kernel.bump, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have e : (-Complex.cosh ((x : ℂ) + y * Complex.I)).re = -(Real.cosh x * Real.cos y) := by
    rw [Complex.neg_re, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    simp [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [e]
  have := mul_le_mul_of_nonneg_left (cos_ge_half hy) (Real.cosh_pos x).le
  linarith

theorem one_add_half_sq_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h1 : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have h2 := Real.cosh_two_mul (x / 2)
    have h3 := Real.cosh_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h2
    linarith
  have h2 : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := by
    rw [← sq_abs (x / 2), ← sq_abs (Real.sinh (x / 2)), Real.abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.self_le_sinh_iff.mpr (abs_nonneg _)) 2
  rw [h1]
  nlinarith

theorem exp_half_cosh_le (x : ℝ) : Real.exp (-(1 / 2) * Real.cosh x) ≤ Real.exp 1 * Real.exp (-|x|) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := one_add_half_sq_le_cosh x
  have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  nlinarith [sq_nonneg (|x| - 2)]

/-- The contour shift by `i` against the kernel, for entire functions bounded on the strip. -/
theorem shift_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {F : ℂ → E}
    (hF : Differentiable ℂ F) {M : ℝ}
    (hb : ∀ x y : ℝ, 0 ≤ y → y ≤ 1 → ‖F (x + y * Complex.I)‖ ≤ M) :
    ∫ t : ℝ, Kernel.bump (t + Complex.I) • F (t + Complex.I) = ∫ t : ℝ, Kernel.bump t • F t := by
  set Φ : ℂ → E := fun z => Kernel.bump (z + (1 / 2 : ℝ) * Complex.I) • F (z + (1 / 2 : ℝ) * Complex.I)
    with hΦ
  have hd : Differentiable ℂ Φ :=
    (Kernel.differentiable_bump.comp (differentiable_id.add_const _)).smul
      (hF.comp (differentiable_id.add_const _))
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 0 le_rfl zero_le_one)
  have h := Strip.strip_shift (Φ := Φ) hd.continuous.continuousOn (fun z _ _ => hd z)
    (C := M * Real.exp 1) (fun z hz _ => by
      have e : z + (1 / 2 : ℝ) * Complex.I = (z.re : ℂ) + ((z.im + 1 / 2 : ℝ) : ℂ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im z]
        push_cast; ring
      obtain ⟨h1, h2⟩ := abs_le.mp hz
      have h3 : |z.im + 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hΦ]
      beta_reduce
      rw [e, norm_smul]
      calc _ ≤ Real.exp (-(1 / 2) * Real.cosh z.re) * M :=
            mul_le_mul (norm_bump_le_half _ h3) (hb _ _ (by linarith) (by linarith)) (norm_nonneg _)
              (Real.exp_pos _).le
        _ ≤ (Real.exp 1 * Real.exp (-|z.re|)) * M :=
            mul_le_mul_of_nonneg_right (exp_half_cosh_le _) hM
        _ = _ := by ring)
  have e1 : ∀ t : ℝ, Φ (t + (1 / 2 : ℝ) * Complex.I) = Kernel.bump (t + Complex.I) • F (t + Complex.I) := by
    intro t
    have : (t : ℂ) + (1 / 2 : ℝ) * Complex.I + (1 / 2 : ℝ) * Complex.I = t + Complex.I := by
      push_cast; ring
    rw [hΦ]; beta_reduce; rw [this]
  have e2 : ∀ t : ℝ, Φ (t + (-(1 / 2) : ℝ) * Complex.I) = Kernel.bump t • F t := by
    intro t
    have : (t : ℂ) + (-(1 / 2) : ℝ) * Complex.I + (1 / 2 : ℝ) * Complex.I = t := by
      push_cast; ring
    rw [hΦ]; beta_reduce; rw [this]
  simp only [e1, e2] at h
  exact h

/-- The normalized kernel `μ(t + i)` on the shifted line, Eq. (301). -/
def nuI (u : ℝ) : ℂ := (Kernel.mass : ℂ)⁻¹ * Kernel.bump (u + Complex.I)

/-- The bound shared by the two kernels of Eqs. (300) and (301). -/
structure Kern (ν : ℝ → ℂ) : Prop where
  cont : Continuous ν
  bound : ∀ u, ‖ν u‖ ≤ Kernel.mass⁻¹ * Real.exp (-(1 / 2) * Real.cosh u)
  one : ∫ u : ℝ, ν u = 1

theorem kern_A : Kern Kernel.nuA where
  cont := Kernel.continuous_nuA
  bound u := by
    refine (Kernel.norm_nuA_le u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (inv_nonneg.mpr Kernel.mass_pos.le))
    have := Real.cosh_pos u
    linarith
  one := by
    have hm : (Kernel.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Kernel.mass_pos.ne'
    simp only [Kernel.nuA]
    rw [← Kernel.const_mul_integral, Kernel.integral_bump, inv_mul_cancel₀ hm]

theorem kern_I : Kern nuI where
  cont := continuous_const.mul (Kernel.differentiable_bump.continuous.comp (by fun_prop))
  bound u := by
    have h := norm_bump_le_half u (y := 1) (by rw [abs_one])
    rw [Complex.ofReal_one, one_mul] at h
    rw [nuI, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Kernel.mass_pos.le]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr Kernel.mass_pos.le)
  one := by
    have hm : (Kernel.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Kernel.mass_pos.ne'
    have h := shift_unit (F := fun _ => (1 : ℂ)) (differentiable_const _) (M := 1)
      (fun _ _ _ _ => by rw [norm_one])
    simp only [smul_eq_mul, mul_one] at h
    simp only [nuI]
    rw [← Kernel.const_mul_integral, h, Kernel.integral_bump, inv_mul_cancel₀ hm]

/-- `∫ e^{-cosh u} du ≥ 2/5`. -/
theorem mass_ge : 2 / 5 ≤ Kernel.mass := by
  have hc : Real.cosh 1 ≤ 8 / 5 := by
    rw [Real.cosh_eq, Real.exp_neg]
    have h1 := Real.exp_one_lt_d9
    have h2 := Real.exp_one_gt_d9
    have h3 : (Real.exp 1)⁻¹ ≤ 2 / 5 := by
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    linarith
  have he : 1 / 5 ≤ Real.exp (-(8 / 5)) := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (Real.exp_pos _)
    have h1 : Real.exp (8 / 5) ^ 5 ≤ 5 ^ 5 := by
      rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * (8 / 5) = ((8 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_nat_mul]
      calc Real.exp 1 ^ 8 ≤ 2.7182818286 ^ 8 :=
            pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 8
        _ ≤ 5 ^ 5 := by norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h1
  have hi : Integrable fun x : ℝ => Real.exp (-Real.cosh x) := by
    refine Kernel.integrable_bump.norm.congr (Eventually.of_forall fun x => ?_)
    simp only [Kernel.bump_real, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  have h1 : ∫ x in Set.Icc (-1 : ℝ) 1, Real.exp (-Real.cosh x) ≤ Kernel.mass :=
    setIntegral_le_integral hi (Eventually.of_forall fun x => (Real.exp_pos _).le)
  have h2 : ∫ _x in Set.Icc (-1 : ℝ) 1, (1 / 5 : ℝ) ≤ ∫ x in Set.Icc (-1 : ℝ) 1, Real.exp (-Real.cosh x) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc ?_
    intro x hx
    refine he.trans (Real.exp_le_exp.mpr (neg_le_neg (le_trans ?_ hc)))
    rw [Real.cosh_le_cosh, abs_one]
    exact abs_le.mpr hx
  refine le_trans ?_ (h2.trans h1)
  rw [setIntegral_const]
  norm_num

/-- The common majorant of both kernels, in the bulk and in the tail. -/
def major (u : ℝ) : ℝ := Kernel.mass⁻¹ * Real.exp (-(1 / 4) * Real.cosh u)

theorem major_nonneg (u : ℝ) : 0 ≤ major u :=
  mul_nonneg (inv_nonneg.mpr Kernel.mass_pos.le) (Real.exp_pos _).le

theorem major_le (u : ℝ) : Real.exp (-(1 / 4) * Real.cosh u) ≤
    Real.exp (-(1 / 4)) * Real.exp (-(1 / 8) * u ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := one_add_half_sq_le_cosh u
  linarith

theorem integrable_major : Integrable major := by
  refine Integrable.const_mul ?_ _
  refine ((integrable_exp_neg_mul_sq (b := 1 / 8) (by norm_num)).const_mul (Real.exp (-(1 / 4)))).mono'
    (by fun_prop) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact major_le u

theorem integral_major_le : ∫ u : ℝ, major u ≤ 10 := by
  have h1 : ∫ u : ℝ, Real.exp (-(1 / 4) * Real.cosh u) ≤ 4 := by
    have hg := (integrable_exp_neg_mul_sq (b := 1 / 8) (by norm_num)).const_mul (Real.exp (-(1 / 4)))
    refine (integral_mono_of_nonneg (Eventually.of_forall fun u => (Real.exp_pos _).le) hg
      (Eventually.of_forall major_le)).trans ?_
    rw [integral_const_mul, integral_gaussian]
    have h2 : √(Real.pi / (1 / 8)) ≤ 4 * Real.exp (1 / 4) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, ← Real.exp_nat_mul]
      have h3 := Real.quadratic_le_exp_of_nonneg (x := ((2 : ℕ) : ℝ) * (1 / 4)) (by norm_num)
      have h4 := Real.pi_lt_d2
      norm_num at h3 ⊢
      linarith
    calc Real.exp (-(1 / 4)) * √(Real.pi / (1 / 8)) ≤ Real.exp (-(1 / 4)) * (4 * Real.exp (1 / 4)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = 4 * (Real.exp (-(1 / 4)) * Real.exp (1 / 4)) := by ring
      _ = 4 := by rw [← Real.exp_add]; norm_num
  have h2 : Kernel.mass⁻¹ ≤ 5 / 2 := by
    rw [inv_le_comm₀ Kernel.mass_pos (by norm_num)]
    exact le_trans (by norm_num) mass_ge
  have h3 : ∫ u : ℝ, major u = Kernel.mass⁻¹ * ∫ u : ℝ, Real.exp (-(1 / 4) * Real.cosh u) :=
    integral_const_mul _ _
  rw [h3]
  calc _ ≤ 5 / 2 * 4 := mul_le_mul h2 h1 (integral_nonneg fun u => (Real.exp_pos _).le) (by norm_num)
    _ = 10 := by norm_num

theorem Kern.integrable {ν : ℝ → ℂ} (h : Kern ν) : Integrable ν := by
  refine integrable_major.mono' h.cont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  refine (h.bound u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (inv_nonneg.mpr Kernel.mass_pos.le))
  have := Real.cosh_pos u
  linarith

/-- A kernel times a quantity that is at most `δ` up to time `T` and at most `M` always. -/
theorem Kern.pointwise {ν : ℝ → ℂ} (h : Kern ν) {T δ M : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    {u g : ℝ} (h1 : |u| ≤ T → g ≤ δ) (h2 : g ≤ M) :
    ‖ν u‖ * g ≤ (δ + M * Real.exp (-(1 / 8) * Real.exp T)) * major u := by
  have hm : 0 ≤ Kernel.mass⁻¹ := inv_nonneg.mpr Kernel.mass_pos.le
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  have hj := major_nonneg u
  have he := Real.exp_pos (-(1 / 8) * Real.exp T)
  rcases le_or_gt |u| T with hu | hu
  · have e1 : ‖ν u‖ ≤ major u := (h.bound u).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hm)
    calc ‖ν u‖ * g ≤ ‖ν u‖ * δ := mul_le_mul_of_nonneg_left (h1 hu) (norm_nonneg _)
      _ ≤ major u * δ := mul_le_mul_of_nonneg_right e1 hδ
      _ = δ * major u := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by have := mul_nonneg hM he.le; linarith) hj
  · have e1 : ‖ν u‖ ≤ Real.exp (-(1 / 8) * Real.exp T) * major u := by
      refine (h.bound u).trans ?_
      rw [major, ← mul_assoc, mul_comm (Real.exp _) Kernel.mass⁻¹, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm
      have h3 : Real.cosh T ≤ Real.cosh u := by
        rw [Real.cosh_le_cosh, abs_of_nonneg hT]; exact hu.le
      have h4 : Real.exp T / 2 ≤ Real.cosh T := by
        rw [Real.cosh_eq]; have := Real.exp_pos (-T); linarith
      linarith
    calc ‖ν u‖ * g ≤ ‖ν u‖ * M := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ Real.exp (-(1 / 8) * Real.exp T) * major u * M := mul_le_mul_of_nonneg_right e1 hM
      _ = M * Real.exp (-(1 / 8) * Real.exp T) * major u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hj

/-- **Averages.** If `f` stays within `δ` of `f₀` up to time `T` and within `M` at all times, so does its
average against one of the two kernels, up to the constant `10` and a doubly exponential tail. -/
theorem Kern.average_sub_le {ν : ℝ → ℂ} (h : Kern ν) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (f₀ : E) {T δ M : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hM : 0 ≤ M) (h1 : ∀ t, |t| ≤ T → ‖f t - f₀‖ ≤ δ) (h2 : ∀ t, ‖f t - f₀‖ ≤ M) :
    Integrable (fun t => ν t • f t) ∧
      ‖(∫ t, ν t • f t) - f₀‖ ≤ 10 * (δ + M * Real.exp (-(1 / 8) * Real.exp T)) := by
  have hj := integrable_major.const_mul (δ + M * Real.exp (-(1 / 8) * Real.exp T))
  have hp : ∀ t, ‖ν t • (f t - f₀)‖ ≤ (δ + M * Real.exp (-(1 / 8) * Real.exp T)) * major t := fun t => by
    rw [norm_smul]
    exact h.pointwise hT hδ hM (h1 t) (h2 t)
  have i1 : Integrable fun t => ν t • (f t - f₀) :=
    hj.mono' (h.cont.smul (hf.sub continuous_const)).aestronglyMeasurable (Eventually.of_forall hp)
  have i2 : Integrable fun t => ν t • f₀ := h.integrable.smul_const f₀
  have e : (fun t => ν t • f t) = fun t => ν t • (f t - f₀) + ν t • f₀ := by
    funext t; rw [← smul_add, sub_add_cancel]
  have i3 : Integrable fun t => ν t • f t := by rw [e]; exact i1.add i2
  refine ⟨i3, ?_⟩
  have e3 : ∫ t, ν t • f₀ = f₀ :=
    (integral_smul_const ν f₀).trans ((congrArg (· • f₀) h.one).trans (one_smul ℂ f₀))
  have e2 : (∫ t, ν t • f t) - f₀ = ∫ t, ν t • (f t - f₀) := by
    rw [e, integral_add i1 i2, e3, add_sub_cancel_right]
  rw [e2]
  refine (norm_integral_le_of_norm_le hj (Eventually.of_forall hp)).trans ?_
  rw [integral_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right integral_major_le (by positivity)

/-! ### Operators on one side of the cut -/

section Kron
variable {o ι : Type*} [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]

/-- `A ↦ A ⊗ 1` as a star homomorphism. -/
def outHom (o ι : Type*) [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι] :
    Matrix o o ℂ →⋆ₐ[ℂ] Matrix (o × ι) (o × ι) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix ι ι ℂ)
  map_one' := one_kronecker_one
  map_mul' A B := by rw [← mul_kronecker_mul, Matrix.one_mul]
  map_zero' := zero_kronecker _
  map_add' A B := add_kronecker _ _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one,
      Algebra.algebraMap_eq_smul_one]
  map_star' A := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

/-- `B ↦ 1 ⊗ B` as a star homomorphism. -/
def innHom (o ι : Type*) [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →⋆ₐ[ℂ] Matrix (o × ι) (o × ι) ℂ where
  toFun B := (1 : Matrix o o ℂ) ⊗ₖ B
  map_one' := one_kronecker_one
  map_mul' A B := by rw [← mul_kronecker_mul, Matrix.one_mul]
  map_zero' := kronecker_zero _
  map_add' A B := kronecker_add _ _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one,
      Algebra.algebraMap_eq_smul_one]
  map_star' A := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

theorem norm_out_le (A : Matrix o o ℂ) : ‖A ⊗ₖ (1 : Matrix ι ι ℂ)‖ ≤ ‖A‖ :=
  norm_starAlgHom_le (outHom o ι) A

theorem norm_inn_le (B : Matrix ι ι ℂ) : ‖(1 : Matrix o o ℂ) ⊗ₖ B‖ ≤ ‖B‖ :=
  norm_starAlgHom_le (innHom o ι) B

theorem norm_out_ge [Nonempty ι] (A : Matrix o o ℂ) : ‖A‖ ≤ ‖A ⊗ₖ (1 : Matrix ι ι ℂ)‖ := by
  obtain ⟨k⟩ := ‹Nonempty ι›
  have e : A = (A ⊗ₖ (1 : Matrix ι ι ℂ)).submatrix (fun x => (x, k)) (fun x => (x, k)) := by
    ext i j; simp [kroneckerMap_apply]
  conv_lhs => rw [e]
  exact norm_submatrix_le _ (fun _ _ h => (Prod.mk.inj h).1) (fun _ _ h => (Prod.mk.inj h).1)

theorem kron_eq (A : Matrix o o ℂ) (B : Matrix ι ι ℂ) :
    A ⊗ₖ B = (A ⊗ₖ (1 : Matrix ι ι ℂ)) * ((1 : Matrix o o ℂ) ⊗ₖ B) := by
  rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem norm_kron_le (A : Matrix o o ℂ) (B : Matrix ι ι ℂ) : ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [kron_eq]
  exact (norm_mul_le _ _).trans (mul_le_mul (norm_out_le A) (norm_inn_le B) (norm_nonneg _) (norm_nonneg _))

omit [DecidableEq o] in
theorem out_mul (A B : Matrix o o ℂ) :
    (A * B) ⊗ₖ (1 : Matrix ι ι ℂ) = (A ⊗ₖ (1 : Matrix ι ι ℂ)) * (B ⊗ₖ (1 : Matrix ι ι ℂ)) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem out_sub (A B : Matrix o o ℂ) :
    (A - B) ⊗ₖ (1 : Matrix ι ι ℂ) = A ⊗ₖ (1 : Matrix ι ι ℂ) - B ⊗ₖ (1 : Matrix ι ι ℂ) :=
  map_sub (outHom o ι) A B

theorem inn_sub (A B : Matrix ι ι ℂ) :
    (1 : Matrix o o ℂ) ⊗ₖ (A - B) = (1 : Matrix o o ℂ) ⊗ₖ A - (1 : Matrix o o ℂ) ⊗ₖ B :=
  map_sub (innHom o ι) A B

omit [Fintype o] [DecidableEq o] [Fintype ι] in
theorem out_adj (A : Matrix o o ℂ) : (A ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ = Aᴴ ⊗ₖ (1 : Matrix ι ι ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one]

omit [Fintype o] [Fintype ι] [DecidableEq ι] in
theorem inn_adj (A : Matrix ι ι ℂ) : ((1 : Matrix o o ℂ) ⊗ₖ A)ᴴ = (1 : Matrix o o ℂ) ⊗ₖ Aᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one]

theorem out_inn_commute (A : Matrix o o ℂ) (B : Matrix ι ι ℂ) :
    Commute (A ⊗ₖ (1 : Matrix ι ι ℂ)) ((1 : Matrix o o ℂ) ⊗ₖ B) := by
  rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

theorem ex_out (c : ℂ) (A : Matrix o o ℂ) :
    ex c (A ⊗ₖ (1 : Matrix ι ι ℂ)) = ex c A ⊗ₖ (1 : Matrix ι ι ℂ) := by
  letI : NormedAlgebra ℚ (Matrix o o ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix (o × ι) (o × ι) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hc : Continuous (outHom o ι) :=
    (outHom o ι).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have h := NormedSpace.map_exp (outHom o ι) hc (c • A)
  rw [map_smul] at h
  exact h.symm

theorem ex_inn (c : ℂ) (B : Matrix ι ι ℂ) :
    ex c ((1 : Matrix o o ℂ) ⊗ₖ B) = (1 : Matrix o o ℂ) ⊗ₖ ex c B := by
  letI : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix (o × ι) (o × ι) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hc : Continuous (innHom o ι) :=
    (innHom o ι).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have h := NormedSpace.map_exp (innHom o ι) hc (c • B)
  rw [map_smul] at h
  exact h.symm

/-- The exponential of a Hamiltonian without interaction across the cut factors, Eq. (292). -/
theorem ex_cut (c : ℂ) (A : Matrix o o ℂ) (B : Matrix ι ι ℂ) :
    ex c (A ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix o o ℂ) ⊗ₖ B) = ex c A ⊗ₖ ex c B := by
  rw [ex, smul_add, Matrix.exp_add_of_commute _ _ (((out_inn_commute A B).smul_left c).smul_right c)]
  change ex c _ * ex c _ = _
  rw [ex_out, ex_inn, ← kron_eq]

omit [Fintype o] [DecidableEq o] [Fintype ι] in
theorem isHermitian_out {A : Matrix o o ℂ} (h : A.IsHermitian) :
    (A ⊗ₖ (1 : Matrix ι ι ℂ)).IsHermitian := by rw [IsHermitian, out_adj, h.eq]

omit [Fintype o] [Fintype ι] [DecidableEq ι] in
theorem isHermitian_inn {B : Matrix ι ι ℂ} (h : B.IsHermitian) :
    ((1 : Matrix o o ℂ) ⊗ₖ B).IsHermitian := by rw [IsHermitian, inn_adj, h.eq]

theorem unitary_kron {U : Matrix o o ℂ} {V : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix o o ℂ))
    (hV : V ∈ unitary (Matrix ι ι ℂ)) : U ⊗ₖ V ∈ unitary (Matrix (o × ι) (o × ι) ℂ) :=
  kronecker_mem_unitary hU hV

end Kron

/-! ### Inverses and commuting matrices -/

section Inv
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem unit_mul_inv {A : Matrix n n ℂ} (h : IsUnit A) : A * A⁻¹ = 1 :=
  mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp h)

theorem unit_inv_mul {A : Matrix n n ℂ} (h : IsUnit A) : A⁻¹ * A = 1 :=
  nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp h)

theorem isUnit_of_mul {A B : Matrix n n ℂ} (h : A * B = 1) : IsUnit A :=
  (isUnit_iff_isUnit_det A).mpr (isUnit_det_of_right_inverse h)

theorem commute_inv {P B : Matrix n n ℂ} (h : Commute P B) : Commute P B⁻¹ := by
  have := Matrix.Commute.zpow_right h (-1)
  rwa [Matrix.zpow_neg_one] at this

theorem unitary_mul_adj {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) : U * Uᴴ = 1 :=
  (Unitary.mem_iff.mp hU).2

theorem unitary_adj_mul {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) : Uᴴ * U = 1 :=
  (Unitary.mem_iff.mp hU).1

theorem unitary_adj {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) :
    Uᴴ ∈ unitary (Matrix n n ℂ) := Unitary.star_mem hU

theorem isUnit_of_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) : IsUnit U :=
  isUnit_of_mul (unitary_mul_adj hU)

theorem commute_adj_of_unitary {P U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ))
    (h : Commute P U) : Commute P Uᴴ := by
  have h1 := unitary_mul_adj hU
  have h2 := unitary_adj_mul hU
  calc P * Uᴴ = (Uᴴ * U) * P * Uᴴ := by rw [h2, Matrix.one_mul]
    _ = Uᴴ * (U * P) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * (P * U) * Uᴴ := by rw [h.eq]
    _ = Uᴴ * P * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * P := by rw [h1, Matrix.mul_one]

/-- What commutes with a Hermitian matrix commutes with every function of it. -/
theorem commute_hermFn {A P : Matrix n n ℂ} (hA : A.IsHermitian) (h : Commute P A) (f : ℝ → ℝ) :
    Commute P (hermFn hA f) := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  set Us : Matrix n n ℂ := (star hA.eigenvectorUnitary : Matrix n n ℂ) with hUs
  have h1 : Us * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h2 : U * Us = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hA1 : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Us := (hermFn_eq_spectral hA).symm
  set d : Matrix n n ℂ := diagonal fun i => (hA.eigenvalues i : ℂ) with hd
  set P' : Matrix n n ℂ := Us * P * U with hP'
  have h3 : P' * d = d * P' := by
    calc P' * d = Us * P * (U * d * Us) * U := by
          rw [hP']; simp only [Matrix.mul_assoc]; rw [h1, Matrix.mul_one]
      _ = Us * (P * A) * U := by rw [← hA1]; simp only [Matrix.mul_assoc]
      _ = Us * (A * P) * U := by rw [h.eq]
      _ = (Us * U) * d * (Us * P * U) := by rw [hA1]; simp only [Matrix.mul_assoc]
      _ = d * P' := by rw [h1, Matrix.one_mul]
  have h4 : P' * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) =
      diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * P' := by
    ext i j
    have h5 := congrFun (congrFun h3 i) j
    rw [hd, mul_diagonal, diagonal_mul] at h5
    rw [mul_diagonal, diagonal_mul]
    by_cases h0 : P' i j = 0
    · rw [h0, zero_mul, mul_zero]
    · have h6 : (hA.eigenvalues j : ℂ) = hA.eigenvalues i := by
        have h7 : P' i j * ((hA.eigenvalues j : ℂ) - hA.eigenvalues i) = 0 := by
          rw [mul_sub, h5]; ring
        rcases mul_eq_zero.mp h7 with h8 | h8
        · exact absurd h8 h0
        · exact sub_eq_zero.mp h8
      rw [Complex.ofReal_inj.mp h6, mul_comm]
  have h5 : hermFn hA f = U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Us := rfl
  set g : Matrix n n ℂ := diagonal fun i => (f (hA.eigenvalues i) : ℂ)
  rw [h5]
  calc P * (U * g * Us) = (U * Us) * P * U * g * Us := by
        rw [h2, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = U * (P' * g) * Us := by rw [hP']; simp only [Matrix.mul_assoc]
    _ = U * (g * P') * Us := by rw [h4]
    _ = U * g * Us * P * (U * Us) := by rw [hP']; simp only [Matrix.mul_assoc]
    _ = U * g * Us * P := by rw [h2, Matrix.mul_one]

theorem commute_ex {P K : Matrix n n ℂ} (h : Commute P K) (c : ℂ) : Commute P (ex c K) :=
  (h.smul_right c).exp_right

/-- The product of commuting positive matrices is positive. -/
theorem posSemidef_mul_of_commute {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : Commute A B) : (A * B).PosSemidef := by
  set C := hermFn hA.1 Real.sqrt with hC
  have h1 : C * C = A := hermFn_sqrt_sq hA
  have h2 : Commute B C := commute_hermFn hA.1 h.symm _
  have h3 : Cᴴ = C := (hermFn_isHermitian hA.1 _).eq
  have h4 : A * B = C * B * Cᴴ := by
    calc A * B = C * (C * B) := by rw [← h1, Matrix.mul_assoc]
      _ = C * (B * C) := by rw [h2.eq]
      _ = C * B * Cᴴ := by rw [h3, Matrix.mul_assoc]
  rw [h4]
  exact hB.mul_mul_conjTranspose_same C

theorem gibbsRoot_inv (K : Matrix n n ℂ) : (gibbsRoot K)⁻¹ = ex (1 / 2) K :=
  inv_eq_right_inv (ex_neg_mul (1 / 2) K)

theorem isUnit_gibbsRoot (K : Matrix n n ℂ) : IsUnit (gibbsRoot K) :=
  isUnit_of_mul (ex_neg_mul (1 / 2) K)

theorem ex_add_of_commute {A B : Matrix n n ℂ} (h : Commute A B) (c : ℂ) :
    ex c (A + B) = ex c A * ex c B := by
  rw [ex, smul_add, Matrix.exp_add_of_commute _ _ ((h.smul_left c).smul_right c), ex, ex]

theorem posDef_gibbsRoot {K : Matrix n n ℂ} (hK : K.IsHermitian) : (gibbsRoot K).PosDef := by
  have h : ((-(1 / 2) : ℂ) • K).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, hK.eq]
    congr 1
    exact conj_half
  exact posSemidef_exp h

theorem isUnit_left_of_mul {A B : Matrix n n ℂ} (h : IsUnit (A * B)) : IsUnit A := by
  rw [isUnit_iff_isUnit_det, det_mul] at h
  exact (isUnit_iff_isUnit_det A).mpr (isUnit_of_mul_isUnit_left h)

theorem isUnit_right_of_mul {A B : Matrix n n ℂ} (h : IsUnit (A * B)) : IsUnit B := by
  rw [isUnit_iff_isUnit_det, det_mul] at h
  exact (isUnit_iff_isUnit_det B).mpr (isUnit_of_mul_isUnit_right h)

/-- A matrix within `d < 1` of a unitary is invertible. It and its inverse have norm at most `1/(1-d)`. -/
theorem near_unitary {A U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) {d : ℝ} (hd : d < 1)
    (h : ‖A - U‖ ≤ d) : ‖A‖ ≤ (1 - d)⁻¹ ∧ IsUnit A ∧ ‖A⁻¹‖ ≤ (1 - d)⁻¹ := by
  have hd0 : 0 ≤ d := (norm_nonneg _).trans h
  have hd1 : 0 < 1 - d := by linarith
  have h1 : ∀ v, vnorm v ≤ (1 - d)⁻¹ * vnorm (A *ᵥ v) := by
    intro v
    have e : U *ᵥ v = A *ᵥ v - (A - U) *ᵥ v := by rw [sub_mulVec]; abel
    have h2 := vnorm_sub_le (A *ᵥ v) ((A - U) *ᵥ v)
    rw [← e, vnorm_unitary_mulVec hU] at h2
    have h3 := (vnorm_mulVec_le (A - U) v).trans (mul_le_mul_of_nonneg_right h (vnorm_nonneg v))
    rw [← div_eq_inv_mul, le_div_iff₀ hd1]
    linarith
  have h2 : IsUnit A := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h3 := h1 v
    rw [hv0, vnorm_zero, mul_zero] at h3
    exact hv (vnorm_eq_zero.mp (le_antisymm h3 (vnorm_nonneg v)))
  refine ⟨?_, h2, norm_le_of_vnorm (inv_nonneg.mpr hd1.le) fun v => ?_⟩
  · calc ‖A‖ = ‖U + (A - U)‖ := by rw [add_sub_cancel]
      _ ≤ 1 + d := (norm_add_le _ _).trans (add_le_add (norm_unitary_le hU) h)
      _ ≤ (1 - d)⁻¹ := by rw [← one_div, le_div_iff₀ hd1]; nlinarith
  · have h3 := h1 (A⁻¹ *ᵥ v)
    rwa [mulVec_mulVec, unit_mul_inv h2, one_mulVec] at h3

theorem norm_mul_three_le (A B C : Matrix n n ℂ) : ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

theorem norm_conj_unitary_le {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (Y : Matrix n n ℂ) :
    ‖U * Y * Uᴴ‖ ≤ ‖Y‖ := PolarTest.norm_conj_le hU Y

theorem norm_adj_unitary_le {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) : ‖Uᴴ‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_conjTranspose]; exact norm_unitary_le hU

theorem gram_near_unitary {A U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) {d : ℝ}
    (h : ‖A - U‖ ≤ d) : ‖Aᴴ * A - 1‖ ≤ d * (d + 2) := by
  have hd : 0 ≤ d := (norm_nonneg _).trans h
  have e : Aᴴ * A - 1 = (A - U)ᴴ * (A - U) + ((A - U)ᴴ * U + Uᴴ * (A - U)) := by
    rw [conjTranspose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub, unitary_adj_mul hU]
    abel
  have h1 : ‖(A - U)ᴴ‖ ≤ d := by rwa [l2_opNorm_conjTranspose]
  have h2 := norm_unitary_le hU
  have h3 := norm_adj_unitary_le hU
  rw [e]
  calc _ ≤ ‖(A - U)ᴴ‖ * ‖A - U‖ + (‖(A - U)ᴴ‖ * ‖U‖ + ‖Uᴴ‖ * ‖A - U‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _)
          ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))))
    _ ≤ d * d + (d * 1 + 1 * d) := by gcongr
    _ = _ := by ring

theorem mul_sub_mul_le {A A' B B' : Matrix n n ℂ} {a b : ℝ} (hA : ‖A' - A‖ ≤ a) (hB : ‖B' - B‖ ≤ b)
    (nA : ‖A‖ ≤ 1) (nB : ‖B‖ ≤ 1) : ‖A' * B' - A * B‖ ≤ a * (1 + b) + b := by
  have e : A' * B' - A * B = (A' - A) * B' + A * (B' - B) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hB' : ‖B'‖ ≤ 1 + b := by
    calc ‖B'‖ = ‖B + (B' - B)‖ := by rw [add_sub_cancel]
      _ ≤ 1 + b := (norm_add_le _ _).trans (add_le_add nB hB)
  have ha : 0 ≤ a := (norm_nonneg _).trans hA
  have hb : 0 ≤ b := (norm_nonneg _).trans hB
  rw [e]
  calc _ ≤ ‖A' - A‖ * ‖B'‖ + ‖A‖ * ‖B' - B‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ a * (1 + b) + 1 * b := by gcongr
    _ = _ := by ring

/-- A similarity that barely moves two contractions barely moves their product. -/
theorem quiet_mul {A U V : Matrix n n ℂ} (hA : IsUnit A) {a b : ℝ} (h1 : ‖A⁻¹ * U * A - U‖ ≤ a)
    (h2 : ‖A⁻¹ * V * A - V‖ ≤ b) (nU : ‖U‖ ≤ 1) (nV : ‖V‖ ≤ 1) :
    ‖A⁻¹ * (U * V) * A - U * V‖ ≤ a * (1 + b) + b := by
  have e : A⁻¹ * (U * V) * A = (A⁻¹ * U * A) * (A⁻¹ * V * A) := by
    calc A⁻¹ * (U * V) * A = A⁻¹ * U * (A * A⁻¹) * V * A := by
          rw [unit_mul_inv hA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e]
  exact mul_sub_mul_le h1 h2 nU nV

end Inv

/-! ### The polar isometry of Eq. (252) -/

section Polar
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Eq. (252).** `Y(A) = A† (A A†)^{-1/2}`, the unitary in `A = |A†| Y(A)†` for invertible `A`. -/
def polarY (A : Matrix n n ℂ) : Matrix n n ℂ := Aᴴ * (matAbs Aᴴ)⁻¹

theorem matAbs_adj_sq (A : Matrix n n ℂ) : matAbs Aᴴ * matAbs Aᴴ = A * Aᴴ := by
  rw [matAbs_sq, conjTranspose_conjTranspose]

theorem isUnit_adj {A : Matrix n n ℂ} (hA : IsUnit A) : IsUnit Aᴴ := by
  refine isUnit_of_mul (B := (A⁻¹)ᴴ) ?_
  rw [← conjTranspose_mul, unit_inv_mul hA, conjTranspose_one]

theorem isUnit_matAbs {A : Matrix n n ℂ} (hA : IsUnit A) : IsUnit (matAbs Aᴴ) := by
  refine isUnit_of_mul (B := matAbs Aᴴ * ((Aᴴ)⁻¹ * A⁻¹)) ?_
  rw [← Matrix.mul_assoc, matAbs_adj_sq]
  calc A * Aᴴ * ((Aᴴ)⁻¹ * A⁻¹) = A * (Aᴴ * (Aᴴ)⁻¹) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [unit_mul_inv (isUnit_adj hA), Matrix.mul_one, unit_mul_inv hA]

theorem matAbs_inv_adj (A : Matrix n n ℂ) : ((matAbs Aᴴ)⁻¹)ᴴ = (matAbs Aᴴ)⁻¹ := by
  rw [conjTranspose_nonsing_inv, (matAbs_isHermitian Aᴴ).eq]

theorem polarY_adj (A : Matrix n n ℂ) : (polarY A)ᴴ = (matAbs Aᴴ)⁻¹ * A := by
  rw [polarY, conjTranspose_mul, conjTranspose_conjTranspose, matAbs_inv_adj]

variable {A : Matrix n n ℂ} (hA : IsUnit A)
include hA

theorem polarY_mem_unitary : polarY A ∈ unitary (Matrix n n ℂ) := by
  have h := isUnit_matAbs hA
  have h1 : (polarY A)ᴴ * polarY A = 1 := by
    rw [polarY_adj, polarY]
    calc (matAbs Aᴴ)⁻¹ * A * (Aᴴ * (matAbs Aᴴ)⁻¹) =
          (matAbs Aᴴ)⁻¹ * (A * Aᴴ) * (matAbs Aᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = ((matAbs Aᴴ)⁻¹ * matAbs Aᴴ) * (matAbs Aᴴ * (matAbs Aᴴ)⁻¹) := by
          rw [← matAbs_adj_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [unit_inv_mul h, unit_mul_inv h, Matrix.one_mul]
  exact Unitary.mem_iff.mpr ⟨h1, mul_eq_one_comm.mp h1⟩

theorem polarY_mul_matAbs : polarY A * matAbs Aᴴ = Aᴴ := by
  rw [polarY, Matrix.mul_assoc, unit_inv_mul (isUnit_matAbs hA), Matrix.mul_one]

theorem matAbs_mul_polarY : matAbs Aᴴ * (polarY A)ᴴ = A := by
  rw [polarY_adj, ← Matrix.mul_assoc, unit_mul_inv (isUnit_matAbs hA), Matrix.one_mul]

/-- **Eq. (295).** `Y(A)† A† = A Y(A)`, both sides being `(A A†)^{1/2}`. -/
theorem polarY_adj_mul : (polarY A)ᴴ * Aᴴ = A * polarY A := by
  have hu := polarY_mem_unitary hA
  have h1 : (polarY A)ᴴ * Aᴴ = matAbs Aᴴ := by
    conv_lhs => rw [← polarY_mul_matAbs hA]
    rw [← Matrix.mul_assoc, unitary_adj_mul hu, Matrix.one_mul]
  have h2 : A * polarY A = matAbs Aᴴ := by
    calc A * polarY A = matAbs Aᴴ * (polarY A)ᴴ * polarY A := by rw [matAbs_mul_polarY hA]
      _ = matAbs Aᴴ := by rw [Matrix.mul_assoc, unitary_adj_mul hu, Matrix.mul_one]
  rw [h1, h2]

/-- The polar decomposition is unique. -/
theorem polarY_of_eq {P U : Matrix n n ℂ} (hP : P.PosSemidef) (hU : U ∈ unitary (Matrix n n ℂ))
    (h : A = P * U) : polarY A = Uᴴ := by
  have h1 : matAbs Aᴴ = P := by
    refine posSemidef_sqrt_unique hP (matAbs_posSemidef _) ?_
    rw [matAbs_adj_sq, h, conjTranspose_mul, hP.1.eq]
    calc P * U * (Uᴴ * P) = P * (U * Uᴴ) * P := by simp only [Matrix.mul_assoc]
      _ = P * P := by rw [unitary_mul_adj hU, Matrix.mul_one]
  have h2 := isUnit_matAbs hA
  rw [h1] at h2
  rw [polarY, h1]
  calc Aᴴ * P⁻¹ = Uᴴ * (P * P⁻¹) := by rw [h, conjTranspose_mul, hP.1.eq, Matrix.mul_assoc]
    _ = Uᴴ := by rw [unit_mul_inv h2, Matrix.mul_one]

omit hA in
theorem commute_polarY {P : Matrix n n ℂ} (h1 : Commute P A) (h2 : Commute P Aᴴ) :
    Commute P (polarY A) := by
  have h3 : Commute P ((Aᴴ)ᴴ * Aᴴ) := by
    rw [conjTranspose_conjTranspose]; exact h1.mul_right h2
  exact h2.mul_right (commute_inv (commute_hermFn _ h3 _))

/-- A unitary on the right passes through the polar isometry. -/
theorem polarY_mul_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) :
    polarY (A * U) = Uᴴ * polarY A := by
  have h1 : A * U = matAbs Aᴴ * ((polarY A)ᴴ * U) := by
    rw [← Matrix.mul_assoc, matAbs_mul_polarY hA]
  have h2 := polarY_of_eq (hA.mul (isUnit_of_unitary hU)) (matAbs_posSemidef _)
    (mul_mem (unitary_adj (polarY_mem_unitary hA)) hU) h1
  rw [h2, conjTranspose_mul, conjTranspose_conjTranspose]

/-- A positive factor that commutes with `A` and `A†` does not change the polar isometry. -/
theorem polarY_spectator {B : Matrix n n ℂ} (hB : B.PosDef) (h1 : Commute B A) (h2 : Commute B Aᴴ) :
    polarY (B * A) = polarY A := by
  have h3 : Commute B (matAbs Aᴴ) := by
    have h3 : Commute B ((Aᴴ)ᴴ * Aᴴ) := by
      rw [conjTranspose_conjTranspose]; exact h1.mul_right h2
    exact commute_hermFn _ h3 _
  have h4 : (B * matAbs Aᴴ).PosSemidef :=
    posSemidef_mul_of_commute hB.posSemidef (matAbs_posSemidef _) h3
  have h5 : B * A = (B * matAbs Aᴴ) * (polarY A)ᴴ := by
    rw [Matrix.mul_assoc, matAbs_mul_polarY hA]
  have h6 := polarY_of_eq (hB.isUnit.mul hA) h4 (unitary_adj (polarY_mem_unitary hA)) h5
  rw [h6, conjTranspose_conjTranspose]

omit hA in
/-- A spectator Hamiltonian drops out of a polar isometry. -/
theorem polarY_gibbs_spectator {K₂ Z A : Matrix n n ℂ} (hK₂ : K₂.IsHermitian) (hZ : Z.IsHermitian)
    (hA : IsUnit A) (h₂ : Commute Z K₂) (h3 : Commute Z A) (h4 : Commute Z Aᴴ) :
    polarY (gibbsRoot (K₂ + Z) * A) = polarY (gibbsRoot K₂ * A) := by
  have e : gibbsRoot (K₂ + Z) * A = gibbsRoot Z * (gibbsRoot K₂ * A) := by
    rw [add_comm, ← Matrix.mul_assoc]
    exact congrArg (· * A) (ex_add_of_commute h₂ (-(1 / 2)))
  have c1 : Commute (gibbsRoot Z) (gibbsRoot K₂) :=
    (commute_ex (commute_ex h₂ (-(1 / 2))).symm (-(1 / 2))).symm
  have c2 : Commute (gibbsRoot Z) A := (commute_ex h3.symm (-(1 / 2))).symm
  have c3 : Commute (gibbsRoot Z) Aᴴ := (commute_ex h4.symm (-(1 / 2))).symm
  rw [e]
  refine polarY_spectator ((isUnit_gibbsRoot _).mul hA) (posDef_gibbsRoot hZ) (c1.mul_right c2) ?_
  rw [conjTranspose_mul, gibbsRoot_conjTranspose hK₂]
  exact c3.mul_right c1

omit hA in
/-- The logarithm `J = log(S R² S)` of Lemma 18 exists for every positive definite `R`. -/
theorem exists_logTest {K R : Matrix n n ℂ} (hK : K.IsHermitian) (hR : R.PosDef) :
    ∃ J, LogTest J K R R⁻¹ := by
  have hS := gibbsRoot_conjTranspose hK
  have hu : IsUnit (R * gibbsRoot K) := hR.isUnit.mul (isUnit_gibbsRoot K)
  have h1 : (gibbsRoot K * (R * R) * gibbsRoot K).PosDef := by
    have h2 : gibbsRoot K * (R * R) * gibbsRoot K = (R * gibbsRoot K)ᴴ * (R * gibbsRoot K) := by
      rw [conjTranspose_mul, hS, hR.1.eq]; simp only [Matrix.mul_assoc]
    rw [h2]
    exact (posSemidef_conjTranspose_mul_self _).posDef_iff_isUnit.mpr ((isUnit_adj hu).mul hu)
  have hJ := hermFn_isHermitian h1.1 Real.log
  refine ⟨hermFn h1.1 Real.log, hJ, hK, hR.1, unit_mul_inv hR.isUnit, ?_⟩
  rw [hermFn_exp_eq_normedExp hJ]
  exact hermFn_exp_log h1

omit hA in
/-- The unitary of Lemma 18 is the adjoint of the polar isometry of Eq. (252). -/
theorem polarY_eq_polarU {J K R Ri : Matrix n n ℂ} (h : LogTest J K R Ri) :
    polarY (gibbsRoot K * R) = (polarU J K R)ᴴ := by
  have e : gibbsRoot K * R = ex (1 / 2) J * polarU J K R := by
    rw [polarU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ex_mul_neg, Matrix.one_mul]; rfl
  have hp : (ex (1 / 2) J).PosDef := by
    have h1 := posDef_gibbsRoot h.hermJ.neg
    have h2 : gibbsRoot (-J) = ex (1 / 2) J := by
      rw [gibbsRoot, ex, smul_neg, ← neg_smul, neg_neg]
    rwa [h2] at h1
  exact polarY_of_eq ((isUnit_gibbsRoot K).mul (isUnit_of_mul h.inv)) hp.posSemidef h.polar_unitary e

end Polar

/-! ### Columns -/

section Stack
variable {n m κ : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype κ]
  [DecidableEq κ]

/-- The column with the blocks `X K_a`. Its Gram matrix is `∑ K_a† X† X K_a`. For the partial trace against
a density this is the column of `X` with a purification of the density attached. -/
def stack (Kr : κ → Matrix n m ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix (n × κ) m ℂ where
  toFun X := fun p y => (X * Kr p.2) p.1 y
  map_add' X Y := by ext p y; simp only [Matrix.add_mul]; rfl
  map_smul' c X := by ext p y; simp only [Matrix.smul_mul]; rfl

omit [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ] in
theorem stack_apply (Kr : κ → Matrix n m ℂ) (X : Matrix n n ℂ) (p : n × κ) (y : m) :
    stack Kr X p y = (X * Kr p.2) p.1 y := rfl

omit [DecidableEq n] [Fintype m] [DecidableEq m] [DecidableEq κ] in
theorem stack_gram (Kr : κ → Matrix n m ℂ) (X Y : Matrix n n ℂ) :
    (stack Kr X)ᴴ * stack Kr Y = unitalMap Kr (Xᴴ * Y) := by
  ext i j
  rw [unitalMap, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun a _ => ?_
  have e : (Kr a)ᴴ * (Xᴴ * Y) * Kr a = (X * Kr a)ᴴ * (Y * Kr a) := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.mul_apply]
  rfl

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem stack_mul_left (Kr : κ → Matrix n m ℂ) (B X : Matrix n n ℂ) :
    stack Kr (B * X) = (B ⊗ₖ (1 : Matrix κ κ ℂ)) * stack Kr X := by
  ext ⟨p, a⟩ y
  change (B * X * Kr a) p y = _
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [kroneckerMap_apply, Matrix.one_apply_eq, mul_one, stack_apply]
  · intro b _ hb
    rw [kroneckerMap_apply, Matrix.one_apply_ne hb.symm, mul_zero, zero_mul]
  · intro h; exact absurd (mem_univ a) h

omit [DecidableEq n] [DecidableEq m] [Fintype κ] [DecidableEq κ] in
theorem stack_mul_right {Kr : κ → Matrix n m ℂ} {C : Matrix n n ℂ} {c : Matrix m m ℂ}
    (h : ∀ a, C * Kr a = Kr a * c) (X : Matrix n n ℂ) : stack Kr (X * C) = stack Kr X * c := by
  ext ⟨p, a⟩ y
  rw [stack_apply, Matrix.mul_assoc, h a, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  rfl

theorem norm_stack_mul_left (Kr : κ → Matrix n m ℂ) (B X : Matrix n n ℂ) :
    ‖stack Kr (B * X)‖ ≤ ‖B‖ * ‖stack Kr X‖ := by
  rw [stack_mul_left]
  exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (norm_out_le B) (norm_nonneg _))

omit [DecidableEq n] [DecidableEq κ] in
theorem norm_stack_mul_right {Kr : κ → Matrix n m ℂ} {C : Matrix n n ℂ} {c : Matrix m m ℂ}
    (h : ∀ a, C * Kr a = Kr a * c) (X : Matrix n n ℂ) : ‖stack Kr (X * C)‖ ≤ ‖stack Kr X‖ * ‖c‖ := by
  rw [stack_mul_right h]
  exact l2_opNorm_mul _ _

omit [DecidableEq n] [DecidableEq κ] in
theorem norm_stack_sq (Kr : κ → Matrix n m ℂ) (X : Matrix n n ℂ) :
    ‖stack Kr X‖ * ‖stack Kr X‖ = ‖unitalMap Kr (Xᴴ * X)‖ := by
  rw [← stack_gram, l2_opNorm_conjTranspose_mul_self]

omit [DecidableEq κ] in
theorem norm_stack_le {Kr : κ → Matrix n m ℂ} (h1 : ∑ a, (Kr a)ᴴ * Kr a = 1) (X : Matrix n n ℂ) :
    ‖stack Kr X‖ ≤ ‖X‖ := by
  have h := norm_stack_sq Kr X
  have h2 := norm_unitalMap_le h1 (Xᴴ * X)
  rw [l2_opNorm_conjTranspose_mul_self, ← h] at h2
  exact abs_le_of_sq_le_sq' (by simpa [sq] using h2) (norm_nonneg _) |>.2

/-- The Gram matrices of two columns differ by at most the distance of the columns times their norms. -/
theorem norm_gram_sub_le (Kr : κ → Matrix n m ℂ) (X Y : Matrix n n ℂ) :
    ‖unitalMap Kr (Xᴴ * X) - unitalMap Kr (Yᴴ * Y)‖ ≤
      ‖stack Kr (X - Y)‖ * (‖stack Kr (X - Y)‖ + 2 * ‖stack Kr Y‖) := by
  set d := stack Kr (X - Y) with hd
  set y := stack Kr Y with hy
  have e0 : stack Kr X = d + y := by rw [hd, hy, ← map_add, sub_add_cancel]
  have e : unitalMap Kr (Xᴴ * X) - unitalMap Kr (Yᴴ * Y) = dᴴ * d + (dᴴ * y + yᴴ * d) := by
    rw [← stack_gram, ← stack_gram, e0, ← hy, conjTranspose_add]
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  rw [e]
  have b1 : ‖dᴴ * d‖ ≤ ‖d‖ * ‖d‖ := (l2_opNorm_conjTranspose_mul_self d).le
  have b2 : ‖dᴴ * y‖ ≤ ‖d‖ * ‖y‖ := by
    have := l2_opNorm_mul dᴴ y; rwa [l2_opNorm_conjTranspose] at this
  have b3 : ‖yᴴ * d‖ ≤ ‖y‖ * ‖d‖ := by
    have := l2_opNorm_mul yᴴ d; rwa [l2_opNorm_conjTranspose] at this
  calc _ ≤ ‖dᴴ * d‖ + (‖dᴴ * y‖ + ‖yᴴ * d‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ‖d‖ * ‖d‖ + (‖d‖ * ‖y‖ + ‖y‖ * ‖d‖) := add_le_add b1 (add_le_add b2 b3)
    _ = _ := by ring

theorem quad_unitalMap (Kr : κ → Matrix n m ℂ) (A : Matrix n n ℂ) (v : m → ℂ) :
    quad (unitalMap Kr A) v = ∑ a, quad A (Kr a *ᵥ v) := by
  have h : ∀ s : Finset κ, quad (∑ a ∈ s, (Kr a)ᴴ * A * Kr a) v = ∑ a ∈ s, quad A (Kr a *ᵥ v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [quad]
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, quad_add, ih, quad_conj]
  exact h univ

omit [DecidableEq n] [Fintype m] [DecidableEq m] [DecidableEq κ] in
theorem unitalMap_isHermitian (Kr : κ → Matrix n m ℂ) {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (unitalMap Kr A).IsHermitian := by
  rw [IsHermitian, unitalMap, conjTranspose_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

theorem unitalMap_posDef {Kr : κ → Matrix n m ℂ} (h1 : ∑ a, (Kr a)ᴴ * Kr a = 1) {A : Matrix n n ℂ}
    (hA : A.PosDef) : (unitalMap Kr A).PosDef := by
  have hH := unitalMap_isHermitian Kr hA.1
  refine hH.posDef_iff_eigenvalues_pos.mpr fun i => ?_
  rw [← quad_eigvec hH i, quad_unitalMap]
  have h2 : ∑ a, vnorm (Kr a *ᵥ eigvec hH i) ^ 2 = 1 := by
    have h3 := quad_unitalMap Kr 1 (eigvec hH i)
    have h4 : unitalMap Kr 1 = 1 := by simp only [unitalMap, Matrix.mul_one]; exact h1
    rw [h4, quad_one, vnorm_eigvec] at h3
    simp only [quad_one] at h3
    rw [← h3]; norm_num
  have hpos : ∀ w : n → ℂ, w ≠ 0 → 0 < quad A w := fun w hw => hA.re_dotProduct_pos hw
  have hnn : ∀ w : n → ℂ, 0 ≤ quad A w := fun w => hA.posSemidef.re_dotProduct_nonneg w
  by_contra hle
  push Not at hle
  have h5 : ∀ a, quad A (Kr a *ᵥ eigvec hH i) = 0 := by
    have h6 := (sum_eq_zero_iff_of_nonneg fun a _ => hnn (Kr a *ᵥ eigvec hH i)).mp
      (le_antisymm hle (sum_nonneg fun a _ => hnn _))
    exact fun a => h6 a (mem_univ a)
  have h7 : ∀ a, Kr a *ᵥ eigvec hH i = 0 := fun a => by
    by_contra h8; exact (hpos _ h8).ne' (h5 a)
  simp only [h7, vnorm_zero] at h2
  norm_num at h2

end Stack

/-! ### The partial trace against a density -/

section Trace
variable {o ι : Type*} [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]

/-- The Kraus matrices `1 ⊗ A e_k` of the map `X ↦ Tr_in[(1 ⊗ A A†) X]`. -/
def colKr (o : Type*) [DecidableEq o] (A : Matrix ι ι ℂ) (k : ι) : Matrix (o × ι) o ℂ :=
  fun p y => if p.1 = y then A p.2 k else 0

omit [DecidableEq ι] in
theorem unitalMap_colKr (A : Matrix ι ι ℂ) (X : Matrix (o × ι) (o × ι) ℂ) :
    unitalMap (colKr o A) X = matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ (A * Aᴴ)) * X) := by
  ext y z
  have e1 : ∀ k, ((colKr o A k)ᴴ * X * colKr o A k) y z =
      ∑ j, ∑ i, star (A i k) * X (y, i) (z, j) * A j k := by
    intro k
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z]
    · refine sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y, sum_mul]
      · refine sum_congr rfl fun i _ => ?_
        simp only [conjTranspose_apply, colKr, if_true]
      · intro x _ hx
        refine sum_eq_zero fun i _ => ?_
        simp only [conjTranspose_apply, colKr, if_neg hx, star_zero, zero_mul]
      · intro h; exact absurd (mem_univ y) h
    · intro x _ hx
      refine sum_eq_zero fun i _ => ?_
      simp only [colKr, if_neg hx, mul_zero]
    · intro h; exact absurd (mem_univ z) h
  rw [unitalMap, Matrix.sum_apply]
  simp only [e1]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · refine sum_congr rfl fun i _ => ?_
    rw [kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply]; ring
  · intro x _ hx
    refine sum_eq_zero fun i _ => ?_
    rw [kroneckerMap_apply, Matrix.one_apply_ne hx.symm, zero_mul, zero_mul]
  · intro h; exact absurd (mem_univ y) h

theorem out_mul_colKr (A : Matrix ι ι ℂ) (C : Matrix o o ℂ) (k : ι) :
    (C ⊗ₖ (1 : Matrix ι ι ℂ)) * colKr o A k = colKr o A k * C := by
  ext ⟨x, i⟩ y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_eq_single y,
    Finset.sum_eq_single i, Finset.sum_eq_single x]
  · simp only [colKr, if_true, kroneckerMap_apply, Matrix.one_apply_eq, mul_one]; ring
  · intro z _ hz; simp only [colKr, if_neg hz.symm, zero_mul]
  · intro h; exact absurd (mem_univ x) h
  · intro j _ hj; rw [kroneckerMap_apply, Matrix.one_apply_ne hj.symm, mul_zero, zero_mul]
  · intro h; exact absurd (mem_univ i) h
  · intro z _ hz; exact sum_eq_zero fun i _ => by simp only [colKr, if_neg hz, mul_zero]
  · intro h; exact absurd (mem_univ y) h

omit [DecidableEq ι] in
theorem inn_mul_colKr (A B : Matrix ι ι ℂ) (k : ι) :
    ((1 : Matrix o o ℂ) ⊗ₖ B) * colKr o A k = colKr o (B * A) k := by
  ext ⟨x, i⟩ y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · by_cases h : x = y
    · simp only [colKr, if_pos h, kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply]
    · simp only [colKr, if_neg h, mul_zero, sum_const_zero]
  · intro z _ hz
    exact sum_eq_zero fun j _ => by rw [kroneckerMap_apply, Matrix.one_apply_ne hz.symm, zero_mul, zero_mul]
  · intro h; exact absurd (mem_univ x) h

theorem unchanged_out (A : Matrix ι ι ℂ) (C : Matrix o o ℂ) :
    Unchanged (colKr o A) (C ⊗ₖ (1 : Matrix ι ι ℂ)) C :=
  ⟨out_mul_colKr A C, fun k => by rw [out_adj]; exact out_mul_colKr A Cᴴ k⟩

theorem sum_colKr {A : Matrix ι ι ℂ} (h : trace (A * Aᴴ) = 1) :
    ∑ k, (colKr o A k)ᴴ * colKr o A k = 1 := by
  have h1 := unitalMap_colKr (o := o) A 1
  simp only [unitalMap, Matrix.mul_one] at h1
  rw [h1]
  ext y z
  change ∑ k, (1 : Matrix o o ℂ) y z * (A * Aᴴ) k k = _
  rw [← mul_sum]
  have h2 : ∑ k, (A * Aᴴ) k k = 1 := h
  rw [h2, mul_one]

/-- A unitary product on both sides of the test operator passes to the density and to the outside. -/
theorem unitalMap_colKr_conj (A : Matrix ι ι ℂ) (U : Matrix o o ℂ) (V : Matrix ι ι ℂ)
    (X : Matrix (o × ι) (o × ι) ℂ) :
    unitalMap (colKr o A) ((U ⊗ₖ V) * X * (U ⊗ₖ V)ᴴ) = U * unitalMap (colKr o (Vᴴ * A)) X * Uᴴ := by
  have h1 : ∀ k, (U ⊗ₖ V)ᴴ * colKr o A k = colKr o (Vᴴ * A) k * Uᴴ := fun k => by
    rw [conjTranspose_kronecker, kron_eq, Matrix.mul_assoc, inn_mul_colKr, out_mul_colKr]
  simp only [unitalMap, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have h2 : (colKr o A k)ᴴ * (U ⊗ₖ V) = U * (colKr o (Vᴴ * A) k)ᴴ := by
    have := congrArg conjTranspose (h1 k)
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose] at this
  calc (colKr o A k)ᴴ * ((U ⊗ₖ V) * X * (U ⊗ₖ V)ᴴ) * colKr o A k =
        ((colKr o A k)ᴴ * (U ⊗ₖ V)) * X * ((U ⊗ₖ V)ᴴ * colKr o A k) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h2]; simp only [Matrix.mul_assoc]

end Trace

/-! ### The square root of a boundary test -/

section Root
variable {n m κ : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype κ]
  [DecidableEq κ]
variable {Kr : κ → Matrix n m ℂ} {G Gi : Matrix n n ℂ} {R Ri : Matrix m m ℂ}

omit [DecidableEq κ] in
theorem root_norm_le (h : BoundaryTest Kr G Gi R Ri) (h1 : ∑ a, (Kr a)ᴴ * Kr a = 1) :
    ‖R‖ ≤ ‖G‖ ∧ ‖Ri‖ ≤ ‖Gi‖ := by
  have hsq : ∀ {A : Matrix m m ℂ} {B : Matrix n n ℂ}, ‖A‖ * ‖A‖ ≤ ‖B‖ * ‖B‖ → ‖A‖ ≤ ‖B‖ := fun h =>
    abs_le_of_sq_le_sq' (by simpa [sq] using h) (norm_nonneg _) |>.2
  have hs : ∀ B : Matrix n n ℂ, ‖B * Bᴴ‖ = ‖B‖ * ‖B‖ := fun B => by
    have := l2_opNorm_conjTranspose_mul_self Bᴴ
    rwa [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at this
  constructor
  · apply hsq
    have h2 := l2_opNorm_conjTranspose_mul_self R
    rw [h.hermR, h.root] at h2
    rw [← h2, ← hs]
    exact norm_unitalMap_le h1 _
  · apply hsq
    have h2 := l2_opNorm_conjTranspose_mul_self Ri
    rw [h.hermRi] at h2
    rw [← h2, ← hs]
    have h3 := norm_relative_map_le h.hermR h.inv' h.root (Gi * Giᴴ)
    have h4 : G * (Gi * Giᴴ) * Gᴴ = 1 := by
      calc G * (Gi * Giᴴ) * Gᴴ = (G * Gi) * (G * Gi)ᴴ := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h.inv, conjTranspose_one, Matrix.one_mul]
    have h5 : unitalMap Kr 1 = 1 := by simp only [unitalMap, Matrix.mul_one]; exact h1
    rwa [h4, h5, Matrix.mul_one] at h3

theorem eig_bounds (hR : R.PosDef) (hi : Ri * R = 1) {a : ℝ} (h1 : ‖R‖ ≤ Real.exp a)
    (h2 : ‖Ri‖ ≤ Real.exp a) (i : m) :
    Real.exp (-a) ≤ hR.1.eigenvalues i ∧ hR.1.eigenvalues i ≤ Real.exp a := by
  have hp := hR.eigenvalues_pos i
  refine ⟨?_, (le_abs_self _).trans ((abs_eig_le hR.1 i).trans h1)⟩
  have h3 : vnorm (eigvec hR.1 i) ≤ ‖Ri‖ * vnorm (R *ᵥ eigvec hR.1 i) := by
    calc vnorm (eigvec hR.1 i) = vnorm (Ri *ᵥ (R *ᵥ eigvec hR.1 i)) := by
          rw [mulVec_mulVec, hi, one_mulVec]
      _ ≤ _ := vnorm_mulVec_le _ _
  rw [mulVec_eigvec, vnorm_smul, vnorm_eigvec, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hp.le] at h3
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm]
  exact h3.trans (mul_le_mul_of_nonneg_right h2 hp.le)

omit [DecidableEq κ] in
/-- **Eq. (303).** If conjugation by `G` moves an outside operator and its adjoint by at most `ε`, then
conjugation by the square root of `E(G G†)` moves it by at most `4 ε (1 + 2 Λ)`. -/
theorem root_conj_small (h : BoundaryTest Kr G Gi R Ri) (hR : R.PosDef)
    (h1 : ∑ a, (Kr a)ᴴ * Kr a = 1) {Λ : ℝ} (hΛ : 0 ≤ Λ) (hG : ‖G‖ ≤ Real.exp Λ)
    (hGi : ‖Gi‖ ≤ Real.exp Λ) {O : Matrix n n ℂ} {u : Matrix m m ℂ} (hO : Unchanged Kr O u) {ε : ℝ}
    (e1 : ‖Gi * O * G - O‖ ≤ ε) (e2 : ‖Gi * Oᴴ * G - Oᴴ‖ ≤ ε) :
    ‖Ri * u * R - u‖ ≤ 4 * (ε * (1 + 2 * Λ)) := by
  obtain ⟨n1, n2⟩ := root_norm_le h h1
  have he := eig_bounds hR h.inv' (n1.trans hG) (n2.trans hGi)
  have h2 := norm_root_conj_sub_le (O := u) hR.1 h.inv' (Real.exp_pos (-Λ)) (fun i => (he i).1)
    (fun i => (he i).2) (Real.exp_le_exp.mpr (by linarith))
  have h3 := norm_relative_commutator_le h.hermR h.inv' h.root h.inv hO.1 hO.2
  have h4 : Real.log (Real.exp Λ / Real.exp (-Λ)) = 2 * Λ := by
    rw [← Real.exp_sub, Real.log_exp]; ring
  rw [h4] at h2
  refine h2.trans ?_
  have h5 : ‖Ri * (u * (R * R) - R * R * u) * Ri‖ ≤ 2 * ε := by linarith
  have h6 : 0 ≤ 1 + 2 * Λ := by linarith
  have := mul_le_mul_of_nonneg_right h5 h6
  linarith

end Root

/-! ### Integrals of matrices -/

section Picture
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Y ↦ A Y B` as a continuous linear map. -/
def conjL (A B : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => A * Y * B
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

omit [DecidableEq n] in
theorem conjL_apply (A B Y : Matrix n n ℂ) : conjL A B Y = A * Y * B := rfl

theorem mul_integral_mul {f : ℝ → Matrix n n ℂ} (hf : Integrable f) (A B : Matrix n n ℂ) :
    A * (∫ t, f t) * B = ∫ t, A * f t * B :=
  ((conjL A B).integral_comp_comm hf).symm

theorem commute_integral {f : ℝ → Matrix n n ℂ} (hf : Integrable f) {P : Matrix n n ℂ}
    (h : ∀ t, Commute P (f t)) : Commute P (∫ t, f t) := by
  have h1 := mul_integral_mul hf P 1
  have h2 := mul_integral_mul hf 1 P
  simp only [Matrix.mul_one, Matrix.one_mul] at h1 h2
  rw [Commute, SemiconjBy, h1, h2]
  exact integral_congr_ae (Eventually.of_forall fun t => (h t).eq)

omit [DecidableEq n] in
theorem smul_conj (c : ℂ) (A B Y : Matrix n n ℂ) : A * (c • Y) * B = c • (A * Y * B) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-! ### The interaction picture without interaction across the cut -/

theorem continuous_interaction (K₁ K₂ : Matrix n n ℂ) : Continuous (interaction K₁ K₂) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_interaction K₁ K₂ t).continuousAt

theorem interaction_cut {o ι : Type*} [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]
    (A A' : Matrix o o ℂ) (B B' : Matrix ι ι ℂ) (t : ℝ) :
    interaction (A ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix o o ℂ) ⊗ₖ B)
      (A' ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix o o ℂ) ⊗ₖ B') t = interaction A A' t ⊗ₖ interaction B B' t := by
  rw [interaction, ex_cut, ex_cut, ← mul_kronecker_mul, interaction, interaction]

theorem interaction_out {o ι : Type*} [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]
    (A A' : Matrix o o ℂ) (t : ℝ) :
    interaction (A ⊗ₖ (1 : Matrix ι ι ℂ)) (A' ⊗ₖ (1 : Matrix ι ι ℂ)) t =
      interaction A A' t ⊗ₖ (1 : Matrix ι ι ℂ) := by
  rw [interaction, ex_out, ex_out, ← out_mul, interaction]

theorem interaction_inn {o ι : Type*} [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]
    (B B' : Matrix ι ι ℂ) (t : ℝ) :
    interaction ((1 : Matrix o o ℂ) ⊗ₖ B) ((1 : Matrix o o ℂ) ⊗ₖ B') t =
      (1 : Matrix o o ℂ) ⊗ₖ interaction B B' t := by
  rw [interaction, ex_inn, ex_inn, ← mul_kronecker_mul, Matrix.one_mul, interaction]

/-- A spectator Hamiltonian drops out of the interaction picture. -/
theorem interaction_spectator {K₁ K₂ Z : Matrix n n ℂ} (h₁ : Commute Z K₁) (h₂ : Commute Z K₂) (t : ℝ) :
    interaction (K₁ + Z) (K₂ + Z) t = interaction K₁ K₂ t := by
  have h3 : ex (-Complex.I * t) Z * ex (Complex.I * t) Z = 1 := by
    rw [← ex_add, neg_mul, neg_add_cancel, ex_zero]
  rw [interaction, ex_add_of_commute h₁.symm, add_comm K₂ Z, ex_add_of_commute h₂]
  calc _ = ex (-Complex.I * t) K₁ * (ex (-Complex.I * t) Z * ex (Complex.I * t) Z) *
        ex (Complex.I * t) K₂ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h3, Matrix.mul_one, interaction]

/-! ### The contour identity of Eq. (301) -/

/-- The continuation of `Θ_t(Y)` to complex times. -/
def flow (K K₀ Y : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  ex (Complex.I / 2 * z) K * ex (-(Complex.I / 2) * z) K₀ * Y * ex (Complex.I / 2 * z) K₀ *
    ex (-(Complex.I / 2) * z) K

theorem differentiable_flow (K K₀ Y : Matrix n n ℂ) : Differentiable ℂ (flow K K₀ Y) := fun z =>
  ((((((hasDerivAt_ex K (Complex.I / 2) z).mul (hasDerivAt_ex K₀ (-(Complex.I / 2)) z)).mul_const Y).mul
    (hasDerivAt_ex K₀ (Complex.I / 2) z)).mul (hasDerivAt_ex K (-(Complex.I / 2)) z))).differentiableAt

theorem flow_real {K K₀ : Matrix n n ℂ} (hK : K.IsHermitian) (hK₀ : K₀.IsHermitian) (Y : Matrix n n ℂ)
    (t : ℝ) : flow K K₀ Y t =
      interaction K K₀ (-(t / 2)) * Y * (interaction K K₀ (-(t / 2)))ᴴ := by
  have e1 : -Complex.I * ((-(t / 2) : ℝ) : ℂ) = Complex.I / 2 * t := by push_cast; ring
  have e2 : Complex.I * ((-(t / 2) : ℝ) : ℂ) = -(Complex.I / 2) * t := by push_cast; ring
  rw [interaction_conjTranspose hK hK₀, interaction, interaction, e1, e2, flow]
  simp only [Matrix.mul_assoc]

theorem flow_shift {K K₀ : Matrix n n ℂ} (hK : K.IsHermitian) (hK₀ : K₀.IsHermitian) (Y : Matrix n n ℂ)
    (t : ℝ) : flow K K₀ Y (t + Complex.I) = gibbsRoot K * (interaction K K₀ (-(t / 2)) *
      ((gibbsRoot K₀)⁻¹ * Y * gibbsRoot K₀) * (interaction K K₀ (-(t / 2)))ᴴ) * (gibbsRoot K)⁻¹ := by
  have h1 : Complex.I / 2 * (t + Complex.I) = -(1 / 2) + Complex.I / 2 * t := by
    linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
  have h2 : -(Complex.I / 2) * (t + Complex.I) = -(Complex.I / 2) * t + 1 / 2 := by
    linear_combination (-(1 / 2 : ℂ)) * Complex.I_mul_I
  have h3 : ∀ A : Matrix n n ℂ, ex (-(1 / 2)) A = gibbsRoot A := fun A => rfl
  have h4 : ex (Complex.I / 2 * t) K₀ * gibbsRoot K₀ = gibbsRoot K₀ * ex (Complex.I / 2 * t) K₀ := by
    rw [← h3, ← ex_add, ← ex_add, add_comm]
  rw [← flow_real hK hK₀, flow, flow, h1, h2, ex_add, ex_add, ex_add, ex_add, h3, h3, gibbsRoot_inv,
    gibbsRoot_inv]
  simp only [Matrix.mul_assoc]

theorem norm_flow_le {K K₀ : Matrix n n ℂ} (hK : K.IsHermitian) (hK₀ : K₀.IsHermitian) (Y : Matrix n n ℂ)
    (x : ℝ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : ‖flow K K₀ Y (x + y * Complex.I)‖ ≤
      Real.exp (1 / 2 * ‖K‖) * Real.exp (1 / 2 * ‖K₀‖) * ‖Y‖ * Real.exp (1 / 2 * ‖K₀‖) *
        Real.exp (1 / 2 * ‖K‖) := by
  have r : ∀ c : ℂ, c = Complex.I / 2 ∨ c = -(Complex.I / 2) →
      |(c * ((x : ℂ) + y * Complex.I)).re| ≤ 1 / 2 := by
    rintro c (rfl | rfl)
    · have e : (Complex.I / 2 * ((x : ℂ) + y * Complex.I)).re = -(y / 2) := by
        have : Complex.I / 2 * ((x : ℂ) + y * Complex.I) =
            ((-(y / 2) : ℝ) : ℂ) + ((x / 2 : ℝ) : ℂ) * Complex.I := by
          push_cast; linear_combination (y / 2 : ℂ) * Complex.I_mul_I
        rw [this]; simp
      rw [e, abs_neg, abs_of_nonneg (by linarith)]; linarith
    · have e : (-(Complex.I / 2) * ((x : ℂ) + y * Complex.I)).re = y / 2 := by
        have : -(Complex.I / 2) * ((x : ℂ) + y * Complex.I) =
            ((y / 2 : ℝ) : ℂ) + ((-(x / 2) : ℝ) : ℂ) * Complex.I := by
          push_cast; linear_combination (-(y / 2) : ℂ) * Complex.I_mul_I
        rw [this]; simp
      rw [e, abs_of_nonneg (by linarith)]; linarith
  have b : ∀ {A : Matrix n n ℂ}, A.IsHermitian → ∀ c : ℂ, c = Complex.I / 2 ∨ c = -(Complex.I / 2) →
      ‖ex (c * ((x : ℂ) + y * Complex.I)) A‖ ≤ Real.exp (1 / 2 * ‖A‖) := fun hA c hc =>
    (norm_ex_le hA _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (r c hc) (norm_nonneg _)))
  rw [flow]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ (b hK _ (Or.inr rfl)) (norm_nonneg _) (by positivity))
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ (b hK₀ _ (Or.inl rfl)) (norm_nonneg _) (by positivity))
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_mul_le _ _).trans (mul_le_mul (b hK _ (Or.inl rfl)) (b hK₀ _ (Or.inr rfl)) (norm_nonneg _)
    (by positivity))

end Picture

/-! ### Scalar bounds for a small error `ε` and `s = ε (1 + Λ)` -/

section Scalar
variable {ε s : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ s) (h2 : s ≤ 1 / 1000)
include h0 h1 h2

theorem scalar₁ : ε * (1 + ε) + ε ≤ 201 / 100 * ε := by nlinarith
theorem scalar₂ : ε * (1 + 3 * ε) + 3 * ε ≤ 401 / 100 * ε := by nlinarith
theorem scalar₃ : 8 * s * (1 + ε) + ε ≤ 902 / 100 * s := by nlinarith
theorem scalar₄ : ε * (1 + 10 * s) + 10 * s ≤ 1102 / 100 * s := by nlinarith
theorem scalar₅ : 3 * ε * (1 + 1102 / 100 * s) + 1102 / 100 * s + 201 / 100 * ε ≤ 17 * s := by nlinarith

theorem scalar₆ :
    (ε * (1 + 190 * s) + 190 * s) * (1 + 201 / 100 * ε) + 201 / 100 * ε ≤ 195 * s := by
  have hs : 0 ≤ s := h0.trans h1
  have h3 : ε * (1 + 190 * s) ≤ 119 / 100 * s := by nlinarith
  have h4 : (ε * (1 + 190 * s) + 190 * s) * (1 + 201 / 100 * ε) ≤
      (119 / 100 * s + 190 * s) * (1 + 3 / 1000) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  linarith

omit h2 in
theorem scalar₇ :
    401 / 100 * ε * (101 / 100 * (101 / 100)) + 1 * (101 / 100 * (902 / 100 * s)) ≤ 14 * s := by linarith

end Scalar

end LinkedOperations

open LinkedOperations

variable {o ι : Type*} [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]

/-! ### The data and the hypotheses -/

/-- The matrices of Proposition 10. The Hilbert space is the product of an outside, with index `o`, and an
inside, with index `ι`. All matrices except the central ratio `G` and the exterior amplitude factor across
the cut, and their outside and inside factors carry the letters `o` and `i`. -/
structure LinkedData (o ι : Type*) where
  /-- The Hamiltonian of the band `P` with the central cut open, `S = e^{-K/2}`. -/
  Ko : Matrix o o ℂ
  Ki : Matrix ι ι ℂ
  /-- The same with the outer edges of the narrow band `P₀` cut as well, `S₀' = e^{-K₀/2}`. -/
  Ko₀ : Matrix o o ℂ
  Ki₀ : Matrix ι ι ℂ
  /-- The ratio at the central cut. -/
  G : Matrix (o × ι) (o × ι) ℂ
  /-- The isolated amplitudes of the two sides, `R = L_o ⊗ M`, Eq. (290). -/
  Lo : Matrix o o ℂ
  M : Matrix ι ι ℂ
  /-- The ratio `G_*` at the outer cut. -/
  Gso : Matrix o o ℂ
  Gsi : Matrix ι ι ℂ
  /-- The relative error `E_P` of the regular amplitude on `P`, Eq. (249). -/
  Eo : Matrix o o ℂ
  Ei : Matrix ι ι ℂ
  /-- The unitary `V = U_*† Z_P` of Eq. (297). -/
  Vo : Matrix o o ℂ
  Vi : Matrix ι ι ℂ
  /-- The exterior amplitude `L_*`. -/
  Lx : Matrix (o × ι) (o × ι) ℂ

namespace LinkedData
variable (X : LinkedData o ι)

/-- The Hamiltonian of the band `P` with the central cut open. -/
def K : Matrix (o × ι) (o × ι) ℂ := X.Ko ⊗ₖ 1 + 1 ⊗ₖ X.Ki

/-- The Hamiltonian of the band with the edges of `P₀` cut as well. -/
def K₀ : Matrix (o × ι) (o × ι) ℂ := X.Ko₀ ⊗ₖ 1 + 1 ⊗ₖ X.Ki₀

/-- `S = e^{-K/2}`. -/
def S : Matrix (o × ι) (o × ι) ℂ := gibbsRoot X.K

/-- `S₀' = e^{-K₀/2}`. -/
def S₀ : Matrix (o × ι) (o × ι) ℂ := gibbsRoot X.K₀

/-- `G_* = G_{*,o} ⊗ G_{*,i}`. -/
def Gs : Matrix (o × ι) (o × ι) ℂ := X.Gso ⊗ₖ X.Gsi

/-- `E_P = E_o ⊗ E_i`. -/
def E : Matrix (o × ι) (o × ι) ℂ := X.Eo ⊗ₖ X.Ei

/-- `V = V_o ⊗ V_i`. -/
def V : Matrix (o × ι) (o × ι) ℂ := X.Vo ⊗ₖ X.Vi

/-- `R = L_o ⊗ M`, Eq. (290). -/
def R : Matrix (o × ι) (o × ι) ℂ := X.Lo ⊗ₖ X.M

/-- **Eq. (290).** The outside weight `Q = Tr_in[(1 ⊗ M† M) G G†]`. -/
def Q : Matrix o o ℂ := matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ (X.Mᴴ * X.M)) * (X.G * X.Gᴴ))

/-- The weight `Tr_in[(1 ⊗ V_i† M M† V_i) G G†]` on the left of Eq. (298). -/
def Q' : Matrix o o ℂ :=
  matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ (X.Viᴴ * (X.M * X.Mᴴ) * X.Vi)) * (X.G * X.Gᴴ))

omit [DecidableEq ι] in
theorem Q_eq : X.Q = unitalMap (colKr o X.Mᴴ) (X.G * X.Gᴴ) := by
  rw [unitalMap_colKr, conjTranspose_conjTranspose, Q]

omit [DecidableEq ι] in
theorem Q'_eq : X.Q' = unitalMap (colKr o (X.Viᴴ * X.M)) (X.G * X.Gᴴ) := by
  rw [unitalMap_colKr, conjTranspose_mul, conjTranspose_conjTranspose, Q']
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem Q_isHermitian : X.Q.IsHermitian := by
  rw [Q_eq]; exact unitalMap_isHermitian _ (isHermitian_mul_conjTranspose_self X.G)

/-- `√Q`. -/
def rootQ : Matrix o o ℂ := hermFn X.Q_isHermitian Real.sqrt

/-- **Eq. (293).** `Y₀ = Y(S₀' G)`. -/
def Y₀ : Matrix (o × ι) (o × ι) ℂ := polarY (X.S₀ * X.G)

/-- **Eq. (293).** `W₀ = √Q S₀'ₒ (S₀'ₒ Q S₀'ₒ)^{-1/2} = Y(S₀'ₒ √Q)`. -/
def W₀ : Matrix o o ℂ := polarY (gibbsRoot X.Ko₀ * X.rootQ)

/-- **Eq. (293).** `T₀ = Y₀† G† Q^{-1/2} W₀`. -/
def T₀ : Matrix (o × ι) (o × ι) ℂ := X.Y₀ᴴ * X.Gᴴ * (X.rootQ⁻¹ ⊗ₖ 1) * (X.W₀ ⊗ₖ 1)

/-- **Eq. (293).** `D₀ = Y₀ W₀†`. -/
def D₀ : Matrix (o × ι) (o × ι) ℂ := X.Y₀ * (X.W₀ᴴ ⊗ₖ 1)

/-- **Eq. (299).** `W(t) = S^{-it} (S₀')^{it} = e^{itK/2} e^{-itK₀/2}`. -/
def W (t : ℝ) : Matrix (o × ι) (o × ι) ℂ := interaction X.K X.K₀ (-(t / 2))

/-- The outside factor of `W(t)`. -/
def Wo (t : ℝ) : Matrix o o ℂ := interaction X.Ko X.Ko₀ (-(t / 2))

/-- The inside factor of `W(t)`. -/
def Wi (t : ℝ) : Matrix ι ι ℂ := interaction X.Ki X.Ki₀ (-(t / 2))

/-- **Eq. (299).** `Θ_t(O) = W(t) O W(t)†`. -/
def Θ (t : ℝ) (O : Matrix (o × ι) (o × ι) ℂ) : Matrix (o × ι) (o × ι) ℂ := X.W t * O * (X.W t)ᴴ

/-- **Eq. (300).** `T̂ = ∫ μ(t) Θ_t(T₀) dt`. -/
def That : Matrix (o × ι) (o × ι) ℂ := ∫ t : ℝ, Kernel.nuA t • X.Θ t X.T₀

/-- **Eq. (300).** The physical operation `T = V T̂ V†`. -/
def T : Matrix (o × ι) (o × ι) ℂ := X.V * X.That * X.Vᴴ

/-- **Eq. (301).** The copy operation `D = G⁻¹ G_*⁻¹ E⁻¹ S⁻¹ T̂ S E G_* √Q`. -/
def D : Matrix (o × ι) (o × ι) ℂ :=
  X.G⁻¹ * X.Gs⁻¹ * X.E⁻¹ * X.S⁻¹ * X.That * X.S * X.E * X.Gs * (X.rootQ ⊗ₖ 1)

end LinkedData

/-- Conjugation by `A` moves `U` and its adjoint by at most `ε`, as in Eq. (302). -/
def LinkedOperations.Quiet {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ) (ε : ℝ) : Prop :=
  ‖A⁻¹ * U * A - U‖ ≤ ε ∧ ‖A⁻¹ * Uᴴ * A - Uᴴ‖ ≤ ε

theorem LinkedOperations.Quiet.mono {n : Type*} [Fintype n] [DecidableEq n] {A U : Matrix n n ℂ} {ε ε' : ℝ}
    (h : Quiet A U ε) (hε : ε ≤ ε') : Quiet A U ε' := ⟨h.1.trans hε, h.2.trans hε⟩

/-- The algebraic hypotheses on the data: Hermitian Hamiltonians, unitary `V`, invertible ratios and
errors, and a normalized inside amplitude. -/
structure LinkedData.Regular (X : LinkedData o ι) : Prop where
  hermKo : X.Ko.IsHermitian
  hermKi : X.Ki.IsHermitian
  hermKo₀ : X.Ko₀.IsHermitian
  hermKi₀ : X.Ki₀.IsHermitian
  unitary_Vo : X.Vo ∈ unitary (Matrix o o ℂ)
  unitary_Vi : X.Vi ∈ unitary (Matrix ι ι ℂ)
  isUnit_G : IsUnit X.G
  isUnit_Gso : IsUnit X.Gso
  isUnit_Gsi : IsUnit X.Gsi
  isUnit_Eo : IsUnit X.Eo
  isUnit_Ei : IsUnit X.Ei
  /-- The inside amplitude is normalized in the Hilbert-Schmidt norm. -/
  trace_M : trace (X.Mᴴ * X.M) = 1

/-- The hypotheses of Proposition 10. The geometry enters only through commuting operators and norm
estimates. All matrices and inverses except `S` have norm at most `e^Λ`, and `T₁` is the time up to which
the evolutions are local. -/
structure LinkedBounds (X : LinkedData o ι) (ε Λ T₁ : ℝ) : Prop extends X.Regular where
  /-- Eq. (297), `R = V (S ⊗ L_*) E_P G_*`. -/
  factor : X.R = X.V * (X.S * X.Lx) * X.E * X.Gs
  /-- The exterior amplitude commutes with the operators on the band. -/
  comm_Lx_K : Commute X.Lx X.K
  comm_Lx_K₀ : Commute X.Lx X.K₀
  comm_Lx_T₀ : Commute X.Lx X.T₀
  /-- The outer cut is far from the center, so `G_*` commutes with the narrow band solution. -/
  comm_Gs_G : Commute X.Gs X.G
  comm_Gs_Q : Commute X.Gs (X.Q ⊗ₖ 1)
  comm_Gs_Y₀ : Commute X.Gs X.Y₀
  comm_Gs_W₀ : Commute X.Gs (X.W₀ ⊗ₖ 1)
  nonneg : 0 ≤ Λ
  time_nonneg : 0 ≤ T₁
  /-- The tails of the two kernels beyond `T₁` absorb the size of all matrices. -/
  time : Real.exp (8 * Λ) * Real.exp (-(1 / 8) * Real.exp T₁) ≤ ε
  norm_G : ‖X.G‖ ≤ Real.exp Λ
  norm_G_inv : ‖X.G⁻¹‖ ≤ Real.exp Λ
  norm_Gs : ‖X.Gs‖ ≤ Real.exp Λ
  norm_Gs_inv : ‖X.Gs⁻¹‖ ≤ Real.exp Λ
  norm_E : ‖X.E‖ ≤ Real.exp Λ
  norm_E_inv : ‖X.E⁻¹‖ ≤ Real.exp Λ
  /-- Eq. (302), for the evolution on each side and the similarities by `G`, `G_* G` and `G_*`. -/
  quiet_G_out : ∀ t, |t| ≤ T₁ → Quiet X.G (X.Wo t ⊗ₖ 1) ε
  quiet_G_inn : ∀ t, |t| ≤ T₁ → Quiet X.G (1 ⊗ₖ X.Wi t) ε
  quiet_GsG_out : ∀ t, |t| ≤ T₁ → Quiet (X.Gs * X.G) (X.Wo t ⊗ₖ 1) ε
  quiet_GsG_inn : ∀ t, |t| ≤ T₁ → Quiet (X.Gs * X.G) (1 ⊗ₖ X.Wi t) ε
  quiet_Gs_inn : ∀ t, |t| ≤ T₁ → Quiet X.Gs (1 ⊗ₖ X.Wi t) ε
  /-- Eq. (249), the weighted bounds on the relative error of the amplitude and its two factors. -/
  err_inv : ‖(X.Gs * X.G)⁻¹ * (X.E⁻¹ - 1) * (X.Gs * X.G)‖ ≤ ε
  err_out : ‖(X.Gs * X.G)⁻¹ * ((X.Eo - 1) ⊗ₖ 1) * (X.Gs * X.G)‖ ≤ ε
  err_inn : ‖X.Gs⁻¹ * (1 ⊗ₖ (X.Ei - 1)) * X.Gs‖ ≤ ε
  /-- The evolution barely moves the two polar unitaries, by Lemma 18. -/
  fixed_Y₀ : ∀ t, |t| ≤ T₁ → ‖X.Θ t X.Y₀ - X.Y₀‖ ≤ ε
  fixed_W₀ : ∀ t, |t| ≤ T₁ → ‖X.Θ t (X.W₀ ⊗ₖ 1) - X.W₀ ⊗ₖ 1‖ ≤ ε
  /-- Eq. (298), the relative order of the two weights. -/
  weight_ge : ((1 - ε : ℝ) : ℂ) • X.Q ≤ X.Q'
  weight_le : X.Q' ≤ ((1 + ε : ℝ) : ℂ) • X.Q

variable {X : LinkedData o ι} {ε Λ T₁ : ℝ}

/-! ### Identities -/

namespace LinkedData
variable (X)

theorem S₀_eq : X.S₀ = gibbsRoot X.Ko₀ ⊗ₖ gibbsRoot X.Ki₀ := ex_cut _ _ _

theorem W_eq_exp (t : ℝ) : X.W t = NormedSpace.exp ((Complex.I * t / 2) • X.K) *
    NormedSpace.exp (-(Complex.I * t / 2) • X.K₀) := by
  rw [W, interaction_eq]
  congr 3 <;> (push_cast; ring)

theorem W_eq (t : ℝ) : X.W t = X.Wo t ⊗ₖ X.Wi t := interaction_cut _ _ _ _ _

theorem W_eq_mul (t : ℝ) : X.W t = (X.Wo t ⊗ₖ 1) * (1 ⊗ₖ X.Wi t) := by rw [W_eq, kron_eq]

theorem continuous_W : Continuous X.W := (continuous_interaction _ _).comp (by fun_prop)

theorem continuous_Θ (O : Matrix (o × ι) (o × ι) ℂ) : Continuous fun t => X.Θ t O :=
  (X.continuous_W.mul continuous_const).mul X.continuous_W.matrix_conjTranspose

omit [DecidableEq ι] in
theorem rootQ_isHermitian : X.rootQ.IsHermitian := hermFn_isHermitian _ _

theorem posSemidef_Q : X.Q.PosSemidef := by
  have h : (X.G * X.Gᴴ).PosSemidef := posSemidef_self_mul_conjTranspose X.G
  refine posSemidef_of_quad X.Q_isHermitian fun v => ?_
  rw [Q_eq, quad_unitalMap]
  exact sum_nonneg fun a _ => quad_nonneg h _

theorem rootQ_sq : X.rootQ * X.rootQ = X.Q := hermFn_sqrt_sq X.posSemidef_Q

omit [DecidableEq ι] in
theorem rootQ_posSemidef : X.rootQ.PosSemidef := hermFn_posSemidef _ fun _ => Real.sqrt_nonneg _

/-- What commutes with `Q ⊗ 1` commutes with `√Q ⊗ 1`. -/
theorem commute_rootQ {P : Matrix (o × ι) (o × ι) ℂ} (h : Commute P (X.Q ⊗ₖ 1)) :
    Commute P (X.rootQ ⊗ₖ 1) := by
  have h1 : (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ)).PosSemidef := X.rootQ_posSemidef.kronecker PosSemidef.one
  have h2 : (X.Q ⊗ₖ (1 : Matrix ι ι ℂ)).PosSemidef := X.posSemidef_Q.kronecker PosSemidef.one
  have h3 : X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ) = hermFn h2.1 Real.sqrt := by
    refine posSemidef_sqrt_unique (hermFn_posSemidef _ fun _ => Real.sqrt_nonneg _) h1 ?_
    rw [← out_mul, rootQ_sq, hermFn_sqrt_sq h2]
  rw [h3]
  exact commute_hermFn _ h _

end LinkedData

namespace LinkedData.Regular
variable (h : X.Regular)
include h

theorem hermK : X.K.IsHermitian := (isHermitian_out h.hermKo).add (isHermitian_inn h.hermKi)
theorem hermK₀ : X.K₀.IsHermitian := (isHermitian_out h.hermKo₀).add (isHermitian_inn h.hermKi₀)

theorem unitary_V : X.V ∈ unitary (Matrix (o × ι) (o × ι) ℂ) := unitary_kron h.unitary_Vo h.unitary_Vi

theorem isUnit_Gs : IsUnit X.Gs := by
  refine isUnit_of_mul (B := X.Gso⁻¹ ⊗ₖ X.Gsi⁻¹) ?_
  rw [LinkedData.Gs, ← mul_kronecker_mul, unit_mul_inv h.isUnit_Gso, unit_mul_inv h.isUnit_Gsi,
    one_kronecker_one]

theorem isUnit_E : IsUnit X.E := by
  refine isUnit_of_mul (B := X.Eo⁻¹ ⊗ₖ X.Ei⁻¹) ?_
  rw [LinkedData.E, ← mul_kronecker_mul, unit_mul_inv h.isUnit_Eo, unit_mul_inv h.isUnit_Ei,
    one_kronecker_one]

theorem sumKr : ∑ k, (colKr o X.Mᴴ k)ᴴ * colKr o X.Mᴴ k = 1 :=
  sum_colKr (by rw [conjTranspose_conjTranspose]; exact h.trace_M)

theorem nonempty_inside : Nonempty ι := by
  by_contra hι
  rw [not_nonempty_iff] at hι
  have := h.trace_M
  rw [trace, univ_eq_empty, sum_empty] at this
  exact zero_ne_one this

theorem posDef_Q : X.Q.PosDef := by
  rw [LinkedData.Q_eq]
  refine unitalMap_posDef h.sumKr ?_
  have h1 : (X.G * X.Gᴴ).PosSemidef := posSemidef_self_mul_conjTranspose X.G
  exact h1.posDef_iff_isUnit.mpr (h.isUnit_G.mul (isUnit_adj h.isUnit_G))

theorem posDef_rootQ : X.rootQ.PosDef :=
  hermFn_posDef _ fun i => Real.sqrt_pos.mpr (h.posDef_Q.eigenvalues_pos i)

theorem isUnit_rootQ : IsUnit X.rootQ := h.posDef_rootQ.isUnit

/-- The boundary test on the outside, Eq. (253) with the inside density `M† M`. -/
theorem boundary : BoundaryTest (colKr o X.Mᴴ) X.G X.G⁻¹ X.rootQ X.rootQ⁻¹ where
  inv := unit_mul_inv h.isUnit_G
  root := by rw [X.rootQ_sq, X.Q_eq]
  hermR := X.rootQ_isHermitian
  invR := unit_mul_inv h.isUnit_rootQ

theorem unitary_Y₀ : X.Y₀ ∈ unitary (Matrix (o × ι) (o × ι) ℂ) :=
  polarY_mem_unitary ((isUnit_gibbsRoot _).mul h.isUnit_G)

theorem unitary_W₀ : X.W₀ ∈ unitary (Matrix o o ℂ) :=
  polarY_mem_unitary ((isUnit_gibbsRoot _).mul h.isUnit_rootQ)

theorem unitary_W₀' : X.W₀ ⊗ₖ (1 : Matrix ι ι ℂ) ∈ unitary (Matrix (o × ι) (o × ι) ℂ) :=
  unitary_kron h.unitary_W₀ (one_mem _)

theorem unitary_D₀ : X.D₀ ∈ unitary (Matrix (o × ι) (o × ι) ℂ) :=
  mul_mem h.unitary_Y₀ (unitary_kron (unitary_adj h.unitary_W₀) (one_mem _))

theorem unitary_W (t : ℝ) : X.W t ∈ unitary (Matrix (o × ι) (o × ι) ℂ) :=
  interaction_mem_unitary h.hermK h.hermK₀ _

theorem unitary_Wo (t : ℝ) : X.Wo t ∈ unitary (Matrix o o ℂ) :=
  interaction_mem_unitary h.hermKo h.hermKo₀ _

theorem unitary_Wi (t : ℝ) : X.Wi t ∈ unitary (Matrix ι ι ℂ) :=
  interaction_mem_unitary h.hermKi h.hermKi₀ _

/-- **Eq. (296).** -/
theorem outside_identity : X.rootQ⁻¹ * X.W₀ * gibbsRoot X.Ko₀ = gibbsRoot X.Ko₀ * (X.W₀ᴴ * X.rootQ⁻¹) := by
  have hr := unit_inv_mul h.isUnit_rootQ
  have hr' := unit_mul_inv h.isUnit_rootQ
  have hu := unitary_mul_adj h.unitary_W₀
  have h1 : X.W₀ᴴ * (X.rootQ * gibbsRoot X.Ko₀) = gibbsRoot X.Ko₀ * X.rootQ * X.W₀ := by
    have h2 := polarY_adj_mul ((isUnit_gibbsRoot X.Ko₀).mul h.isUnit_rootQ)
    rwa [conjTranspose_mul, X.rootQ_isHermitian.eq, gibbsRoot_conjTranspose h.hermKo₀] at h2
  set s := gibbsRoot X.Ko₀
  set r := X.rootQ
  calc r⁻¹ * X.W₀ * s = r⁻¹ * X.W₀ * s * (r * (X.W₀ * X.W₀ᴴ) * r⁻¹) := by
        rw [hu, Matrix.mul_one, hr', Matrix.mul_one]
    _ = r⁻¹ * X.W₀ * (s * r * X.W₀) * (X.W₀ᴴ * r⁻¹) := by simp only [Matrix.mul_assoc]
    _ = r⁻¹ * X.W₀ * (X.W₀ᴴ * (r * s)) * (X.W₀ᴴ * r⁻¹) := by rw [h1]
    _ = r⁻¹ * (X.W₀ * X.W₀ᴴ) * (r * s) * (X.W₀ᴴ * r⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (r⁻¹ * r) * s * (X.W₀ᴴ * r⁻¹) := by rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hr, Matrix.one_mul]

/-- **Eq. (294).** `T₀ S₀' = S₀' G D₀ Q^{-1/2}` exactly. -/
theorem narrow_identity : X.T₀ * X.S₀ = X.S₀ * (X.G * X.D₀ * (X.rootQ⁻¹ ⊗ₖ 1)) := by
  have hS : X.S₀ᴴ = X.S₀ := gibbsRoot_conjTranspose h.hermK₀
  have h1 : X.Y₀ᴴ * (X.Gᴴ * X.S₀) = X.S₀ * X.G * X.Y₀ := by
    have h2 := polarY_adj_mul ((isUnit_gibbsRoot X.K₀).mul h.isUnit_G)
    rw [conjTranspose_mul] at h2
    change X.Y₀ᴴ * (X.Gᴴ * X.S₀ᴴ) = X.S₀ * X.G * X.Y₀ at h2
    rwa [hS] at h2
  have h2 : (X.rootQ⁻¹ ⊗ₖ (1 : Matrix ι ι ℂ)) * (X.W₀ ⊗ₖ 1) * X.S₀ =
      X.S₀ * ((X.W₀ᴴ ⊗ₖ 1) * (X.rootQ⁻¹ ⊗ₖ 1)) := by
    rw [← out_mul, ← out_mul, X.S₀_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, h.outside_identity,
      Matrix.one_mul, Matrix.mul_one]
  calc X.T₀ * X.S₀ = X.Y₀ᴴ * X.Gᴴ * ((X.rootQ⁻¹ ⊗ₖ 1) * (X.W₀ ⊗ₖ 1) * X.S₀) := by
        rw [LinkedData.T₀]; simp only [Matrix.mul_assoc]
    _ = X.Y₀ᴴ * (X.Gᴴ * X.S₀) * ((X.W₀ᴴ ⊗ₖ 1) * (X.rootQ⁻¹ ⊗ₖ 1)) := by
        rw [h2]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, LinkedData.D₀]; simp only [Matrix.mul_assoc]

end LinkedData.Regular

namespace LinkedBounds
variable (h : LinkedBounds X ε Λ T₁)
include h

theorem norm_rootQ : ‖X.rootQ‖ ≤ Real.exp Λ := (root_norm_le h.boundary h.sumKr).1.trans h.norm_G
theorem norm_rootQ_inv : ‖X.rootQ⁻¹‖ ≤ Real.exp Λ :=
  (root_norm_le h.boundary h.sumKr).2.trans h.norm_G_inv

end LinkedBounds

namespace LinkedData.Regular
variable (h : X.Regular)
include h

theorem norm_Θ_le (t : ℝ) (O : Matrix (o × ι) (o × ι) ℂ) : ‖X.Θ t O‖ ≤ ‖O‖ :=
  norm_conj_unitary_le (h.unitary_W t) O

theorem Θ_out (t : ℝ) (y : Matrix o o ℂ) :
    X.Θ t (y ⊗ₖ 1) = (X.Wo t * y * (X.Wo t)ᴴ) ⊗ₖ (1 : Matrix ι ι ℂ) := by
  rw [LinkedData.Θ, X.W_eq, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, unitary_mul_adj (h.unitary_Wi t)]

/-- Averages of evolved operators exist for both kernels. -/
theorem integrable_Θ {ν : ℝ → ℂ} (hν : Kern ν) (O : Matrix (o × ι) (o × ι) ℂ) :
    Integrable fun t => ν t • X.Θ t O :=
  (hν.average_sub_le (X.continuous_Θ O) 0 le_rfl (norm_nonneg O) (norm_nonneg O)
    (fun t _ => by rw [sub_zero]; exact h.norm_Θ_le t O)
    (fun t => by rw [sub_zero]; exact h.norm_Θ_le t O)).1

/-- **Eq. (301), first line.** `T̂ S = S ∫ μ(t + i) Θ_t(G D₀ Q^{-1/2}) dt`. -/
theorem copy_formula :
    X.That * X.S = X.S * ∫ t : ℝ, nuI t • X.Θ t (X.G * X.D₀ * (X.rootQ⁻¹ ⊗ₖ 1)) := by
  set Z := X.G * X.D₀ * (X.rootQ⁻¹ ⊗ₖ (1 : Matrix ι ι ℂ)) with hZ
  have hS := isUnit_gibbsRoot X.K
  have hS₀ := isUnit_gibbsRoot X.K₀
  have hY : X.S₀⁻¹ * X.T₀ * X.S₀ = Z := by
    rw [Matrix.mul_assoc, h.narrow_identity, ← Matrix.mul_assoc]
    change (gibbsRoot X.K₀)⁻¹ * gibbsRoot X.K₀ * _ = _
    rw [unit_inv_mul hS₀, Matrix.one_mul]
  have hsh := shift_unit (differentiable_flow X.K X.K₀ X.T₀)
    (fun x y h0 h1 => norm_flow_le h.hermK h.hermK₀ X.T₀ x h0 h1)
  have e1 : ∀ t : ℝ, flow X.K X.K₀ X.T₀ t = X.Θ t X.T₀ := fun t => flow_real h.hermK h.hermK₀ _ t
  have e2 : ∀ t : ℝ, flow X.K X.K₀ X.T₀ (t + Complex.I) = X.S * X.Θ t Z * X.S⁻¹ := fun t => by
    rw [flow_shift h.hermK h.hermK₀, ← hY]; rfl
  simp only [e1, e2] at hsh
  have e3 : X.That = X.S * (∫ t : ℝ, nuI t • X.Θ t Z) * X.S⁻¹ := by
    rw [mul_integral_mul (h.integrable_Θ kern_I Z)]
    have e4 : ∀ t : ℝ, X.S * (nuI t • X.Θ t Z) * X.S⁻¹ =
        (Kernel.mass : ℂ)⁻¹ • (Kernel.bump (t + Complex.I) • (X.S * X.Θ t Z * X.S⁻¹)) := fun t => by
      rw [smul_conj, nuI, ← smul_smul]
    simp only [e4]
    rw [integral_smul, hsh, ← integral_smul, LinkedData.That]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [Kernel.nuA, ← smul_smul]
  rw [e3, Matrix.mul_assoc _ X.S⁻¹]
  change _ * ((gibbsRoot X.K)⁻¹ * gibbsRoot X.K) = _
  rw [unit_inv_mul hS, Matrix.mul_one]

/-- The remaining cost of the band in the inverse bound. -/
theorem norm_S_mul_le : ‖X.S‖ * ‖X.S⁻¹‖ ≤ Real.exp ‖X.K‖ := by
  have hK := h.hermK
  have h1 : ‖X.S‖ ≤ Real.exp (1 / 2 * ‖X.K‖) := by
    have := norm_ex_le hK (-(1 / 2))
    have e : |(-(1 / 2) : ℂ).re| = 1 / 2 := by norm_num [abs_of_pos]
    rwa [e] at this
  have h2 : ‖X.S⁻¹‖ ≤ Real.exp (1 / 2 * ‖X.K‖) := by
    have := norm_ex_le hK (1 / 2)
    have e : |(1 / 2 : ℂ).re| = 1 / 2 := by norm_num [abs_of_pos]
    rw [e] at this
    rw [LinkedData.S, gibbsRoot_inv]; exact this
  calc _ ≤ Real.exp (1 / 2 * ‖X.K‖) * Real.exp (1 / 2 * ‖X.K‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- What commutes with the evolution and with `T₀` commutes with the average. -/
theorem commute_That {P : Matrix (o × ι) (o × ι) ℂ} (hW : ∀ t, Commute P (X.W t)) (hT : Commute P X.T₀) :
    Commute P X.That :=
  commute_integral (h.integrable_Θ kern_A X.T₀) fun t =>
    (((hW t).mul_right hT).mul_right (commute_adj_of_unitary (h.unitary_W t) (hW t))).smul_right _

omit h in
theorem commute_W {P : Matrix (o × ι) (o × ι) ℂ} (h₁ : Commute P X.K) (h₂ : Commute P X.K₀) (t : ℝ) :
    Commute P (X.W t) := (commute_ex h₁ _).mul_right (commute_ex h₂ _)

/-- **Eq. (291), first line.** The exact relation `T R √Q = R G D`. It uses only the factorization of
Eq. (297) and an exterior amplitude that commutes with the band. -/
theorem exact_relation (factor : X.R = X.V * (X.S * X.Lx) * X.E * X.Gs) (cK : Commute X.Lx X.K)
    (cK₀ : Commute X.Lx X.K₀) (cT₀ : Commute X.Lx X.T₀) :
    X.T * X.R * (X.rootQ ⊗ₖ 1) = X.R * X.G * X.D := by
  have hV := unitary_adj_mul h.unitary_V
  have hG := unit_mul_inv h.isUnit_G
  have hGs := unit_mul_inv h.isUnit_Gs
  have hE := unit_mul_inv h.isUnit_E
  have hS : X.S * X.S⁻¹ = 1 := unit_mul_inv (isUnit_gibbsRoot X.K)
  have hLS : Commute X.Lx X.S := commute_ex cK _
  have hLT := h.commute_That (commute_W cK cK₀) cT₀
  set q := X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ)
  have e1 : X.T * X.R * q = X.V * (X.That * X.S * X.Lx) * X.E * X.Gs * q := by
    rw [factor, LinkedData.T]
    calc _ = X.V * X.That * (X.Vᴴ * X.V) * (X.S * X.Lx) * X.E * X.Gs * q := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have e2 : X.R * X.G * X.D = X.V * (X.Lx * X.That * X.S) * X.E * X.Gs * q := by
    rw [factor, LinkedData.D]
    calc _ = X.V * X.S * X.Lx * X.E * X.Gs * (X.G * X.G⁻¹) * X.Gs⁻¹ * X.E⁻¹ * X.S⁻¹ * X.That * X.S * X.E *
          X.Gs * q := by simp only [Matrix.mul_assoc]; rfl
      _ = X.V * X.S * X.Lx * X.E * (X.Gs * X.Gs⁻¹) * X.E⁻¹ * X.S⁻¹ * X.That * X.S * X.E * X.Gs * q := by
          rw [hG, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = X.V * X.S * X.Lx * (X.E * X.E⁻¹) * X.S⁻¹ * X.That * X.S * X.E * X.Gs * q := by
          rw [hGs, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = X.V * (X.S * X.Lx) * X.S⁻¹ * X.That * X.S * X.E * X.Gs * q := by
          rw [hE, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = X.V * X.Lx * (X.S * X.S⁻¹) * X.That * X.S * X.E * X.Gs * q := by
          rw [← hLS.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have e3 : X.That * X.S * X.Lx = X.Lx * X.That * X.S := by
    rw [Matrix.mul_assoc, ← hLS.eq, ← Matrix.mul_assoc, ← hLT.eq]
  rw [e1, e2, e3]

end LinkedData.Regular

namespace LinkedBounds
variable (h : LinkedBounds X ε Λ T₁)
include h

/-! ### The copy operation as an average -/

theorem comm_Gs_D₀ : Commute X.Gs X.D₀ := by
  have h1 := commute_adj_of_unitary h.unitary_W₀' h.comm_Gs_W₀
  rw [out_adj] at h1
  exact h.comm_Gs_Y₀.mul_right h1

theorem comm_Gs_rootQ_inv : Commute X.Gs (X.rootQ⁻¹ ⊗ₖ 1) := by
  have h1 := commute_inv (X.commute_rootQ h.comm_Gs_Q)
  rwa [inv_kronecker, inv_one] at h1

/-- The integrand of the copy operation, with the two similarities. -/
theorem copy_average : X.D = ((X.Gs * X.G)⁻¹ * X.E⁻¹ * (X.Gs * X.G)) *
    (∫ t : ℝ, nuI t • (((X.Gs * X.G)⁻¹ * X.W t * (X.Gs * X.G)) * X.D₀ *
      ((X.Gs * (X.rootQ ⊗ₖ 1))⁻¹ * (X.W t)ᴴ * (X.Gs * (X.rootQ ⊗ₖ 1))))) *
    ((X.Gs * (X.rootQ ⊗ₖ 1))⁻¹ * X.E * (X.Gs * (X.rootQ ⊗ₖ 1))) := by
  have hq : IsUnit (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ)) :=
    isUnit_of_mul (B := X.rootQ⁻¹ ⊗ₖ 1) (by
      rw [← out_mul, unit_mul_inv h.isUnit_rootQ, one_kronecker_one])
  have hqi : (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ))⁻¹ = X.rootQ⁻¹ ⊗ₖ 1 := by rw [inv_kronecker, inv_one]
  have hN : IsUnit (X.Gs * X.G) := h.isUnit_Gs.mul h.isUnit_G
  have hH : IsUnit (X.Gs * (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ))) := h.isUnit_Gs.mul hq
  have hS := unit_inv_mul (isUnit_gibbsRoot X.K)
  set Z := X.G * X.D₀ * (X.rootQ⁻¹ ⊗ₖ (1 : Matrix ι ι ℂ)) with hZ
  set A := ∫ t : ℝ, nuI t • X.Θ t Z with hA
  have h1 : X.S⁻¹ * (X.That * X.S) = A := by
    rw [h.copy_formula, ← Matrix.mul_assoc]
    change (gibbsRoot X.K)⁻¹ * gibbsRoot X.K * _ = _
    rw [hS, Matrix.one_mul]
  have h2 : X.D = (X.Gs * X.G)⁻¹ * X.E⁻¹ * A * X.E * (X.Gs * (X.rootQ ⊗ₖ 1)) := by
    rw [LinkedData.D, ← h1, Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
  have h3 : Z = (X.Gs * X.G) * X.D₀ * (X.Gs * (X.rootQ ⊗ₖ 1))⁻¹ := by
    have h4 : Commute X.Gs Z := (h.comm_Gs_G.mul_right h.comm_Gs_D₀).mul_right h.comm_Gs_rootQ_inv
    rw [Matrix.mul_inv_rev, hqi]
    calc Z = Z * (X.Gs * X.Gs⁻¹) := by rw [unit_mul_inv h.isUnit_Gs, Matrix.mul_one]
      _ = (X.Gs * Z) * X.Gs⁻¹ := by rw [h4.eq]; exact (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hZ]; simp only [Matrix.mul_assoc]
  set N := X.Gs * X.G
  set H := X.Gs * (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ))
  have h5 : N⁻¹ * A * H = ∫ t : ℝ, nuI t • ((N⁻¹ * X.W t * N) * X.D₀ * (H⁻¹ * (X.W t)ᴴ * H)) := by
    rw [hA, mul_integral_mul (h.integrable_Θ kern_I Z)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [smul_conj, LinkedData.Θ, h3]
    simp only [Matrix.mul_assoc]
  rw [← h5, h2]
  calc N⁻¹ * X.E⁻¹ * A * X.E * H = N⁻¹ * X.E⁻¹ * (N * N⁻¹) * A * (H * H⁻¹) * X.E * H := by
        rw [unit_mul_inv hN, unit_mul_inv hH, Matrix.mul_one, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

end LinkedBounds

/-! ### Estimates up to the time `T₁` -/

namespace LinkedBounds
variable (h : LinkedBounds X ε Λ T₁)
include h

theorem eps_nonneg : 0 ≤ ε := (norm_nonneg _).trans h.err_inv

/-- The small parameter of the theorem. -/
theorem small_facts (hs : 1000 * (ε * (1 + Λ)) ≤ 1) :
    0 ≤ ε * (1 + Λ) ∧ ε ≤ ε * (1 + Λ) ∧ ε * (1 + Λ) ≤ 1 / 1000 ∧ ε ≤ 1 / 1000 := by
  have h0 := h.eps_nonneg
  have h1 : 0 ≤ ε * Λ := mul_nonneg h0 h.nonneg
  have h2 : ε * (1 + Λ) = ε + ε * Λ := by ring
  refine ⟨by rw [h2]; linarith, by rw [h2]; linarith, by linarith, by rw [h2] at hs; linarith⟩

theorem norm_Wo (t : ℝ) : ‖X.Wo t ⊗ₖ (1 : Matrix ι ι ℂ)‖ ≤ 1 :=
  norm_unitary_le (unitary_kron (h.unitary_Wo t) (one_mem _))

theorem norm_Wi (t : ℝ) : ‖(1 : Matrix o o ℂ) ⊗ₖ X.Wi t‖ ≤ 1 :=
  norm_unitary_le (unitary_kron (one_mem _) (h.unitary_Wi t))

/-- **Eq. (303).** The evolution of the outside barely changes under the similarity by `√Q`. -/
theorem root_evolution {t : ℝ} (ht : |t| ≤ T₁) :
    ‖X.rootQ⁻¹ * (X.Wo t)ᴴ * X.rootQ - (X.Wo t)ᴴ‖ ≤ 8 * (ε * (1 + Λ)) ∧
      ‖X.rootQ * X.Wo t * X.rootQ⁻¹ - X.Wo t‖ ≤ 8 * (ε * (1 + Λ)) := by
  obtain ⟨q1, q2⟩ := h.quiet_G_out t ht
  have hu := unchanged_out X.Mᴴ (X.Wo t)ᴴ
  have q2' : ‖X.G⁻¹ * ((X.Wo t)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) * X.G - (X.Wo t)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)‖ ≤ ε := by
    rw [← out_adj]; exact q2
  have q1' : ‖X.G⁻¹ * ((X.Wo t)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ * X.G - ((X.Wo t)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ‖ ≤ ε := by
    rw [out_adj, conjTranspose_conjTranspose]; exact q1
  have h1 := root_conj_small h.boundary h.posDef_rootQ h.sumKr h.nonneg h.norm_G h.norm_G_inv hu q2' q1'
  have h2 : 4 * (ε * (1 + 2 * Λ)) ≤ 8 * (ε * (1 + Λ)) := by
    have := h.eps_nonneg
    nlinarith
  refine ⟨h1.trans h2, ?_⟩
  have e : X.rootQ * X.Wo t * X.rootQ⁻¹ - X.Wo t = (X.rootQ⁻¹ * (X.Wo t)ᴴ * X.rootQ - (X.Wo t)ᴴ)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      X.rootQ_isHermitian.eq, conjTranspose_nonsing_inv, X.rootQ_isHermitian.eq, Matrix.mul_assoc]
  rw [e, l2_opNorm_conjTranspose]
  exact h1.trans h2

/-! ### The physical Gram matrix -/

theorem sumKr' : ∑ k, (colKr o (X.Viᴴ * X.M) k)ᴴ * colKr o (X.Viᴴ * X.M) k = 1 := by
  refine sum_colKr ?_
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  calc trace (X.Viᴴ * X.M * (X.Mᴴ * X.Vi)) = trace ((X.Viᴴ * (X.M * X.Mᴴ)) * X.Vi) := by
        simp only [Matrix.mul_assoc]
    _ = trace ((X.Vi * X.Viᴴ) * (X.M * X.Mᴴ)) := by rw [trace_mul_comm, Matrix.mul_assoc]
    _ = trace (X.Mᴴ * X.M) := by
        rw [unitary_mul_adj h.unitary_Vi, Matrix.one_mul, trace_mul_comm]
    _ = 1 := h.trace_M

/-- Eq. (298) after the congruence by `Q^{-1/2}`. -/
theorem weight_normalized : ‖X.rootQ⁻¹ * X.Q' * X.rootQ⁻¹ - 1‖ ≤ ε := by
  have hr := unit_mul_inv h.isUnit_rootQ
  have hr' := unit_inv_mul h.isUnit_rootQ
  have hri : (X.rootQ⁻¹)ᴴ = X.rootQ⁻¹ := h.boundary.hermRi
  have hQ : X.rootQ⁻¹ * X.Q * X.rootQ⁻¹ = 1 := by
    rw [← X.rootQ_sq]
    calc _ = (X.rootQ⁻¹ * X.rootQ) * (X.rootQ * X.rootQ⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hr, hr', Matrix.one_mul]
  have hH : X.Q'.IsHermitian := by
    rw [X.Q'_eq]; exact unitalMap_isHermitian _ (isHermitian_mul_conjTranspose_self X.G)
  have key : ∀ {A B : Matrix o o ℂ}, A ≤ B → ∀ v, quad (X.rootQ⁻¹ * A * X.rootQ⁻¹) v ≤
      quad (X.rootQ⁻¹ * B * X.rootQ⁻¹) v := by
    intro A B hAB v
    have h1 := quad_nonneg (Matrix.le_iff.mp hAB) (X.rootQ⁻¹ *ᵥ v)
    have h2 : ∀ C : Matrix o o ℂ, quad (X.rootQ⁻¹ * C * X.rootQ⁻¹) v = quad C (X.rootQ⁻¹ *ᵥ v) := fun C => by
      have := quad_conj C X.rootQ⁻¹ v
      rwa [hri] at this
    rw [quad_sub] at h1
    rw [h2, h2]; linarith
  have hsm : ∀ c : ℝ, X.rootQ⁻¹ * ((c : ℂ) • X.Q) * X.rootQ⁻¹ = (c : ℂ) • (1 : Matrix o o ℂ) := fun c => by
    rw [smul_conj, hQ]
  refine norm_le_of_quad ?_ h.eps_nonneg fun v => ?_
  · refine IsHermitian.sub ?_ isHermitian_one
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hri, hH.eq, Matrix.mul_assoc]
  · have h1 := key h.weight_ge v
    have h2 := key h.weight_le v
    rw [hsm, quad_real_smul, quad_one] at h1 h2
    rw [quad_sub, quad_one, abs_le]
    constructor <;> linarith

/-- The column of `G† Q^{-1/2}` has a Gram matrix close to the identity. -/
theorem gram_base : unitalMap (colKr o (X.Viᴴ * X.M)) ((X.Gᴴ * (X.rootQ⁻¹ ⊗ₖ 1))ᴴ *
    (X.Gᴴ * (X.rootQ⁻¹ ⊗ₖ 1))) = X.rootQ⁻¹ * X.Q' * X.rootQ⁻¹ := by
  have hri : (X.rootQ⁻¹)ᴴ = X.rootQ⁻¹ := h.boundary.hermRi
  have e : (X.Gᴴ * (X.rootQ⁻¹ ⊗ₖ (1 : Matrix ι ι ℂ)))ᴴ * (X.Gᴴ * (X.rootQ⁻¹ ⊗ₖ 1)) =
      (X.rootQ⁻¹ ⊗ₖ 1) * (X.G * X.Gᴴ) * (X.rootQ⁻¹ ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, out_adj, hri]
    simp only [Matrix.mul_assoc]
  rw [e, unitalMap_colKr_conj, conjTranspose_one, Matrix.one_mul, hri, ← X.Q'_eq]

theorem norm_col_base (he : ε ≤ 1 / 1000) :
    ‖stack (colKr o (X.Viᴴ * X.M)) (X.Gᴴ * (X.rootQ⁻¹ ⊗ₖ 1))‖ ≤ 101 / 100 := by
  have h1 := norm_stack_sq (colKr o (X.Viᴴ * X.M)) (X.Gᴴ * (X.rootQ⁻¹ ⊗ₖ 1))
  rw [h.gram_base] at h1
  have h2 : ‖X.rootQ⁻¹ * X.Q' * X.rootQ⁻¹‖ ≤ 1 + ε := by
    calc _ = ‖1 + (X.rootQ⁻¹ * X.Q' * X.rootQ⁻¹ - 1)‖ := by rw [add_sub_cancel]
      _ ≤ 1 + ε := (norm_add_le _ _).trans (add_le_add norm_one_matrix_le h.weight_normalized)
  rw [← h1] at h2
  nlinarith [norm_nonneg (stack (colKr o (X.Viᴴ * X.M)) (X.Gᴴ * (X.rootQ⁻¹ ⊗ₖ 1)))]

/-- The Gram matrix of the column of `T₀`. -/
theorem gram_T₀ : ‖unitalMap (colKr o (X.Viᴴ * X.M)) (X.T₀ᴴ * X.T₀) - 1‖ ≤ ε := by
  have hY := unitary_mul_adj h.unitary_Y₀
  have hW := unitary_adj_mul h.unitary_W₀
  set B := X.Gᴴ * (X.rootQ⁻¹ ⊗ₖ (1 : Matrix ι ι ℂ)) with hB
  have e : X.T₀ᴴ * X.T₀ = (X.W₀ᴴ ⊗ₖ 1) * (Bᴴ * B) * (X.W₀ᴴ ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ := by
    have e1 : X.T₀ = X.Y₀ᴴ * B * (X.W₀ ⊗ₖ 1) := by
      rw [LinkedData.T₀, hB]; simp only [Matrix.mul_assoc]
    rw [e1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, out_adj, out_adj,
      conjTranspose_conjTranspose]
    calc _ = (X.W₀ᴴ ⊗ₖ 1) * (Bᴴ * (X.Y₀ * X.Y₀ᴴ) * B) * (X.W₀ ⊗ₖ 1) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hY, Matrix.mul_one]
  rw [e, unitalMap_colKr_conj, conjTranspose_one, Matrix.one_mul, conjTranspose_conjTranspose, h.gram_base]
  have e2 : X.W₀ᴴ * (X.rootQ⁻¹ * X.Q' * X.rootQ⁻¹) * X.W₀ - 1 =
      X.W₀ᴴ * (X.rootQ⁻¹ * X.Q' * X.rootQ⁻¹ - 1) * (X.W₀ᴴ)ᴴ := by
    rw [conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hW]
  rw [e2]
  exact (norm_conj_unitary_le (unitary_adj h.unitary_W₀) _).trans h.weight_normalized

theorem norm_col_T₀ (he : ε ≤ 1 / 1000) : ‖stack (colKr o (X.Viᴴ * X.M)) X.T₀‖ ≤ 101 / 100 := by
  have h1 := norm_stack_sq (colKr o (X.Viᴴ * X.M)) X.T₀
  have h2 : ‖unitalMap (colKr o (X.Viᴴ * X.M)) (X.T₀ᴴ * X.T₀)‖ ≤ 1 + ε := by
    calc _ = ‖1 + (unitalMap (colKr o (X.Viᴴ * X.M)) (X.T₀ᴴ * X.T₀) - 1)‖ := by rw [add_sub_cancel]
      _ ≤ 1 + ε := (norm_add_le _ _).trans (add_le_add norm_one_matrix_le h.gram_T₀)
  rw [← h1] at h2
  nlinarith [norm_nonneg (stack (colKr o (X.Viᴴ * X.M)) X.T₀)]

/-- **Eq. (304).** The column of `T₀` barely moves up to time `T₁`. -/
theorem physical_step (hs : 1000 * (ε * (1 + Λ)) ≤ 1) {t : ℝ} (ht : |t| ≤ T₁) :
    ‖stack (colKr o (X.Viᴴ * X.M)) (X.Θ t X.T₀ - X.T₀)‖ ≤ 14 * (ε * (1 + Λ)) := by
  haveI := h.nonempty_inside
  obtain ⟨s0, s1, s2, s3⟩ := h.small_facts hs
  have he := h.eps_nonneg
  set s := ε * (1 + Λ) with hsdef
  set Kr := colKr o (X.Viᴴ * X.M) with hKr
  set B := X.Gᴴ * (X.rootQ⁻¹ ⊗ₖ (1 : Matrix ι ι ℂ)) with hB
  set W := X.W t with hWdef
  have hW := h.unitary_W t
  have hWW := unitary_adj_mul hW
  have hWW' := unitary_mul_adj hW
  have hWo := h.unitary_Wo t
  have hWi := unitary_mul_adj (h.unitary_Wi t)
  have hr := unit_mul_inv h.isUnit_rootQ
  have hr' := unit_inv_mul h.isUnit_rootQ
  have hG' : X.Gᴴ * (X.G⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, unit_inv_mul h.isUnit_G, conjTranspose_one]
  have hGi' : (X.G⁻¹)ᴴ * X.Gᴴ = 1 := by
    rw [← conjTranspose_mul, unit_mul_inv h.isUnit_G, conjTranspose_one]
  -- the four factors
  set a : Matrix (o × ι) (o × ι) ℂ := (X.Θ t X.Y₀)ᴴ * (W * X.Gᴴ * Wᴴ * (X.G⁻¹)ᴴ) with ha
  set β : Matrix o o ℂ := X.rootQ * X.Wo t * X.rootQ⁻¹ * (X.Wo t)ᴴ with hβ
  set γ : Matrix o o ℂ := X.Wo t * X.W₀ * (X.Wo t)ᴴ with hγ
  have hγ' : X.Θ t (X.W₀ ⊗ₖ 1) = γ ⊗ₖ (1 : Matrix ι ι ℂ) := h.Θ_out t X.W₀
  have hβ' : (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ)) * W * (X.rootQ⁻¹ ⊗ₖ 1) * Wᴴ = β ⊗ₖ (1 : Matrix ι ι ℂ) := by
    rw [hWdef, X.W_eq, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hWi]
  have hsplit : X.Θ t X.T₀ = a * B * ((β * γ) ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    have hYt : (X.Θ t X.Y₀)ᴴ = W * X.Y₀ᴴ * Wᴴ := by
      rw [LinkedData.Θ, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [out_mul, ← hβ', ← hγ', ha, hB, hYt, LinkedData.Θ, LinkedData.Θ, LinkedData.T₀, ← hWdef]
    have q1 : (X.rootQ⁻¹ ⊗ₖ (1 : Matrix ι ι ℂ)) * (X.rootQ ⊗ₖ 1) = 1 := by
      rw [← out_mul, hr', one_kronecker_one]
    calc W * (X.Y₀ᴴ * X.Gᴴ * (X.rootQ⁻¹ ⊗ₖ 1) * (X.W₀ ⊗ₖ 1)) * Wᴴ
        = W * X.Y₀ᴴ * (Wᴴ * W) * X.Gᴴ * (Wᴴ * W) * (X.rootQ⁻¹ ⊗ₖ 1) * (Wᴴ * W) * (X.W₀ ⊗ₖ 1) * Wᴴ := by
          rw [hWW, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = W * X.Y₀ᴴ * Wᴴ * W * X.Gᴴ * Wᴴ * ((X.G⁻¹)ᴴ * X.Gᴴ) * ((X.rootQ⁻¹ ⊗ₖ 1) * (X.rootQ ⊗ₖ 1)) * W *
            (X.rootQ⁻¹ ⊗ₖ 1) * Wᴴ * W * (X.W₀ ⊗ₖ 1) * Wᴴ := by
          rw [hGi', q1, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hT : X.T₀ = X.Y₀ᴴ * B * (X.W₀ ⊗ₖ 1) := by
    rw [LinkedData.T₀, hB]; simp only [Matrix.mul_assoc]
  -- their distances
  have nY := norm_adj_unitary_le h.unitary_Y₀
  have d1 : ‖W * X.Gᴴ * Wᴴ * (X.G⁻¹)ᴴ - 1‖ ≤ 3 * ε := by
    have g1 := (h.quiet_G_out t ht).1
    have g2 := (h.quiet_G_inn t ht).1
    have g3 := quiet_mul h.isUnit_G g1 g2 (h.norm_Wo t) (h.norm_Wi t)
    rw [← X.W_eq_mul, ← hWdef] at g3
    have e : W * X.Gᴴ * Wᴴ * (X.G⁻¹)ᴴ - 1 = W * (X.G⁻¹ * W * X.G - W)ᴴ := by
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, Matrix.mul_sub, hWW']
      simp only [Matrix.mul_assoc]
    rw [e]
    calc _ ≤ ‖W‖ * ‖(X.G⁻¹ * W * X.G - W)ᴴ‖ := norm_mul_le _ _
      _ ≤ 1 * (ε * (1 + ε) + ε) := by
          rw [l2_opNorm_conjTranspose]
          exact mul_le_mul (norm_unitary_le hW) g3 (norm_nonneg _) zero_le_one
      _ ≤ 3 * ε := by linarith [scalar₁ he s1 s2]
  have d2 : ‖(X.Θ t X.Y₀)ᴴ - X.Y₀ᴴ‖ ≤ ε := by
    rw [← conjTranspose_sub, l2_opNorm_conjTranspose]; exact h.fixed_Y₀ t ht
  have d3 : ‖a - X.Y₀ᴴ‖ ≤ 401 / 100 * ε := by
    have := mul_sub_mul_le d2 d1 nY norm_one_matrix_le
    rw [Matrix.mul_one] at this
    exact this.trans (scalar₂ he s1 s2)
  have d4 : ‖β - 1‖ ≤ 8 * s := by
    have e : β - 1 = (X.rootQ * X.Wo t * X.rootQ⁻¹ - X.Wo t) * (X.Wo t)ᴴ := by
      rw [Matrix.sub_mul, unitary_mul_adj hWo]
    rw [e]
    calc _ ≤ ‖X.rootQ * X.Wo t * X.rootQ⁻¹ - X.Wo t‖ * ‖(X.Wo t)ᴴ‖ := norm_mul_le _ _
      _ ≤ 8 * s * 1 := mul_le_mul (h.root_evolution ht).2 (norm_adj_unitary_le hWo) (norm_nonneg _)
          (mul_nonneg (by norm_num) s0)
      _ = 8 * s := mul_one _
  have d5 : ‖γ - X.W₀‖ ≤ ε := by
    refine (norm_out_ge (ι := ι) _).trans ?_
    rw [out_sub, ← hγ']; exact h.fixed_W₀ t ht
  have d6 : ‖β * γ - X.W₀‖ ≤ 902 / 100 * s := by
    have := mul_sub_mul_le d4 d5 norm_one_matrix_le (norm_unitary_le h.unitary_W₀)
    rw [Matrix.one_mul] at this
    exact this.trans (scalar₃ he s1 s2)
  have d7 : ‖β * γ‖ ≤ 101 / 100 := by
    calc ‖β * γ‖ = ‖X.W₀ + (β * γ - X.W₀)‖ := by rw [add_sub_cancel]
      _ ≤ 1 + 902 / 100 * s := (norm_add_le _ _).trans (add_le_add (norm_unitary_le h.unitary_W₀) d6)
      _ ≤ _ := by linarith
  -- the column
  have e : X.Θ t X.T₀ - X.T₀ = (a - X.Y₀ᴴ) * (B * ((β * γ) ⊗ₖ (1 : Matrix ι ι ℂ))) +
      X.Y₀ᴴ * (B * ((β * γ - X.W₀) ⊗ₖ (1 : Matrix ι ι ℂ))) := by
    rw [hsplit, hT, out_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have n0 : ‖stack Kr B‖ ≤ 101 / 100 := h.norm_col_base s3
  have r1 := norm_stack_mul_right (Kr := Kr) (out_mul_colKr (X.Viᴴ * X.M) (β * γ)) B
  have r2 := norm_stack_mul_right (Kr := Kr) (out_mul_colKr (X.Viᴴ * X.M) (β * γ - X.W₀)) B
  have e' : stack Kr (X.Θ t X.T₀ - X.T₀) =
      stack Kr ((a - X.Y₀ᴴ) * (B * ((β * γ) ⊗ₖ (1 : Matrix ι ι ℂ)))) +
      stack Kr (X.Y₀ᴴ * (B * ((β * γ - X.W₀) ⊗ₖ (1 : Matrix ι ι ℂ)))) := by
    rw [e]; exact map_add _ _ _
  have r3 := norm_add_le (stack Kr ((a - X.Y₀ᴴ) * (B * ((β * γ) ⊗ₖ (1 : Matrix ι ι ℂ)))))
    (stack Kr (X.Y₀ᴴ * (B * ((β * γ - X.W₀) ⊗ₖ (1 : Matrix ι ι ℂ)))))
  rw [← e'] at r3
  calc _ ≤ ‖a - X.Y₀ᴴ‖ * ‖stack Kr (B * ((β * γ) ⊗ₖ (1 : Matrix ι ι ℂ)))‖ +
        ‖X.Y₀ᴴ‖ * ‖stack Kr (B * ((β * γ - X.W₀) ⊗ₖ (1 : Matrix ι ι ℂ)))‖ :=
        r3.trans (add_le_add (norm_stack_mul_left _ _ _) (norm_stack_mul_left _ _ _))
    _ ≤ (401 / 100 * ε) * (101 / 100 * (101 / 100)) + 1 * (101 / 100 * (902 / 100 * s)) := by
        have p1 : ‖stack Kr B‖ * ‖β * γ‖ ≤ 101 / 100 * (101 / 100) :=
          mul_le_mul n0 d7 (norm_nonneg _) (by norm_num)
        have p2 : ‖stack Kr B‖ * ‖β * γ - X.W₀‖ ≤ 101 / 100 * (902 / 100 * s) :=
          mul_le_mul n0 d6 (norm_nonneg _) (by norm_num)
        exact add_le_add (mul_le_mul d3 (r1.trans p1) (norm_nonneg _) (mul_nonneg (by norm_num) he))
          (mul_le_mul nY (r2.trans p2) (norm_nonneg _) zero_le_one)
    _ ≤ 14 * s := scalar₇ he s1

theorem norm_T₀_le : ‖X.T₀‖ ≤ Real.exp (2 * Λ) := by
  rw [LinkedData.T₀]
  have h1 := norm_adj_unitary_le h.unitary_Y₀
  have h2 : ‖X.Gᴴ‖ ≤ Real.exp Λ := by rw [l2_opNorm_conjTranspose]; exact h.norm_G
  have h3 : ‖X.rootQ⁻¹ ⊗ₖ (1 : Matrix ι ι ℂ)‖ ≤ Real.exp Λ := (norm_out_le _).trans h.norm_rootQ_inv
  have h4 := norm_unitary_le h.unitary_W₀'
  calc _ ≤ ‖X.Y₀ᴴ‖ * ‖X.Gᴴ‖ * ‖X.rootQ⁻¹ ⊗ₖ (1 : Matrix ι ι ℂ)‖ * ‖X.W₀ ⊗ₖ (1 : Matrix ι ι ℂ)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_three_le _ _ _) (norm_nonneg _))
    _ ≤ 1 * Real.exp Λ * Real.exp Λ * 1 := by gcongr
    _ = _ := by rw [two_mul, Real.exp_add]; ring

/-- The tail of either kernel absorbs every matrix norm in the proof. -/
theorem tail_le {c : ℝ} (hc : c ≤ 8) : Real.exp (c * Λ) * Real.exp (-(1 / 8) * Real.exp T₁) ≤ ε := by
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le) h.time
  exact mul_le_mul_of_nonneg_right hc h.nonneg

theorem physical_average (hs : 1000 * (ε * (1 + Λ)) ≤ 1) :
    ‖stack (colKr o (X.Viᴴ * X.M)) (X.That - X.T₀)‖ ≤ 160 * (ε * (1 + Λ)) := by
  obtain ⟨s0, s1, s2, s3⟩ := h.small_facts hs
  set Kr := colKr o (X.Viᴴ * X.M)
  let L : Matrix (o × ι) (o × ι) ℂ →L[ℂ] Matrix ((o × ι) × ι) o ℂ :=
    LinearMap.toContinuousLinearMap (stack Kr)
  have hL : ∀ A, L A = stack Kr A := fun A => rfl
  have hc : Continuous fun t => L (X.Θ t X.T₀) := L.continuous.comp (X.continuous_Θ X.T₀)
  have h1 := (kern_A.average_sub_le hc (L X.T₀) h.time_nonneg (δ := 14 * (ε * (1 + Λ)))
    (M := 2 * Real.exp (2 * Λ)) (mul_nonneg (by norm_num) s0)
    (mul_nonneg zero_le_two (Real.exp_pos _).le)
    (fun t ht => by rw [← map_sub]; exact h.physical_step hs ht)
    (fun t => by
      rw [← map_sub, hL]
      refine (norm_stack_le h.sumKr' _).trans ((norm_sub_le _ _).trans ?_)
      have := (h.norm_Θ_le t X.T₀).trans h.norm_T₀_le
      linarith [h.norm_T₀_le])).2
  have h2 : ∫ t : ℝ, Kernel.nuA t • L (X.Θ t X.T₀) = L X.That := by
    rw [LinkedData.That, ← L.integral_comp_comm (h.integrable_Θ kern_A X.T₀)]
    simp only [map_smul]
  rw [h2, ← map_sub, hL] at h1
  refine h1.trans ?_
  have h3 := h.tail_le (c := 2) (by norm_num)
  linarith

/-- The physical Gram matrix before the rotation by `V`. -/
theorem physical_gram' (hs : 1000 * (ε * (1 + Λ)) ≤ 1) :
    ‖unitalMap (colKr o (X.Viᴴ * X.M)) (X.Thatᴴ * X.That) - 1‖ ≤ 350 * (ε * (1 + Λ)) := by
  obtain ⟨s0, s1, s2, s3⟩ := h.small_facts hs
  have h1 := norm_gram_sub_le (colKr o (X.Viᴴ * X.M)) X.That X.T₀
  have h2 := h.physical_average hs
  have h3 := h.norm_col_T₀ s3
  have h4 := h.gram_T₀
  have h5 := norm_nonneg (stack (colKr o (X.Viᴴ * X.M)) (X.That - X.T₀))
  set d := ‖stack (colKr o (X.Viᴴ * X.M)) (X.That - X.T₀)‖
  set A := unitalMap (colKr o (X.Viᴴ * X.M)) (X.Thatᴴ * X.That)
  set B := unitalMap (colKr o (X.Viᴴ * X.M)) (X.T₀ᴴ * X.T₀)
  calc ‖A - 1‖ = ‖(A - B) + (B - 1)‖ := by rw [sub_add_sub_cancel]
    _ ≤ d * (d + 2 * ‖stack (colKr o (X.Viᴴ * X.M)) X.T₀‖) + ε :=
        (norm_add_le _ _).trans (add_le_add h1 h4)
    _ ≤ 160 * (ε * (1 + Λ)) * (218 / 100) + ε := by
        refine add_le_add (mul_le_mul h2 ?_ (add_nonneg h5 (mul_nonneg zero_le_two (norm_nonneg _)))
          (mul_nonneg (by norm_num) s0)) le_rfl
        linarith
    _ ≤ _ := by linarith

/-- **The physical half of Eq. (291).** -/
theorem physical_gram (hs : 1000 * (ε * (1 + Λ)) ≤ 1) :
    ‖matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ (X.M * X.Mᴴ)) * (X.Tᴴ * X.T)) - 1‖ ≤
      350 * (ε * (1 + Λ)) := by
  have hV := unitary_adj_mul h.unitary_V
  have hVo := unitary_mul_adj h.unitary_Vo
  have e1 : X.Tᴴ * X.T = X.V * (X.Thatᴴ * X.That) * X.Vᴴ := by
    rw [LinkedData.T, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = X.V * X.Thatᴴ * (X.Vᴴ * X.V) * X.That * X.Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [← unitalMap_colKr, e1, LinkedData.V, unitalMap_colKr_conj]
  set A := unitalMap (colKr o (X.Viᴴ * X.M)) (X.Thatᴴ * X.That)
  have e2 : X.Vo * A * X.Voᴴ - 1 = X.Vo * (A - 1) * X.Voᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVo]
  rw [e2]
  exact (norm_conj_unitary_le h.unitary_Vo _).trans (h.physical_gram' hs)

/-! ### The copy Gram matrix -/

omit h in
theorem Gs_inv : X.Gs⁻¹ = X.Gso⁻¹ ⊗ₖ X.Gsi⁻¹ := inv_kronecker _ _

theorem star_out (A : Matrix o o ℂ) :
    X.Gs⁻¹ * (A ⊗ₖ 1) * X.Gs = (X.Gso⁻¹ * A * X.Gso) ⊗ₖ (1 : Matrix ι ι ℂ) := by
  rw [Gs_inv, LinkedData.Gs, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    unit_inv_mul h.isUnit_Gsi]

/-- Similarity of an outside operator by `G_* √Q`. -/
theorem copy_out (A : Matrix o o ℂ) :
    (X.Gs * (X.rootQ ⊗ₖ 1))⁻¹ * (A ⊗ₖ 1) * (X.Gs * (X.rootQ ⊗ₖ 1)) =
      (X.rootQ⁻¹ * (X.Gso⁻¹ * A * X.Gso) * X.rootQ) ⊗ₖ (1 : Matrix ι ι ℂ) := by
  have hqi : (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ))⁻¹ = X.rootQ⁻¹ ⊗ₖ 1 := by rw [inv_kronecker, inv_one]
  rw [Matrix.mul_inv_rev, hqi, out_mul, out_mul, ← h.star_out]
  simp only [Matrix.mul_assoc]

/-- Similarity of an inside operator by `G_* √Q`. -/
theorem copy_inn (B : Matrix ι ι ℂ) :
    (X.Gs * (X.rootQ ⊗ₖ 1))⁻¹ * (1 ⊗ₖ B) * (X.Gs * (X.rootQ ⊗ₖ 1)) = X.Gs⁻¹ * (1 ⊗ₖ B) * X.Gs := by
  have hr := unit_inv_mul h.isUnit_rootQ
  have hqi : (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ))⁻¹ = X.rootQ⁻¹ ⊗ₖ 1 := by rw [inv_kronecker, inv_one]
  have e : X.Gs⁻¹ * (1 ⊗ₖ B) * X.Gs = (1 : Matrix o o ℂ) ⊗ₖ (X.Gsi⁻¹ * B * X.Gsi) := by
    rw [Gs_inv, LinkedData.Gs, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      unit_inv_mul h.isUnit_Gso]
  calc _ = (X.rootQ⁻¹ ⊗ₖ 1) * (X.Gs⁻¹ * (1 ⊗ₖ B) * X.Gs) * (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ)) := by
        rw [Matrix.mul_inv_rev, hqi]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [e, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hr, Matrix.one_mul,
          Matrix.mul_one]

/-- Eq. (254) for the outside: similarity by `G_* √Q` costs no more than similarity by `G_* G`. -/
theorem copy_out_le (A : Matrix o o ℂ) :
    ‖(X.rootQ⁻¹ * (X.Gso⁻¹ * A * X.Gso) * X.rootQ) ⊗ₖ (1 : Matrix ι ι ℂ)‖ ≤
      ‖(X.Gs * X.G)⁻¹ * (A ⊗ₖ 1) * (X.Gs * X.G)‖ := by
  refine (norm_out_le _).trans ?_
  refine (h.boundary.norm_conj_le (unchanged_out X.Mᴴ (X.Gso⁻¹ * A * X.Gso))).1.trans_eq ?_
  rw [← h.star_out, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

theorem copy_step (hs : 1000 * (ε * (1 + Λ)) ≤ 1) {t : ℝ} (ht : |t| ≤ T₁) :
    ‖((X.Gs * X.G)⁻¹ * X.W t * (X.Gs * X.G)) * X.D₀ *
      ((X.Gs * (X.rootQ ⊗ₖ 1))⁻¹ * (X.W t)ᴴ * (X.Gs * (X.rootQ ⊗ₖ 1))) - X.D₀‖ ≤
      17 * (ε * (1 + Λ)) := by
  obtain ⟨s0, s1, s2, s3⟩ := h.small_facts hs
  have he := h.eps_nonneg
  set s := ε * (1 + Λ) with hsdef
  have hN : IsUnit (X.Gs * X.G) := h.isUnit_Gs.mul h.isUnit_G
  have hq : IsUnit (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ)) :=
    isUnit_of_mul (B := X.rootQ⁻¹ ⊗ₖ 1) (by
      rw [← out_mul, unit_mul_inv h.isUnit_rootQ, one_kronecker_one])
  have hH : IsUnit (X.Gs * (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ))) := h.isUnit_Gs.mul hq
  have hW := h.unitary_W t
  -- the left similarity
  have c1 : ‖(X.Gs * X.G)⁻¹ * X.W t * (X.Gs * X.G) - X.W t‖ ≤ 3 * ε := by
    have := quiet_mul hN (h.quiet_GsG_out t ht).1 (h.quiet_GsG_inn t ht).1 (h.norm_Wo t) (h.norm_Wi t)
    rw [← X.W_eq_mul] at this
    linarith [scalar₁ he s1 s2]
  -- the right similarity, outside
  have c2 : ‖(X.Gs * (X.rootQ ⊗ₖ 1))⁻¹ * (X.Wo t ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ * (X.Gs * (X.rootQ ⊗ₖ 1)) -
      (X.Wo t ⊗ₖ 1)ᴴ‖ ≤ 10 * s := by
    have g1 := (h.quiet_GsG_out t ht).2
    have g2 := (h.quiet_G_out t ht).2
    rw [out_adj] at g1 g2 ⊢
    set u := (X.Wo t)ᴴ
    set v := X.Gso⁻¹ * u * X.Gso with hv
    have e1 : X.rootQ⁻¹ * v * X.rootQ - u = X.rootQ⁻¹ * (v - u) * X.rootQ +
        (X.rootQ⁻¹ * u * X.rootQ - u) := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    have e2 : X.G⁻¹ * ((v - u) ⊗ₖ (1 : Matrix ι ι ℂ)) * X.G =
        ((X.Gs * X.G)⁻¹ * (u ⊗ₖ 1) * (X.Gs * X.G) - u ⊗ₖ 1) - (X.G⁻¹ * (u ⊗ₖ 1) * X.G - u ⊗ₖ 1) := by
      rw [out_sub, Matrix.mul_sub, Matrix.sub_mul, hv, ← h.star_out, Matrix.mul_inv_rev]
      simp only [Matrix.mul_assoc]
      abel
    have b1 : ‖X.rootQ⁻¹ * (v - u) * X.rootQ‖ ≤ 2 * ε := by
      refine (h.boundary.norm_conj_le (unchanged_out X.Mᴴ (v - u))).1.trans ?_
      rw [e2]
      exact (norm_sub_le _ _).trans (by linarith)
    rw [h.copy_out, ← out_sub, e1]
    refine (norm_out_le _).trans ((norm_add_le _ _).trans ?_)
    have b2 := (h.root_evolution ht).1
    linarith
  -- the right similarity, inside
  have c3 : ‖(X.Gs * (X.rootQ ⊗ₖ 1))⁻¹ * ((1 : Matrix o o ℂ) ⊗ₖ X.Wi t)ᴴ * (X.Gs * (X.rootQ ⊗ₖ 1)) -
      (1 ⊗ₖ X.Wi t)ᴴ‖ ≤ ε := by
    have g1 := (h.quiet_Gs_inn t ht).2
    rw [inn_adj] at g1 ⊢
    rwa [h.copy_inn]
  have c4 : ‖(X.Gs * (X.rootQ ⊗ₖ 1))⁻¹ * (X.W t)ᴴ * (X.Gs * (X.rootQ ⊗ₖ 1)) - (X.W t)ᴴ‖ ≤
      1102 / 100 * s := by
    have n1 : ‖((1 : Matrix o o ℂ) ⊗ₖ X.Wi t)ᴴ‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose]; exact h.norm_Wi t
    have n2 : ‖(X.Wo t ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose]; exact h.norm_Wo t
    have := quiet_mul hH c3 c2 n1 n2
    rw [← conjTranspose_mul, ← X.W_eq_mul] at this
    exact this.trans (scalar₄ he s1 s2)
  -- the middle factor
  have c5 : ‖X.W t * (X.D₀ * (X.W t)ᴴ) - X.D₀‖ ≤ 201 / 100 * ε := by
    have e : X.W t * (X.D₀ * (X.W t)ᴴ) = X.Θ t X.Y₀ * (X.Θ t (X.W₀ ⊗ₖ 1))ᴴ := by
      rw [LinkedData.Θ, LinkedData.Θ, LinkedData.D₀, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, out_adj]
      calc _ = X.W t * X.Y₀ * 1 * (X.W₀ᴴ ⊗ₖ 1) * (X.W t)ᴴ := by
            rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [← unitary_adj_mul hW]; simp only [Matrix.mul_assoc]
    have g2 : ‖(X.Θ t (X.W₀ ⊗ₖ 1))ᴴ - X.W₀ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)‖ ≤ ε := by
      rw [← out_adj, ← conjTranspose_sub, l2_opNorm_conjTranspose]; exact h.fixed_W₀ t ht
    have n2 : ‖X.W₀ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)‖ ≤ 1 :=
      (norm_out_le _).trans (norm_adj_unitary_le h.unitary_W₀)
    have := mul_sub_mul_le (h.fixed_Y₀ t ht) g2 (norm_unitary_le h.unitary_Y₀) n2
    rw [e, LinkedData.D₀]
    exact this.trans (scalar₁ he s1 s2)
  set A' := (X.Gs * X.G)⁻¹ * X.W t * (X.Gs * X.G)
  set B' := (X.Gs * (X.rootQ ⊗ₖ 1))⁻¹ * (X.W t)ᴴ * (X.Gs * (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ)))
  have nD := norm_unitary_le h.unitary_D₀
  have nW := norm_unitary_le hW
  have nW' := norm_adj_unitary_le hW
  have c6 : ‖X.D₀ * B' - X.D₀ * (X.W t)ᴴ‖ ≤ 1102 / 100 * s := by
    rw [← Matrix.mul_sub]
    calc _ ≤ ‖X.D₀‖ * ‖B' - (X.W t)ᴴ‖ := norm_mul_le _ _
      _ ≤ 1 * (1102 / 100 * s) := mul_le_mul nD c4 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have n3 : ‖X.D₀ * (X.W t)ᴴ‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul nD nW' (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have c7 := mul_sub_mul_le c1 c6 nW n3
  have e : A' * X.D₀ * B' - X.D₀ = (A' * (X.D₀ * B') - X.W t * (X.D₀ * (X.W t)ᴴ)) +
      (X.W t * (X.D₀ * (X.W t)ᴴ) - X.D₀) := by rw [sub_add_sub_cancel, Matrix.mul_assoc]
  rw [e]
  exact (norm_add_le _ _).trans ((add_le_add c7 c5).trans (scalar₅ he s1 s2))

/-- **The copy operation is close to the unitary `D₀`.** -/
theorem copy_near (hs : 1000 * (ε * (1 + Λ)) ≤ 1) : ‖X.D - X.D₀‖ ≤ 195 * (ε * (1 + Λ)) := by
  obtain ⟨s0, s1, s2, s3⟩ := h.small_facts hs
  have he := h.eps_nonneg
  have hN : IsUnit (X.Gs * X.G) := h.isUnit_Gs.mul h.isUnit_G
  have hq : IsUnit (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ)) :=
    isUnit_of_mul (B := X.rootQ⁻¹ ⊗ₖ 1) (by
      rw [← out_mul, unit_mul_inv h.isUnit_rootQ, one_kronecker_one])
  have hqi : (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ))⁻¹ = X.rootQ⁻¹ ⊗ₖ 1 := by rw [inv_kronecker, inv_one]
  have hH : IsUnit (X.Gs * (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ))) := h.isUnit_Gs.mul hq
  have hΛ := Real.exp_pos Λ
  have nD := norm_unitary_le h.unitary_D₀
  -- the global bound
  have b1 : ‖X.Gs * X.G‖ ≤ Real.exp Λ * Real.exp Λ :=
    (norm_mul_le _ _).trans (mul_le_mul h.norm_Gs h.norm_G (norm_nonneg _) hΛ.le)
  have b2 : ‖(X.Gs * X.G)⁻¹‖ ≤ Real.exp Λ * Real.exp Λ := by
    rw [Matrix.mul_inv_rev]
    exact (norm_mul_le _ _).trans (mul_le_mul h.norm_G_inv h.norm_Gs_inv (norm_nonneg _) hΛ.le)
  have b3 : ‖X.Gs * (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ))‖ ≤ Real.exp Λ * Real.exp Λ :=
    (norm_mul_le _ _).trans (mul_le_mul h.norm_Gs ((norm_out_le _).trans h.norm_rootQ) (norm_nonneg _) hΛ.le)
  have b4 : ‖(X.Gs * (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ)))⁻¹‖ ≤ Real.exp Λ * Real.exp Λ := by
    rw [Matrix.mul_inv_rev, hqi]
    exact (norm_mul_le _ _).trans
      (mul_le_mul ((norm_out_le _).trans h.norm_rootQ_inv) h.norm_Gs_inv (norm_nonneg _) hΛ.le)
  set N := X.Gs * X.G
  set H := X.Gs * (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ))
  set F : ℝ → Matrix (o × ι) (o × ι) ℂ := fun t => (N⁻¹ * X.W t * N) * X.D₀ * (H⁻¹ * (X.W t)ᴴ * H) with hF
  have hFc : Continuous F := by
    have q1 := X.continuous_W
    have q2 := q1.matrix_conjTranspose
    exact (((continuous_const.mul q1).mul continuous_const).mul continuous_const).mul
      ((continuous_const.mul q2).mul continuous_const)
  have hglob : ∀ t, ‖F t - X.D₀‖ ≤ 2 * Real.exp (8 * Λ) := by
    intro t
    have g1 : ‖N⁻¹ * X.W t * N‖ ≤ Real.exp Λ * Real.exp Λ * 1 * (Real.exp Λ * Real.exp Λ) := by
      refine (norm_mul_three_le _ _ _).trans ?_
      have := norm_unitary_le (h.unitary_W t)
      gcongr
    have g2 : ‖H⁻¹ * (X.W t)ᴴ * H‖ ≤ Real.exp Λ * Real.exp Λ * 1 * (Real.exp Λ * Real.exp Λ) := by
      refine (norm_mul_three_le _ _ _).trans ?_
      have := norm_adj_unitary_le (h.unitary_W t)
      gcongr
    have g3 : ‖F t‖ ≤ Real.exp (8 * Λ) := by
      refine (norm_mul_three_le _ _ _).trans ?_
      calc _ ≤ Real.exp Λ * Real.exp Λ * 1 * (Real.exp Λ * Real.exp Λ) * 1 *
            (Real.exp Λ * Real.exp Λ * 1 * (Real.exp Λ * Real.exp Λ)) := by gcongr
        _ = Real.exp Λ ^ 8 := by ring
        _ = Real.exp (8 * Λ) := by rw [← Real.exp_nat_mul]; norm_num
    have g4 : 1 ≤ Real.exp (8 * Λ) := Real.one_le_exp (by linarith [h.nonneg])
    refine (norm_sub_le _ _).trans ?_
    linarith
  have h1 := (kern_I.average_sub_le hFc X.D₀ h.time_nonneg (δ := 17 * (ε * (1 + Λ)))
    (M := 2 * Real.exp (8 * Λ)) (mul_nonneg (by norm_num) s0)
    (mul_nonneg zero_le_two (Real.exp_pos _).le)
    (fun t ht => h.copy_step hs ht) hglob).2
  have h2 : ‖(∫ t : ℝ, nuI t • F t) - X.D₀‖ ≤ 190 * (ε * (1 + Λ)) := by
    refine h1.trans ?_
    have h3 := h.tail_le (c := 8) le_rfl
    linarith
  -- the two errors of the amplitude
  have e1 : ‖N⁻¹ * X.E⁻¹ * N - 1‖ ≤ ε := by
    have : N⁻¹ * X.E⁻¹ * N - 1 = N⁻¹ * (X.E⁻¹ - 1) * N := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unit_inv_mul hN]
    rw [this]; exact h.err_inv
  have e2 : ‖H⁻¹ * X.E * H - 1‖ ≤ 201 / 100 * ε := by
    have f1 : ‖H⁻¹ * (X.Eo ⊗ₖ (1 : Matrix ι ι ℂ)) * H - 1‖ ≤ ε := by
      have : H⁻¹ * (X.Eo ⊗ₖ (1 : Matrix ι ι ℂ)) * H - 1 = H⁻¹ * ((X.Eo - 1) ⊗ₖ 1) * H := by
        rw [out_sub, one_kronecker_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unit_inv_mul hH]
      rw [this, h.copy_out]
      exact (h.copy_out_le _).trans h.err_out
    have f2 : ‖H⁻¹ * ((1 : Matrix o o ℂ) ⊗ₖ X.Ei) * H - 1‖ ≤ ε := by
      have : H⁻¹ * ((1 : Matrix o o ℂ) ⊗ₖ X.Ei) * H - 1 = H⁻¹ * (1 ⊗ₖ (X.Ei - 1)) * H := by
        rw [inn_sub, one_kronecker_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unit_inv_mul hH]
      rw [this, h.copy_inn]
      exact h.err_inn
    have f3 := mul_sub_mul_le f1 f2 norm_one_matrix_le norm_one_matrix_le
    have f4 : H⁻¹ * X.E * H =
        H⁻¹ * (X.Eo ⊗ₖ (1 : Matrix ι ι ℂ)) * H * (H⁻¹ * ((1 : Matrix o o ℂ) ⊗ₖ X.Ei) * H) := by
      rw [LinkedData.E, kron_eq]
      calc _ = H⁻¹ * (X.Eo ⊗ₖ (1 : Matrix ι ι ℂ)) * (H * H⁻¹) * ((1 : Matrix o o ℂ) ⊗ₖ X.Ei) * H := by
            rw [unit_mul_inv hH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [Matrix.one_mul, ← f4] at f3
    exact f3.trans (scalar₁ he s1 s2)
  rw [h.copy_average]
  have h3 := mul_sub_mul_le e1 h2 norm_one_matrix_le nD
  rw [Matrix.one_mul] at h3
  have h4 := mul_sub_mul_le h3 e2 nD norm_one_matrix_le
  rw [Matrix.mul_one] at h4
  exact h4.trans (scalar₆ he s1 s2)

/-- **The copy half of Eq. (291).** -/
theorem copy_gram (hs : 1000 * (ε * (1 + Λ)) ≤ 1) : ‖X.Dᴴ * X.D - 1‖ ≤ 430 * (ε * (1 + Λ)) := by
  obtain ⟨s0, s1, s2, s3⟩ := h.small_facts hs
  refine (gram_near_unitary h.unitary_D₀ (h.copy_near hs)).trans ?_
  nlinarith

end LinkedBounds

/-! ### Proposition 10 -/

namespace LinkedBounds
variable (h : LinkedBounds X ε Λ T₁)
include h

/-- The averaged operation has norm at most that of `T₀`, since the kernel `μ` is a probability density. -/
theorem norm_That_le : ‖X.That‖ ≤ Real.exp (2 * Λ) := by
  have hm := Kernel.mass_pos
  have hi : Integrable fun x : ℝ => Real.exp (-Real.cosh x) := by
    refine Kernel.integrable_bump.norm.congr (Eventually.of_forall fun x => ?_)
    simp only [Kernel.bump_real, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  have h1 : ∀ t : ℝ, ‖Kernel.nuA t • X.Θ t X.T₀‖ ≤
      Real.exp (-Real.cosh t) * (Kernel.mass⁻¹ * Real.exp (2 * Λ)) := by
    intro t
    have e : ‖Kernel.nuA t‖ = Kernel.mass⁻¹ * Real.exp (-Real.cosh t) := by
      rw [Kernel.nuA, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hm.le, Kernel.bump_real,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [norm_smul, e]
    have h2 := (h.norm_Θ_le t X.T₀).trans h.norm_T₀_le
    calc _ ≤ Kernel.mass⁻¹ * Real.exp (-Real.cosh t) * Real.exp (2 * Λ) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (inv_nonneg.mpr hm.le) (Real.exp_pos _).le)
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le (hi.mul_const _) (Eventually.of_forall h1)).trans_eq ?_
  rw [integral_mul_const]
  change Kernel.mass * (Kernel.mass⁻¹ * Real.exp (2 * Λ)) = _
  rw [← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]

theorem norm_T_le : ‖X.T‖ ≤ Real.exp (2 * Λ) :=
  (norm_conj_unitary_le h.unitary_V _).trans h.norm_That_le

theorem copy_inverse (hs : 1000 * (ε * (1 + Λ)) ≤ 1) : IsUnit X.D ∧ ‖X.D⁻¹‖ ≤ 2 := by
  obtain ⟨s0, s1, s2, s3⟩ := h.small_facts hs
  obtain ⟨-, h1, h2⟩ := near_unitary h.unitary_D₀ (d := 1 / 2) (by norm_num)
    ((h.copy_near hs).trans (by linarith))
  exact ⟨h1, h2.trans_eq (by norm_num)⟩

theorem norm_D_le (hs : 1000 * (ε * (1 + Λ)) ≤ 1) : ‖X.D‖ ≤ 2 := by
  obtain ⟨s0, s1, s2, s3⟩ := h.small_facts hs
  obtain ⟨h1, -, -⟩ := near_unitary h.unitary_D₀ (d := 1 / 2) (by norm_num)
    ((h.copy_near hs).trans (by linarith))
  exact h1.trans_eq (by norm_num)

omit h in
/-- The two factors around `T̂` in the second line of Eq. (301). -/
theorem D_split : X.D = (X.G⁻¹ * X.Gs⁻¹ * X.E⁻¹ * X.S⁻¹) * X.That * (X.S * X.E * X.Gs * (X.rootQ ⊗ₖ 1)) := by
  rw [LinkedData.D]; simp only [Matrix.mul_assoc]

theorem physical_inverse (hs : 1000 * (ε * (1 + Λ)) ≤ 1) :
    IsUnit X.T ∧ ‖X.T⁻¹‖ ≤ 2 * Real.exp (6 * Λ) * (‖X.S‖ * ‖X.S⁻¹‖) := by
  obtain ⟨hD, hDi⟩ := h.copy_inverse hs
  have hV := h.unitary_V
  have hsp := D_split (X := X)
  set P₁ := X.G⁻¹ * X.Gs⁻¹ * X.E⁻¹ * X.S⁻¹ with hP₁
  set P₂ := X.S * X.E * X.Gs * (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ)) with hP₂
  have u1 : IsUnit P₁ := by
    refine isUnit_left_of_mul (B := X.That * P₂) ?_
    rw [← Matrix.mul_assoc, ← hsp]; exact hD
  have u2 : IsUnit X.That := by
    refine isUnit_right_of_mul (A := P₁) (isUnit_left_of_mul (B := P₂) ?_)
    rw [← hsp]; exact hD
  have hTu : IsUnit X.T := ((isUnit_of_unitary hV).mul u2).mul (isUnit_of_unitary (unitary_adj hV))
  refine ⟨hTu, ?_⟩
  have e1 : X.That * (P₂ * X.D⁻¹ * P₁) = 1 := by
    calc X.That * (P₂ * X.D⁻¹ * P₁) = (P₁⁻¹ * P₁) * X.That * P₂ * X.D⁻¹ * P₁ := by
          rw [unit_inv_mul u1, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = P₁⁻¹ * (P₁ * X.That * P₂) * X.D⁻¹ * P₁ := by simp only [Matrix.mul_assoc]
      _ = P₁⁻¹ * (X.D * X.D⁻¹) * P₁ := by rw [← hsp]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [unit_mul_inv hD, Matrix.mul_one, unit_inv_mul u1]
  have e2 : X.T⁻¹ = X.V * (P₂ * X.D⁻¹ * P₁) * X.Vᴴ := by
    refine inv_eq_right_inv ?_
    rw [LinkedData.T]
    calc _ = X.V * X.That * (X.Vᴴ * X.V) * (P₂ * X.D⁻¹ * P₁) * X.Vᴴ := by simp only [Matrix.mul_assoc]
      _ = X.V * (X.That * (P₂ * X.D⁻¹ * P₁)) * X.Vᴴ := by
          rw [unitary_adj_mul hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [e1, Matrix.mul_one, unitary_mul_adj hV]
  rw [e2]
  refine (norm_conj_unitary_le hV _).trans ?_
  have hΛ := (Real.exp_pos Λ).le
  have b1 : ‖P₁‖ ≤ Real.exp Λ * Real.exp Λ * Real.exp Λ * ‖X.S⁻¹‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (norm_mul_three_le _ _ _).trans ?_
    have := h.norm_G_inv; have := h.norm_Gs_inv; have := h.norm_E_inv
    gcongr
  have b2 : ‖P₂‖ ≤ ‖X.S‖ * Real.exp Λ * Real.exp Λ * Real.exp Λ := by
    refine (norm_mul_le _ _).trans ?_
    have c1 := norm_mul_three_le X.S X.E X.Gs
    have c2 := (norm_out_le (ι := ι) X.rootQ).trans h.norm_rootQ
    have := h.norm_E; have := h.norm_Gs
    calc _ ≤ ‖X.S‖ * ‖X.E‖ * ‖X.Gs‖ * Real.exp Λ := by gcongr
      _ ≤ _ := by gcongr
  calc _ ≤ ‖P₂‖ * ‖X.D⁻¹‖ * ‖P₁‖ := norm_mul_three_le _ _ _
    _ ≤ (‖X.S‖ * Real.exp Λ * Real.exp Λ * Real.exp Λ) * 2 *
        (Real.exp Λ * Real.exp Λ * Real.exp Λ * ‖X.S⁻¹‖) := by gcongr
    _ = 2 * Real.exp Λ ^ 6 * (‖X.S‖ * ‖X.S⁻¹‖) := by ring
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

end LinkedBounds

/-- **Proposition 10 (Linked operations on the two sides of a cut).** Under the hypotheses `LinkedBounds`
the matrices `T` of Eq. (300) and `D` of Eq. (301) are invertible, they satisfy the exact relation of
Eq. (291), and both Gram matrices are close to the identity. The last three bounds are the log costs. The
norms of `S` and `S⁻¹` cost at most `e^{‖K‖}`, see `LinkedData.Regular.norm_S_mul_le`. -/
theorem linked_operations (h : LinkedBounds X ε Λ T₁) (hs : 1000 * (ε * (1 + Λ)) ≤ 1) :
    IsUnit X.T ∧ IsUnit X.D ∧
      X.T * X.R * (X.rootQ ⊗ₖ 1) = X.R * X.G * X.D ∧
      ‖X.Dᴴ * X.D - 1‖ + ‖matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ (X.M * X.Mᴴ)) * (X.Tᴴ * X.T)) - 1‖ ≤
        1000 * (ε * (1 + Λ)) ∧
      ‖X.T‖ ≤ Real.exp (2 * Λ) ∧
      ‖X.T⁻¹‖ ≤ 2 * Real.exp (6 * Λ) * (‖X.S‖ * ‖X.S⁻¹‖) ∧
      ‖X.D⁻¹‖ ≤ 2 := by
  obtain ⟨s0, s1, s2, s3⟩ := h.small_facts hs
  obtain ⟨d1, d2⟩ := h.copy_inverse hs
  obtain ⟨t1, t2⟩ := h.physical_inverse hs
  refine ⟨t1, d1, h.exact_relation h.factor h.comm_Lx_K h.comm_Lx_K₀ h.comm_Lx_T₀, ?_, h.norm_T_le, t2, d2⟩
  have g1 := h.copy_gram hs
  have g2 := h.physical_gram hs
  linarith

/-! ### The consequences used in Section 11.4 -/

/-- **Eq. (235).** `Σ = √Q D⁻¹ D⁻† √Q`, with the identity on the inside understood. -/
def LinkedData.Sig (X : LinkedData o ι) : Matrix (o × ι) (o × ι) ℂ :=
  (X.rootQ ⊗ₖ 1) * (X.D⁻¹ * (X.D⁻¹)ᴴ) * (X.rootQ ⊗ₖ 1)

/-- **Eq. (235).** `T R Σ R† T† = R G G† R†`. -/
theorem linked_gram (h : LinkedBounds X ε Λ T₁) (hs : 1000 * (ε * (1 + Λ)) ≤ 1) :
    X.T * X.R * X.Sig * X.Rᴴ * X.Tᴴ = X.R * (X.G * X.Gᴴ) * X.Rᴴ := by
  have hD := unit_mul_inv (h.copy_inverse hs).1
  have h1 : X.T * X.R * (X.rootQ ⊗ₖ 1) * X.D⁻¹ = X.R * X.G := by
    rw [h.exact_relation h.factor h.comm_Lx_K h.comm_Lx_K₀ h.comm_Lx_T₀, Matrix.mul_assoc, hD, Matrix.mul_one]
  have hq : (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ = X.rootQ ⊗ₖ 1 := by rw [out_adj, X.rootQ_isHermitian.eq]
  have h2 : (X.D⁻¹)ᴴ * (X.rootQ ⊗ₖ 1) * X.Rᴴ * X.Tᴴ = X.Gᴴ * X.Rᴴ := by
    have := congrArg conjTranspose h1
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hq] at this
    rw [← this]; simp only [Matrix.mul_assoc]
  calc _ = (X.T * X.R * (X.rootQ ⊗ₖ 1) * X.D⁻¹) * ((X.D⁻¹)ᴴ * (X.rootQ ⊗ₖ 1) * X.Rᴴ * X.Tᴴ) := by
        rw [LinkedData.Sig]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h2]; simp only [Matrix.mul_assoc]

/-- **Eq. (236).** `(1 - η) Q ≤ Σ ≤ (1 + η) Q` with the same error `η` as in the proposition. -/
theorem linked_weight (h : LinkedBounds X ε Λ T₁) (hs : 1000 * (ε * (1 + Λ)) ≤ 1) :
    ((1 - 1000 * (ε * (1 + Λ)) : ℝ) : ℂ) • (X.Q ⊗ₖ (1 : Matrix ι ι ℂ)) ≤ X.Sig ∧
      X.Sig ≤ ((1 + 1000 * (ε * (1 + Λ)) : ℝ) : ℂ) • (X.Q ⊗ₖ (1 : Matrix ι ι ℂ)) := by
  obtain ⟨s0, s1, s2, s3⟩ := h.small_facts hs
  have hD := (h.copy_inverse hs).1
  have hg := h.copy_gram hs
  set s := ε * (1 + Λ)
  set q := X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ) with hqdef
  have hq : qᴴ = q := by rw [hqdef, out_adj, X.rootQ_isHermitian.eq]
  have hqq : q * q = X.Q ⊗ₖ (1 : Matrix ι ι ℂ) := by rw [hqdef, ← out_mul, X.rootQ_sq]
  set B := X.D⁻¹ * (X.D⁻¹)ᴴ with hB
  -- `B` is the inverse of `D† D`
  have hinv : (X.Dᴴ * X.D) * B = 1 := by
    calc _ = X.Dᴴ * (X.D * X.D⁻¹) * (X.D⁻¹)ᴴ := by rw [hB]; simp only [Matrix.mul_assoc]
      _ = (X.D⁻¹ * X.D)ᴴ := by rw [unit_mul_inv hD, Matrix.mul_one, ← conjTranspose_mul]
      _ = 1 := by rw [unit_inv_mul hD, conjTranspose_one]
  have hBeq : (X.Dᴴ * X.D)⁻¹ = B := inv_eq_right_inv hinv
  obtain ⟨-, -, hn⟩ := near_unitary (one_mem (unitary (Matrix (o × ι) (o × ι) ℂ))) (d := 1 / 2)
    (by norm_num) (hg.trans (by linarith))
  rw [hBeq, show ((1 : ℝ) - 1 / 2)⁻¹ = 2 by norm_num] at hn
  have hB1 : ‖B - 1‖ ≤ 1000 * s := by
    have e : B - 1 = B * (1 - X.Dᴴ * X.D) := by
      rw [Matrix.mul_sub, Matrix.mul_one, mul_eq_one_comm.mp hinv]
    rw [e]
    calc _ ≤ ‖B‖ * ‖1 - X.Dᴴ * X.D‖ := norm_mul_le _ _
      _ ≤ 2 * (430 * s) := by
          rw [norm_sub_rev]
          exact mul_le_mul hn hg (norm_nonneg _) zero_le_two
      _ ≤ _ := by linarith
  have hBh : Bᴴ = B := by rw [hB, conjTranspose_mul, conjTranspose_conjTranspose]
  have hquad : ∀ v, quad X.Sig v = quad B (q *ᵥ v) := fun v => by
    have := quad_conj B q v
    rwa [hq] at this
  have hquad' : ∀ v, quad (X.Q ⊗ₖ (1 : Matrix ι ι ℂ)) v = vnorm (q *ᵥ v) ^ 2 := fun v => by
    rw [← quad_gram, hq, hqq]
  have hbd : ∀ w, |quad B w - vnorm w ^ 2| ≤ 1000 * s * vnorm w ^ 2 := fun w => by
    rw [← quad_one, ← quad_sub]
    refine (abs_quad_le _ _).trans ?_
    rw [quad_one]
    exact mul_le_mul_of_nonneg_right hB1 (sq_nonneg _)
  have hSh : X.Sig.IsHermitian := by
    change (q * B * q)ᴴ = q * B * q
    rw [conjTranspose_mul, conjTranspose_mul, hq, hBh]
    exact (Matrix.mul_assoc _ _ _).symm
  have hQh : ∀ c : ℝ, ((c : ℂ) • (X.Q ⊗ₖ (1 : Matrix ι ι ℂ))).IsHermitian := fun c => by
    rw [IsHermitian, conjTranspose_smul, out_adj, X.Q_isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  constructor
  · rw [Matrix.le_iff]
    refine posSemidef_of_quad (hSh.sub (hQh _)) fun v => ?_
    rw [quad_sub, quad_real_smul, hquad, hquad']
    have := (abs_le.mp (hbd (q *ᵥ v))).1
    linarith
  · rw [Matrix.le_iff]
    refine posSemidef_of_quad ((hQh _).sub hSh) fun v => ?_
    rw [quad_sub, quad_real_smul, hquad, hquad']
    have := (abs_le.mp (hbd (q *ᵥ v))).2
    linarith

/-! ### Locality -/

namespace LinkedOperations

/-- An outside operator that commutes with `G` and `G†` commutes with the weight of Eq. (290). -/
theorem commute_weight (A : Matrix ι ι ℂ) {G : Matrix (o × ι) (o × ι) ℂ} {p : Matrix o o ℂ}
    (h1 : Commute (p ⊗ₖ (1 : Matrix ι ι ℂ)) G) (h2 : Commute (p ⊗ₖ (1 : Matrix ι ι ℂ)) Gᴴ) :
    Commute p (unitalMap (colKr o A) (G * Gᴴ)) := by
  have h3 := h1.mul_right h2
  have h4 : ∀ k, p * (colKr o A k)ᴴ = (colKr o A k)ᴴ * (p ⊗ₖ (1 : Matrix ι ι ℂ)) := fun k => by
    have := congrArg conjTranspose (out_mul_colKr A pᴴ k)
    rwa [conjTranspose_mul, conjTranspose_mul, out_adj, conjTranspose_conjTranspose, eq_comm] at this
  rw [Commute, SemiconjBy, unitalMap, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  calc p * ((colKr o A k)ᴴ * (G * Gᴴ) * colKr o A k)
      = (p * (colKr o A k)ᴴ) * (G * Gᴴ) * colKr o A k := by simp only [Matrix.mul_assoc]
    _ = (colKr o A k)ᴴ * ((p ⊗ₖ (1 : Matrix ι ι ℂ)) * (G * Gᴴ)) * colKr o A k := by
        rw [h4]; simp only [Matrix.mul_assoc]
    _ = (colKr o A k)ᴴ * (G * Gᴴ) * ((p ⊗ₖ (1 : Matrix ι ι ℂ)) * colKr o A k) := by
        rw [h3.eq]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [out_mul_colKr]; simp only [Matrix.mul_assoc]

end LinkedOperations

namespace LinkedData

/-- An outside operator that commutes with `G` and `G†` commutes with `Q`. -/
theorem commute_Q_out {p : Matrix o o ℂ} (h1 : Commute (p ⊗ₖ (1 : Matrix ι ι ℂ)) X.G)
    (h2 : Commute (p ⊗ₖ (1 : Matrix ι ι ℂ)) X.Gᴴ) :
    Commute (p ⊗ₖ (1 : Matrix ι ι ℂ)) (X.Q ⊗ₖ (1 : Matrix ι ι ℂ)) := by
  have h3 : Commute p X.Q := by rw [X.Q_eq]; exact commute_weight _ h1 h2
  rw [Commute, SemiconjBy, ← out_mul, ← out_mul, h3.eq]

/-- An inside operator commutes with `Q`. -/
theorem commute_Q_inn (p : Matrix ι ι ℂ) :
    Commute ((1 : Matrix o o ℂ) ⊗ₖ p) (X.Q ⊗ₖ (1 : Matrix ι ι ℂ)) := (out_inn_commute _ _).symm

/-- `W₀` in terms of the whole band, `W₀ ⊗ 1 = Y(S₀' √Q)`. -/
theorem W₀_eq (hKi₀ : X.Ki₀.IsHermitian) (hr : IsUnit X.rootQ) :
    X.W₀ ⊗ₖ (1 : Matrix ι ι ℂ) = polarY (X.S₀ * (X.rootQ ⊗ₖ 1)) := by
  have hu : IsUnit (gibbsRoot X.Ko₀ * X.rootQ) := (isUnit_gibbsRoot _).mul hr
  have hq : IsUnit (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ)) :=
    isUnit_of_mul (B := X.rootQ⁻¹ ⊗ₖ 1) (by rw [← out_mul, unit_mul_inv hr, one_kronecker_one])
  have e : X.S₀ * (X.rootQ ⊗ₖ 1) =
      (matAbs (gibbsRoot X.Ko₀ * X.rootQ)ᴴ ⊗ₖ gibbsRoot X.Ki₀) * (X.W₀ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    rw [X.S₀_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, W₀, matAbs_mul_polarY hu]
  have h1 := polarY_of_eq ((isUnit_gibbsRoot X.K₀).mul hq)
    ((matAbs_posSemidef _).kronecker (posDef_gibbsRoot hKi₀).posSemidef)
    (unitary_kron (unitary_adj (polarY_mem_unitary hu)) (one_mem _)) e
  change polarY (X.S₀ * (X.rootQ ⊗ₖ 1)) = _ at h1
  rw [h1, out_adj, conjTranspose_conjTranspose, W₀]

end LinkedData

namespace LinkedData.Regular
variable (h : X.Regular)
include h

/-- **The two bands.** The cut Hamiltonian is `K₀ = Kₙ + Z`, with the narrow band `Kₙ` and the pieces `Z` of
`P` beyond the edges of `P₀`. If `Z` commutes with `Kₙ`, `G`, `G†` and `Q`, it does not enter the two polar
unitaries, and whatever commutes with `Kₙ`, `G`, `G†` and `Q` commutes with them. This gives the hypotheses
on `G_*` in `LinkedBounds`: the support of `G_*` meets `Z` but not the narrow band. -/
theorem commute_narrow {Kn Z P : Matrix (o × ι) (o × ι) ℂ} (e : X.K₀ = Kn + Z) (hKn : Kn.IsHermitian)
    (hZ : Z.IsHermitian) (z1 : Commute Z Kn) (z2 : Commute Z X.G) (z3 : Commute Z X.Gᴴ)
    (z4 : Commute Z (X.Q ⊗ₖ 1)) (p1 : Commute P Kn) (p2 : Commute P X.G) (p3 : Commute P X.Gᴴ)
    (p4 : Commute P (X.Q ⊗ₖ 1)) : Commute P X.Y₀ ∧ Commute P (X.W₀ ⊗ₖ 1) := by
  have hq : IsUnit (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ)) :=
    isUnit_of_mul (B := X.rootQ⁻¹ ⊗ₖ 1) (by
      rw [← out_mul, unit_mul_inv h.isUnit_rootQ, one_kronecker_one])
  have hqh : (X.rootQ ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ = X.rootQ ⊗ₖ 1 := by rw [out_adj, X.rootQ_isHermitian.eq]
  have c1 : Commute P (gibbsRoot Kn) := commute_ex p1 _
  have key : ∀ {A : Matrix (o × ι) (o × ι) ℂ}, IsUnit A → Commute Z A → Commute Z Aᴴ → Commute P A →
      Commute P Aᴴ → Commute P (polarY (X.S₀ * A)) := by
    intro A hA a1 a2 a3 a4
    have e1 : polarY (X.S₀ * A) = polarY (gibbsRoot Kn * A) := by
      rw [LinkedData.S₀, e]; exact polarY_gibbs_spectator hKn hZ hA z1 a1 a2
    rw [e1]
    refine commute_polarY (c1.mul_right a3) ?_
    rw [conjTranspose_mul, gibbsRoot_conjTranspose hKn]
    exact a4.mul_right c1
  have z5 := X.commute_rootQ z4
  have p5 := X.commute_rootQ p4
  refine ⟨key h.isUnit_G z2 z3 p2 p3, ?_⟩
  rw [X.W₀_eq h.hermKi₀ h.isUnit_rootQ]
  exact key hq z5 (by rwa [hqh]) p5 (by rwa [hqh])

/-- What commutes with the two polar unitaries, `G†` and `Q` commutes with `T₀`. -/
theorem commute_T₀ {P : Matrix (o × ι) (o × ι) ℂ} (hY : Commute P X.Y₀) (hW : Commute P (X.W₀ ⊗ₖ 1))
    (hG : Commute P X.Gᴴ) (hQ : Commute P (X.Q ⊗ₖ 1)) : Commute P X.T₀ := by
  have h1 := commute_inv (X.commute_rootQ hQ)
  rw [inv_kronecker, inv_one] at h1
  exact (((commute_adj_of_unitary h.unitary_Y₀ hY).mul_right hG).mul_right h1).mul_right hW

/-- **Locality of `T` and `D`.** Here `P` acts on tensor factors on which the data of the cut act as
products without interaction. The two Hamiltonians may have a common part `Z` there, `K = K₁ + Z` and
`K₀ = K₂ + Z`, where `Z` commutes with the other data. If `P` commutes with `K₁`, `K₂`, `G`, `G†`, `Q`,
`G_*`, `E` and `V`, then it commutes with `T` and `D`. -/
theorem commute_linked {P K₁ K₂ Z : Matrix (o × ι) (o × ι) ℂ} (e₁ : X.K = K₁ + Z) (e₂ : X.K₀ = K₂ + Z)
    (hK₂ : K₂.IsHermitian) (hZ : Z.IsHermitian) (z1 : Commute Z K₁) (z2 : Commute Z K₂)
    (z3 : Commute Z X.G) (z4 : Commute Z X.Gᴴ) (z5 : Commute Z (X.Q ⊗ₖ 1)) (p1 : Commute P K₁)
    (p2 : Commute P K₂) (p3 : Commute P X.G) (p4 : Commute P X.Gᴴ) (p5 : Commute P (X.Q ⊗ₖ 1))
    (p6 : Commute P X.Gs) (p7 : Commute P X.E) (p8 : Commute P X.V) : Commute P X.T ∧ Commute P X.D := by
  obtain ⟨hY, hW⟩ := h.commute_narrow e₂ hK₂ hZ z2 z3 z4 z5 p2 p3 p4 p5
  have hT := h.commute_T₀ hY hW p4 p5
  have hWt : ∀ t, Commute P (X.W t) := fun t => by
    rw [LinkedData.W, e₁, e₂, interaction_spectator z1 z2]
    exact (commute_ex p1 _).mul_right (commute_ex p2 _)
  have hq := X.commute_rootQ p5
  have hqi := commute_inv hq
  rw [inv_kronecker, inv_one] at hqi
  constructor
  · exact (p8.mul_right (h.commute_That hWt hT)).mul_right (commute_adj_of_unitary h.unitary_V p8)
  · -- `S⁻¹ T̂ S` is an average of evolved operators
    have hW' := commute_adj_of_unitary h.unitary_W₀' hW
    rw [out_adj] at hW'
    have hA : Commute P (∫ t : ℝ, nuI t • X.Θ t (X.G * X.D₀ * (X.rootQ⁻¹ ⊗ₖ 1))) :=
      commute_integral (h.integrable_Θ kern_I _) fun t =>
        (((hWt t).mul_right ((p3.mul_right (hY.mul_right hW')).mul_right hqi)).mul_right
          (commute_adj_of_unitary (h.unitary_W t) (hWt t))).smul_right _
    have h1 : X.S⁻¹ * (X.That * X.S) = ∫ t : ℝ, nuI t • X.Θ t (X.G * X.D₀ * (X.rootQ⁻¹ ⊗ₖ 1)) := by
      rw [h.copy_formula, ← Matrix.mul_assoc]
      change (gibbsRoot X.K)⁻¹ * gibbsRoot X.K * _ = _
      rw [unit_inv_mul (isUnit_gibbsRoot X.K), Matrix.one_mul]
    have h2 : X.D = X.G⁻¹ * X.Gs⁻¹ * X.E⁻¹ * (X.S⁻¹ * (X.That * X.S)) * X.E * X.Gs * (X.rootQ ⊗ₖ 1) := by
      rw [LinkedData.D]; simp only [Matrix.mul_assoc]
    rw [h2, h1]
    have h3 := ((commute_inv p3).mul_right (commute_inv p6)).mul_right (commute_inv p7)
    exact (((h3.mul_right hA).mul_right p7).mul_right p6).mul_right hq

/-- **Locality of `T` and `D`**, without a common part. For a Hermitian or unitary `P` the hypothesis on `G†`
follows from the one on `G`. In general it is needed. If the outside is one-dimensional, `K` and `K₀` vanish
and `V`, `E`, `G_*` are trivial, then `T² Q = G G†`, which need not commute with `P = G`. -/
theorem linked_local {P : Matrix (o × ι) (o × ι) ℂ} (hK : Commute P X.K) (hK₀ : Commute P X.K₀)
    (hG : Commute P X.G) (hG' : Commute P X.Gᴴ) (hQ : Commute P (X.Q ⊗ₖ 1)) (hGs : Commute P X.Gs)
    (hE : Commute P X.E) (hV : Commute P X.V) : Commute P X.T ∧ Commute P X.D :=
  h.commute_linked (Z := 0) (by rw [add_zero]) (by rw [add_zero]) h.hermK₀ isHermitian_zero
    (Commute.zero_left _) (Commute.zero_left _) (Commute.zero_left _) (Commute.zero_left _)
    (Commute.zero_left _) hK hK₀ hG hG' hQ hGs hE hV

end LinkedData.Regular

/-! ### The hypotheses from locality estimates -/

namespace LinkedOperations
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem evo_out (H A : Matrix o o ℂ) (s : ℝ) :
    evo (H ⊗ₖ (1 : Matrix ι ι ℂ)) s (A ⊗ₖ (1 : Matrix ι ι ℂ)) = evo H s A ⊗ₖ (1 : Matrix ι ι ℂ) := by
  change ex _ _ * _ * ex _ _ = (ex _ _ * _ * ex _ _) ⊗ₖ _
  rw [ex_out, ex_out, out_mul, out_mul]

/-- **Eq. (302) for one factor.** If the similarity by `A` moves the evolved difference of the two
Hamiltonians by at most `ε₀` up to time `T₁/2`, it moves `e^{itK₁/2} e^{-itK₂/2}` and its adjoint by at
most `ε₀ T₁` up to time `T₁`. -/
theorem quiet_of_local {A K₁ K₂ : Matrix n n ℂ} (hA : IsUnit A) (h₁ : K₁.IsHermitian)
    (h₂ : K₂.IsHermitian) {ε₀ T₁ : ℝ} (hε : ε₀ * T₁ ≤ 2)
    (hl : ∀ s, |s| ≤ T₁ / 2 → ‖A⁻¹ * evo K₂ s (K₁ - K₂) * A - evo K₂ s (K₁ - K₂)‖ ≤ ε₀) {t : ℝ}
    (ht : |t| ≤ T₁) : Quiet A (interaction K₁ K₂ (-(t / 2))) (ε₀ * T₁) := by
  have h3 : |-(t / 2)| ≤ T₁ / 2 := by
    rw [abs_neg, abs_div, abs_two]; linarith
  have h0 : 0 ≤ ε₀ := (norm_nonneg _).trans (hl 0 (by rw [abs_zero]; exact (abs_nonneg _).trans h3))
  obtain ⟨q1, q2⟩ := interaction_conj (unit_inv_mul hA) h₁ h₂ h0 hl h3
  have h4 : Real.exp (ε₀ * |-(t / 2)|) - 1 ≤ ε₀ * T₁ := by
    have h5 : 0 ≤ ε₀ * |-(t / 2)| := mul_nonneg h0 (abs_nonneg _)
    have h6 := mul_le_mul_of_nonneg_left h3 h0
    have h7 := Real.abs_exp_sub_one_le (x := ε₀ * |-(t / 2)|) (by rw [abs_of_nonneg h5]; linarith)
    rw [abs_of_nonneg h5] at h7
    linarith [le_abs_self (Real.exp (ε₀ * |-(t / 2)|) - 1)]
  exact ⟨q1.trans h4, q2.trans h4⟩

/-- **The evolution of an operator in the interaction picture.** If the evolved difference of the two
Hamiltonians nearly commutes with `Y` up to time `T`, then `Y` is nearly invariant. -/
theorem interaction_fixed {K₁ K₂ Y : Matrix n n ℂ} (h₁ : K₁.IsHermitian) (h₂ : K₂.IsHermitian)
    {ε₀ T : ℝ} (hl : ∀ s, |s| ≤ T → ‖evo K₂ s (K₁ - K₂) * Y - Y * evo K₂ s (K₁ - K₂)‖ ≤ ε₀) {t : ℝ}
    (ht : |t| ≤ T) : ‖interaction K₁ K₂ t * Y * (interaction K₁ K₂ t)ᴴ - Y‖ ≤ ε₀ * |t| := by
  set Q : ℝ → Matrix n n ℂ := interaction K₁ K₂ with hQ
  set B : ℝ → Matrix n n ℂ := fun s => evo K₂ (-s) (K₁ - K₂) with hB
  have hBh : ∀ s, (B s)ᴴ = B s := fun s => evo_isHermitian h₂ _ (h₁.sub h₂)
  have hU : ∀ s, Q s ∈ unitary (Matrix n n ℂ) := fun s => interaction_mem_unitary h₁ h₂ s
  have hd : ∀ s, HasDerivAt (fun s => Q s * Y * (Q s)ᴴ)
      (Q s * (-Complex.I • (B s * Y - Y * B s)) * (Q s)ᴴ) s := by
    intro s
    have h3 : HasDerivAt Q (Q s * (-Complex.I • B s)) s := hasDerivAt_interaction K₁ K₂ s
    have h4 : HasDerivAt (fun s => (Q s)ᴴ) ((Q s * (-Complex.I • B s))ᴴ) s := h3.star
    have h5 := (h3.mul_const Y).mul h4
    refine h5.congr_deriv ?_
    rw [conjTranspose_mul, conjTranspose_smul, hBh, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_assoc,
      neg_smul, Matrix.mul_neg, Matrix.neg_mul]
    abel
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have h6 := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => Q s * Y * (Q s)ᴴ)
    (C := ε₀) (x := 0) (y := t) (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => by
      refine (norm_conj_unitary_le (hU s) _).trans ?_
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact hl (-s) (by rw [abs_neg]; exact abs_le.mpr hs)) ⟨by linarith, hT⟩ (abs_le.mp ht)
  have h7 : Q 0 * Y * (Q 0)ᴴ = Y := by
    rw [hQ, interaction_zero, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  beta_reduce at h6
  rwa [h7, sub_zero, Real.norm_eq_abs] at h6

theorem norm_commutator_adj {P U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) :
    ‖P * Uᴴ - Uᴴ * P‖ ≤ ‖U * P * Uᴴ - P‖ := by
  have e : P * Uᴴ - Uᴴ * P = Uᴴ * (U * P * Uᴴ - P) := by
    rw [Matrix.mul_sub]
    calc _ = (Uᴴ * U) * P * Uᴴ - Uᴴ * P := by rw [unitary_adj_mul hU, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e]
  calc _ ≤ ‖Uᴴ‖ * ‖U * P * Uᴴ - P‖ := norm_mul_le _ _
    _ ≤ 1 * ‖U * P * Uᴴ - P‖ := mul_le_mul_of_nonneg_right (norm_adj_unitary_le hU) (norm_nonneg _)
    _ = _ := one_mul _

end LinkedOperations

namespace LinkedData

theorem evo_K₀_out (A : Matrix o o ℂ) (s : ℝ) :
    evo X.K₀ s (A ⊗ₖ 1) = evo (X.Ko₀ ⊗ₖ (1 : Matrix ι ι ℂ)) s (A ⊗ₖ 1) :=
  evo_add_eq_left s (out_inn_commute _ _).symm (out_inn_commute _ _).symm

theorem evo_K₀_inn (B : Matrix ι ι ℂ) (s : ℝ) :
    evo X.K₀ s (1 ⊗ₖ B) = evo ((1 : Matrix o o ℂ) ⊗ₖ X.Ki₀) s (1 ⊗ₖ B) := by
  rw [K₀, add_comm]
  exact evo_add_eq_left s (out_inn_commute _ _) (out_inn_commute _ _)

/-- **Eq. (302), outside.** The locality estimate is needed for the crossing terms `K_o - K_{0,o}` at the
edge of `P₀`, evolved in the cut Hamiltonian `K₀` up to time `T₁/2`. -/
theorem quiet_Wo {A : Matrix (o × ι) (o × ι) ℂ} (hA : IsUnit A) (h₁ : X.Ko.IsHermitian)
    (h₂ : X.Ko₀.IsHermitian) {ε₀ : ℝ} (hε : ε₀ * T₁ ≤ 2)
    (hl : ∀ s, |s| ≤ T₁ / 2 → ‖A⁻¹ * evo X.K₀ s ((X.Ko - X.Ko₀) ⊗ₖ 1) * A -
      evo X.K₀ s ((X.Ko - X.Ko₀) ⊗ₖ 1)‖ ≤ ε₀) {t : ℝ} (ht : |t| ≤ T₁) :
    Quiet A (X.Wo t ⊗ₖ 1) (ε₀ * T₁) := by
  rw [Wo, ← interaction_out]
  refine quiet_of_local hA (isHermitian_out h₁) (isHermitian_out h₂) hε (fun s hs => ?_) ht
  have := hl s hs
  rwa [evo_K₀_out, out_sub] at this

/-- **Eq. (302), inside.** -/
theorem quiet_Wi {A : Matrix (o × ι) (o × ι) ℂ} (hA : IsUnit A) (h₁ : X.Ki.IsHermitian)
    (h₂ : X.Ki₀.IsHermitian) {ε₀ : ℝ} (hε : ε₀ * T₁ ≤ 2)
    (hl : ∀ s, |s| ≤ T₁ / 2 → ‖A⁻¹ * evo X.K₀ s (1 ⊗ₖ (X.Ki - X.Ki₀)) * A -
      evo X.K₀ s (1 ⊗ₖ (X.Ki - X.Ki₀))‖ ≤ ε₀) {t : ℝ} (ht : |t| ≤ T₁) :
    Quiet A (1 ⊗ₖ X.Wi t) (ε₀ * T₁) := by
  rw [Wi, ← interaction_inn]
  refine quiet_of_local hA (isHermitian_inn h₁) (isHermitian_inn h₂) hε (fun s hs => ?_) ht
  have := hl s hs
  rwa [evo_K₀_inn, inn_sub] at this

/-- **The hypothesis on `Y₀` from commutators.** It suffices that the evolved crossing terms nearly commute
with the unitary up to time `T₁/2`. -/
theorem fixed_of_local {Y : Matrix (o × ι) (o × ι) ℂ} (h₁ : X.K.IsHermitian) (h₂ : X.K₀.IsHermitian)
    {ε₀ : ℝ} (hl : ∀ s, |s| ≤ T₁ / 2 →
      ‖evo X.K₀ s (X.K - X.K₀) * Y - Y * evo X.K₀ s (X.K - X.K₀)‖ ≤ ε₀) {t : ℝ} (ht : |t| ≤ T₁) :
    ‖X.Θ t Y - Y‖ ≤ ε₀ * (T₁ / 2) := by
  have h3 : |-(t / 2)| ≤ T₁ / 2 := by
    rw [abs_neg, abs_div, abs_two]; linarith
  have h0 : 0 ≤ ε₀ := (norm_nonneg _).trans (hl 0 (by rw [abs_zero]; exact (abs_nonneg _).trans h3))
  exact (interaction_fixed h₁ h₂ hl h3).trans (mul_le_mul_of_nonneg_left h3 h0)

/-- The same for an operator on the outside, such as `W₀`, where only the outside Hamiltonian enters. -/
theorem fixed_out_of_local (h : X.Regular) {y : Matrix o o ℂ} {ε₀ : ℝ} (hl : ∀ s, |s| ≤ T₁ / 2 →
      ‖evo X.Ko₀ s (X.Ko - X.Ko₀) * y - y * evo X.Ko₀ s (X.Ko - X.Ko₀)‖ ≤ ε₀) {t : ℝ} (ht : |t| ≤ T₁) :
    ‖X.Θ t (y ⊗ₖ 1) - y ⊗ₖ 1‖ ≤ ε₀ * (T₁ / 2) := by
  have h3 : |-(t / 2)| ≤ T₁ / 2 := by
    rw [abs_neg, abs_div, abs_two]; linarith
  have h0 : 0 ≤ ε₀ := (norm_nonneg _).trans (hl 0 (by rw [abs_zero]; exact (abs_nonneg _).trans h3))
  rw [h.Θ_out, ← out_sub]
  exact (norm_out_le _).trans ((interaction_fixed h.hermKo h.hermKo₀ hl h3).trans
    (mul_le_mul_of_nonneg_left h3 h0))

/-- **`Y₀` in terms of Lemma 18**, for the test `√(G G†)`. The additional unitary is the polar isometry
of `G` itself. -/
theorem Y₀_eq_polarU (hG : IsUnit X.G) {J : Matrix (o × ι) (o × ι) ℂ}
    (h : LogTest J X.K₀ (matAbs X.Gᴴ) (matAbs X.Gᴴ)⁻¹) :
    X.Y₀ = polarY X.G * (polarU J X.K₀ (matAbs X.Gᴴ))ᴴ := by
  have hU := unitary_adj (polarY_mem_unitary hG)
  have e : X.S₀ * X.G = (gibbsRoot X.K₀ * matAbs X.Gᴴ) * (polarY X.G)ᴴ := by
    rw [Matrix.mul_assoc, matAbs_mul_polarY hG]; rfl
  rw [Y₀, e, polarY_mul_unitary ((isUnit_gibbsRoot _).mul (isUnit_matAbs hG)) hU,
    conjTranspose_conjTranspose, polarY_eq_polarU h]

omit [DecidableEq ι] in
/-- **`W₀` in terms of Lemma 18**, for the test `√Q`. -/
theorem W₀_eq_polarU {J : Matrix o o ℂ} (h : LogTest J X.Ko₀ X.rootQ X.rootQ⁻¹) :
    X.W₀ = (polarU J X.Ko₀ X.rootQ)ᴴ := polarY_eq_polarU h

/-- The conclusion of Lemma 18 for the test `√(G G†)` bounds the commutator of `Y₀` with an operator that
commutes with `G` and `G†`. -/
theorem commutator_Y₀_le (hG : IsUnit X.G) {J P : Matrix (o × ι) (o × ι) ℂ}
    (h : LogTest J X.K₀ (matAbs X.Gᴴ) (matAbs X.Gᴴ)⁻¹) (c1 : Commute P X.G) (c2 : Commute P X.Gᴴ) :
    ‖P * X.Y₀ - X.Y₀ * P‖ ≤ ‖polarU J X.K₀ (matAbs X.Gᴴ) * P * (polarU J X.K₀ (matAbs X.Gᴴ))ᴴ - P‖ := by
  have c3 := commute_polarY c1 c2
  have hu := polarY_mem_unitary hG
  refine le_trans ?_ (norm_commutator_adj h.polar_unitary)
  rw [Y₀_eq_polarU hG h]
  set U := polarU J X.K₀ (matAbs X.Gᴴ)
  have e : P * (polarY X.G * Uᴴ) - polarY X.G * Uᴴ * P = polarY X.G * (P * Uᴴ - Uᴴ * P) := by
    rw [← Matrix.mul_assoc, c3.eq, Matrix.mul_sub]; simp only [Matrix.mul_assoc]
  rw [e]
  calc _ ≤ ‖polarY X.G‖ * ‖P * Uᴴ - Uᴴ * P‖ := norm_mul_le _ _
    _ ≤ 1 * ‖P * Uᴴ - Uᴴ * P‖ := mul_le_mul_of_nonneg_right (norm_unitary_le hu) (norm_nonneg _)
    _ = _ := one_mul _

omit [DecidableEq ι] in
/-- The same for `W₀`, with the test `√Q` on the outside. -/
theorem commutator_W₀_le {J P : Matrix o o ℂ} (h : LogTest J X.Ko₀ X.rootQ X.rootQ⁻¹) :
    ‖P * X.W₀ - X.W₀ * P‖ ≤ ‖polarU J X.Ko₀ X.rootQ * P * (polarU J X.Ko₀ X.rootQ)ᴴ - P‖ := by
  rw [W₀_eq_polarU h]; exact norm_commutator_adj h.polar_unitary

end LinkedData

/-! ### Eq. (298) from the regular form of the inside amplitude -/

namespace LinkedOperations

/-- `v ⊗ 1` for an exterior vector `v`. -/
def colv (ι : Type*) [DecidableEq ι] (v : o → ℂ) : Matrix (o × ι) ι ℂ :=
  fun p k => if p.2 = k then v p.1 else 0

theorem inn_mul_colv (B : Matrix ι ι ℂ) (v : o → ℂ) :
    ((1 : Matrix o o ℂ) ⊗ₖ B) * colv ι v = colv ι v * B := by
  ext ⟨x, i⟩ k
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_eq_single x,
    Finset.sum_eq_single k, Finset.sum_eq_single i]
  · simp only [colv, if_true, kroneckerMap_apply, Matrix.one_apply_eq, one_mul]; ring
  · intro j _ hj; simp only [colv, if_neg hj.symm, zero_mul]
  · intro h; exact absurd (mem_univ i) h
  · intro j _ hj; simp only [colv, if_neg hj, mul_zero]
  · intro h; exact absurd (mem_univ k) h
  · intro y _ hy
    exact sum_eq_zero fun j _ => by rw [kroneckerMap_apply, Matrix.one_apply_ne hy.symm, zero_mul, zero_mul]
  · intro h; exact absurd (mem_univ x) h

/-- The weight of Eq. (290) in an exterior vector is a Hilbert-Schmidt norm on the inside. -/
theorem quad_weight (A : Matrix ι ι ℂ) (G : Matrix (o × ι) (o × ι) ℂ) (v : o → ℂ) :
    quad (unitalMap (colKr o A) (G * Gᴴ)) v = matHsNorm (Gᴴ * colv ι v * A) ^ 2 := by
  have h1 : ∀ (k : ι) (p : o × ι), (colKr o A k *ᵥ v) p = (colv ι v * A) p k := by
    rintro k ⟨x, i⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · change ∑ y, colKr o A k (x, i) y * v y = _
      rw [Finset.sum_eq_single x]
      · simp only [colKr, colv, if_true]; ring
      · intro y _ hy; simp only [colKr, if_neg hy.symm, zero_mul]
      · intro h; exact absurd (mem_univ x) h
    · intro j _ hj; simp only [colv, if_neg hj.symm, zero_mul]
    · intro h; exact absurd (mem_univ i) h
  rw [quad_unitalMap, matHsNorm_sq, matHsNormSq_eq_sum, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have h2 := quad_gram Gᴴ (colKr o A k *ᵥ v)
  rw [conjTranspose_conjTranspose] at h2
  rw [h2, vnorm_sq]
  refine sum_congr rfl fun p _ => ?_
  congr 2
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  exact sum_congr rfl fun q _ => by rw [h1]

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Multiplication by a matrix close to the identity barely changes a Hilbert-Schmidt norm. -/
theorem hs_left {A : Matrix n n ℂ} {d : ℝ} (hd : d < 1) (h : ‖A - 1‖ ≤ d) (Y : Matrix n m ℂ) :
    matHsNorm (A * Y) ≤ (1 - d)⁻¹ * matHsNorm Y ∧ matHsNorm Y ≤ (1 - d)⁻¹ * matHsNorm (A * Y) := by
  obtain ⟨n1, hu, n2⟩ := near_unitary (one_mem (unitary (Matrix n n ℂ))) hd h
  refine ⟨(matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans
    (mul_le_mul_of_nonneg_right n1 (matHsNorm_nonneg _)), ?_⟩
  have e : Y = A⁻¹ * (A * Y) := by rw [← Matrix.mul_assoc, unit_inv_mul hu, Matrix.one_mul]
  conv_lhs => rw [e]
  exact (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans
    (mul_le_mul_of_nonneg_right n2 (matHsNorm_nonneg _))

theorem hs_right {A : Matrix m m ℂ} {d : ℝ} (hd : d < 1) (h : ‖A - 1‖ ≤ d) (Y : Matrix n m ℂ) :
    matHsNorm (Y * A) ≤ (1 - d)⁻¹ * matHsNorm Y ∧ matHsNorm Y ≤ (1 - d)⁻¹ * matHsNorm (Y * A) := by
  have h' : ‖Aᴴ - 1‖ ≤ d := by
    have : Aᴴ - 1 = (A - 1)ᴴ := by rw [conjTranspose_sub, conjTranspose_one]
    rwa [this, l2_opNorm_conjTranspose]
  have h1 := hs_left hd h' Yᴴ
  rwa [← conjTranspose_mul, matHsNorm_conjTranspose, matHsNorm_conjTranspose] at h1

/-- An inside operator passes through `G†` at the cost of a similarity by `G`. -/
theorem colv_similarity {G : Matrix (o × ι) (o × ι) ℂ} (hG : IsUnit G) (B : Matrix ι ι ℂ) (v : o → ℂ) :
    Gᴴ * colv ι v * B = (G⁻¹ * ((1 : Matrix o o ℂ) ⊗ₖ Bᴴ) * G)ᴴ * (Gᴴ * colv ι v) := by
  have h1 : (G⁻¹)ᴴ * Gᴴ = 1 := by rw [← conjTranspose_mul, unit_mul_inv hG, conjTranspose_one]
  rw [conjTranspose_mul, conjTranspose_mul, inn_adj, conjTranspose_conjTranspose]
  calc Gᴴ * colv ι v * B = Gᴴ * ((1 : Matrix o o ℂ) ⊗ₖ B) * 1 * colv ι v := by
        rw [Matrix.mul_one, Matrix.mul_assoc, ← inn_mul_colv, Matrix.mul_assoc]
    _ = _ := by rw [← h1]; simp only [Matrix.mul_assoc]

theorem similarity_near {G : Matrix (o × ι) (o × ι) ℂ} (hG : IsUnit G) {B : Matrix ι ι ℂ} {d : ℝ}
    (h : ‖G⁻¹ * (1 ⊗ₖ (B - 1)) * G‖ ≤ d) : ‖(G⁻¹ * ((1 : Matrix o o ℂ) ⊗ₖ B) * G)ᴴ - 1‖ ≤ d := by
  have e : (G⁻¹ * ((1 : Matrix o o ℂ) ⊗ₖ B) * G)ᴴ - 1 = (G⁻¹ * (1 ⊗ₖ (B - 1)) * G)ᴴ := by
    rw [inn_sub, one_kronecker_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unit_inv_mul hG,
      conjTranspose_sub, conjTranspose_one]
  rwa [e, l2_opNorm_conjTranspose]

end LinkedOperations

/-- **Eq. (298).** Let the inside amplitude have the regular form `M = Z S E` of Eq. (249), with a Hermitian
`S` that contains the normalization, and let `V_i = U† Z_P` with a unitary `U` that commutes with `G`. If
the errors `E`, `Z†` and `Z_P` are close to the identity after the similarity by `G`, and `E` also without
it, then the two weights agree in relative order. -/
theorem LinkedData.Regular.relative_weight (h : X.Regular) {Z S E U Zp : Matrix ι ι ℂ} {δ : ℝ}
    (hM : X.M = Z * S * E) (hV : X.Vi = Uᴴ * Zp) (hS : S.IsHermitian) (hZ : Z ∈ unitary (Matrix ι ι ℂ))
    (hU : U ∈ unitary (Matrix ι ι ℂ)) (hUG : Commute ((1 : Matrix o o ℂ) ⊗ₖ U) X.G) (hδ : δ ≤ 1 / 40)
    (e₁ : ‖E - 1‖ ≤ δ) (e₂ : ‖X.G⁻¹ * (1 ⊗ₖ (E - 1)) * X.G‖ ≤ δ)
    (e₃ : ‖X.G⁻¹ * (1 ⊗ₖ (Zᴴ - 1)) * X.G‖ ≤ δ) (e₄ : ‖X.G⁻¹ * (1 ⊗ₖ (Zp - 1)) * X.G‖ ≤ δ) :
    ((1 - 10 * δ : ℝ) : ℂ) • X.Q ≤ X.Q' ∧ X.Q' ≤ ((1 + 10 * δ : ℝ) : ℂ) • X.Q := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans e₁
  have hδ1 : δ < 1 := by linarith
  have hG := h.isUnit_G
  set c := (1 - δ)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.mpr (by linarith)
  -- the scalar bounds
  have hb : 1 - 8 * δ ≤ (1 - δ) ^ 8 := by
    have := one_add_mul_le_pow (a := -δ) (by linarith) 8
    calc 1 - 8 * δ = 1 + ((8 : ℕ) : ℝ) * -δ := by push_cast; ring
      _ ≤ (1 + -δ) ^ 8 := this
      _ = _ := by ring
  have hc1 : (1 - 8 * δ) * c ^ 8 ≤ 1 := by
    have h1 : (1 - δ) * c = 1 := mul_inv_cancel₀ (by linarith)
    calc (1 - 8 * δ) * c ^ 8 ≤ (1 - δ) ^ 8 * c ^ 8 := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 1 := by rw [← mul_pow, h1, one_pow]
  have hc2 : c ^ 8 ≤ 1 + 10 * δ := by
    have h1 : 1 ≤ (1 - 8 * δ) * (1 + 10 * δ) := by nlinarith
    have h2 : 0 < 1 - 8 * δ := by linarith
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_left hlt h2
    linarith
  have hUG' : Commute ((1 : Matrix o o ℂ) ⊗ₖ U) X.Gᴴ := by
    have h1 := commute_adj_of_unitary (unitary_kron (one_mem _) hU) hUG.symm
    -- `G` commutes with `U†`, take adjoints
    have h2 := congrArg conjTranspose h1.eq
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h2
    exact h2
  -- the comparison in one exterior vector
  have key : ∀ v : o → ℂ, quad X.Q' v ≤ c ^ 8 * quad X.Q v ∧ quad X.Q v ≤ c ^ 8 * quad X.Q' v := by
    intro v
    rw [X.Q_eq, X.Q'_eq, quad_weight, quad_weight]
    set Y := X.Gᴴ * colv ι v * S with hY
    set b := matHsNorm Y with hbdef
    -- the right Gram
    have a1 : X.Gᴴ * colv ι v * X.Mᴴ = (X.G⁻¹ * (1 ⊗ₖ E) * X.G)ᴴ * Y * Zᴴ := by
      have := colv_similarity hG Eᴴ v
      rw [conjTranspose_conjTranspose] at this
      rw [hM, conjTranspose_mul, conjTranspose_mul, hS.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, hY]
      simp only [Matrix.mul_assoc]
    have m1 : matHsNorm (X.Gᴴ * colv ι v * X.Mᴴ) = matHsNorm ((X.G⁻¹ * (1 ⊗ₖ E) * X.G)ᴴ * Y) := by
      rw [a1]; exact matHsNorm_mul_unitary_right (unitary_adj hZ) _
    obtain ⟨p1, p2⟩ := hs_left hδ1 (similarity_near hG e₂) Y
    rw [← m1] at p1 p2
    -- the left Gram
    have a2 : X.Gᴴ * colv ι v * (X.Viᴴ * X.M) = (X.G⁻¹ * (1 ⊗ₖ Zp) * X.G)ᴴ * (((1 : Matrix o o ℂ) ⊗ₖ U) *
        ((X.G⁻¹ * (1 ⊗ₖ Zᴴ) * X.G)ᴴ * Y)) * E := by
      have b1 := colv_similarity hG Zpᴴ v
      rw [conjTranspose_conjTranspose] at b1
      have b2 : X.Gᴴ * colv ι v * U = ((1 : Matrix o o ℂ) ⊗ₖ U) * (X.Gᴴ * colv ι v) := by
        rw [Matrix.mul_assoc, ← inn_mul_colv, ← Matrix.mul_assoc, ← hUG'.eq, Matrix.mul_assoc]
      have b3 := colv_similarity hG Z v
      rw [hV, hM, conjTranspose_mul, conjTranspose_conjTranspose]
      calc _ = X.Gᴴ * colv ι v * Zpᴴ * U * Z * S * E := by simp only [Matrix.mul_assoc]
        _ = (X.G⁻¹ * (1 ⊗ₖ Zp) * X.G)ᴴ * (X.Gᴴ * colv ι v * U) * Z * S * E := by
            rw [b1]; simp only [Matrix.mul_assoc]
        _ = (X.G⁻¹ * (1 ⊗ₖ Zp) * X.G)ᴴ * ((1 : Matrix o o ℂ) ⊗ₖ U) * (X.Gᴴ * colv ι v * Z) * S * E := by
            rw [b2]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [b3, hY]; simp only [Matrix.mul_assoc]
    set A₃ := (X.G⁻¹ * ((1 : Matrix o o ℂ) ⊗ₖ Zᴴ) * X.G)ᴴ
    set A₄ := (X.G⁻¹ * ((1 : Matrix o o ℂ) ⊗ₖ Zp) * X.G)ᴴ
    obtain ⟨q1, q2⟩ := hs_left hδ1 (similarity_near hG e₃) Y
    have m2 : matHsNorm (((1 : Matrix o o ℂ) ⊗ₖ U) * (A₃ * Y)) = matHsNorm (A₃ * Y) :=
      matHsNorm_mul_unitary_left (unitary_kron (one_mem _) hU) _
    obtain ⟨r1, r2⟩ := hs_left hδ1 (similarity_near hG e₄) (((1 : Matrix o o ℂ) ⊗ₖ U) * (A₃ * Y))
    rw [m2] at r1 r2
    obtain ⟨t1, t2⟩ := hs_right hδ1 e₁ (A₄ * (((1 : Matrix o o ℂ) ⊗ₖ U) * (A₃ * Y)))
    rw [← a2] at t1 t2
    set x := matHsNorm (X.Gᴴ * colv ι v * X.Mᴴ)
    set y := matHsNorm (X.Gᴴ * colv ι v * (X.Viᴴ * X.M))
    have hx0 : 0 ≤ x := matHsNorm_nonneg _
    have hy0 : 0 ≤ y := matHsNorm_nonneg _
    have hb0 : 0 ≤ b := matHsNorm_nonneg _
    have s1 : y ≤ c ^ 4 * x := by
      calc y ≤ c * (c * (c * b)) := t1.trans (mul_le_mul_of_nonneg_left
            (r1.trans (mul_le_mul_of_nonneg_left q1 hc0.le)) hc0.le)
        _ ≤ c * (c * (c * (c * x))) := by gcongr
        _ = _ := by ring
    have s2 : x ≤ c ^ 4 * y := by
      calc x ≤ c * b := p1
        _ ≤ c * (c * (c * (c * y))) := by
            refine mul_le_mul_of_nonneg_left (q2.trans (mul_le_mul_of_nonneg_left
              (r2.trans (mul_le_mul_of_nonneg_left t2 hc0.le)) hc0.le)) hc0.le
        _ = _ := by ring
    constructor
    · calc y ^ 2 ≤ (c ^ 4 * x) ^ 2 := pow_le_pow_left₀ hy0 s1 2
        _ = _ := by ring
    · calc x ^ 2 ≤ (c ^ 4 * y) ^ 2 := pow_le_pow_left₀ hx0 s2 2
        _ = _ := by ring
  have hQ' : X.Q'.IsHermitian := by
    rw [X.Q'_eq]; exact unitalMap_isHermitian _ (isHermitian_mul_conjTranspose_self X.G)
  have hQh : ∀ r : ℝ, ((r : ℂ) • X.Q).IsHermitian := fun r => by
    rw [IsHermitian, conjTranspose_smul, X.Q_isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  have hQn : ∀ v, 0 ≤ quad X.Q v := fun v => quad_nonneg X.posSemidef_Q v
  constructor
  · rw [Matrix.le_iff]
    refine posSemidef_of_quad (hQ'.sub (hQh _)) fun v => ?_
    rw [quad_sub, quad_real_smul]
    have h1 := (key v).2
    have h2 := hQn v
    have h3 : (1 - 8 * δ) * quad X.Q v ≤ quad X.Q' v := by
      have h4 : 0 ≤ quad X.Q' v := by
        by_contra hlt; push Not at hlt
        have := mul_neg_of_pos_of_neg (pow_pos hc0 8) hlt
        linarith
      calc (1 - 8 * δ) * quad X.Q v ≤ (1 - 8 * δ) * (c ^ 8 * quad X.Q' v) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = ((1 - 8 * δ) * c ^ 8) * quad X.Q' v := by ring
        _ ≤ 1 * quad X.Q' v := mul_le_mul_of_nonneg_right hc1 h4
        _ = _ := one_mul _
    have h5 : 0 ≤ δ * quad X.Q v := mul_nonneg hδ0 h2
    nlinarith
  · rw [Matrix.le_iff]
    refine posSemidef_of_quad ((hQh _).sub hQ') fun v => ?_
    rw [quad_sub, quad_real_smul]
    have h1 := (key v).1
    have h2 := mul_le_mul_of_nonneg_right hc2 (hQn v)
    linarith

end GibbsDepth
