import ThermalSeparability.Analysis.Amplitude
import ThermalSeparability.Quantum.Approximation
import ThermalSeparability.Quantum.Profiles
import ThermalSeparability.Quantum.Rotate
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Lemma 6: two strip bounds and an unrotated product

For a state `Ω` on `ABC` put `X = Ω_AB`, `Y = Ω_BC`, `s = Ω_B` and `δ = I(A : C | B)`. In Lean
`Ω : State ((A × B) × C)`, and `X`, `Y`, `s`, `δ` are `left Ω`, `right (ungroup Ω)`,
`right (left Ω)` and `ThermalSeparability.conditional Ω`. The points of the two lines are
`edge t = 1/2 + it` and `axis t = it`.

* `strip_edge` is Eq. (116) with constant `1`, and `strip_axis` is Eq. (117) with constant `2/π`.
  Both include integrability and hold for every state. For faithful states `strip_identity` says
  that the two weighted integrals add up to exactly `δ`.
* `strip_good_time` and `strip_good_time_one` give one time at which both errors are at most
  `7 √δ`. `strip_good_time_reversed` has the order of the marginals used in Eq. (210).
  `strip_edge_mean` and `strip_axis_mean` bound the two squared errors in the mean over `[-1, 1]`.
* `marginal_domination` is the inequality `ω ⪯ d_A (1_A ⊗ ω_R)` below Eq. (121).
  `log_ratio_second_moment` is Eq. (122), and `rotation_speed` is the resulting bound on the speed
  of `t ↦ ω^{1/2+it} (1_A ⊗ ω_R)^{-it}`.
* `unrotated_product` is Eq. (118) for every state, with constant `11`.
* `turned_root` is Eq. (180), which combines (116) and (117).

Complex powers are `JointAreaLaws.cp`, which vanish on the kernel. In particular
`JointAreaLaws.invRoot s` is the inverse square root on the support, see `StripBounds.invRoot_eval`.

The bounds for singular states are limits of the faithful case under mixing with the identity. The
middle factor `s^{-z}` alone diverges there. On the kernel of `s` it is compensated by the first
factor, because right multiplication by `s^{-z} Y^z` is an isometry (`StripBounds.append_hs`).
-/

noncomputable section
open Matrix Gibbs JointAreaLaws ThermalSeparability ThermalSeparability.Analysis CkgGap Real Finset
open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Topology

namespace GibbsDepth

/-! ### Operators on part of the system -/

section Definitions
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

namespace StripBounds

/-- An operator on `AB`, extended by the identity to `ABC`. -/
abbrev onAB (M : Op (A × B)) : Op ((A × B) × C) := fstOp (A × B) C M

/-- An operator on `B`, extended by the identity to `ABC`. -/
abbrev onB (M : Op B) : Op ((A × B) × C) := fstOp (A × B) C (sndOp A B M)

/-- An operator on `BC`, extended by the identity to `ABC`. -/
abbrev onBC (M : Op (B × C)) : Op ((A × B) × C) := tailOp A B C M

theorem onAB_eq (M : Op (A × B)) : (onAB M : Op ((A × B) × C)) = M ⊗ₖ (1 : Op C) := rfl

theorem onB_eq (M : Op B) :
    (onB M : Op ((A × B) × C)) = ((1 : Op A) ⊗ₖ M) ⊗ₖ (1 : Op C) := by
  rw [onB, fst_eq, snd_eq]

theorem onBC_eq (M : Op (B × C)) :
    (onBC M : Op ((A × B) × C)) =
      ((1 : Op A) ⊗ₖ M).submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) :=
  tail_eq M

/-- `invRoot` is the inverse square root on the support and zero on the kernel. -/
theorem invRoot_eval {ι : Type} [Fintype ι] [DecidableEq ι] (σ : State ι) :
    invRoot σ = σ.eval (fun p => (√p)⁻¹) := by
  rw [invRoot, cp, curve, State.eval]
  congr 3
  funext i
  rcases (σ.pos i).eq_or_lt with h | h
  · simp [← h, powerEntry]
  · rw [powerEntry, if_neg h.ne', Real.sqrt_eq_rpow, ← Real.rpow_neg h.le, Real.rpow_def_of_pos h]
    push_cast
    rfl

end StripBounds

open StripBounds

/-- The weight `w(t) = π / (2 cosh² (πt))` of Eq. (115). -/
def stripWeight (t : ℝ) : ℝ := π / (2 * cosh (π * t) ^ 2)

/-- The product `X^z s^{-z} Y^z` of the marginals of a state on `ABC`. -/
def stripProduct (ρ : State ((A × B) × C)) (z : ℂ) : Op ((A × B) × C) :=
  onAB (cp (left ρ) z) * onB (cp (right (left ρ)) (-z)) * onBC (cp (right (ungroup ρ)) z)

/-- The operator `(Y^{it} Ω^{-it} - s^{it} X^{-it}) √Ω` of Eq. (117). -/
def turnDefect (ρ : State ((A × B) × C)) (t : ℝ) : Op ((A × B) × C) :=
  (onBC (cp (right (ungroup ρ)) (axis t)) * cp ρ (-axis t) -
    onB (cp (right (left ρ)) (axis t)) * onAB (cp (left ρ) (-axis t))) * ρ.eval sqrt

theorem stripWeight_nonneg (t : ℝ) : 0 ≤ stripWeight t := by
  have := cosh_pos (π * t)
  unfold stripWeight; positivity

/-- The adjoint exchanges the order of the marginals and reflects the time. -/
theorem stripProduct_star (ρ : State ((A × B) × C)) (z : ℂ) :
    (stripProduct ρ z)ᴴ = onBC (cp (right (ungroup ρ)) (star z)) *
      onB (cp (right (left ρ)) (-star z)) * onAB (cp (left ρ) (star z)) := by
  rw [stripProduct, conjTranspose_mul, conjTranspose_mul, onAB, onB, onBC, ← embed_star,
    ← embed_star, ← embed_star, ← embed_star, cp_star, cp_star, cp_star, star_neg,
    Matrix.mul_assoc]

end Definitions

namespace StripBounds

/-! ### The two boundary integrals -/

section Profile
variable {f : ℂ → ℂ} {δ : ℝ}

theorem cost_integrable (hf : Profile f δ) : Integrable (cost f) := by
  refine integrable_of_intervalIntegral_norm_tendsto (a := fun t : ℝ => -t) (b := fun t => t)
    (l := atTop) δ (fun t => ?_) tendsto_neg_atTop_atBot tendsto_id ?_
  · exact ((cost_cont hf.diff).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · simpa only [Real.norm_of_nonneg (hf.nonneg _)] using hf.limit

theorem cost_integral (hf : Profile f δ) : ∫ t, cost f t = δ :=
  tendsto_nhds_unique (intervalIntegral_tendsto_integral (cost_integrable hf)
    tendsto_neg_atTop_atBot tendsto_id) hf.limit

/-- The contribution of the line of real part one half. -/
def edgePart (f : ℂ → ℂ) (t : ℝ) : ℝ := π * (1 - (f (edge t)).re) / cosh (π * t) ^ 2

/-- The contribution of the imaginary axis. -/
def axisPart (f : ℂ → ℂ) (t : ℝ) : ℝ := π * (1 - (f (axis t)).re) / sinh (π * t) ^ 2

theorem edgePart_nonneg (hf : Profile f δ) (t : ℝ) : 0 ≤ edgePart f t := by
  have := sub_nonneg.mpr (hf.right t)
  unfold edgePart; positivity

theorem edgePart_cont (hf : Profile f δ) : Continuous (edgePart f) := by
  have h : Continuous (fun u => (f (edge u)).re) :=
    Complex.continuous_re.comp (hf.diff.continuous.comp (by unfold edge line; fun_prop))
  unfold edgePart
  exact Continuous.div (by fun_prop) (by fun_prop) (fun u => pow_ne_zero _ (cosh_pos _).ne')

theorem parts_ae (hf : Profile f δ) : ∀ᵐ t : ℝ, cost f t - edgePart f t = axisPart f t := by
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
  rw [hf.eq ht, edgePart, axisPart, add_sub_cancel_right]

theorem edgePart_integrable (hf : Profile f δ) : Integrable (edgePart f) :=
  (cost_integrable hf).mono' (edgePart_cont hf).aestronglyMeasurable
    (.of_forall fun t => by
      rw [Real.norm_of_nonneg (edgePart_nonneg hf t)]; exact hf.edge_bound t)

theorem axisPart_integrable (hf : Profile f δ) : Integrable (axisPart f) :=
  ((cost_integrable hf).sub (edgePart_integrable hf)).congr (parts_ae hf)

/-- The derivative at zero is the sum of the two weighted boundary integrals. -/
theorem parts_integral (hf : Profile f δ) :
    (∫ t, edgePart f t) + ∫ t, axisPart f t = δ := by
  rw [← integral_congr_ae (parts_ae hf), integral_sub (cost_integrable hf) (edgePart_integrable hf),
    cost_integral hf, add_sub_cancel]

end Profile

/-- Fatou's lemma for nonnegative integrands with a converging bound on the integrals. -/
theorem fatou {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {d : ℕ → ℝ} {δ : ℝ} (hG : ∀ n, Integrable (G n))
    (h0 : ∀ n t, 0 ≤ G n t) (hlim : ∀ t, Tendsto (fun n => G n t) atTop (𝓝 (g t)))
    (hd : ∀ n, ∫ t, G n t ≤ d n) (hδ : Tendsto d atTop (𝓝 δ)) :
    Integrable g ∧ ∫ t, g t ≤ δ := by
  have hg0 : ∀ t, 0 ≤ g t := fun t => ge_of_tendsto' (hlim t) fun n => h0 n t
  have hδ0 : 0 ≤ δ := ge_of_tendsto' hδ fun n => (integral_nonneg (h0 n)).trans (hd n)
  have h1 : ∀ n, ∫⁻ t, ‖G n t‖ₑ = ENNReal.ofReal (∫ t, G n t) := fun n => by
    rw [ofReal_integral_eq_lintegral_ofReal (hG n) (.of_forall (h0 n))]
    exact lintegral_congr fun t => Real.enorm_of_nonneg (h0 n t)
  have h2 : liminf (fun n => ∫⁻ t, ‖G n t‖ₑ) atTop ≤ ENNReal.ofReal δ := by
    have h3 : Tendsto (fun n => ENNReal.ofReal (d n)) atTop (𝓝 (ENNReal.ofReal δ)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hδ
    rw [← h3.liminf_eq]
    refine liminf_le_liminf (.of_forall fun n => ?_)
    rw [h1]
    exact ENNReal.ofReal_le_ofReal (hd n)
  have h4 := lintegral_enorm_le_liminf_of_tendsto (μ := volume) (.of_forall hlim)
    (fun n => (hG n).aestronglyMeasurable.aemeasurable.enorm)
  have hi : Integrable g := integrable_of_tendsto (.of_forall hlim)
    (fun n => (hG n).aestronglyMeasurable) (h2.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hi, ?_⟩
  have h5 : ENNReal.ofReal (∫ t, g t) ≤ ENNReal.ofReal δ := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall hg0)]
    refine (le_of_eq (lintegral_congr fun t => ?_)).trans (h4.trans h2)
    exact (Real.enorm_of_nonneg (hg0 t)).symm
  exact (ENNReal.ofReal_le_ofReal_iff hδ0).mp h5

/-! ### Numerals -/

theorem exp_pi_lt : exp π < 24 := by
  have h1 : exp π ≤ exp 1 ^ 3 * exp (15 / 100) := by
    rw [← Real.exp_nat_mul, ← exp_add]
    exact exp_le_exp.mpr (by push_cast; linarith [Real.pi_lt_d2])
  have h2 : exp (15 / 100) ≤ 100 / 85 := by
    have h3 := Real.add_one_le_exp (-(15 / 100 : ℝ))
    rw [exp_neg] at h3
    have h4 := inv_anti₀ (by norm_num) h3
    rw [inv_inv] at h4
    exact h4.trans (by norm_num)
  have h3 : exp 1 ^ 3 ≤ 2.7182818286 ^ 3 :=
    pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le 3
  calc exp π ≤ exp 1 ^ 3 * exp (15 / 100) := h1
    _ ≤ 2.7182818286 ^ 3 * (100 / 85) := mul_le_mul h3 h2 (exp_pos _).le (by positivity)
    _ < 24 := by norm_num

theorem cosh_ratio {t : ℝ} (ht : |t| ≤ 1) : cosh (π * t) ^ 2 / π ≤ 49 := by
  have h0 : cosh (π * t) ≤ cosh π := by
    rw [Real.cosh_le_cosh, abs_mul, abs_of_pos pi_pos]
    exact mul_le_of_le_one_right pi_pos.le ht
  have h1 := exp_pi_lt
  have h2 : exp (-π) ≤ 1 / 4 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp π, Real.pi_gt_three])
  have h3 : cosh π ≤ 12.125 := by rw [cosh_eq]; linarith
  have h4 := pow_le_pow_left₀ (cosh_pos _).le (h0.trans h3) 2
  rw [div_le_iff₀ pi_pos]
  norm_num at h4
  linarith [Real.pi_gt_d2]

theorem sinh_ratio {t : ℝ} (ht : |t| ≤ 1) : sinh (π * t) ^ 2 / π ≤ 49 := by
  refine (div_le_div_of_nonneg_right ?_ pi_pos.le).trans (cosh_ratio ht)
  rw [Real.sinh_sq]
  linarith

theorem log_card_nonneg (A : Type*) [Fintype A] : 0 ≤ log (Fintype.card A) :=
  Real.log_natCast_nonneg _

/-! ### Errors on the two lines for faithful states -/

section Faithful
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] {ρ : State ((A × B) × C)}

theorem star_edge (t : ℝ) : star (edge t) = edge (-t) := by
  apply Complex.ext <;> simp

theorem axis_neg (t : ℝ) : axis (-t) = -axis t := by simp [axis]

theorem edge_zero : edge 0 = 1 / 2 := by simp [edge, line]

theorem axis_zero : axis 0 = 0 := by simp [axis]

theorem recovered_eq (ρ : State ((A × B) × C)) (z : ℂ) :
    recovered ρ z = onBC (cp (right (ungroup ρ)) z) * onB (cp (right (left ρ)) (-z)) *
      onAB (cp (left ρ) z) := by
  rw [recovered, rotatedInsert, map_mul, tail_middle]

theorem edge_deficit (hp : ρ.Faithful) (t : ℝ) :
    matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2 =
      2 * (1 - (test ρ (recovered ρ) (edge (-t))).re) := by
  rw [← edge_error hp, ← matHsNorm_conjTranspose, conjTranspose_sub, stripProduct_star, cp_star,
    star_edge, recovered_eq]

theorem axis_deficit (hp : ρ.Faithful) (t : ℝ) :
    matHsNorm (turnDefect ρ t) ^ 2 = 2 * (1 - (test ρ (recovered ρ) (axis (-t))).re) := by
  rw [← (recover_path hp).axis_deficit hp]
  have hY : (right (ungroup ρ)).Faithful := faithful_right (faithful_ungroup hp)
  have hU : (onBC (cp (right (ungroup ρ)) (axis (-t))) : Op ((A × B) × C)) ∈ unitaryGroup _ ℂ :=
    embed_unitary _ (cp_unitary _ hY (-t))
  rw [← matHsNorm_mul_unitary_left hU]
  congr 2
  have h1 : (onBC (cp (right (ungroup ρ)) (axis (-t))) : Op ((A × B) × C)) *
      onBC (cp (right (ungroup ρ)) (axis t)) = 1 := by
    rw [onBC, onBC, ← map_mul, cp_mul, axis_neg, neg_add_cancel, cp_full _ hY, map_one]
  rw [turnDefect, ← Matrix.sub_mul, ← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc, h1,
    Matrix.one_mul, ← axis_neg]
  congr 2
  rw [recovered_eq, axis_neg, neg_neg, Matrix.mul_assoc]

theorem weight_edge (hp : ρ.Faithful) (t : ℝ) :
    stripWeight t * matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2 =
      edgePart (test ρ (recovered ρ)) (-t) := by
  have := cosh_pos (π * t)
  rw [edge_deficit hp, stripWeight, edgePart, mul_neg, cosh_neg]
  field_simp

theorem weight_axis (hp : ρ.Faithful) (t : ℝ) :
    matHsNorm (turnDefect ρ t) ^ 2 / sinh (π * t) ^ 2 =
      2 / π * axisPart (test ρ (recovered ρ)) (-t) := by
  rw [axis_deficit hp, axisPart, mul_neg, sinh_neg, neg_sq]
  field_simp

theorem edge_integrable (hp : ρ.Faithful) :
    Integrable (fun t => stripWeight t *
      matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2) := by
  simp only [weight_edge hp]
  exact (edgePart_integrable (conditional_profile hp)).comp_neg

theorem axis_integrable (hp : ρ.Faithful) :
    Integrable (fun t => matHsNorm (turnDefect ρ t) ^ 2 / sinh (π * t) ^ 2) := by
  simp only [weight_axis hp]
  exact (axisPart_integrable (conditional_profile hp)).comp_neg.const_mul _

end Faithful
end StripBounds

open StripBounds

/-- **The exact form of Eqs. (116) and (117).** For a faithful state the two squared errors, with
their weights, add up to the conditional information. -/
theorem strip_identity {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] {ρ : State ((A × B) × C)} (hp : ρ.Faithful) :
    (∫ t, stripWeight t * matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2) +
      π / 2 * ∫ t, matHsNorm (turnDefect ρ t) ^ 2 / sinh (π * t) ^ 2 = conditional ρ := by
  simp only [weight_edge hp, weight_axis hp]
  rw [integral_const_mul, integral_neg_eq_self (edgePart _), integral_neg_eq_self (axisPart _),
    ← mul_assoc, show π / 2 * (2 / π) = 1 by field_simp, one_mul,
    parts_integral (conditional_profile hp)]

/-! ### A density is dominated by its marginal -/

namespace StripBounds
section Domination
variable {A R : Type*} [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R]

/-- Matrix units on the first factor. -/
def unitOn (R : Type*) [DecidableEq R] (a b : A) : Op (A × R) :=
  Matrix.single a b (1 : ℂ) ⊗ₖ (1 : Op R)

omit [Fintype A] [Fintype R] in
theorem unitOn_apply (a b : A) (x y : A × R) :
    unitOn R a b x y = if a = x.1 ∧ b = y.1 ∧ x.2 = y.2 then 1 else 0 := by
  simp only [unitOn, kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
  split_ifs <;> simp_all

theorem unitOn_mul (ω : Op (A × R)) (a b : A) (x y : A × R) :
    (unitOn R a b * ω) x y = if a = x.1 then ω (b, x.2) y else 0 := by
  simp only [Matrix.mul_apply, unitOn_apply, Fintype.sum_prod_type]
  by_cases h1 : a = x.1 <;> simp [h1, ite_and, Finset.sum_ite_eq]

theorem mul_unitOn (ω : Op (A × R)) (a b : A) (x y : A × R) :
    (ω * (unitOn R a b)ᴴ) x y = if a = y.1 then ω x (b, y.2) else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, unitOn_apply, Fintype.sum_prod_type]
  by_cases h1 : a = y.1 <;>
    simp [h1, ite_and, apply_ite (starRingEnd ℂ), Finset.sum_ite_eq]

omit [Fintype R] in
theorem sum_unitOn : ∑ a : A, unitOn R a a = 1 := by
  ext x y
  simp only [Matrix.sum_apply, unitOn_apply, Matrix.one_apply, Prod.ext_iff, ite_and,
    Finset.sum_ite_eq', mem_univ, if_true]

omit [Fintype A] [Fintype R] in
theorem unitOn_star (a b : A) : (unitOn R a b)ᴴ = unitOn R b a := by
  ext x y
  simp only [conjTranspose_apply, unitOn_apply]
  split_ifs <;> simp_all

theorem kron_ptrace (ω : Op (A × R)) :
    (1 : Op A) ⊗ₖ matPtrace1 ω = ∑ a, ∑ b, unitOn R a b * ω * (unitOn R a b)ᴴ := by
  ext x y
  simp only [Matrix.sum_apply, mul_unitOn, unitOn_mul, kroneckerMap_apply, Matrix.one_apply,
    matPtrace1]
  by_cases h1 : x.1 = y.1
  · simp [h1]
  · simp only [h1, if_false, zero_mul]
    refine (sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_).symm
    split_ifs with h2 h3
    · exact absurd (h3.symm.trans h2) h1
    · rfl
    · rfl

end Domination
end StripBounds

/-- **The domination below Eq. (121).** A positive matrix `ω` on `A ⊗ R` satisfies
`ω ⪯ d_A (1_A ⊗ ω_R)`. The pinching on `A` is written as a sum of squares. -/
theorem marginal_domination {A R : Type*} [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R]
    {ω : Matrix (A × R) (A × R) ℂ} (h : ω.PosSemidef) :
    ((Fintype.card A : ℂ) • ((1 : Matrix A A ℂ) ⊗ₖ matPtrace1 ω) - ω).PosSemidef := by
  have hE : ∀ V : Op (A × R), (V * ω * Vᴴ).PosSemidef := fun V => h.mul_mul_conjTranspose_same V
  have h4 : ∑ a, ∑ b, unitOn R a b * ω * (unitOn R a b)ᴴ =
      ∑ a : A, unitOn R a a * ω * (unitOn R a a)ᴴ +
        ∑ a, ∑ b ∈ univ.erase a, unitOn R a b * ω * (unitOn R a b)ᴴ := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => (add_sum_erase univ _ (mem_univ a)).symm
  have h3 : ((Fintype.card A : ℂ)) • (∑ a : A, unitOn R a a * ω * (unitOn R a a)ᴴ) - ω =
      ((1 / 2 : ℝ) : ℂ) • ∑ a : A, ∑ b : A,
        (unitOn R a a - unitOn R b b) * ω * (unitOn R a a - unitOn R b b)ᴴ := by
    have e : ∀ a b : A, (unitOn R a a - unitOn R b b) * ω * (unitOn R a a - unitOn R b b)ᴴ =
        unitOn R a a * ω * (unitOn R a a)ᴴ + unitOn R b b * ω * (unitOn R b b)ᴴ -
          unitOn R a a * ω * unitOn R b b - unitOn R b b * ω * unitOn R a a := by
      intro a b
      rw [conjTranspose_sub, unitOn_star, unitOn_star]
      noncomm_ring
    simp only [e, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_unitOn, Matrix.one_mul, Matrix.mul_one, ← Finset.smul_sum]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    module
  rw [kron_ptrace, h4, smul_add, add_sub_right_comm, h3]
  refine ((PosSemidef.smul ?_ ?_)).add (PosSemidef.smul ?_ ?_)
  · exact posSemidef_sum _ fun a _ => posSemidef_sum _ fun b _ => hE _
  · exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · exact posSemidef_sum _ fun a _ => posSemidef_sum _ fun b _ => hE _
  · exact_mod_cast Nat.zero_le _

/-- The mirror image of `marginal_domination`: `ω ⪯ d_R (ω_A ⊗ 1_R)`. -/
theorem marginal_domination' {A R : Type*} [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R]
    {ω : Matrix (A × R) (A × R) ℂ} (h : ω.PosSemidef) :
    ((Fintype.card R : ℂ) • (matPtrace2 ω ⊗ₖ (1 : Matrix R R ℂ)) - ω).PosSemidef := by
  have h1 := (marginal_domination (h.submatrix (Equiv.prodComm R A))).submatrix
    (Equiv.prodComm A R)
  convert h1 using 1
  ext ⟨a, r⟩ ⟨b, s⟩
  simp [matPtrace1, matPtrace2, mul_comm]

/-! ### The logarithmic ratio of eigenvalues -/

namespace StripBounds

section Order
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open scoped MatrixOrder

local instance : CStarAlgebra (Op ι) where

theorem norm_mono {M N : Op ι} (h : M.PosSemidef) (p : (N - M).PosSemidef) : ‖M‖ ≤ ‖N‖ :=
  CStarAlgebra.norm_le_norm_of_nonneg_of_le h.nonneg (sub_nonneg.mp p.nonneg)

end Order

section Moment
variable {A R : Type} [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R]

/-- The eigenbasis of `1 ⊗ ω_R`. -/
def sideFrame (ω : State (A × R)) : Op (A × R) := (1 : Op A) ⊗ₖ (right ω).U

theorem sideFrame_unitary (ω : State (A × R)) : sideFrame ω ∈ unitaryGroup (A × R) ℂ :=
  product_unitary (unitary_one A) (right ω).unit

/-- The overlaps `⟨i|j⟩` of Eq. (120), between eigenvectors of `ω` and of `1 ⊗ ω_R`. -/
def angles (ω : State (A × R)) : Op (A × R) := ω.Uᴴ * sideFrame ω

/-- The matrix with entries `φ i j ⟨i|j⟩` in the two eigenbases. -/
def schur (ω : State (A × R)) (φ : A × R → A × R → ℂ) : Op (A × R) :=
  ω.U * (Matrix.of fun i j => φ i j * angles ω i j) * (sideFrame ω)ᴴ

theorem schur_sub (ω : State (A × R)) (φ ψ : A × R → A × R → ℂ) :
    schur ω φ - schur ω ψ = schur ω (fun i j => φ i j - ψ i j) := by
  rw [schur, schur, schur, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  simp [sub_mul]

theorem schur_hs (ω : State (A × R)) (φ : A × R → A × R → ℂ) :
    matHsNorm (schur ω φ) ^ 2 = ∑ i, ∑ j, ‖φ i j‖ ^ 2 * ‖angles ω i j‖ ^ 2 := by
  rw [schur, matHsNorm_mul_unitary_right (unitaryGroup_conjTranspose (sideFrame_unitary ω)),
    matHsNorm_mul_unitary_left ω.unit, matHsNorm_sq, matHsNormSq_eq_sum]
  simp only [of_apply, norm_mul, mul_pow]

theorem side_cp (ω : State (A × R)) (w : ℂ) :
    sndOp A R (cp (right ω) w) =
      sideFrame ω * diagonal (fun j => powerEntry ((right ω).p j.2) w) * (sideFrame ω)ᴴ := by
  rw [snd_eq, cp, curve, sideFrame, conjTranspose_kronecker, conjTranspose_one]
  have e : diagonal (fun j : A × R => powerEntry ((right ω).p j.2) w) =
      (1 : Op A) ⊗ₖ diagonal (fun j => powerEntry ((right ω).p j) w) := by
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    simp
  rw [e, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

/-- Eq. (120): the product of a power of `ω` and a power of `1 ⊗ ω_R` in the two eigenbases. -/
theorem schur_cp (ω : State (A × R)) (z w : ℂ) :
    cp ω z * sndOp A R (cp (right ω) w) =
      schur ω (fun i j => powerEntry (ω.p i) z * powerEntry ((right ω).p j.2) w) := by
  rw [side_cp, cp, curve, schur, angles]
  have e : (Matrix.of fun i j => powerEntry (ω.p i) z * powerEntry ((right ω).p j.2) w *
      (ω.Uᴴ * sideFrame ω) i j) = diagonal (fun i => powerEntry (ω.p i) z) *
        (ω.Uᴴ * sideFrame ω) * diagonal (fun j => powerEntry ((right ω).p j.2) w) := by
    ext i j
    rw [mul_diagonal, diagonal_mul, of_apply]
    ring
  rw [e]
  simp only [Matrix.mul_assoc]

theorem powerEntry_exp {p : ℝ} (hp : 0 < p) (z : ℂ) : ‖powerEntry p z‖ = exp (z.re * log p) := by
  rw [powerEntry_norm hp, Real.rpow_def_of_pos hp, mul_comm]

theorem exp_mul_self {p : ℝ} (hp : 0 < p) (x : ℝ) : exp x * p = exp (x + log p) := by
  rw [exp_add, exp_log hp]

/-- The squared Hilbert–Schmidt norm of a product of two powers. -/
theorem power_moment {ω : State (A × R)} (hp : ω.Faithful) (z w : ℂ) :
    matHsNorm (cp ω z * sndOp A R (cp (right ω) w)) ^ 2 =
      ∑ i, ∑ j, exp (2 * z.re * log (ω.p i) + 2 * w.re * log ((right ω).p j.2)) *
        ‖angles ω i j‖ ^ 2 := by
  rw [schur_cp, schur_hs]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [norm_mul, powerEntry_exp (hp i), powerEntry_exp (faithful_right hp j.2), ← exp_add, sq,
    ← exp_add]
  congr 2
  ring

/-- The frequency `ν = log (λ_i / μ_j)` of Eq. (121), for eigenvalues `λ_i` of `ω` and `μ_j` of
`1 ⊗ ω_R`. -/
def logRatio (ω : State (A × R)) (i j : A × R) : ℝ := log (ω.p i) - log ((right ω).p j.2)

/-- The squared amplitudes in Eq. (120) are a probability distribution. -/
theorem mass_one {ω : State (A × R)} (hp : ω.Faithful) :
    ∑ i, ∑ j, ω.p i * ‖angles ω i j‖ ^ 2 = 1 := by
  have h := power_moment hp (1 / 2) 0
  rw [cp_full _ (faithful_right hp), map_one, Matrix.mul_one, cp_half_hs _ (by norm_num),
    one_pow] at h
  rw [h]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show 2 * (1 / 2 : ℂ).re * log (ω.p i) + 2 * (0 : ℂ).re * log ((right ω).p j.2) =
    log (ω.p i) by norm_num, exp_log (hp i)]

/-- `E e^{-ν} = Tr ξ = d_A` in Eq. (121). -/
theorem moment_neg {ω : State (A × R)} (hp : ω.Faithful) :
    ∑ i, ∑ j, exp (-logRatio ω i j) * (ω.p i * ‖angles ω i j‖ ^ 2) = Fintype.card A := by
  have h := power_moment hp 0 (1 / 2)
  rw [cp_full _ hp, Matrix.one_mul, matHsNorm_sq, matHsNormSq, matInner, ← embed_star, ← map_mul,
    cp_star, cp_mul, show star (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, cp_one, snd_eq,
    trace_kronecker, State.trace_mat, trace_one, mul_one, Complex.natCast_re] at h
  rw [h]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, exp_mul_self (hp i), logRatio]
  congr 2
  norm_num

/-- `E e^{ν} = Tr ω² ξ⁻¹ ≤ d_A` in Eq. (121). -/
theorem moment_pos {ω : State (A × R)} (hp : ω.Faithful) :
    ∑ i, ∑ j, exp (logRatio ω i j) * (ω.p i * ‖angles ω i j‖ ^ 2) ≤ Fintype.card A := by
  have h := power_moment hp 1 (-(1 / 2))
  have hr := faithful_right hp
  have e : ∑ i, ∑ j, exp (logRatio ω i j) * (ω.p i * ‖angles ω i j‖ ^ 2) =
      matHsNorm (cp ω 1 * sndOp A R (cp (right ω) (-(1 / 2)))) ^ 2 := by
    rw [h]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, exp_mul_self (hp i), logRatio]
    congr 2
    norm_num
    ring
  rw [e]
  -- `T = ξ^{-1/2} ω^{1/2}` has squared norm at most `d_A` by the domination
  letI : Nonempty (A × R) := nonempty_state ω
  let T := sndOp A R (invRoot (right ω)) * cp ω (1 / 2)
  have hT : T * Tᴴ = sndOp A R (invRoot (right ω)) * ω.mat * sndOp A R (invRoot (right ω)) := by
    simp only [T]
    rw [conjTranspose_mul, ← embed_star, invRoot_star, cp_star, Matrix.mul_assoc,
      ← Matrix.mul_assoc (cp ω _), cp_mul, show (1 / 2 : ℂ) + star (1 / 2) = 1 by norm_num, cp_one,
      ← Matrix.mul_assoc]
  have hd := (marginal_domination ω.psd).mul_mul_conjTranspose_same
    (sndOp A R (invRoot (right ω)))
  have hx : sndOp A R (invRoot (right ω)) * ((1 : Op A) ⊗ₖ matPtrace1 ω.mat) *
      sndOp A R (invRoot (right ω)) = 1 := by
    rw [← right_mat, ← snd_eq, ← map_mul, ← map_mul, invRoot_cancel hr, map_one]
  rw [← embed_star, invRoot_star, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    hx, ← hT] at hd
  have hn : ‖T‖ ^ 2 ≤ Fintype.card A := by
    have p := norm_mono (posSemidef_self_mul_conjTranspose T) hd
    rw [norm_smul, Complex.norm_natCast, norm_one, mul_one] at p
    have k := Matrix.l2_opNorm_conjTranspose_mul_self Tᴴ
    rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at k
    rwa [sq, ← k]
  refine le_trans (pow_le_pow_left₀ (matHsNorm_nonneg _) ?_ 2) hn
  have e2 : cp ω 1 * sndOp A R (cp (right ω) (-(1 / 2))) = cp ω (1 / 2) * Tᴴ := by
    simp only [T]
    rw [conjTranspose_mul, ← embed_star, invRoot_star, cp_star, ← Matrix.mul_assoc, cp_mul,
      show (1 / 2 : ℂ) + star (1 / 2) = 1 by norm_num]
    rfl
  rw [e2]
  refine (matHsNorm_mul_le_hsNorm_mul_opNorm _ _).trans_eq ?_
  rw [cp_half_hs _ (by norm_num), one_mul]
  exact l2_opNorm_conjTranspose T

/-- A square is controlled by two exponentials at any level `L`. -/
theorem square_split (x : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    x ^ 2 ≤ L ^ 2 + 2 * (L + 1) * exp (-L) * (exp x + exp (-x)) := by
  rcases le_total |x| L with h | h
  · have h1 : x ^ 2 ≤ L ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) h 2
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  · have h1 := quadratic_le_exp_of_nonneg (sub_nonneg.mpr h)
    have h2 : exp |x| ≤ exp x + exp (-x) := by
      rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith [exp_pos x, exp_pos (-x)]
    have h3 : exp (|x| - L) ≤ exp (-L) * (exp x + exp (-x)) := by
      rw [sub_eq_neg_add, exp_add]
      exact mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    have h4 : x ^ 2 ≤ L ^ 2 + 2 * (L + 1) * exp (|x| - L) := by
      rw [← sq_abs]
      have h5 := sub_nonneg.mpr h
      nlinarith [mul_nonneg hL h5, mul_nonneg hL (sq_nonneg (|x| - L)),
        mul_le_mul_of_nonneg_left h1 hL]
    refine h4.trans (add_le_add_right ?_ _)
    rw [mul_assoc (2 * (L + 1))]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)

theorem phase_step (ν t u : ℝ) :
    ‖Complex.exp (Complex.I * (t * ν : ℝ)) - Complex.exp (Complex.I * (u * ν : ℝ))‖ ≤
      |t - u| * |ν| := by
  have e : Complex.exp (Complex.I * (t * ν : ℝ)) - Complex.exp (Complex.I * (u * ν : ℝ)) =
      Complex.exp (Complex.I * (u * ν : ℝ)) *
        (Complex.exp (Complex.I * ((t - u) * ν : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul]

end Moment
end StripBounds

section Speed
variable {A R : Type} [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R]

/-- **Eq. (122).** Draw the pair of eigenvectors `(i, j)` of `ω` and `1 ⊗ ω_R` with probability
`λ_i |⟨i|j⟩|²`. The second moment of `ν = log (λ_i / μ_j)` is at most `(2 (1 + log d_A))²`. -/
theorem log_ratio_second_moment {ω : State (A × R)} (hp : ω.Faithful) :
    ∑ i, ∑ j, logRatio ω i j ^ 2 * (ω.p i * ‖angles ω i j‖ ^ 2) ≤
      (2 * (1 + log (Fintype.card A))) ^ 2 := by
  have hA : 0 < (Fintype.card A : ℝ) := by
    have : Nonempty A := (nonempty_state ω).map Prod.fst
    exact_mod_cast Fintype.card_pos
  have hl := log_card_nonneg A
  set L := log 2 + log (Fintype.card A) with hLdef
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hL : 0 ≤ L := add_nonneg h2 hl
  have he : exp (-L) = (2 * Fintype.card A : ℝ)⁻¹ := by
    rw [hLdef, exp_neg, exp_add, exp_log hA, exp_log (by norm_num)]
  calc _ ≤ ∑ i, ∑ j,
        (L ^ 2 + 2 * (L + 1) * exp (-L) * (exp (logRatio ω i j) + exp (-logRatio ω i j))) *
          (ω.p i * ‖angles ω i j‖ ^ 2) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (square_split _ hL)
        (mul_nonneg (ω.pos i) (sq_nonneg _))
    _ = L ^ 2 * (∑ i, ∑ j, ω.p i * ‖angles ω i j‖ ^ 2) + 2 * (L + 1) * exp (-L) *
        ((∑ i, ∑ j, exp (logRatio ω i j) * (ω.p i * ‖angles ω i j‖ ^ 2)) +
          ∑ i, ∑ j, exp (-logRatio ω i j) * (ω.p i * ‖angles ω i j‖ ^ 2)) := by
      simp only [Finset.mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ ≤ L ^ 2 + 2 * (L + 1) * exp (-L) * (Fintype.card A + Fintype.card A) := by
      rw [mass_one hp, mul_one, moment_neg hp]
      gcongr
      exact moment_pos hp
    _ = L ^ 2 + 2 * (L + 1) := by rw [he]; field_simp; ring
    _ ≤ _ := by
      have h3 := Real.log_two_lt_d9
      rw [hLdef]
      nlinarith [mul_nonneg hl h2, mul_nonneg h2 h2, sq_nonneg (log (Fintype.card A : ℝ))]

/-- **The rotated square root moves slowly.** For a faithful density `ω` on `A ⊗ R` the curve
`t ↦ ω^{1/2+it} (1_A ⊗ ω_R)^{-it}` has Hilbert–Schmidt speed at most `2 (1 + log d_A)`. -/
theorem rotation_speed {ω : State (A × R)} (hp : ω.Faithful) (t u : ℝ) :
    matHsNorm (cp ω (edge t) * sndOp A R (cp (right ω) (-axis t)) -
      cp ω (edge u) * sndOp A R (cp (right ω) (-axis u))) ≤
        2 * (1 + log (Fintype.card A)) * |t - u| := by
  have hl := log_card_nonneg A
  have hr := faithful_right hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [schur_cp, schur_cp, schur_sub, schur_hs, mul_pow, mul_comm (_ ^ 2)]
  have hentry : ∀ (s : ℝ) (i j : A × R),
      powerEntry (ω.p i) (edge s) * powerEntry ((right ω).p j.2) (-axis s) =
        (exp (log (ω.p i) / 2) : ℂ) * Complex.exp (Complex.I * (s * logRatio ω i j : ℝ)) := by
    intro s i j
    rw [powerEntry, powerEntry, if_neg (hp i).ne', if_neg (hr j.2).ne', ← Complex.exp_add,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [edge, line, axis, logRatio]
    push_cast
    ring
  calc _ ≤ ∑ i, ∑ j, |t - u| ^ 2 * (logRatio ω i j ^ 2 * (ω.p i * ‖angles ω i j‖ ^ 2)) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        rw [hentry, hentry, ← mul_sub, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (exp_pos _).le]
        have h1 : exp (log (ω.p i) / 2) ^ 2 = ω.p i := by
          rw [sq, ← exp_add, add_halves, exp_log (hp i)]
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (phase_step (logRatio ω i j) t u) 2
        rw [mul_pow, sq_abs (logRatio ω i j)] at h2
        rw [h1]
        calc _ ≤ ω.p i * (|t - u| ^ 2 * logRatio ω i j ^ 2) * ‖angles ω i j‖ ^ 2 := by
              gcongr
              exact ω.pos i
          _ = _ := by ring
    _ = |t - u| ^ 2 * ∑ i, ∑ j, logRatio ω i j ^ 2 * (ω.p i * ‖angles ω i j‖ ^ 2) := by
        simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_ratio_second_moment hp) (sq_nonneg _)

end Speed

/-! ### Limits of singular states -/

namespace StripBounds

section Limits
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem cp_eval (σ : State ι) (z : ℂ) :
    cp σ z = σ.eval (fun p => (powerEntry p z).re) +
      Complex.I • σ.eval (fun p => (powerEntry p z).im) := by
  rw [cp, curve, State.eval, State.eval, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul,
    ← Matrix.mul_add]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h
    simp [mul_comm Complex.I]
  · simp [h]

/-- Complex powers depend only on the density matrix, not on the chosen eigenbasis. -/
theorem cp_congr {σ τ : State ι} (h : σ.mat = τ.mat) (z : ℂ) : cp σ z = cp τ z := by
  rw [cp_eval, cp_eval, σ.eval_congr τ h, σ.eval_congr τ h]

theorem cp_cont (σ : State ι) : Continuous (cp σ) :=
  continuous_pi fun i => continuous_pi fun j => (curve_entire σ.U σ.U σ.p i j).continuous

omit [DecidableEq ι] in
theorem entry_le_hs (M : Op ι) (i j : ι) : ‖M i j‖ ≤ matHsNorm M := by
  apply le_of_sq_le_sq _ (matHsNorm_nonneg _)
  rw [matHsNorm_sq, matHsNormSq_eq_sum]
  exact (single_le_sum (f := fun j => ‖M i j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun i => ∑ j, ‖M i j‖ ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))

omit [DecidableEq ι] in
theorem eq_zero_of_hs {M : Op ι} (h : matHsNorm M = 0) : M = 0 := by
  ext i j
  exact norm_le_zero_iff.mp ((entry_le_hs M i j).trans_eq h)

omit [DecidableEq ι] in
theorem tendsto_zero_of_hs {R : ℕ → Op ι} (h : Tendsto (fun n => matHsNorm (R n)) atTop (𝓝 0)) :
    Tendsto R atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  change Tendsto (fun n => R n i j) atTop (𝓝 (0 : ℂ))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => entry_le_hs _ i j) h

/-- The complement of the support projection of a reduced state annihilates the global state. The
support projection of `σ` is `cp σ 0`. -/
theorem support_right (ω : State ι) (σ : State κ) (e : Op κ →⋆ₐ[ℂ] Op ι)
    (h : ∀ M, ω.mean (e M) = σ.mean M) (z : ℂ) : cp ω z * e (1 - cp σ 0) = 0 := by
  have hQ : (1 - cp σ 0) * (1 - cp σ 0) = 1 - cp σ 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, cp_mul, add_zero, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, sub_self, sub_zero]
  have hQs : (1 - cp σ 0)ᴴ = 1 - cp σ 0 := by
    rw [conjTranspose_sub, conjTranspose_one, cp_star, star_zero]
  have h0 : matHsNorm (cp ω (1 / 2) * e (1 - cp σ 0)) ^ 2 = 0 := by
    rw [matHsNorm_sq, matHsNormSq, matInner, conjTranspose_mul, ← embed_star, hQs,
      Matrix.mul_assoc, ← Matrix.mul_assoc (cp ω _)ᴴ, cp_star, cp_mul,
      show star (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, cp_one, trace_mul_comm, Matrix.mul_assoc,
      ← map_mul, hQ]
    change (ω.mean _).re = 0
    rw [h, State.mean, Matrix.mul_sub, Matrix.mul_one, ← cp_one, cp_mul, add_zero, sub_self,
      trace_zero, Complex.zero_re]
  have h1 : cp ω (1 / 2) * e (1 - cp σ 0) = 0 :=
    eq_zero_of_hs (pow_eq_zero_iff two_ne_zero |>.mp h0)
  rw [show z = (z - 1 / 2) + 1 / 2 by ring, ← cp_mul, Matrix.mul_assoc, h1, Matrix.mul_zero]

theorem support_left (ω : State ι) (σ : State κ) (e : Op κ →⋆ₐ[ℂ] Op ι)
    (h : ∀ M, ω.mean (e M) = σ.mean M) (z : ℂ) : e (1 - cp σ 0) * cp ω z = 0 := by
  have h1 := congrArg conjTranspose (support_right ω σ e h (star z))
  rwa [conjTranspose_mul, ← embed_star, conjTranspose_sub, conjTranspose_one, cp_star, cp_star,
    star_zero, star_star, conjTranspose_zero] at h1

/-- The mixing parameter of `JointAreaLaws.regular`. -/
def eps (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem eps_lt (n : ℕ) : eps n < 1 := by
  unfold eps
  rw [inv_lt_one_iff₀]
  right
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem eps_tendsto : Tendsto eps atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- The eigenvalues of a state mixed with the normalized identity. -/
def shadeValue (σ : State ι) (n : ℕ) (i : ι) : ℝ :=
  (1 - eps n) * σ.p i + eps n / Fintype.card ι

theorem shadeValue_tendsto (σ : State ι) (i : ι) :
    Tendsto (fun n => shadeValue σ n i) atTop (𝓝 (σ.p i)) := by
  have h := ((eps_tendsto.const_sub 1).mul_const (σ.p i)).add
    (eps_tendsto.div_const (Fintype.card ι : ℝ))
  simpa [shadeValue] using h

theorem frame_tendsto (U : Op ι) {f : ℕ → ι → ℂ} {g : ι → ℂ}
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n => U * diagonal (f n) * Uᴴ) atTop (𝓝 (U * diagonal g * Uᴴ)) := by
  have h1 : Continuous fun d : ι → ℂ => U * diagonal d * Uᴴ := by fun_prop
  exact (h1.tendsto g).comp (tendsto_pi_nhds.mpr h)

theorem powerEntry_tendsto {p : ℕ → ℝ} {q : ℝ} (hp : ∀ n, 0 < p n) (h : Tendsto p atTop (𝓝 q))
    (hq : 0 < q) (z : ℂ) : Tendsto (fun n => powerEntry (p n) z) atTop (𝓝 (powerEntry q z)) := by
  have e : ∀ n, powerEntry (p n) z = Complex.exp (log (p n) * z) := fun n => by
    rw [powerEntry, if_neg (hp n).ne']
  simp only [e]
  rw [powerEntry, if_neg hq.ne']
  have h1 : Tendsto (fun n => log (p n)) atTop (𝓝 (log q)) :=
    (Real.continuousAt_log hq.ne').tendsto.comp h
  have h2 : Continuous fun x : ℝ => Complex.exp (x * z) := by fun_prop
  exact (h2.tendsto _).comp h1

theorem powerEntry_tendsto_zero {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) (h : Tendsto p atTop (𝓝 0))
    {z : ℂ} (hz : 0 < z.re) : Tendsto (fun n => powerEntry (p n) z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [powerEntry_norm (hp _)]
  have h1 := h.rpow_const (p := z.re) (Or.inr hz.le)
  rwa [Real.zero_rpow hz.ne'] at h1

theorem frame_mul (σ : State ι) (d e : ι → ℂ) :
    σ.U * diagonal d * σ.Uᴴ * (σ.U * diagonal e * σ.Uᴴ) =
      σ.U * diagonal (fun i => d i * e i) * σ.Uᴴ := by
  rw [← diagonal_mul_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc σ.Uᴴ σ.U, σ.star_mul_U, Matrix.one_mul]

variable [Nonempty ι]

theorem shadeValue_pos (σ : State ι) (n : ℕ) (i : ι) : 0 < shadeValue σ n i := by
  have h1 := mul_nonneg (sub_nonneg.mpr (eps_lt n).le) (σ.pos i)
  have h2 : 0 < eps n / Fintype.card ι := div_pos (eps_pos n) (by exact_mod_cast Fintype.card_pos)
  unfold shadeValue; linarith

/-- The regularized state in the eigenbasis of the original state. -/
def shade (σ : State ι) (n : ℕ) : State ι where
  U := σ.U
  unit := σ.unit
  p := shadeValue σ n
  pos i := (shadeValue_pos σ n i).le
  sum := by
    have h : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [shadeValue, sum_add_distrib, ← Finset.mul_sum, σ.sum, sum_const, card_univ,
      nsmul_eq_mul]
    field_simp
    ring

theorem shade_mat (σ : State ι) (n : ℕ) : (shade σ n).mat = (regular σ n).mat := by
  have e : diagonal (fun i => ((shadeValue σ n i : ℝ) : ℂ)) =
      ((1 - eps n : ℝ) : ℂ) • diagonal (fun i => (σ.p i : ℂ)) +
        ((eps n / Fintype.card ι : ℝ) : ℂ) • (1 : Op ι) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [shadeValue]
    · simp [h]
  rw [regular_mat]
  change σ.U * diagonal (fun i => ((shadeValue σ n i : ℝ) : ℂ)) * σ.Uᴴ =
    ((1 - eps n : ℝ) : ℂ) • (σ.U * diagonal (fun i => (σ.p i : ℂ)) * σ.Uᴴ) +
      ((eps n / Fintype.card ι : ℝ) : ℂ) • (1 : Op ι)
  rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, σ.U_mul_star]

theorem cp_regular (σ : State ι) (n : ℕ) (z : ℂ) :
    cp (regular σ n) z = σ.U * diagonal (fun i => powerEntry (shadeValue σ n i) z) * σ.Uᴴ := by
  rw [← cp_congr (shade_mat σ n) z]
  rfl

/-- Powers with positive real part are continuous under regularization. -/
theorem cp_tendsto (σ : State ι) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n => cp (regular σ n) z) atTop (𝓝 (cp σ z)) := by
  simp only [cp_regular]
  refine frame_tendsto σ.U fun i => ?_
  rcases (σ.pos i).eq_or_lt with h | h
  · have h1 := shadeValue_tendsto σ i
    rw [← h] at h1 ⊢
    rw [powerEntry, if_pos rfl]
    exact powerEntry_tendsto_zero (shadeValue_pos σ · i) h1 hz
  · exact powerEntry_tendsto (shadeValue_pos σ · i) (shadeValue_tendsto σ i) h z

/-- On the support of the original state every power is continuous under regularization. -/
theorem cp_support_tendsto (σ : State ι) (z : ℂ) :
    Tendsto (fun n => cp (regular σ n) z * cp σ 0) atTop (𝓝 (cp σ z)) := by
  have e : ∀ n, cp (regular σ n) z * cp σ 0 = σ.U * diagonal (fun i =>
      powerEntry (shadeValue σ n i) z * powerEntry (σ.p i) 0) * σ.Uᴴ := fun n => by
    rw [cp_regular, cp, curve, frame_mul]
  simp only [e]
  refine frame_tendsto σ.U fun i => ?_
  rcases (σ.pos i).eq_or_lt with h | h
  · rw [← h]
    simp [powerEntry]
  · have h1 := powerEntry_tendsto (shadeValue_pos σ · i) (shadeValue_tendsto σ i) h z
    have h2 : powerEntry (σ.p i) 0 = 1 := by simp [powerEntry, h.ne']
    simpa [h2] using h1

theorem cp_support_comm (σ : State ι) (n : ℕ) (z : ℂ) :
    cp (regular σ n) z * cp σ 0 = cp σ 0 * cp (regular σ n) z := by
  rw [cp_regular, cp, curve, frame_mul, frame_mul]
  simp only [mul_comm]

omit [Nonempty ι] in
/-- A rotation converges on every family whose limit lies in the support. -/
theorem rotate_tendsto [Nonempty κ] (σ : State κ) (e : Op κ →⋆ₐ[ℂ] Op ι) {G : ℕ → Op ι} {g : Op ι}
    (hG : Tendsto G atTop (𝓝 g)) (h0 : e (1 - cp σ 0) * g = 0) (t : ℝ) :
    Tendsto (fun n => e (cp (regular σ n) (axis t)) * G n) atTop (𝓝 (e (cp σ (axis t)) * g)) := by
  have c : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have h1 := ((c.tendsto _).comp (cp_support_tendsto σ (axis t))).mul hG
  have h2 : Tendsto (fun n => e (cp (regular σ n) (axis t)) * (e (1 - cp σ 0) * G n)) atTop
      (𝓝 0) := by
    apply tendsto_zero_of_hs
    have h3 : ∀ n, matHsNorm (e (cp (regular σ n) (axis t)) * (e (1 - cp σ 0) * G n)) =
        matHsNorm (e (1 - cp σ 0) * G n) := fun n =>
      matHsNorm_mul_unitary_left (embed_unitary e (cp_unitary _ (regular_faithful σ n) t)) _
    simp only [h3]
    have h4 := (hs_cont.tendsto _).comp (hG.const_mul (e (1 - cp σ 0)))
    rwa [h0, hzero] at h4
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← Matrix.mul_assoc, ← map_mul, ← Matrix.add_mul, ← map_add, Matrix.mul_sub, Matrix.mul_one,
    add_sub_cancel]

end Limits

section Tripartite
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Right multiplication by `s^{-z} Y^z` with `Re z = 1/2` preserves the Hilbert–Schmidt norm of
an operator on `AB`, by tracing out `C`. -/
theorem append_hs {ρ : State ((A × B) × C)} (hp : ρ.Faithful) {z : ℂ} (hz : z.re = 1 / 2)
    (M : Op (A × B)) :
    matHsNorm (onAB (C := C) M * onB (cp (right (left ρ)) (-z)) *
      onBC (cp (right (ungroup ρ)) z)) = matHsNorm M := by
  have e : (onAB (C := C) M * onB (cp (right (left ρ)) (-z)) *
      onBC (cp (right (ungroup ρ)) z))ᴴ =
        tailOp A B C (rotatedInsert (right (ungroup ρ)) (right (left ρ)) (star z)) *
          fstOp (A × B) C Mᴴ := by
    rw [rotatedInsert, map_mul, tail_middle, conjTranspose_mul, conjTranspose_mul, onAB, onB, onBC,
      ← embed_star, ← embed_star, ← embed_star, ← embed_star, cp_star, cp_star, star_neg,
      Matrix.mul_assoc]
  have hz' : (star z).re = 1 / 2 := by simpa using hz
  have h := gram_iso (retainSmall Mᴴ) (rotated_iso (faithful_right (faithful_left hp))
    (same_middle ρ) hz')
  rw [← matHsNorm_conjTranspose, e, ← matHsNorm_conjTranspose M]
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  rw [← retain_hs, retain_append, ← gram_trace, h, gram_trace, retainSmall_hs]

theorem stripProduct_hs {ρ : State ((A × B) × C)} (hp : ρ.Faithful) {z : ℂ} (hz : z.re = 1 / 2) :
    matHsNorm (stripProduct ρ z) = 1 := by
  rw [stripProduct, append_hs hp hz, cp_half_hs _ hz]

theorem stripProduct_cont (ρ : State ((A × B) × C)) : Continuous (stripProduct ρ) := by
  have c1 : Continuous (fstOp (A × B) C) :=
    (fstOp (A × B) C).toLinearMap.continuous_of_finiteDimensional
  have c2 : Continuous (sndOp A B) := (sndOp A B).toLinearMap.continuous_of_finiteDimensional
  have c3 : Continuous (tailOp A B C) := (tailOp A B C).toLinearMap.continuous_of_finiteDimensional
  exact ((c1.comp (cp_cont _)).mul (c1.comp (c2.comp ((cp_cont _).comp continuous_neg)))).mul
    (c3.comp (cp_cont _))

theorem turnDefect_cont (ρ : State ((A × B) × C)) : Continuous (turnDefect ρ) := by
  have c1 : Continuous (fstOp (A × B) C) :=
    (fstOp (A × B) C).toLinearMap.continuous_of_finiteDimensional
  have c2 : Continuous (sndOp A B) := (sndOp A B).toLinearMap.continuous_of_finiteDimensional
  have c3 : Continuous (tailOp A B C) := (tailOp A B C).toLinearMap.continuous_of_finiteDimensional
  have c4 : Continuous axis := by unfold axis; fun_prop
  exact (((c3.comp ((cp_cont _).comp c4)).mul ((cp_cont _).comp c4.neg)).sub
    ((c1.comp (c2.comp ((cp_cont _).comp c4))).mul
      (c1.comp ((cp_cont _).comp c4.neg)))).mul continuous_const

variable [Nonempty A] [Nonempty B] [Nonempty C]

theorem regular_mid (ρ : State ((A × B) × C)) (n : ℕ) :
    (right (left (regular ρ n))).mat = (regular (right (left ρ)) n).mat := by
  rw [right_mat, regular_left, ← right_mat, regular_right]

theorem regular_tail (ρ : State ((A × B) × C)) (n : ℕ) :
    (right (ungroup (regular ρ n))).mat = (regular (right (ungroup ρ)) n).mat := by
  rw [right_mat, ungroup, regular_rename, ← right_mat, regular_right, ungroup]

theorem regular_conditional (ρ : State ((A × B) × C)) :
    Tendsto (fun n => conditional (regular ρ n)) atTop (𝓝 (conditional ρ)) := by
  have h1 : Tendsto (fun n => S (left (regular ρ n))) atTop (𝓝 (S (left ρ))) :=
    (regular_entropy _).congr fun n => S_congr (regular_left ρ n).symm
  have h2 : Tendsto (fun n => S (right (ungroup (regular ρ n)))) atTop
      (𝓝 (S (right (ungroup ρ)))) :=
    (regular_entropy _).congr fun n => S_congr (regular_tail ρ n).symm
  have h3 : Tendsto (fun n => S (right (left (regular ρ n)))) atTop (𝓝 (S (right (left ρ)))) :=
    (regular_entropy _).congr fun n => S_congr (regular_mid ρ n).symm
  exact ((h1.add h2).sub h3).sub (regular_entropy ρ)

/-- The product of powers of the three marginals is continuous under regularization, although the
middle factor alone is not. On the kernel of `s` the first factor pays for the inverse. -/
theorem stripProduct_tendsto (ρ : State ((A × B) × C)) {z : ℂ} (hz : z.re = 1 / 2) :
    Tendsto (fun n => stripProduct (regular ρ n) z) atTop (𝓝 (stripProduct ρ z)) := by
  have hz0 : 0 < z.re := by rw [hz]; norm_num
  let X := left ρ
  let s := right (left ρ)
  let Y := right (ungroup ρ)
  let P : Op B := cp s 0
  have e : ∀ n, stripProduct (regular ρ n) z =
      onAB (cp (regular X n) z) * onB (cp (regular s n) (-z) * P) * onBC (cp (regular Y n) z) +
        onAB (cp (regular X n) z * sndOp A B (1 - P)) * onB (cp (regular s n) (-z)) *
          onBC (cp (regular Y n) z) := by
    intro n
    rw [stripProduct, cp_congr (regular_left ρ n), cp_congr (regular_mid ρ n),
      cp_congr (regular_tail ρ n), ← Matrix.add_mul]
    congr 1
    have h1 : cp (regular s n) (-z) = cp (regular s n) (-z) * P +
        (1 - P) * cp (regular s n) (-z) := by
      rw [cp_support_comm, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    conv_lhs => rw [h1]
    simp only [onAB, onB, map_add, map_mul, Matrix.mul_add, Matrix.mul_assoc]
    rfl
  have h1 : Tendsto (fun n => (onAB (cp (regular X n) z) * onB (cp (regular s n) (-z) * P) *
      onBC (cp (regular Y n) z) : Op ((A × B) × C))) atTop (𝓝 (stripProduct ρ z)) := by
    have c1 : Continuous (fstOp (A × B) C) :=
      (fstOp (A × B) C).toLinearMap.continuous_of_finiteDimensional
    have c2 : Continuous (sndOp A B) := (sndOp A B).toLinearMap.continuous_of_finiteDimensional
    have c3 : Continuous (tailOp A B C) :=
      (tailOp A B C).toLinearMap.continuous_of_finiteDimensional
    exact ((c1.continuousAt.tendsto.comp (cp_tendsto X hz0)).mul
      ((c1.comp c2).continuousAt.tendsto.comp (cp_support_tendsto s (-z)))).mul
        (c3.continuousAt.tendsto.comp (cp_tendsto Y hz0))
  have h2 : Tendsto (fun n => (onAB (cp (regular X n) z * sndOp A B (1 - P)) *
      onB (cp (regular s n) (-z)) * onBC (cp (regular Y n) z) : Op ((A × B) × C))) atTop (𝓝 0) := by
    apply tendsto_zero_of_hs
    have h3 : ∀ n, matHsNorm (onAB (cp (regular X n) z * sndOp A B (1 - P)) *
        onB (cp (regular s n) (-z)) * onBC (cp (regular Y n) z) : Op ((A × B) × C)) =
        matHsNorm (cp (regular X n) z * sndOp A B (1 - P)) := by
      intro n
      rw [← cp_congr (regular_mid ρ n), ← cp_congr (regular_tail ρ n)]
      exact append_hs (regular_faithful ρ n) hz _
    simp only [h3]
    have h4 : Tendsto (fun n => cp (regular X n) z * sndOp A B (1 - P)) atTop (𝓝 0) := by
      have h5 := (cp_tendsto X hz0).mul_const (sndOp A B (1 - P))
      rwa [support_right X s (sndOp A B) (mean_snd X) z] at h5
    have h6 := (hs_cont.tendsto _).comp h4
    rwa [hzero] at h6
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact h3.congr fun n => (e n).symm

theorem turnDefect_tendsto (ρ : State ((A × B) × C)) (t : ℝ) :
    Tendsto (fun n => turnDefect (regular ρ n) t) atTop (𝓝 (turnDefect ρ t)) := by
  have e : ∀ σ : State ((A × B) × C), turnDefect σ t =
      onBC (cp (right (ungroup σ)) (axis t)) * cp σ (1 / 2 - axis t) -
        ((fstOp (A × B) C).comp (sndOp A B)) (cp (right (left σ)) (axis t)) *
          (fstOp (A × B) C (cp (left σ) (axis (-t))) * cp σ (1 / 2)) := by
    intro σ
    rw [turnDefect, ← cp_half, Matrix.sub_mul, Matrix.mul_assoc, cp_mul, Matrix.mul_assoc,
      show -axis t = axis (-t) by simp [axis],
      show axis (-t) + 1 / 2 = 1 / 2 - axis t by simp [axis]; ring]
    rfl
  have h1 := rotate_tendsto (right (ungroup ρ)) (tailOp A B C)
    (cp_tendsto ρ (z := 1 / 2 - axis t) (by simp)) (support_left ρ _ _ (mean_tail ρ) _) t
  have h2 := rotate_tendsto (left ρ) (fstOp (A × B) C)
    (cp_tendsto ρ (z := 1 / 2) (by norm_num)) (support_left ρ _ _ (mean_fst ρ) _) (-t)
  have h3 := rotate_tendsto (right (left ρ)) ((fstOp (A × B) C).comp (sndOp A B)) h2 (by
    rw [← Matrix.mul_assoc]
    change fstOp (A × B) C (sndOp A B _) * _ * _ = 0
    rw [← map_mul, support_left (left ρ) (right (left ρ)) (sndOp A B) (mean_snd (left ρ)), map_zero,
      Matrix.zero_mul]) t
  rw [e]
  refine (h1.sub h3).congr fun n => ?_
  rw [e, cp_congr (regular_left ρ n), cp_congr (regular_mid ρ n), cp_congr (regular_tail ρ n)]

theorem edge_tendsto (ρ : State ((A × B) × C)) (t : ℝ) :
    Tendsto (fun n => stripWeight t *
      matHsNorm (cp (regular ρ n) (edge t) - stripProduct (regular ρ n) (edge t)) ^ 2) atTop
      (𝓝 (stripWeight t * matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2)) :=
  (((hs_cont.tendsto _).comp ((cp_tendsto ρ (z := edge t) (by simp)).sub
    (stripProduct_tendsto ρ (z := edge t) (by simp)))).pow 2).const_mul _

theorem axis_tendsto (ρ : State ((A × B) × C)) (t : ℝ) :
    Tendsto (fun n => matHsNorm (turnDefect (regular ρ n) t) ^ 2 / sinh (π * t) ^ 2) atTop
      (𝓝 (matHsNorm (turnDefect ρ t) ^ 2 / sinh (π * t) ^ 2)) :=
  (((hs_cont.tendsto _).comp (turnDefect_tendsto ρ t)).pow 2).div_const _

end Tripartite
end StripBounds

/-! ### Lemma 6, Eqs. (116) and (117) -/

section Main
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] (ρ : State ((A × B) × C))

/-- **Lemma 6, Eq. (116), with integrability.** For every state on `ABC`, faithful or not,
`∫ w(t) ‖Ω^{1/2+it} - X^{1/2+it} s^{-1/2-it} Y^{1/2+it}‖₂² dt ≤ I(A : C | B)`. -/
theorem strip_edge :
    Integrable (fun t => stripWeight t *
      matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2) ∧
    ∫ t, stripWeight t * matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2 ≤
      conditional ρ := by
  letI : Nonempty A := (nonempty_state ρ).map (fun i => i.1.1)
  letI : Nonempty B := (nonempty_state ρ).map (fun i => i.1.2)
  letI : Nonempty C := (nonempty_state ρ).map Prod.snd
  refine fatou (fun n => edge_integrable (regular_faithful ρ n))
    (fun n t => mul_nonneg (stripWeight_nonneg t) (sq_nonneg _)) (edge_tendsto ρ) (fun n => ?_)
    (regular_conditional ρ)
  rw [← strip_identity (regular_faithful ρ n)]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (integral_nonneg fun t => div_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- **Lemma 6, Eq. (117), with integrability.** For every state on `ABC`, faithful or not,
`∫ ‖(Y^{it} Ω^{-it} - s^{it} X^{-it}) √Ω‖₂² / sinh² (πt) dt ≤ (2/π) I(A : C | B)`. -/
theorem strip_axis :
    Integrable (fun t => matHsNorm (turnDefect ρ t) ^ 2 / sinh (π * t) ^ 2) ∧
    ∫ t, matHsNorm (turnDefect ρ t) ^ 2 / sinh (π * t) ^ 2 ≤ 2 / π * conditional ρ := by
  letI : Nonempty A := (nonempty_state ρ).map (fun i => i.1.1)
  letI : Nonempty B := (nonempty_state ρ).map (fun i => i.1.2)
  letI : Nonempty C := (nonempty_state ρ).map Prod.snd
  refine fatou (fun n => axis_integrable (regular_faithful ρ n))
    (fun n t => div_nonneg (sq_nonneg _) (sq_nonneg _)) (axis_tendsto ρ) (fun n => ?_)
    ((regular_conditional ρ).const_mul _)
  rw [← strip_identity (regular_faithful ρ n), mul_add, ← mul_assoc,
    show 2 / π * (π / 2) = 1 by field_simp, one_mul]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity)
    (integral_nonneg fun t => mul_nonneg (stripWeight_nonneg t) (sq_nonneg _)))

/-- Eqs. (116) and (117) added with their weights: the sum is still at most `I(A : C | B)`. -/
theorem strip_sum :
    (∫ t, stripWeight t * matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2) +
      π / 2 * ∫ t, matHsNorm (turnDefect ρ t) ^ 2 / sinh (π * t) ^ 2 ≤ conditional ρ := by
  letI : Nonempty A := (nonempty_state ρ).map (fun i => i.1.1)
  letI : Nonempty B := (nonempty_state ρ).map (fun i => i.1.2)
  letI : Nonempty C := (nonempty_state ρ).map Prod.snd
  have h := fatou (fun n => (edge_integrable (regular_faithful ρ n)).add
    ((axis_integrable (regular_faithful ρ n)).const_mul (π / 2)))
    (fun n t => add_nonneg (mul_nonneg (stripWeight_nonneg t) (sq_nonneg _))
      (mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (sq_nonneg _))))
    (fun t => (edge_tendsto ρ t).add ((axis_tendsto ρ t).const_mul _)) (fun n => by
      rw [integral_add' (edge_integrable (regular_faithful ρ n))
        ((axis_integrable (regular_faithful ρ n)).const_mul _), integral_const_mul,
        strip_identity (regular_faithful ρ n)]) (regular_conditional ρ)
  rw [integral_add (strip_edge ρ).1 ((strip_axis ρ).1.const_mul _), integral_const_mul] at h
  exact h.2

/-- **One good time for Eqs. (116) and (117).** Every state and every interval `[-h, h]` with
`0 < h ≤ 1` have a time `t ≠ 0` in the interval at which both errors are at most `7 √(δ / h)`. -/
theorem strip_good_time {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    ∃ t : ℝ, |t| ≤ h ∧ t ≠ 0 ∧
      matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ≤ 7 * √(conditional ρ / h) ∧
      matHsNorm (turnDefect ρ t) ≤ 7 * √(conditional ρ / h) := by
  have hδ : 0 ≤ conditional ρ / h := div_nonneg (conditional_all ρ) hh.le
  let P : ℝ → ℝ := fun t =>
    stripWeight t * matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2
  let Q : ℝ → ℝ := fun t => π / 2 * (matHsNorm (turnDefect ρ t) ^ 2 / sinh (π * t) ^ 2)
  have hP : ∀ t, 0 ≤ P t := fun t => mul_nonneg (stripWeight_nonneg t) (sq_nonneg _)
  have hQ : ∀ t, 0 ≤ Q t := fun t =>
    mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hi : Integrable (P + Q) := (strip_edge ρ).1.add ((strip_axis ρ).1.const_mul _)
  have hb : ∫ t, (P + Q) t ≤ conditional ρ := by
    rw [integral_add' (strip_edge ρ).1 ((strip_axis ρ).1.const_mul _), integral_const_mul]
    exact strip_sum ρ
  let I : Set ℝ := Set.Icc (-h) h \ {0}
  have hvol : volume I = ENNReal.ofReal (2 * h) := by
    rw [measure_diff_null (by simp), Real.volume_Icc]
    congr 1; ring
  obtain ⟨t, ⟨ht, ht0⟩, hle⟩ := exists_le_setAverage (μ := volume) (s := I) (f := P + Q)
    (by rw [hvol]; simpa using hh) (by rw [hvol]; exact ENNReal.ofReal_ne_top) hi.integrableOn
  have h1 : 2 * (P t + Q t) ≤ conditional ρ / h := by
    have h2 : ∫ t in I, (P + Q) t ≤ conditional ρ :=
      (setIntegral_le_integral hi (.of_forall fun t => add_nonneg (hP t) (hQ t))).trans hb
    rw [setAverage_eq, measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      ← div_eq_inv_mul, le_div_iff₀ (by positivity), Pi.add_apply] at hle
    rw [le_div_iff₀ hh]
    linarith
  have ht1 : |t| ≤ 1 := (abs_le.mpr ht).trans hh'
  refine ⟨t, abs_le.mpr ht, ht0, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hδ]
    have hcp := cosh_pos (π * t)
    calc _ = cosh (π * t) ^ 2 / π * (2 * P t) := by
          simp only [P, stripWeight]; field_simp
      _ ≤ 49 * (conditional ρ / h) :=
          mul_le_mul (cosh_ratio ht1) (by linarith [hQ t]) (mul_nonneg zero_le_two (hP t))
            (by norm_num)
      _ = _ := by norm_num
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hδ]
    have hs : sinh (π * t) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero pi_ne_zero ht0)
    calc _ = sinh (π * t) ^ 2 / π * (2 * Q t) := by
          simp only [Q]; field_simp
      _ ≤ 49 * (conditional ρ / h) :=
          mul_le_mul (sinh_ratio ht1) (by linarith [hP t]) (mul_nonneg zero_le_two (hQ t))
            (by norm_num)
      _ = _ := by norm_num

/-- Eqs. (116) and (117) at one common time in `[-1, 1]`, for every state. -/
theorem strip_good_time_one :
    ∃ t : ℝ, |t| ≤ 1 ∧
      matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ≤ 7 * √(conditional ρ) ∧
      matHsNorm (turnDefect ρ t) ≤ 7 * √(conditional ρ) := by
  obtain ⟨t, h1, -, h2, h3⟩ := strip_good_time ρ one_pos le_rfl
  rw [div_one] at h2 h3
  exact ⟨t, h1, h2, h3⟩

/-- **The form of Eq. (210).** Some time in `[-1, 1]` satisfies
`‖Ω^{1/2+it} - Y^{1/2+it} s^{-1/2-it} X^{1/2+it}‖₂ ≤ 7 √I(A : C | B)`. -/
theorem strip_good_time_reversed :
    ∃ t : ℝ, |t| ≤ 1 ∧
      matHsNorm (cp ρ (edge t) - onBC (cp (right (ungroup ρ)) (edge t)) *
        onB (cp (right (left ρ)) (-edge t)) * onAB (cp (left ρ) (edge t))) ≤
          7 * √(conditional ρ) := by
  obtain ⟨t, h1, h2, -⟩ := strip_good_time_one ρ
  refine ⟨-t, by rwa [abs_neg], ?_⟩
  rwa [← matHsNorm_conjTranspose, conjTranspose_sub, stripProduct_star, cp_star, star_edge] at h2

/-- Eq. (116) in the mean over `[-1, 1]`, as used in Eq. (195). The integrand is continuous. -/
theorem strip_edge_mean :
    (Continuous fun t : ℝ => matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2) ∧
    ∫ t in (-1 : ℝ)..1, matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2 ≤
      98 * conditional ρ := by
  obtain ⟨hi, hb⟩ := strip_edge ρ
  have c : Continuous fun t : ℝ =>
      matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2 := by
    have ce : Continuous edge := by unfold edge line; fun_prop
    exact (hs_cont.comp (((cp_cont ρ).comp ce).sub ((stripProduct_cont ρ).comp ce))).pow 2
  refine ⟨c, ?_⟩
  calc _ ≤ ∫ t in (-1 : ℝ)..1, 98 * (stripWeight t *
        matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2) := by
        refine intervalIntegral.integral_mono_on (by norm_num) (c.intervalIntegrable _ _)
          (hi.const_mul _).intervalIntegrable fun t ht => ?_
        have h1 := cosh_ratio (abs_le.mpr ht)
        have hcp := cosh_pos (π * t)
        have h2 : 1 ≤ 98 * stripWeight t := by
          rw [div_le_iff₀ pi_pos] at h1
          rw [stripWeight, mul_div_assoc', le_div_iff₀ (by positivity)]
          linarith
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) h2
    _ ≤ 98 * ∫ t, stripWeight t *
        matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by norm_num)]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
          (.of_forall fun t => mul_nonneg (stripWeight_nonneg t) (sq_nonneg _))) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)

/-- Eq. (117) in the mean over `[-1, 1]`. The integrand is continuous. -/
theorem strip_axis_mean :
    (Continuous fun t : ℝ => matHsNorm (turnDefect ρ t) ^ 2) ∧
    ∫ t in (-1 : ℝ)..1, matHsNorm (turnDefect ρ t) ^ 2 ≤ 98 * conditional ρ := by
  obtain ⟨hi, hb⟩ := strip_axis ρ
  have c : Continuous fun t : ℝ => matHsNorm (turnDefect ρ t) ^ 2 :=
    (hs_cont.comp (turnDefect_cont ρ)).pow 2
  have hae : ∀ᵐ t : ℝ, t ≠ 0 := Measure.ae_ne volume 0
  refine ⟨c, ?_⟩
  calc _ ≤ ∫ t in (-1 : ℝ)..1, 49 * π * (matHsNorm (turnDefect ρ t) ^ 2 / sinh (π * t) ^ 2) := by
        refine intervalIntegral.integral_mono_ae_restrict (by norm_num) (c.intervalIntegrable _ _)
          (hi.const_mul _).intervalIntegrable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae] with t ht ht0
        have h1 := sinh_ratio (abs_le.mpr ht)
        have hs : sinh (π * t) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero pi_ne_zero ht0)
        rw [div_le_iff₀ pi_pos] at h1
        rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ ≤ 49 * π * ∫ t, matHsNorm (turnDefect ρ t) ^ 2 / sinh (π * t) ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by norm_num)]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
          (.of_forall fun t => div_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)
    _ ≤ 49 * π * (2 / π * conditional ρ) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp; ring

end Main

/-! ### Returning to real powers: Eq. (118) -/

namespace StripBounds

section Real
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] {ρ : State ((A × B) × C)}

theorem edge_mul_axis {ι : Type} [Fintype ι] [DecidableEq ι] (σ : State ι) (t : ℝ) :
    cp σ (edge t) * cp σ (-axis t) = cp σ (1 / 2) := by
  rw [cp_mul]
  congr 1
  simp [edge, line, axis]

/-- `U_t = Ω^{1/2+it} Y^{-it}` stays within `2 (1 + log d_A) |t|` of `U_0`. -/
theorem first_curve (hp : ρ.Faithful) (t : ℝ) :
    matHsNorm (cp ρ (edge t) * onBC (cp (right (ungroup ρ)) (-axis t)) - cp ρ (1 / 2)) ≤
      2 * (1 + log (Fintype.card A)) * |t| := by
  have h := rotation_speed (faithful_ungroup hp) t 0
  rw [axis_zero, neg_zero, cp_full _ (faithful_right (faithful_ungroup hp)), map_one,
    Matrix.mul_one, edge_zero, sub_zero, ← hs_reindex _ (Equiv.prodAssoc A B C)
      (Equiv.prodAssoc A B C)] at h
  have e : (cp (ungroup ρ) (edge t) * sndOp A (B × C) (cp (right (ungroup ρ)) (-axis t)) -
      cp (ungroup ρ) (1 / 2)).submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) =
      cp ρ (edge t) * onBC (cp (right (ungroup ρ)) (-axis t)) - cp ρ (1 / 2) := by
    rw [← fromRight_cp ρ (edge t), ← fromRight_cp ρ (1 / 2), onBC, tail_eq, snd_eq]
    change fromRight (_ - _) = _
    rw [show ∀ X Y : Op (A × (B × C)), fromRight (X - Y) = fromRight X - fromRight Y from
      fun _ _ => rfl, fromRight_mul]
    rfl
  rwa [e] at h

/-- `V_t = X^{1/2+it} s^{-1/2-it} √Y` stays within `2 (1 + log d_A) |t|` of `V_0`. -/
theorem second_curve (hp : ρ.Faithful) (t : ℝ) :
    matHsNorm (stripProduct ρ (edge t) * onBC (cp (right (ungroup ρ)) (-axis t)) -
      stripProduct ρ (1 / 2)) ≤ 2 * (1 + log (Fintype.card A)) * |t| := by
  have hs := faithful_right (faithful_left hp)
  have h := rotation_speed (faithful_left hp) t 0
  rw [axis_zero, neg_zero, cp_full _ hs, map_one, Matrix.mul_one, edge_zero, sub_zero] at h
  have e : stripProduct ρ (edge t) * onBC (cp (right (ungroup ρ)) (-axis t)) -
      stripProduct ρ (1 / 2) =
      onAB (cp (left ρ) (edge t) * sndOp A B (cp (right (left ρ)) (-axis t)) -
        cp (left ρ) (1 / 2)) * onB (cp (right (left ρ)) (-(1 / 2))) *
          onBC (cp (right (ungroup ρ)) (1 / 2)) := by
    have e1 : cp (right (left ρ)) (-edge t) =
        cp (right (left ρ)) (-axis t) * cp (right (left ρ)) (-(1 / 2)) := by
      rw [cp_mul]
      congr 1
      simp only [edge, line, axis]
      push_cast
      ring
    have e2 : (onBC (cp (right (ungroup ρ)) (edge t)) : Op ((A × B) × C)) *
        onBC (cp (right (ungroup ρ)) (-axis t)) = onBC (cp (right (ungroup ρ)) (1 / 2)) := by
      rw [onBC, onBC, ← map_mul, edge_mul_axis]
    rw [stripProduct, Matrix.mul_assoc _ (onBC _) (onBC _), e2, e1]
    simp only [stripProduct, onAB, onB, map_sub, map_mul, Matrix.sub_mul, Matrix.mul_assoc]
  rwa [e, append_hs hp (by norm_num)]

/-- Eq. (123) before the choice of the interval. -/
theorem unrotated_step (hp : ρ.Faithful) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    matHsNorm (cp ρ (1 / 2) - stripProduct ρ (1 / 2)) ≤
      7 * √(conditional ρ / h) + 4 * (1 + log (Fintype.card A)) * h := by
  obtain ⟨t, ht, -, h1, -⟩ := strip_good_time ρ hh hh'
  have hl := log_card_nonneg A
  set W := (onBC (cp (right (ungroup ρ)) (-axis t)) : Op ((A × B) × C)) with hW
  have hWu : W ∈ unitaryGroup _ ℂ := by
    rw [hW, ← axis_neg]
    exact embed_unitary _ (cp_unitary _ (faithful_right (faithful_ungroup hp)) (-t))
  have h2 : matHsNorm (cp ρ (edge t) * W - stripProduct ρ (edge t) * W) ≤
      7 * √(conditional ρ / h) := by
    rwa [← Matrix.sub_mul, matHsNorm_mul_unitary_right hWu]
  have h3 := first_curve hp t
  have h4 := second_curve hp t
  rw [← hW] at h3 h4
  rw [hs_flip] at h3
  have h5 : 2 * (1 + log (Fintype.card A)) * |t| ≤ 2 * (1 + log (Fintype.card A)) * h :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  have e : cp ρ (1 / 2) - stripProduct ρ (1 / 2) =
      (cp ρ (1 / 2) - cp ρ (edge t) * W) +
        ((cp ρ (edge t) * W - stripProduct ρ (edge t) * W) +
          (stripProduct ρ (edge t) * W - stripProduct ρ (1 / 2))) := by abel
  rw [e]
  refine (hs_add _ _).trans ((add_le_add_right (hs_add _ _) _).trans ?_)
  linarith

/-- Eq. (118) for faithful states. -/
theorem unrotated_faithful (hp : ρ.Faithful) :
    matHsNorm (cp ρ (1 / 2) - stripProduct ρ (1 / 2)) ≤
      11 * (1 + log (Fintype.card A)) * min 1 (conditional ρ ^ (1 / 3 : ℝ)) := by
  have hl := log_card_nonneg A
  have hδ := conditional_all ρ
  rcases le_or_gt 1 (conditional ρ) with h1 | h1
  · rw [min_eq_left (Real.one_le_rpow h1 (by norm_num)), mul_one]
    refine (hs_sub _ _).trans ?_
    rw [cp_half_hs _ (by norm_num), stripProduct_hs hp (by norm_num)]
    linarith
  · rw [min_eq_right (Real.rpow_le_one hδ h1.le (by norm_num))]
    rcases hδ.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by norm_num), mul_zero]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hc : 0 < 4 * (1 + log (Fintype.card A : ℝ)) := by positivity
      have h2 := unrotated_step hp (h := min 1 (ε / (4 * (1 + log (Fintype.card A : ℝ)))))
        (lt_min one_pos (by positivity)) (min_le_left _ _)
      rw [← h0, zero_div, sqrt_zero, mul_zero, zero_add] at h2
      refine h2.trans ?_
      rw [zero_add, ← le_div_iff₀' hc]
      exact min_le_right _ _
    · set h := conditional ρ ^ (1 / 3 : ℝ) with hh
      have hh0 : 0 < h := Real.rpow_pos_of_pos h0 _
      have h3 : conditional ρ = h ^ 3 := by
        rw [hh, ← Real.rpow_natCast, ← Real.rpow_mul hδ]
        norm_num
      have h2 := unrotated_step hp hh0 (Real.rpow_le_one hδ h1.le (by norm_num))
      have h4 : √(conditional ρ / h) = h := by
        rw [h3, show h ^ 3 / h = h ^ 2 by field_simp, Real.sqrt_sq hh0.le]
      rw [h4] at h2
      nlinarith [mul_nonneg hl hh0.le]

end Real
end StripBounds

section Unrotated
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] (ρ : State ((A × B) × C))

/-- Eq. (118) for every state, written with the complex powers at `z = 1/2`. -/
theorem unrotated_powers :
    matHsNorm (cp ρ (1 / 2) - stripProduct ρ (1 / 2)) ≤
      11 * (1 + log (Fintype.card A)) * min 1 (conditional ρ ^ (1 / 3 : ℝ)) := by
  letI : Nonempty A := (nonempty_state ρ).map (fun i => i.1.1)
  letI : Nonempty B := (nonempty_state ρ).map (fun i => i.1.2)
  letI : Nonempty C := (nonempty_state ρ).map Prod.snd
  have h1 := (hs_cont.tendsto _).comp ((cp_tendsto ρ (z := 1 / 2) (by norm_num)).sub
    (stripProduct_tendsto ρ (z := 1 / 2) (by norm_num)))
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).min ((regular_conditional ρ).rpow_const
    (p := (1 / 3 : ℝ)) (Or.inr (by norm_num)))).const_mul (11 * (1 + log (Fintype.card A : ℝ)))
  exact le_of_tendsto_of_tendsto' h1 h2 fun n => unrotated_faithful (regular_faithful ρ n)

/-- The comparison vector `X^z s^{-z} Y^z` with `Re z = 1/2` is a unit vector for every state. -/
theorem stripProduct_unit {z : ℂ} (hz : z.re = 1 / 2) : matHsNorm (stripProduct ρ z) = 1 := by
  letI : Nonempty A := (nonempty_state ρ).map (fun i => i.1.1)
  letI : Nonempty B := (nonempty_state ρ).map (fun i => i.1.2)
  letI : Nonempty C := (nonempty_state ρ).map Prod.snd
  have h := (hs_cont.tendsto _).comp (stripProduct_tendsto ρ hz)
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun n =>
    (stripProduct_hs (regular_faithful ρ n) hz).symm)

/-- **Lemma 6, Eq. (118).** For every state `Ω` on `ABC`, faithful or not,
`‖√Ω - √X s^{-1/2} √Y‖₂ ≤ 11 (1 + log d_A) min(1, I(A : C | B)^{1/3})`, where `X = Ω_AB`,
`Y = Ω_BC`, `s = Ω_B` and `s^{-1/2}` is the inverse square root on the support of `s`. -/
theorem unrotated_product :
    matHsNorm (ρ.eval sqrt - ((left ρ).eval sqrt ⊗ₖ (1 : Op C)) *
      (((1 : Op A) ⊗ₖ invRoot (right (left ρ))) ⊗ₖ (1 : Op C)) *
      ((1 : Op A) ⊗ₖ (right (ungroup ρ)).eval sqrt).submatrix (Equiv.prodAssoc A B C)
        (Equiv.prodAssoc A B C)) ≤
      11 * (1 + log (Fintype.card A)) * min 1 (conditional ρ ^ (1 / 3 : ℝ)) := by
  have h := unrotated_powers ρ
  rwa [stripProduct, cp_half, cp_half, cp_half, onAB_eq, onB_eq, onBC_eq] at h

end Unrotated

/-! ### Comparing the two orders: Eq. (180) -/

section Turned
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] (ρ : State ((A × B) × C))

/-- `Z(t) = s^{it} √X s^{-1/2-it} √Y` of Eq. (179). -/
def turnedProduct (t : ℝ) : Op ((A × B) × C) :=
  onB (cp (right (left ρ)) (axis t)) * onAB ((left ρ).eval sqrt) *
    onB (cp (right (left ρ)) (-edge t)) * onBC ((right (ungroup ρ)).eval sqrt)

/-- `Z_*(t) = Y^{it} √Ω Y^{-it}` of Eq. (179). -/
def turnedRoot (t : ℝ) : Op ((A × B) × C) :=
  onBC (cp (right (ungroup ρ)) (axis t)) * ρ.eval sqrt *
    onBC (cp (right (ungroup ρ)) (-axis t))

/-- The pointwise form of Eq. (180): the error is at most the sum of those in (116) and (117). -/
theorem turned_le (t : ℝ) :
    matHsNorm (turnedProduct ρ t - turnedRoot ρ t) ≤
      matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) + matHsNorm (turnDefect ρ t) := by
  have hn : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (σ : State ι) (u : ℝ),
      ‖cp σ (axis u)‖ ≤ 1 := fun σ u => (cp_ball σ (by simp)).op (by simp)
  set L : Op ((A × B) × C) := onB (cp (right (left ρ)) (axis t)) * onAB (cp (left ρ) (-axis t))
    with hL
  set R : Op ((A × B) × C) := onBC (cp (right (ungroup ρ)) (-axis t)) with hR
  have hLn : ‖L‖ ≤ 1 := by
    rw [hL, ← axis_neg]
    exact (norm_mul_le _ _).trans (mul_le_one₀ ((embed_norm _ _).trans ((embed_norm _ _).trans
      (hn _ _))) (norm_nonneg _) ((embed_norm _ _).trans (hn _ _)))
  have hRn : ‖R‖ ≤ 1 := by
    rw [hR, ← axis_neg]
    exact (embed_norm _ _).trans (hn _ _)
  have hsplit : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (σ : State ι),
      σ.eval sqrt * cp σ (axis t) = cp σ (edge t) := fun σ => (edge_split' σ t).symm
  have hback : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (σ : State ι),
      cp σ (-axis t) * cp σ (edge t) = σ.eval sqrt := fun σ => by
    rw [cp_mul, ← cp_half]; congr 1; simp [edge, line, axis]
  have e1 : L * (cp ρ (edge t) - stripProduct ρ (edge t)) * R =
      L * cp ρ (edge t) * R - turnedProduct ρ t := by
    have h1 : (onAB (cp (left ρ) (-axis t)) : Op ((A × B) × C)) * onAB (cp (left ρ) (edge t)) =
        onAB ((left ρ).eval sqrt) := by rw [onAB, onAB, ← map_mul, hback]
    have h2 : (onBC (cp (right (ungroup ρ)) (edge t)) : Op ((A × B) × C)) * R =
        onBC ((right (ungroup ρ)).eval sqrt) := by
      rw [hR, onBC, onBC, ← map_mul, edge_mul_axis, cp_half]
    rw [Matrix.mul_sub, Matrix.sub_mul, turnedProduct, stripProduct, hL, ← h1, ← h2]
    simp only [Matrix.mul_assoc]
  have e2 : turnDefect ρ t * (cp ρ (axis t) * R) = turnedRoot ρ t - L * cp ρ (edge t) * R := by
    have h1 : cp ρ (-axis t) * cp ρ (edge t) = ρ.eval sqrt := hback ρ
    rw [turnDefect, ← hL, ← Matrix.mul_assoc, Matrix.mul_assoc _ (ρ.eval sqrt), hsplit,
      Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc (onBC _), h1, turnedRoot]
  have e : turnedProduct ρ t - turnedRoot ρ t =
      -(L * (cp ρ (edge t) - stripProduct ρ (edge t)) * R +
        turnDefect ρ t * (cp ρ (axis t) * R)) := by
    rw [e1, e2]; abel
  have hneg : ∀ M : Op ((A × B) × C), matHsNorm (-M) = matHsNorm M := fun M => by
    simpa using hs_scale (-1) M
  rw [e, hneg]
  refine (hs_add _ _).trans (add_le_add ?_ ?_)
  · refine (matHsNorm_mul_le_hsNorm_mul_opNorm _ _).trans
      ((mul_le_of_le_one_right (matHsNorm_nonneg _) hRn).trans ?_)
    exact (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans
      (mul_le_of_le_one_left (matHsNorm_nonneg _) hLn)
  · refine (matHsNorm_mul_le_hsNorm_mul_opNorm _ _).trans
      (mul_le_of_le_one_right (matHsNorm_nonneg _) ?_)
    exact (norm_mul_le _ _).trans (mul_le_one₀ (hn _ _) (norm_nonneg _) hRn)

/-- **Eq. (180).** For every state, `∫ w(t) ‖Z(t) - Z_*(t)‖₂² dt ≤ 2 I(A : C | B)`. -/
theorem turned_root :
    Integrable (fun t => stripWeight t * matHsNorm (turnedProduct ρ t - turnedRoot ρ t) ^ 2) ∧
    ∫ t, stripWeight t * matHsNorm (turnedProduct ρ t - turnedRoot ρ t) ^ 2 ≤
      2 * conditional ρ := by
  have c1 : Continuous (fstOp (A × B) C) :=
    (fstOp (A × B) C).toLinearMap.continuous_of_finiteDimensional
  have c2 : Continuous (sndOp A B) := (sndOp A B).toLinearMap.continuous_of_finiteDimensional
  have c3 : Continuous (tailOp A B C) := (tailOp A B C).toLinearMap.continuous_of_finiteDimensional
  have ca : Continuous axis := by unfold axis; fun_prop
  have ce : Continuous edge := by unfold edge line; fun_prop
  have cZ : Continuous (turnedProduct ρ) :=
    (((c1.comp (c2.comp ((cp_cont _).comp ca))).mul continuous_const).mul
      (c1.comp (c2.comp ((cp_cont _).comp ce.neg)))).mul continuous_const
  have cR : Continuous (turnedRoot ρ) :=
    ((c3.comp ((cp_cont _).comp ca)).mul continuous_const).mul
      (c3.comp ((cp_cont _).comp ca.neg))
  have cw : Continuous stripWeight := by
    unfold stripWeight
    exact continuous_const.div (by fun_prop) fun t => by have := cosh_pos (π * t); positivity
  have cm : Continuous fun t =>
      stripWeight t * matHsNorm (turnedProduct ρ t - turnedRoot ρ t) ^ 2 :=
    cw.mul ((hs_cont.comp (cZ.sub cR)).pow 2)
  have hi := ((strip_edge ρ).1.add ((strip_axis ρ).1.const_mul (π / 2))).const_mul 2
  have hle : ∀ᵐ t : ℝ, stripWeight t * matHsNorm (turnedProduct ρ t - turnedRoot ρ t) ^ 2 ≤
      2 * (stripWeight t * matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2 +
        π / 2 * (matHsNorm (turnDefect ρ t) ^ 2 / sinh (π * t) ^ 2)) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
    have hs0 : sinh (π * t) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero pi_ne_zero ht)
    have hs : 0 < sinh (π * t) ^ 2 := by positivity
    have h1 := pow_le_pow_left₀ (matHsNorm_nonneg _) (turned_le ρ t) 2
    have h2 : stripWeight t ≤ π / 2 / sinh (π * t) ^ 2 := by
      rw [stripWeight, div_div]
      refine div_le_div_of_nonneg_left pi_pos.le (by positivity) ?_
      rw [Real.cosh_sq]
      linarith
    have h3 : matHsNorm (turnedProduct ρ t - turnedRoot ρ t) ^ 2 ≤
        2 * matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) ^ 2 +
          2 * matHsNorm (turnDefect ρ t) ^ 2 := by
      nlinarith [sq_nonneg (matHsNorm (cp ρ (edge t) - stripProduct ρ (edge t)) -
        matHsNorm (turnDefect ρ t))]
    have h4 := mul_le_mul_of_nonneg_left h3 (stripWeight_nonneg t)
    have h5 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (matHsNorm (turnDefect ρ t)))
    have h6 : π / 2 / sinh (π * t) ^ 2 * matHsNorm (turnDefect ρ t) ^ 2 =
        π / 2 * (matHsNorm (turnDefect ρ t) ^ 2 / sinh (π * t) ^ 2) := by ring
    rw [h6] at h5
    linarith
  refine ⟨hi.mono' cm.aestronglyMeasurable ?_, ?_⟩
  · filter_upwards [hle] with t ht
    rwa [Real.norm_of_nonneg (mul_nonneg (stripWeight_nonneg t) (sq_nonneg _))]
  · refine (integral_mono_ae (hi.mono' cm.aestronglyMeasurable ?_) hi hle).trans ?_
    · filter_upwards [hle] with t ht
      rwa [Real.norm_of_nonneg (mul_nonneg (stripWeight_nonneg t) (sq_nonneg _))]
    · rw [integral_const_mul, integral_add' (strip_edge ρ).1 ((strip_axis ρ).1.const_mul _),
        integral_const_mul]
      exact mul_le_mul_of_nonneg_left (strip_sum ρ) zero_le_two

end Turned

end GibbsDepth
