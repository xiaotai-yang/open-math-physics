import GibbsDepth.Evolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The difference of two evolutions as a nested average along paths

Let `K₁` and `K₂` be sums of terms `h Z` over two sets of indices, and let `D (t, Z)` be the difference of the
evolutions of `h Z` under `K₂` and `K₁`. If the two Hamiltonians have the same terms in the neighborhood of
`Z`, then `D (t, Z)` is a time integral over `D (s, Z')` for the neighbors `Z'` of `Z`, conjugated by
unitaries and in a commutator with the evolution of `h Z`. After `k` steps the total weight is
`(2 κ b |t|)^k / k!`. This is the Lieb-Robinson bound in a form in which every step can be implemented by a
circuit.

* `evo_sub_evo_eq_integral`: one step for matrices. The unitaries are `pathU K₁ V t = e^{itK₁} e^{-it(K₁-V)}`.
* `integral_eq_exp_average`: the substitution `s = t e^{-g}` turns a time-ordered integral into an average
  with exponential weights over `g ∈ (0, ∞)`. So the gaps of a nested time-ordered integral are independent.
* `Words.diff_step`, `Words.scaled_step`: the recursion for local terms, with the factor `t^k` taken out.
* `Words.norm_diff_le`: the resulting bound.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology Interval

namespace GibbsDepth

/-! ### One step for matrices -/

section Step
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The unitary `e^{itK} e^{-it(K-V)}` of the interaction picture. -/
def pathU (K V : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((Complex.I * t) • K) * NormedSpace.exp (-(Complex.I * t) • (K - V))

/-- The inverse of `pathU`. -/
def pathUi (K V : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((Complex.I * t) • (K - V)) * NormedSpace.exp (-(Complex.I * t) • K)

theorem pathU_mul_pathUi (K V : Matrix n n ℂ) (t : ℝ) : pathU K V t * pathUi K V t = 1 := by
  rw [pathU, pathUi]
  calc _ = NormedSpace.exp ((Complex.I * t) • K) * (NormedSpace.exp (-(Complex.I * t) • (K - V)) *
        NormedSpace.exp ((Complex.I * t) • (K - V))) * NormedSpace.exp (-(Complex.I * t) • K) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [EvoAux.exp_neg_mul_exp, Matrix.mul_one, EvoAux.exp_mul_exp_neg]

theorem pathUi_mul_pathU (K V : Matrix n n ℂ) (t : ℝ) : pathUi K V t * pathU K V t = 1 :=
  mul_eq_one_comm.mp (pathU_mul_pathUi K V t)

theorem pathU_mem_unitary {K V : Matrix n n ℂ} (hK : K.IsHermitian) (hV : V.IsHermitian) (t : ℝ) :
    pathU K V t ∈ unitary (Matrix n n ℂ) :=
  mul_mem (exp_I_smul_mem_unitary hK t) (exp_neg_I_smul_mem_unitary (hK.sub hV) t)

theorem pathUi_mem_unitary {K V : Matrix n n ℂ} (hK : K.IsHermitian) (hV : V.IsHermitian) (t : ℝ) :
    pathUi K V t ∈ unitary (Matrix n n ℂ) :=
  mul_mem (exp_I_smul_mem_unitary (hK.sub hV) t) (exp_neg_I_smul_mem_unitary hK t)

theorem hasDerivAt_exp_time (K : Matrix n n ℂ) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((c * s) • K)) (c • (K * NormedSpace.exp ((c * t) • K))) t := by
  have h := EvoAux.hasDerivAt_exp_comp K c (hasDerivAt_id' t)
  rwa [Complex.ofReal_one, mul_one] at h

theorem mul_exp_comm (K : Matrix n n ℂ) (c : ℂ) :
    K * NormedSpace.exp (c • K) = NormedSpace.exp (c • K) * K :=
  (((Commute.refl K).smul_right c).exp_right).eq

/-- `e^{itK} V e^{-it(K-V)}` in two ways. -/
theorem evo_mul_pathU (K V : Matrix n n ℂ) (t : ℝ) : evo K t V * pathU K V t =
    NormedSpace.exp ((Complex.I * t) • K) * V * NormedSpace.exp (-(Complex.I * t) • (K - V)) := by
  rw [evo, pathU]
  calc _ = NormedSpace.exp ((Complex.I * t) • K) * V * (NormedSpace.exp (-(Complex.I * t) • K) *
        NormedSpace.exp ((Complex.I * t) • K)) * NormedSpace.exp (-(Complex.I * t) • (K - V)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [EvoAux.exp_neg_mul_exp, Matrix.mul_one]

theorem pathUi_mul_evo (K V : Matrix n n ℂ) (t : ℝ) : pathUi K V t * evo K t V =
    NormedSpace.exp ((Complex.I * t) • (K - V)) * V * NormedSpace.exp (-(Complex.I * t) • K) := by
  rw [evo, pathUi]
  calc _ = NormedSpace.exp ((Complex.I * t) • (K - V)) * (NormedSpace.exp (-(Complex.I * t) • K) *
        NormedSpace.exp ((Complex.I * t) • K)) * V * NormedSpace.exp (-(Complex.I * t) • K) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [EvoAux.exp_neg_mul_exp, Matrix.mul_one]

theorem hasDerivAt_pathU (K V : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (pathU K V) (Complex.I • (evo K t V * pathU K V t)) t := by
  have h1 := hasDerivAt_exp_time K Complex.I t
  have h2 := hasDerivAt_exp_time (K - V) (-Complex.I) t
  simp only [neg_mul] at h2
  refine (h1.mul h2).congr_deriv ?_
  rw [evo_mul_pathU, mul_exp_comm K]
  simp only [neg_smul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul]
  rw [← sub_eq_add_neg, ← smul_sub]
  congr 1
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc _ K, Matrix.mul_assoc _ V]
  abel

theorem hasDerivAt_pathUi (K V : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (pathUi K V) (-(Complex.I • (pathUi K V t * evo K t V))) t := by
  have h1 := hasDerivAt_exp_time (K - V) Complex.I t
  have h2 := hasDerivAt_exp_time K (-Complex.I) t
  simp only [neg_mul] at h2
  refine (h1.mul h2).congr_deriv ?_
  rw [pathUi_mul_evo, mul_exp_comm (K - V)]
  simp only [neg_smul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ K, Matrix.mul_assoc _ V]
  module

theorem continuous_pathU (K V : Matrix n n ℂ) : Continuous (pathU K V) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_pathU K V t).continuousAt

theorem continuous_pathUi (K V : Matrix n n ℂ) : Continuous (pathUi K V) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_pathUi K V t).continuousAt

/-- In the interaction picture the first evolution fixes `P`. -/
theorem pathUi_conj_evo {K P V : Matrix n n ℂ} (h : Commute (K - V) P) (t : ℝ) :
    pathUi K V t * evo K t P * pathU K V t = P := by
  have h1 : pathUi K V t * evo K t P * pathU K V t = evo (K - V) t P := by
    rw [evo, pathUi, pathU, evo]
    calc _ = NormedSpace.exp ((Complex.I * t) • (K - V)) * (NormedSpace.exp (-(Complex.I * t) • K) *
          NormedSpace.exp ((Complex.I * t) • K)) * P * (NormedSpace.exp (-(Complex.I * t) • K) *
          NormedSpace.exp ((Complex.I * t) • K)) * NormedSpace.exp (-(Complex.I * t) • (K - V)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [EvoAux.exp_neg_mul_exp, Matrix.mul_one, Matrix.mul_one]
  rw [h1, evo_of_commute _ h.symm]

/-- **One step.** Let `V` be a part of both Hamiltonians, such that the remaining parts commute with `P`. The
difference of the two evolutions of `P` is an integral over the difference of the evolutions of `V`. -/
theorem evo_sub_evo_eq_integral {K₁ K₂ P V : Matrix n n ℂ} (h₁ : Commute (K₁ - V) P)
    (h₂ : Commute (K₂ - V) P) (t : ℝ) :
    evo K₂ t P - evo K₁ t P = Complex.I • ∫ s in (0 : ℝ)..t, pathU K₁ V t * pathUi K₁ V s *
      ((evo K₂ s V - evo K₁ s V) * evo K₂ s P - evo K₂ s P * (evo K₂ s V - evo K₁ s V)) *
        (pathU K₁ V s * pathUi K₁ V t) := by
  set W := pathU K₁ V with hW
  set Wi := pathUi K₁ V with hWi
  set Q : ℝ → Matrix n n ℂ := fun s =>
    (evo K₂ s V - evo K₁ s V) * evo K₂ s P - evo K₂ s P * (evo K₂ s V - evo K₁ s V) with hQ
  -- the derivative in the interaction picture
  have hd : ∀ s, HasDerivAt (fun s => Wi s * evo K₂ s P * W s)
      (Complex.I • (Wi s * Q s * W s)) s := fun s => by
    have h3 := ((hasDerivAt_pathUi K₁ V s).mul (hasDerivAt_evo' K₂ P s)).mul (hasDerivAt_pathU K₁ V s)
    refine h3.congr_deriv ?_
    have h4 : K₂ * P - P * K₂ = V * P - P * V := by
      have h5 := h₂.eq
      rw [Matrix.sub_mul, Matrix.mul_sub] at h5
      have h6 : K₂ * P = P * K₂ - P * V + V * P := by rw [← h5]; abel
      rw [h6]; abel
    rw [h4, evo_commutator, ← hW, ← hWi]
    simp only [hQ, Pi.mul_apply, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    module
  have hQc : Continuous Q := by
    have c1 := (continuous_evo K₂ V).sub (continuous_evo K₁ V)
    exact (c1.mul (continuous_evo K₂ P)).sub ((continuous_evo K₂ P).mul c1)
  have hc : Continuous fun s => Wi s * Q s * W s :=
    ((continuous_pathUi K₁ V).mul hQc).mul (continuous_pathU K₁ V)
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t) (fun s _ => hd s)
    ((hc.const_smul Complex.I).intervalIntegrable _ _)
  have h0 : Wi 0 * evo K₂ 0 P * W 0 = P := by
    simp only [hW, hWi, pathU, pathUi, evo, Complex.ofReal_zero, mul_zero, neg_zero, zero_smul,
      NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]
  have h1 := pathUi_conj_evo h₁ t
  have hWW : W t * Wi t = 1 := pathU_mul_pathUi K₁ V t
  -- undo the interaction picture
  have h4 : evo K₂ t P - evo K₁ t P = W t * (∫ s in (0 : ℝ)..t, Complex.I • (Wi s * Q s * W s)) * Wi t := by
    rw [h3, h0]
    have h5 : Wi t * evo K₂ t P * W t - P = Wi t * (evo K₂ t P - evo K₁ t P) * W t := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      exact congrArg _ h1.symm
    rw [h5]
    calc evo K₂ t P - evo K₁ t P = 1 * (evo K₂ t P - evo K₁ t P) * 1 := by
          rw [Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [← hWW]; simp only [Matrix.mul_assoc]
  rw [h4, intervalIntegral.integral_smul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  let Λ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.mulRight ℂ (Wi t)).comp (LinearMap.mulLeft ℂ (W t)))
  have h6 := Λ.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)
  refine Eq.trans ?_ (h6.symm.trans ?_)
  · rfl
  · refine intervalIntegral.integral_congr fun s _ => ?_
    change W t * (Wi s * Q s * W s) * Wi t = _
    simp only [hQ, Matrix.mul_assoc]

end Step

/-! ### Exponential averages -/

section Average
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **A time integral as an exponential average.** The substitution `s = t e^{-g}` turns the integral over the
times `s` between `0` and `t` into an average over `g ∈ (0, ∞)` with the weight `e^{-g}`. -/
theorem integral_eq_exp_average {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, f s = ∫ g in Ioi (0 : ℝ), (t * Real.exp (-g)) • f (t * Real.exp (-g)) := by
  set Φ : ℝ → E := fun u => ∫ s in (0 : ℝ)..u, f s with hΦ
  have hd : ∀ u, HasDerivAt Φ (f u) u := fun u => intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have he : ∀ g : ℝ, HasDerivAt (fun g : ℝ => t * Real.exp (-g)) (-(t * Real.exp (-g))) g := fun g => by
    have h1 := ((hasDerivAt_neg g).exp).const_mul t
    exact h1.congr_deriv (by ring)
  have hF : ∀ g : ℝ, HasDerivAt (fun g : ℝ => -Φ (t * Real.exp (-g)))
      ((t * Real.exp (-g)) • f (t * Real.exp (-g))) g := fun g => by
    have h1 := ((hd (t * Real.exp (-g))).scomp g (he g)).neg
    refine h1.congr_deriv ?_
    rw [neg_smul, neg_neg]
  have hΦc : Continuous Φ := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have hlim : Tendsto (fun g : ℝ => t * Real.exp (-g)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul t
    rwa [mul_zero] at h1
  have hm : Tendsto (fun g : ℝ => -Φ (t * Real.exp (-g))) atTop (𝓝 0) := by
    have h1 := ((hΦc.tendsto 0).comp hlim).neg
    have h2 : Φ 0 = 0 := intervalIntegral.integral_same
    rwa [h2, neg_zero] at h1
  -- the integrand decays exponentially
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_bound_of_continuousOn hf.continuousOn
  have hint : IntegrableOn (fun g : ℝ => (t * Real.exp (-g)) • f (t * Real.exp (-g))) (Ioi 0) := by
    have h1 : IntegrableOn (fun g : ℝ => |t| * M * Real.exp (-1 * g)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 one_pos).const_mul _
    refine h1.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun g hg => ?_))
    · exact (Continuous.smul (by fun_prop) (hf.comp (by fun_prop))).aestronglyMeasurable
    · have h2 : Real.exp (-g) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hg))
      have h3 : |t * Real.exp (-g)| ≤ |t| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (abs_nonneg t) h2
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_one_mul]
      calc |t| * Real.exp (-g) * ‖f (t * Real.exp (-g))‖ ≤ |t| * Real.exp (-g) * M :=
            mul_le_mul_of_nonneg_left (hM _ (abs_le.mp h3)) (by positivity)
        _ = _ := by ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun g _ => hF g) hint hm, neg_zero, Real.exp_zero, mul_one,
    sub_neg_eq_add, zero_add]

end Average

/-! ### Local terms -/

namespace Words

section Local
variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [DecidableEq ι]

/-- The sum of the terms in `F`. -/
def ham (h : ι → Matrix n n ℂ) (F : Finset ι) : Matrix n n ℂ := ∑ Z ∈ F, h Z

/-- The difference of the two evolutions of the term `Z`. -/
def diff (h : ι → Matrix n n ℂ) (F₁ F₂ : Finset ι) (Z : ι) (t : ℝ) : Matrix n n ℂ :=
  evo (ham h F₂) t (h Z) - evo (ham h F₁) t (h Z)

/-- The terms of `F₁` that are neighbors of `Z`. -/
def nbrs (nb : ι → Finset ι) (F₁ : Finset ι) (Z : ι) : Finset ι := {Z' ∈ nb Z | Z' ∈ F₁}

/-- The two Hamiltonians agree up to the distance `k` from `Z`: they have the same terms in the neighborhood
of `Z`, and they agree up to the distance `k - 1` from each of these terms. -/
def Agree (nb : ι → Finset ι) (F₁ F₂ : Finset ι) : ℕ → ι → Prop
  | 0, _ => True
  | k + 1, Z => ∀ Z' ∈ nb Z, (Z' ∈ F₁ ↔ Z' ∈ F₂) ∧ (Z' ∈ F₁ → Agree nb F₁ F₂ k Z')

/-- The commutator in one step. -/
def comm (A B : Matrix n n ℂ) : Matrix n n ℂ := A * B - B * A

variable {h : ι → Matrix n n ℂ} {nb : ι → Finset ι} {F₁ F₂ : Finset ι} {Z : ι}

theorem ham_sub_nbrs (h : ι → Matrix n n ℂ) (nb : ι → Finset ι) (F₁ : Finset ι) (Z : ι) :
    ham h F₁ - ham h (nbrs nb F₁ Z) = ∑ Z' ∈ F₁ with Z' ∉ nb Z, h Z' := by
  have e : nbrs nb F₁ Z = {Z' ∈ F₁ | Z' ∈ nb Z} := by
    ext Z'; simp [nbrs, and_comm]
  rw [ham, ham, e, ← Finset.sum_filter_add_sum_filter_not F₁ (fun Z' => Z' ∈ nb Z) h, add_sub_cancel_left]

theorem commute_rest (hnb : ∀ Z Z', Z' ∉ nb Z → Commute (h Z') (h Z)) (F : Finset ι) (Z : ι) :
    Commute (∑ Z' ∈ F with Z' ∉ nb Z, h Z') (h Z) :=
  Commute.sum_left _ _ _ fun Z' hZ' => hnb Z Z' (Finset.mem_filter.mp hZ').2

theorem diff_ham (h : ι → Matrix n n ℂ) (F₁ F₂ : Finset ι) (F : Finset ι) (t : ℝ) :
    evo (ham h F₂) t (ham h F) - evo (ham h F₁) t (ham h F) = ∑ Z ∈ F, diff h F₁ F₂ Z t := by
  simp only [ham, evo_sum, diff, Finset.sum_sub_distrib]

/-- **The recursion for local terms.** If the two Hamiltonians have the same terms in the neighborhood of `Z`,
the difference at `Z` is an integral over the differences at the neighbors. -/
theorem diff_step (hnb : ∀ Z Z', Z' ∉ nb Z → Commute (h Z') (h Z)) (hZ : Agree nb F₁ F₂ 1 Z) (t : ℝ) :
    diff h F₁ F₂ Z t = Complex.I • ∫ s in (0 : ℝ)..t, ∑ Z' ∈ nbrs nb F₁ Z,
      pathU (ham h F₁) (ham h (nbrs nb F₁ Z)) t * pathUi (ham h F₁) (ham h (nbrs nb F₁ Z)) s *
        comm (diff h F₁ F₂ Z' s) (evo (ham h F₂) s (h Z)) *
          (pathU (ham h F₁) (ham h (nbrs nb F₁ Z)) s * pathUi (ham h F₁) (ham h (nbrs nb F₁ Z)) t) := by
  have e : nbrs nb F₁ Z = nbrs nb F₂ Z := Finset.filter_congr fun Z' hZ' => (hZ Z' hZ').1
  have h₁ : Commute (ham h F₁ - ham h (nbrs nb F₁ Z)) (h Z) := by
    rw [ham_sub_nbrs]; exact commute_rest hnb F₁ Z
  have h₂ : Commute (ham h F₂ - ham h (nbrs nb F₁ Z)) (h Z) := by
    rw [e, ham_sub_nbrs]; exact commute_rest hnb F₂ Z
  rw [diff, evo_sub_evo_eq_integral h₁ h₂ t]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  beta_reduce
  rw [diff_ham]
  simp only [comm, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- The difference with the factor `t ^ k` taken out. -/
def sdiff (h : ι → Matrix n n ℂ) (F₁ F₂ : Finset ι) (k : ℕ) (Z : ι) (t : ℝ) : Matrix n n ℂ :=
  ((t : ℂ) ^ k)⁻¹ • diff h F₁ F₂ Z t

theorem comm_smul (c : ℂ) (A B : Matrix n n ℂ) : comm (c • A) B = c • comm A B := by
  rw [comm, comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem continuous_diff (h : ι → Matrix n n ℂ) (F₁ F₂ : Finset ι) (Z : ι) : Continuous (diff h F₁ F₂ Z) :=
  (continuous_evo _ _).sub (continuous_evo _ _)

/-- The integrand of one step: the summand of the neighbor `Z'` with the operator `D` in place of the
difference at `Z'`. -/
def stepTerm (h : ι → Matrix n n ℂ) (nb : ι → Finset ι) (F₁ F₂ : Finset ι) (Z : ι) (t s : ℝ)
    (D : Matrix n n ℂ) : Matrix n n ℂ :=
  pathU (ham h F₁) (ham h (nbrs nb F₁ Z)) t * pathUi (ham h F₁) (ham h (nbrs nb F₁ Z)) s *
    comm D (evo (ham h F₂) s (h Z)) *
      (pathU (ham h F₁) (ham h (nbrs nb F₁ Z)) s * pathUi (ham h F₁) (ham h (nbrs nb F₁ Z)) t)

theorem stepTerm_smul (Z : ι) (t s : ℝ) (c : ℂ) (D : Matrix n n ℂ) :
    stepTerm h nb F₁ F₂ Z t s (c • D) = c • stepTerm h nb F₁ F₂ Z t s D := by
  simp only [stepTerm, comm_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- **One step with independent gaps.** After the time power is taken out, the difference at `Z` is an
exponential average, with the rate `k + 1`, over the scaled differences at the neighbors of `Z`. -/
theorem scaled_step (hnb : ∀ Z Z', Z' ∉ nb Z → Commute (h Z') (h Z)) (hZ : Agree nb F₁ F₂ 1 Z) (k : ℕ)
    {t : ℝ} (ht : t ≠ 0) : sdiff h F₁ F₂ (k + 1) Z t = Complex.I • ∫ g in Ioi (0 : ℝ),
      ((Real.exp (-((k + 1) * g)) : ℝ) : ℂ) • ∑ Z' ∈ nbrs nb F₁ Z, stepTerm h nb F₁ F₂ Z t (t * Real.exp (-g))
        (sdiff h F₁ F₂ k Z' (t * Real.exp (-g))) := by
  have hc : Continuous fun s : ℝ => ∑ Z' ∈ nbrs nb F₁ Z, stepTerm h nb F₁ F₂ Z t s (diff h F₁ F₂ Z' s) := by
    refine continuous_finset_sum _ fun Z' _ => ?_
    have c1 := continuous_pathU (ham h F₁) (ham h (nbrs nb F₁ Z))
    have c2 := continuous_pathUi (ham h F₁) (ham h (nbrs nb F₁ Z))
    have c3 := continuous_diff h F₁ F₂ Z'
    have c4 := continuous_evo (ham h F₂) (h Z)
    exact ((continuous_const.mul c2).mul ((c3.mul c4).sub (c4.mul c3))).mul (c1.mul continuous_const)
  have h1 := diff_step hnb hZ t
  change diff h F₁ F₂ Z t = Complex.I • ∫ s in (0 : ℝ)..t, ∑ Z' ∈ nbrs nb F₁ Z,
    stepTerm h nb F₁ F₂ Z t s (diff h F₁ F₂ Z' s) at h1
  have ht' : ((t : ℂ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast ht)
  rw [sdiff, h1, integral_eq_exp_average hc t, smul_comm, ← integral_smul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun g _ => ?_
  beta_reduce
  rw [← Complex.coe_smul, smul_smul, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Z' _ => ?_
  rw [sdiff, stepTerm_smul, smul_smul]
  congr 1
  have h2 : Real.exp (-((k + 1) * g)) = Real.exp (-g) * Real.exp (-g) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have h3 : (Real.exp (-g) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (-g)).ne'
  have h4 : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [h2]
  push_cast
  field_simp
  ring

theorem norm_le_one_of_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) : ‖U‖ ≤ 1 := by
  rcases isEmpty_or_nonempty n with h | h
  · have h1 : U = 0 := Matrix.ext fun i => isEmptyElim i
    rw [h1, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hU).le

theorem norm_comm_le (A B : Matrix n n ℂ) : ‖comm A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  calc ‖comm A B‖ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = _ := by ring

theorem ham_isHermitian (hh : ∀ Z, (h Z).IsHermitian) (F : Finset ι) : (ham h F).IsHermitian :=
  isSelfAdjoint_sum _ fun Z _ => hh Z

theorem norm_stepTerm_le (hh : ∀ Z, (h Z).IsHermitian) (Z : ι) (t s : ℝ) (D : Matrix n n ℂ) :
    ‖stepTerm h nb F₁ F₂ Z t s D‖ ≤ 2 * ‖D‖ * ‖h Z‖ := by
  have u1 := fun r => norm_le_one_of_unitary (pathU_mem_unitary (ham_isHermitian hh F₁)
    (ham_isHermitian hh (nbrs nb F₁ Z)) r)
  have u2 := fun r => norm_le_one_of_unitary (pathUi_mem_unitary (ham_isHermitian hh F₁)
    (ham_isHermitian hh (nbrs nb F₁ Z)) r)
  have h1 := norm_comm_le D (evo (ham h F₂) s (h Z))
  rw [norm_evo (ham_isHermitian hh F₂)] at h1
  have h0 : 0 ≤ 2 * ‖D‖ * ‖h Z‖ := by positivity
  have key : ∀ {A B : Matrix n n ℂ}, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ‖A * B‖ ≤ 1 := fun hA hB =>
    (norm_mul_le _ _).trans (mul_le_one₀ hA (norm_nonneg _) hB)
  calc ‖stepTerm h nb F₁ F₂ Z t s D‖ ≤ 1 * (2 * ‖D‖ * ‖h Z‖) * 1 := by
        refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul (key (u1 t) (u2 s)) h1 (norm_nonneg _) zero_le_one)) (key (u1 s) (u2 t))
          (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- **The Lieb-Robinson bound along paths.** If the two Hamiltonians agree up to the distance `k` from `Z`,
the evolutions of `h Z` differ by at most `2 b (2 κ b |t|)^k / k!`. -/
theorem norm_diff_le (hh : ∀ Z, (h Z).IsHermitian) (hnb : ∀ Z Z', Z' ∉ nb Z → Commute (h Z') (h Z)) {b : ℝ}
    {κ : ℕ} (hb : ∀ Z, ‖h Z‖ ≤ b) (hκ : ∀ Z, (nb Z).card ≤ κ) (k : ℕ) (hZ : Agree nb F₁ F₂ k Z) (t : ℝ) :
    ‖diff h F₁ F₂ Z t‖ ≤ 2 * b * (2 * κ * b * |t|) ^ k / k.factorial := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb Z)
  induction k generalizing Z t with
  | zero =>
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, diff, two_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_evo (ham_isHermitian hh F₂)]; exact hb Z
    · rw [norm_evo (ham_isHermitian hh F₁)]; exact hb Z
  | succ k ih =>
    have hZ1 : Agree nb F₁ F₂ 1 Z := fun Z' hZ' => ⟨(hZ Z' hZ').1, fun _ => trivial⟩
    have h1 := diff_step hnb hZ1 t
    change diff h F₁ F₂ Z t = Complex.I • ∫ s in (0 : ℝ)..t, ∑ Z' ∈ nbrs nb F₁ Z,
      stepTerm h nb F₁ F₂ Z t s (diff h F₁ F₂ Z' s) at h1
    set A : ℝ := 2 * b * (2 * κ * b) ^ (k + 1) / k.factorial with hA
    have hA0 : 0 ≤ A := by positivity
    have h2 : ∀ s : ℝ, ‖∑ Z' ∈ nbrs nb F₁ Z, stepTerm h nb F₁ F₂ Z t s (diff h F₁ F₂ Z' s)‖ ≤
        A * |s| ^ k := by
      intro s
      calc _ ≤ ∑ Z' ∈ nbrs nb F₁ Z, 2 * (2 * b * (2 * κ * b * |s|) ^ k / k.factorial) * b :=
            norm_sum_le_of_le _ fun Z' hZ' => by
              obtain ⟨m1, m2⟩ := Finset.mem_filter.mp hZ'
              have h3 := ih ((hZ Z' m1).2 m2) s
              refine (norm_stepTerm_le hh Z t s _).trans ?_
              exact mul_le_mul (mul_le_mul_of_nonneg_left h3 zero_le_two) (hb Z) (norm_nonneg _)
                (mul_nonneg zero_le_two ((norm_nonneg _).trans h3))
        _ = ((nbrs nb F₁ Z).card : ℝ) * (2 * (2 * b * (2 * κ * b * |s|) ^ k / k.factorial) * b) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ κ * (2 * (2 * b * (2 * κ * b * |s|) ^ k / k.factorial) * b) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_filter_le _ _).trans (hκ Z)
        _ = A * |s| ^ k := by rw [hA, mul_pow _ |s|, pow_succ]; ring
    rw [h1, norm_smul, Complex.norm_I, one_mul]
    have h3 : |∫ s in (0 : ℝ)..t, A * |s| ^ k| = A * (|t| ^ (k + 1) / (k + 1)) := by
      rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hA0]
      congr 1
      rcases le_total 0 t with h0 | h0
      · have e1 : ∫ s in (0 : ℝ)..t, |s| ^ k = ∫ s in (0 : ℝ)..t, s ^ k :=
          intervalIntegral.integral_congr fun s hs => by
            rw [uIcc_of_le h0] at hs
            beta_reduce; rw [abs_of_nonneg hs.1]
        rw [e1, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, abs_of_nonneg h0,
          abs_of_nonneg (by positivity)]
      · have e1 : ∫ s in (0 : ℝ)..t, |s| ^ k = -∫ s in (0 : ℝ)..(-t), s ^ k := by
          have e2 := intervalIntegral.integral_comp_neg (a := t) (b := 0) (fun s : ℝ => s ^ k)
          rw [neg_zero] at e2
          rw [← e2, intervalIntegral.integral_symm]
          congr 1
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le h0] at hs
          beta_reduce; rw [abs_of_nonpos hs.2]
        rw [e1, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, abs_of_nonpos h0, abs_neg,
          abs_of_nonneg (div_nonneg (pow_nonneg (by linarith) _) (by positivity))]
    have hgc : Continuous fun s : ℝ => A * |s| ^ k := by fun_prop
    refine (intervalIntegral.norm_integral_le_abs_of_norm_le (Eventually.of_forall h2)
      (hgc.intervalIntegrable _ _)).trans ?_
    rw [h3, hA, mul_pow _ |t|, Nat.factorial_succ]
    push_cast
    apply le_of_eq
    field_simp

end Local

end Words

end GibbsDepth
