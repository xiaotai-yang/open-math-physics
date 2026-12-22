import GibbsDepth.ExactFlow
import GibbsDepth.Support
import Mathlib.Analysis.ODE.Gronwall

/-!
# Products of restorations

The interactions missing from an initial Hamiltonian are restored one after another. Each restoration
contributes a unitary on the left and an invertible matrix on the right, Eq. (89). The real-time
Hamiltonian inside a step may be replaced by a restriction to a neighborhood.

* `norm_map_flowGen_sub_le`: the change of a generator when its Hamiltonian changes, after any linear
  map into a normed space. The kernel tail beyond real time `T` is `exp(-e^T/5)`.
* `stepU`, `stepV`, `step_relation`: one restoration.
* `exact_product`: the relation `U S = S(0) V` for a list of restorations.
* `propagator_compare`: Eq. (250). An exact and a restricted list of propagators are compared after a
  common similarity, one position at a time.
-/

noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Kernel moments -/

/-- An absolute constant that bounds the first moments of both kernels and their tails. -/
def flowConst : ℝ := ∫ u : ℝ, Kernel.mass⁻¹ * (|u| * Real.exp (-(2 / 5) * Real.cosh u))

theorem integrable_moment :
    Integrable fun u : ℝ => Kernel.mass⁻¹ * (|u| * Real.exp (-(2 / 5) * Real.cosh u)) := by
  refine Integrable.const_mul ?_ _
  have h1 : Integrable fun x : ℝ => x * Real.exp (-(1 / 10) * x ^ 2) :=
    integrable_mul_exp_neg_mul_sq (by norm_num)
  refine h1.abs.mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  have := Kernel.one_add_sq_le_cosh u
  nlinarith

theorem flowConst_nonneg : 0 ≤ flowConst :=
  integral_nonneg fun u => mul_nonneg (inv_nonneg.mpr Kernel.mass_pos.le)
    (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

/-- One of the two kernels of Eq. (87). -/
structure RapidKernel (ν : ℝ → ℂ) : Prop where
  cont : Continuous ν
  bound : ∀ u, ‖ν u‖ ≤ Kernel.mass⁻¹ * Real.exp (-(4 / 5) * Real.cosh u)

theorem rapid_A : RapidKernel Kernel.nuA := ⟨Kernel.continuous_nuA, Kernel.norm_nuA_le⟩
theorem rapid_F : RapidKernel Kernel.nuF := ⟨Kernel.continuous_nuF, Kernel.norm_nuF_le⟩

theorem RapidKernel.flow {ν : ℝ → ℂ} (h : RapidKernel ν) : FlowKernel ν :=
  flowKernel_of_bound h.cont h.bound

/-- The tail of the exponent for `|u| > T`. -/
theorem exp_cosh_tail {u T : ℝ} (hT : 0 ≤ T) (hu : T < |u|) :
    Real.exp (-(4 / 5) * Real.cosh u) ≤
      Real.exp (-(1 / 5) * Real.exp T) * Real.exp (-(2 / 5) * Real.cosh u) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : Real.cosh T ≤ Real.cosh u := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hT]; exact hu.le
  have h2 : Real.exp T / 2 ≤ Real.cosh T := by
    rw [Real.cosh_eq]; have := Real.exp_pos (-T); linarith
  linarith

/-- Pointwise bound for a primitive that is small up to time `T` and bounded afterwards. -/
theorem RapidKernel.pointwise {ν : ℝ → ℂ} (h : RapidKernel ν) {T δ M : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hM : 0 ≤ M) {u g : ℝ} (h1 : |u| ≤ T → g ≤ δ * |u|) (h2 : g ≤ M * |u|) :
    ‖ν u‖ * g ≤ (δ + M * Real.exp (-(1 / 5) * Real.exp T)) *
      (Kernel.mass⁻¹ * (|u| * Real.exp (-(2 / 5) * Real.cosh u))) := by
  have hm : 0 ≤ Kernel.mass⁻¹ := inv_nonneg.mpr Kernel.mass_pos.le
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  rcases le_or_gt |u| T with hu | hu
  · have e1 : Real.exp (-(4 / 5) * Real.cosh u) ≤ Real.exp (-(2 / 5) * Real.cosh u) :=
      Real.exp_le_exp.mpr (by linarith)
    calc ‖ν u‖ * g ≤ ‖ν u‖ * (δ * |u|) := mul_le_mul_of_nonneg_left (h1 hu) (norm_nonneg _)
      _ ≤ Kernel.mass⁻¹ * Real.exp (-(2 / 5) * Real.cosh u) * (δ * |u|) := by
          refine mul_le_mul_of_nonneg_right ((h.bound u).trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left e1 hm
      _ = δ * (Kernel.mass⁻¹ * (|u| * Real.exp (-(2 / 5) * Real.cosh u))) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ M * Real.exp (-(1 / 5) * Real.exp T) := by positivity
          linarith
  · calc ‖ν u‖ * g ≤ ‖ν u‖ * (M * |u|) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ Kernel.mass⁻¹ * (Real.exp (-(1 / 5) * Real.exp T) * Real.exp (-(2 / 5) * Real.cosh u)) *
          (M * |u|) := by
          refine mul_le_mul_of_nonneg_right ((h.bound u).trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (exp_cosh_tail hT hu) hm
      _ = M * Real.exp (-(1 / 5) * Real.exp T) *
          (Kernel.mass⁻¹ * (|u| * Real.exp (-(2 / 5) * Real.cosh u))) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith

/-- Each generator has norm at most `flowConst * ‖P‖`. -/
theorem norm_flowGen_le_const {ν : ℝ → ℂ} (h : RapidKernel ν) {K : Matrix n n ℂ} (hK : K.IsHermitian)
    (P : Matrix n n ℂ) : ‖flowGen ν K P‖ ≤ flowConst * ‖P‖ := by
  rw [flowGen, norm_smul, norm_neg, Complex.norm_I, one_mul, flowConst, mul_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (integrable_moment.const_mul _) (Eventually.of_forall fun u => ?_)
  rw [norm_smul]
  have h1 := h.pointwise (T := |u|) (δ := ‖P‖) (M := 0) (g := ‖timeInt K P u‖) (abs_nonneg u)
    (norm_nonneg _) le_rfl (u := u) (fun _ => norm_timeInt_le hK P u)
  -- only the first alternative is used
  have hm : 0 ≤ Kernel.mass⁻¹ := inv_nonneg.mpr Kernel.mass_pos.le
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  calc ‖ν u‖ * ‖timeInt K P u‖
      ≤ Kernel.mass⁻¹ * Real.exp (-(2 / 5) * Real.cosh u) * (‖P‖ * |u|) := by
        refine mul_le_mul ((h.bound u).trans ?_) (norm_timeInt_le hK P u) (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hm
    _ = _ := by ring

/-- The change of a generator when its real-time Hamiltonian changes, seen through a linear map. If the
two evolutions differ by at most `δ` up to time `T` and by at most `M` at all times, after the map, the
generators differ by at most `flowConst (δ + M exp(-e^T/5))`. -/
theorem norm_map_flowGen_sub_le {ν : ℝ → ℂ} (h : RapidKernel ν) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (τ : Matrix n n ℂ →L[ℂ] F) {K K' : Matrix n n ℂ} (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) (P : Matrix n n ℂ) {T δ M : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (h1 : ∀ t, |t| ≤ T → ‖τ (evo K t P - evo K' t P)‖ ≤ δ)
    (h2 : ∀ t, ‖τ (evo K t P - evo K' t P)‖ ≤ M) :
    ‖τ (flowGen ν K P - flowGen ν K' P)‖ ≤
      flowConst * (δ + M * Real.exp (-(1 / 5) * Real.exp T)) := by
  have hi : Integrable fun u : ℝ => ν u • timeInt K P u - ν u • timeInt K' P u :=
    (integrable_flow h.flow hK P).sub (integrable_flow h.flow hK' P)
  have e1 : τ (flowGen ν K P - flowGen ν K' P) =
      (-Complex.I) • ∫ u : ℝ, ν u • τ (timeInt K P u - timeInt K' P u) := by
    rw [flowGen, flowGen, ← smul_sub, ← integral_sub (integrable_flow h.flow hK P)
      (integrable_flow h.flow hK' P), map_smul, ← τ.integral_comp_comm hi]
    congr 2
    funext u
    rw [← smul_sub, map_smul]
  have e2 : ∀ u, τ (timeInt K P u - timeInt K' P u) =
      ∫ t in (0 : ℝ)..u, τ (evo K t P - evo K' t P) := by
    intro u
    have i1 : IntervalIntegrable (fun t => evo K t P) volume 0 u :=
      (continuous_evo K P).intervalIntegrable 0 u
    have i2 : IntervalIntegrable (fun t => evo K' t P) volume 0 u :=
      (continuous_evo K' P).intervalIntegrable 0 u
    rw [timeInt, timeInt, ← intervalIntegral.integral_sub i1 i2, ← τ.intervalIntegral_comp_comm (i1.sub i2)]
  have b1 : ∀ u, |u| ≤ T → ‖τ (timeInt K P u - timeInt K' P u)‖ ≤ δ * |u| := by
    intro u hu
    rw [e2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u) (C := δ)
      (f := fun t => τ (evo K t P - evo K' t P)) (fun t ht => h1 t ?_)
    · rwa [sub_zero] at this
    · rcases le_total 0 u with h0 | h0
      · rw [Set.uIoc_of_le h0] at ht
        rw [abs_of_pos ht.1]; rw [abs_of_nonneg h0] at hu; exact ht.2.trans hu
      · rw [Set.uIoc_of_ge h0] at ht
        rw [abs_of_nonpos ht.2]; rw [abs_of_nonpos h0] at hu; linarith [ht.1]
  have b2 : ∀ u, ‖τ (timeInt K P u - timeInt K' P u)‖ ≤ M * |u| := by
    intro u
    rw [e2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u) (C := M)
      (f := fun t => τ (evo K t P - evo K' t P)) (fun t _ => h2 t)
    rwa [sub_zero] at this
  rw [e1, norm_smul, norm_neg, Complex.norm_I, one_mul, flowConst, mul_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (integrable_moment.const_mul _) (Eventually.of_forall fun u => ?_)
  rw [norm_smul]
  exact h.pointwise hT hδ hM (b1 u) (b2 u)

/-! ### Deviation of a propagator from the identity -/

theorem norm_prop_sub_one_le {A : ℝ → Matrix n n ℂ} (hA : Continuous A) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖A s‖ ≤ ε) : ‖prop A 1 - 1‖ ≤ Real.exp ε - 1 := by
  -- Grönwall for the norm of the propagator
  have hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖prop A s - 1‖ ≤ gronwallBound 0 ε ε (s - 0) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le (f' := fun s => prop A s * A s)
      (fun s _ => ((hasDerivAt_prop hA s).sub_const 1).continuousAt.continuousWithinAt)
      (fun s _ => ((hasDerivAt_prop hA s).sub_const 1).hasDerivWithinAt) ?_ ?_
    · rw [prop_zero, sub_self, norm_zero]
    · intro s hs
      have h1 := h s ⟨hs.1, hs.2.le⟩
      have h2 : prop A s * A s = (prop A s - 1) * A s + A s := by
        rw [Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
      change ‖prop A s * A s‖ ≤ _
      rw [h2]
      calc ‖(prop A s - 1) * A s + A s‖ ≤ ‖prop A s - 1‖ * ‖A s‖ + ‖A s‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
        _ ≤ ‖prop A s - 1‖ * ε + ε := by gcongr
        _ = ε * ‖prop A s - 1‖ + ε := by ring
  have h1 := hg 1 ⟨zero_le_one, le_rfl⟩
  rcases eq_or_lt_of_le hε with h0 | h0
  · rw [← h0] at h1 ⊢
    simpa [gronwallBound_K0] using h1
  · rw [gronwallBound_of_K_ne_0 h0.ne'] at h1
    simpa [div_self h0.ne'] using h1

theorem norm_propInv_sub_one_le {A : ℝ → Matrix n n ℂ} (hA : Continuous A) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖A s‖ ≤ ε) : ‖propInv A 1 - 1‖ ≤ Real.exp ε - 1 := by
  have e : propInv A 1 - 1 = (prop (fun s => -(A s)ᵀ) 1 - 1)ᵀ := by
    rw [propInv, transpose_sub, transpose_one]
  rw [e, norm_transpose]
  exact norm_prop_sub_one_le hA.matrix_transpose.neg hε fun s hs => by
    rw [norm_neg, norm_transpose]; exact h s hs

/-! ### One restoration -/

/-- The generator of a step with real-time Hamiltonian `K + w P` and slope `P`. -/
def stepGen (ν : ℝ → ℂ) (K P : Matrix n n ℂ) (w : ℝ) : Matrix n n ℂ := flowGen ν (K + (w : ℂ) • P) P

theorem continuous_stepGen {ν : ℝ → ℂ} (hν : RapidKernel ν) {K P : Matrix n n ℂ} (hK : K.IsHermitian)
    (hP : P.IsHermitian) : Continuous (stepGen ν K P) := continuous_flowGen_path hν.flow hK hP

/-- The unitary factor of a restoration. -/
def stepU (K P : Matrix n n ℂ) : Matrix n n ℂ := prop (stepGen Kernel.nuA K P) 1

/-- The right factor of a restoration. -/
def stepV (K P : Matrix n n ℂ) : Matrix n n ℂ := prop (stepGen Kernel.nuF K P) 1

/-- The inverse of the right factor. -/
def stepVi (K P : Matrix n n ℂ) : Matrix n n ℂ := propInv (stepGen Kernel.nuF K P) 1

section Step
variable {K P : Matrix n n ℂ} (hK : K.IsHermitian) (hP : P.IsHermitian)
include hK hP

theorem stepU_mem_unitary : stepU K P ∈ unitary (Matrix n n ℂ) :=
  prop_mem_unitary (continuous_stepGen rapid_A hK hP)
    (fun w => flowGen_A_skew (isHermitian_path hK hP w) hP) 1

/-- One restoration, Eq. (89): `U e^{-(K+P)/2} = e^{-K/2} V`. -/
theorem step_relation : stepU K P * gibbsRoot (K + P) = gibbsRoot K * stepV K P := by
  have h := (exact_flow hK hP 1).2
  rwa [Complex.ofReal_one, one_smul] at h

theorem stepV_mul_stepVi : stepV K P * stepVi K P = 1 :=
  prop_mul_propInv (continuous_stepGen rapid_F hK hP) 1

theorem stepVi_mul_stepV : stepVi K P * stepV K P = 1 :=
  propInv_mul_prop (continuous_stepGen rapid_F hK hP) 1

theorem norm_stepV_le : ‖stepV K P‖ ≤ Real.exp (flowConst * ‖P‖) := by
  have h := norm_prop_le (continuous_stepGen rapid_F hK hP)
    (M := flowConst * ‖P‖) (T := 1) (mul_nonneg flowConst_nonneg (norm_nonneg _))
    (fun s _ => norm_flowGen_le_const rapid_F (isHermitian_path hK hP s) P) (t := 1) (by simp)
  simpa [stepV] using h

theorem norm_stepVi_le : ‖stepVi K P‖ ≤ Real.exp (flowConst * ‖P‖) := by
  have h := norm_propInv_le (continuous_stepGen rapid_F hK hP)
    (M := flowConst * ‖P‖) (T := 1) (mul_nonneg flowConst_nonneg (norm_nonneg _))
    (fun s _ => norm_flowGen_le_const rapid_F (isHermitian_path hK hP s) P) (t := 1) (by simp)
  simpa [stepVi] using h

end Step

/-! ### Lists of restorations -/

/-- The product of the unitary factors of a list of steps `(K, P)`. -/
def flowU (l : List (Matrix n n ℂ × Matrix n n ℂ)) : Matrix n n ℂ := (l.map fun s => stepU s.1 s.2).prod

/-- The product of the right factors of a list of steps `(K, P)`. -/
def flowV (l : List (Matrix n n ℂ × Matrix n n ℂ)) : Matrix n n ℂ := (l.map fun s => stepV s.1 s.2).prod

/-- The inverse of `flowV`. -/
def flowVi (l : List (Matrix n n ℂ × Matrix n n ℂ)) : Matrix n n ℂ :=
  (l.reverse.map fun s => stepVi s.1 s.2).prod

/-- The steps with their exact Hamiltonians, when the terms `Ps` are restored in order. -/
def exactSteps (K₀ : Matrix n n ℂ) : List (Matrix n n ℂ) → List (Matrix n n ℂ × Matrix n n ℂ)
  | [] => []
  | P :: Ps => (K₀, P) :: exactSteps (K₀ + P) Ps

@[simp] theorem flowU_nil : flowU ([] : List (Matrix n n ℂ × Matrix n n ℂ)) = 1 := rfl
@[simp] theorem flowV_nil : flowV ([] : List (Matrix n n ℂ × Matrix n n ℂ)) = 1 := rfl
@[simp] theorem flowVi_nil : flowVi ([] : List (Matrix n n ℂ × Matrix n n ℂ)) = 1 := rfl

theorem flowU_cons (s : Matrix n n ℂ × Matrix n n ℂ) (l : List (Matrix n n ℂ × Matrix n n ℂ)) :
    flowU (s :: l) = stepU s.1 s.2 * flowU l := by simp [flowU]

theorem flowV_cons (s : Matrix n n ℂ × Matrix n n ℂ) (l : List (Matrix n n ℂ × Matrix n n ℂ)) :
    flowV (s :: l) = stepV s.1 s.2 * flowV l := by simp [flowV]

theorem flowVi_cons (s : Matrix n n ℂ × Matrix n n ℂ) (l : List (Matrix n n ℂ × Matrix n n ℂ)) :
    flowVi (s :: l) = flowVi l * stepVi s.1 s.2 := by simp [flowVi]

/-- All Hamiltonians and slopes of a list are Hermitian. -/
def HermitianSteps (l : List (Matrix n n ℂ × Matrix n n ℂ)) : Prop :=
  ∀ s ∈ l, s.1.IsHermitian ∧ s.2.IsHermitian

theorem flowU_mem_unitary {l : List (Matrix n n ℂ × Matrix n n ℂ)} (h : HermitianSteps l) :
    flowU l ∈ unitary (Matrix n n ℂ) := by
  induction l with
  | nil => exact one_mem _
  | cons s l ih =>
    rw [flowU_cons]
    exact mul_mem (stepU_mem_unitary (h s (by simp)).1 (h s (by simp)).2)
      (ih fun t ht => h t (by simp [ht]))

theorem flowV_mul_flowVi {l : List (Matrix n n ℂ × Matrix n n ℂ)} (h : HermitianSteps l) :
    flowV l * flowVi l = 1 := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [flowV_cons, flowVi_cons]
    calc stepV s.1 s.2 * flowV l * (flowVi l * stepVi s.1 s.2)
        = stepV s.1 s.2 * (flowV l * flowVi l) * stepVi s.1 s.2 := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [ih fun t ht => h t (by simp [ht]), Matrix.mul_one,
            stepV_mul_stepVi (h s (by simp)).1 (h s (by simp)).2]

theorem flowVi_mul_flowV {l : List (Matrix n n ℂ × Matrix n n ℂ)} (h : HermitianSteps l) :
    flowVi l * flowV l = 1 := mul_eq_one_comm.mp (flowV_mul_flowVi h)

theorem exactSteps_hermitian {K₀ : Matrix n n ℂ} (hK : K₀.IsHermitian) {Ps : List (Matrix n n ℂ)}
    (hP : ∀ P ∈ Ps, P.IsHermitian) : HermitianSteps (exactSteps K₀ Ps) := by
  induction Ps generalizing K₀ with
  | nil => intro s hs; simp [exactSteps] at hs
  | cons P Ps ih =>
    intro s hs
    simp only [exactSteps, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨hK, hP P (by simp)⟩
    · exact ih (hK.add (hP P (by simp))) (fun Q hQ => hP Q (by simp [hQ])) s hs

/-- **Eq. (89) for a list of restorations.** `U e^{-(K₀ + ∑ P)/2} = e^{-K₀/2} V`. -/
theorem exact_product {K₀ : Matrix n n ℂ} (hK : K₀.IsHermitian) {Ps : List (Matrix n n ℂ)}
    (hP : ∀ P ∈ Ps, P.IsHermitian) :
    flowU (exactSteps K₀ Ps) * gibbsRoot (K₀ + Ps.sum) = gibbsRoot K₀ * flowV (exactSteps K₀ Ps) := by
  induction Ps generalizing K₀ with
  | nil => simp [exactSteps]
  | cons P Ps ih =>
    have h1 := ih (hK.add (hP P (by simp))) (fun Q hQ => hP Q (by simp [hQ]))
    have h2 := step_relation hK (hP P (by simp))
    rw [exactSteps, flowU_cons, flowV_cons, List.sum_cons, ← add_assoc, Matrix.mul_assoc, h1,
      ← Matrix.mul_assoc, h2, Matrix.mul_assoc]

/-! ### Comparing two lists of propagators, Eq. (250) -/

/-- The product of the propagators over unit intervals. -/
def propList (l : List (ℝ → Matrix n n ℂ)) : Matrix n n ℂ := (l.map fun A => prop A 1).prod

/-- Its inverse. -/
def propListInv (l : List (ℝ → Matrix n n ℂ)) : Matrix n n ℂ := (l.reverse.map fun A => propInv A 1).prod

theorem propList_mul_inv {l : List (ℝ → Matrix n n ℂ)} (h : ∀ A ∈ l, Continuous A) :
    propList l * propListInv l = 1 := by
  induction l with
  | nil => simp [propList, propListInv]
  | cons A l ih =>
    have e1 : propList (A :: l) = prop A 1 * propList l := by simp [propList]
    have e2 : propListInv (A :: l) = propListInv l * propInv A 1 := by simp [propListInv]
    rw [e1, e2]
    calc prop A 1 * propList l * (propListInv l * propInv A 1)
        = prop A 1 * (propList l * propListInv l) * propInv A 1 := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [ih fun B hB => h B (by simp [hB]), Matrix.mul_one, prop_mul_propInv (h A (by simp))]

/-- The generator of the ratio of two propagators, seen after the similarity by the remaining
restricted propagator and by `M`. -/
def ratioGen (A B : ℝ → Matrix n n ℂ) (M Mi : Matrix n n ℂ) (w : ℝ) : Matrix n n ℂ :=
  Mi * (propInv B 1 * prop B w) * (A w - B w) * (propInv B w * prop B 1) * M

theorem continuous_ratioGen {A B : ℝ → Matrix n n ℂ} (hA : Continuous A) (hB : Continuous B)
    (M Mi : Matrix n n ℂ) : Continuous (ratioGen A B M Mi) := by
  have hcp : Continuous (prop B) := continuous_prop hB
  have hci : Continuous (propInv B) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_propInv hB t).continuousAt
  exact (((continuous_const.mul (continuous_const.mul hcp)).mul (hA.sub hB)).mul
    (hci.mul continuous_const)).mul continuous_const

/-- The ratio of two propagators is itself a propagator. -/
theorem interval_ratio {A B : ℝ → Matrix n n ℂ} (hA : Continuous A) (hB : Continuous B)
    {M Mi : Matrix n n ℂ} (hM : M * Mi = 1) :
    Mi * (propInv A 1 * prop B 1) * M = propInv (ratioGen A B M Mi) 1 ∧
      Mi * (propInv B 1 * prop A 1) * M = prop (ratioGen A B M Mi) 1 := by
  have hM' : Mi * M = 1 := mul_eq_one_comm.mp hM
  set D : ℝ → Matrix n n ℂ := ratioGen A B M Mi with hD
  have hDc : Continuous D := continuous_ratioGen hA hB M Mi
  -- `Z(w) = M⁻¹ B(1)⁻¹ A(w) B(w)⁻¹ B(1) M` solves `Z' = Z D`
  have hZ : ∀ w, HasDerivAt (fun w => Mi * (propInv B 1 * (prop A w * propInv B w) * prop B 1) * M)
      ((Mi * (propInv B 1 * (prop A w * propInv B w) * prop B 1) * M) * D w) w := by
    intro w
    have h1 := (hasDerivAt_prop hA w).mul (hasDerivAt_propInv hB w)
    have e1 : prop A w * A w * propInv B w + prop A w * -(B w * propInv B w) =
        prop A w * (A w - B w) * propInv B w := by
      rw [Matrix.mul_neg, Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]; abel
    rw [e1] at h1
    have h2 := (((h1.const_mul (propInv B 1)).mul_const (prop B 1)).const_mul Mi).mul_const M
    convert h2 using 1
    have e2 : prop B 1 * (M * (Mi * (propInv B 1 * prop B w))) = prop B w := by
      rw [← Matrix.mul_assoc M, hM, Matrix.one_mul, ← Matrix.mul_assoc, prop_mul_propInv hB,
        Matrix.one_mul]
    calc Mi * (propInv B 1 * (prop A w * propInv B w) * prop B 1) * M * D w
        = Mi * propInv B 1 * prop A w * (propInv B w *
            (prop B 1 * (M * (Mi * (propInv B 1 * prop B w))))) * (A w - B w) *
            propInv B w * prop B 1 * M := by rw [hD, ratioGen]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [e2, propInv_mul_prop hB, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h0 := prop_unique hDc hZ 1
  have e0 : Mi * (propInv B 1 * (prop A 0 * propInv B 0) * prop B 1) * M = 1 := by
    rw [prop_zero, propInv_zero, Matrix.mul_one, Matrix.mul_one, propInv_mul_prop hB, Matrix.mul_one, hM']
  have e1 : Mi * (propInv B 1 * (prop A 1 * propInv B 1) * prop B 1) * M =
      Mi * (propInv B 1 * prop A 1) * M := by
    have : propInv B 1 * (prop A 1 * propInv B 1) * prop B 1 = propInv B 1 * prop A 1 := by
      calc propInv B 1 * (prop A 1 * propInv B 1) * prop B 1
          = propInv B 1 * prop A 1 * (propInv B 1 * prop B 1) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [propInv_mul_prop hB, Matrix.mul_one]
    rw [this]
  rw [e0, Matrix.one_mul, e1] at h0
  -- the inverse of `Z(1)` is the inverse propagator
  refine ⟨?_, h0⟩
  have h4 : Mi * (propInv B 1 * prop A 1) * M * (Mi * (propInv A 1 * prop B 1) * M) = 1 := by
    calc Mi * (propInv B 1 * prop A 1) * M * (Mi * (propInv A 1 * prop B 1) * M)
        = Mi * (propInv B 1 * (prop A 1 * ((M * Mi) * propInv A 1)) * prop B 1) * M := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hM, Matrix.one_mul, prop_mul_propInv hA, Matrix.mul_one, propInv_mul_prop hB,
            Matrix.mul_one, hM']
  rw [h0] at h4
  calc Mi * (propInv A 1 * prop B 1) * M
      = (propInv D 1 * prop D 1) * (Mi * (propInv A 1 * prop B 1) * M) := by
        rw [propInv_mul_prop hDc, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h4, Matrix.mul_one]

/-- One interval: if the difference of two generators is small after the similarity by the remaining
restricted propagator and by `M`, then the two propagators agree up to a small relative change. -/
theorem interval_compare {A B : ℝ → Matrix n n ℂ} (hA : Continuous A) (hB : Continuous B)
    {M Mi : Matrix n n ℂ} (hM : M * Mi = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ w ∈ Set.Icc (0 : ℝ) 1, ‖Mi * (propInv B 1 * prop B w) * (A w - B w) *
      (propInv B w * prop B 1) * M‖ ≤ ε) :
    ‖Mi * (propInv A 1 * prop B 1) * M - 1‖ ≤ Real.exp ε - 1 ∧
      ‖Mi * (propInv B 1 * prop A 1) * M - 1‖ ≤ Real.exp ε - 1 := by
  obtain ⟨h1, h2⟩ := interval_ratio hA hB hM
  have hDc := continuous_ratioGen hA hB M Mi
  exact ⟨by rw [h1]; exact norm_propInv_sub_one_le hDc hε h,
    by rw [h2]; exact norm_prop_sub_one_le hDc hε h⟩

theorem norm_mul_sub_one_le {A B : Matrix n n ℂ} {a b : ℝ} (ha : ‖A - 1‖ ≤ Real.exp a - 1)
    (hb : ‖B - 1‖ ≤ Real.exp b - 1) : ‖A * B - 1‖ ≤ Real.exp (a + b) - 1 := by
  have e : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
  have h0 := (norm_nonneg _).trans ha
  have h1 := (norm_nonneg _).trans hb
  rw [e, Real.exp_add]
  calc ‖(A - 1) * (B - 1) + (A - 1) + (B - 1)‖ ≤ ‖A - 1‖ * ‖B - 1‖ + ‖A - 1‖ + ‖B - 1‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_mul_le _ _) le_rfl)) le_rfl)
    _ ≤ (Real.exp a - 1) * (Real.exp b - 1) + (Real.exp a - 1) + (Real.exp b - 1) := by gcongr
    _ = _ := by ring

/-- **Eq. (250) for a whole schedule.** `l` lists pairs of generators, exact and restricted. Move a
junction between the exact prefix and the restricted suffix along the schedule. If at each position the
difference of the two generators is at most `ε` after the similarity by the restricted suffix and by
`G`, then the exact and the restricted products agree up to a relative change of size `e^{Nε} - 1`,
after the similarity by `G`. The same holds for the inverse ratio. -/
theorem propagator_compare (l : List ((ℝ → Matrix n n ℂ) × (ℝ → Matrix n n ℂ)))
    (hc : ∀ s ∈ l, Continuous s.1 ∧ Continuous s.2) {G Gi : Matrix n n ℂ} (hG : G * Gi = 1) {ε : ℝ}
    (hε : 0 ≤ ε)
    (h : ∀ (l₁ : List ((ℝ → Matrix n n ℂ) × (ℝ → Matrix n n ℂ)))
      (s : (ℝ → Matrix n n ℂ) × (ℝ → Matrix n n ℂ)) (l₂ : List _), l = l₁ ++ s :: l₂ →
      ∀ w ∈ Set.Icc (0 : ℝ) 1,
      ‖Gi * propListInv (l₂.map Prod.snd) * (propInv s.2 1 * prop s.2 w) * (s.1 w - s.2 w) *
        (propInv s.2 w * prop s.2 1) * (propList (l₂.map Prod.snd) * G)‖ ≤ ε) :
    ‖Gi * (propListInv (l.map Prod.fst) * propList (l.map Prod.snd)) * G - 1‖ ≤
        Real.exp (l.length * ε) - 1 ∧
      ‖Gi * (propListInv (l.map Prod.snd) * propList (l.map Prod.fst)) * G - 1‖ ≤
        Real.exp (l.length * ε) - 1 := by
  have hG' : Gi * G = 1 := mul_eq_one_comm.mp hG
  induction l with
  | nil => simp [propList, propListInv, hG']
  | cons s l ih =>
    have hs := hc s (by simp)
    have hcl : ∀ t ∈ l, Continuous t.1 ∧ Continuous t.2 := fun t ht => hc t (by simp [ht])
    obtain ⟨i1, i2⟩ := ih hcl fun l₁ t l₂ e => h (s :: l₁) t l₂ (by rw [e]; rfl)
    have hB : propList (l.map Prod.snd) * propListInv (l.map Prod.snd) = 1 :=
      propList_mul_inv fun B hB => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hB; exact (hcl t ht).2
    have hB' := mul_eq_one_comm.mp hB
    have hM : propList (l.map Prod.snd) * G * (Gi * propListInv (l.map Prod.snd)) = 1 := by
      calc _ = propList (l.map Prod.snd) * (G * Gi) * propListInv (l.map Prod.snd) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hG, Matrix.mul_one, hB]
    obtain ⟨j1, j2⟩ := interval_compare hs.1 hs.2 hM hε (h [] s l rfl)
    have c1 : propListInv ((s :: l).map Prod.fst) = propListInv (l.map Prod.fst) * propInv s.1 1 := by
      simp [propListInv]
    have c2 : propList ((s :: l).map Prod.snd) = prop s.2 1 * propList (l.map Prod.snd) := by
      simp [propList]
    have c3 : propListInv ((s :: l).map Prod.snd) = propListInv (l.map Prod.snd) * propInv s.2 1 := by
      simp [propListInv]
    have c4 : propList ((s :: l).map Prod.fst) = prop s.1 1 * propList (l.map Prod.fst) := by
      simp [propList]
    set PB := propList (l.map Prod.snd)
    set PBi := propListInv (l.map Prod.snd)
    set PA := propList (l.map Prod.fst)
    set PAi := propListInv (l.map Prod.fst)
    have hlen : ((s :: l).length : ℝ) * ε = l.length * ε + ε := by
      rw [List.length_cons]; push_cast; ring
    constructor
    · have e : Gi * (propListInv ((s :: l).map Prod.fst) * propList ((s :: l).map Prod.snd)) * G =
          (Gi * (PAi * PB) * G) * (Gi * PBi * (propInv s.1 1 * prop s.2 1) * (PB * G)) := by
        rw [c1, c2]
        calc Gi * (PAi * propInv s.1 1 * (prop s.2 1 * PB)) * G
            = Gi * PAi * ((PB * PBi) * (propInv s.1 1 * prop s.2 1)) * PB * G := by
              rw [hB, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = Gi * PAi * (PB * ((G * Gi) * PBi) * (propInv s.1 1 * prop s.2 1)) * PB * G := by
              rw [hG, Matrix.one_mul]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [e, hlen]
      exact norm_mul_sub_one_le i1 j1
    · have e : Gi * (propListInv ((s :: l).map Prod.snd) * propList ((s :: l).map Prod.fst)) * G =
          (Gi * PBi * (propInv s.2 1 * prop s.1 1) * (PB * G)) * (Gi * (PBi * PA) * G) := by
        rw [c3, c4]
        calc Gi * (PBi * propInv s.2 1 * (prop s.1 1 * PA)) * G
            = Gi * PBi * (propInv s.2 1 * prop s.1 1) * ((PB * PBi) * PA) * G := by
              rw [hB, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = Gi * PBi * (propInv s.2 1 * prop s.1 1) * (PB * ((G * Gi) * PBi) * PA) * G := by
              rw [hG, Matrix.one_mul]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [e, hlen, add_comm]
      exact norm_mul_sub_one_le j2 i2

/-! ### Supports -/

section Support
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {Z : Finset V}

/-- The normalized partial trace over the complement, as a continuous linear map. -/
def expectL (Z : Finset V) : Op V q →L[ℂ] Op V q := LinearMap.toContinuousLinearMap (expect Z)

theorem expectL_apply (Z : Finset V) (A : Op V q) : expectL Z A = expect Z A := rfl

/-- The same map over the real numbers, used to differentiate in a real parameter. -/
def expectR (Z : Finset V) : Op V q →L[ℝ] Op V q :=
  LinearMap.toContinuousLinearMap
    ((expect Z).toAddMonoidHom.toRealLinearMap (expectL Z).continuous).toLinearMap

theorem expectR_apply (Z : Finset V) (A : Op V q) : expectR Z A = expect Z A := rfl

theorem supportedOn_flowGen {ν : ℝ → ℂ} (hν : RapidKernel ν) {K P : Op V q} (hK : K.IsHermitian)
    (hKZ : SupportedOn Z K) (hPZ : SupportedOn Z P) : SupportedOn Z (flowGen ν K P) := by
  have he : ∀ t, SupportedOn Z (evo K t P) := fun t =>
    ((hKZ.smul _).exp.mul hPZ).mul (hKZ.smul _).exp
  have ht : ∀ u, SupportedOn Z (timeInt K P u) := by
    intro u
    have hi : IntervalIntegrable (fun t => evo K t P) volume 0 u :=
      (continuous_evo K P).intervalIntegrable 0 u
    have h1 : expectL Zᶜ (timeInt K P u) = timeInt K P u := by
      rw [timeInt, ← (expectL Zᶜ).intervalIntegral_comp_comm hi]
      exact intervalIntegral.integral_congr fun t _ => expect_compl_eq_self (he t)
    rw [← h1]; exact supportedOn_expect_compl Z _
  refine SupportedOn.smul _ ?_
  have h1 : expectL Zᶜ (∫ u : ℝ, ν u • timeInt K P u) = ∫ u : ℝ, ν u • timeInt K P u := by
    rw [← (expectL Zᶜ).integral_comp_comm (integrable_flow hν.flow hK P)]
    exact integral_congr_ae (Eventually.of_forall fun u => expect_compl_eq_self ((ht u).smul _))
  rw [← h1]; exact supportedOn_expect_compl Z _

/-- A propagator with generators supported on `Z` is supported on `Z`. -/
theorem supportedOn_prop {A : ℝ → Op V q} (hA : Continuous A) (h : ∀ w, SupportedOn Z (A w)) (t : ℝ) :
    SupportedOn Z (prop A t) := by
  have hY : ∀ s, HasDerivAt (fun s => expect Zᶜ (prop A s)) (expect Zᶜ (prop A s) * A s) s := by
    intro s
    have h1 := (expectR (q := q) Zᶜ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prop hA s)
    have e : expect Zᶜ (prop A s * A s) = expect Zᶜ (prop A s) * A s :=
      expect_mul_right _ (by rw [compl_compl]; exact h s)
    rw [← e]
    exact h1
  have h1 := prop_unique hA hY t
  rw [prop_zero, expect_one, Matrix.one_mul] at h1
  rw [← h1]; exact supportedOn_expect_compl Z _

theorem supportedOn_step {ν : ℝ → ℂ} (hν : RapidKernel ν) {K P : Op V q} (hK : K.IsHermitian)
    (hP : P.IsHermitian) (hKZ : SupportedOn Z K) (hPZ : SupportedOn Z P) (t : ℝ) :
    SupportedOn Z (prop (stepGen ν K P) t) :=
  supportedOn_prop (continuous_stepGen hν hK hP) (fun w => supportedOn_flowGen hν
    (isHermitian_path hK hP w) (hKZ.add (hPZ.smul _)) hPZ) t

theorem supportedOn_stepU {K P : Op V q} (hK : K.IsHermitian) (hP : P.IsHermitian)
    (hKZ : SupportedOn Z K) (hPZ : SupportedOn Z P) : SupportedOn Z (stepU K P) :=
  supportedOn_step rapid_A hK hP hKZ hPZ 1

theorem supportedOn_stepV {K P : Op V q} (hK : K.IsHermitian) (hP : P.IsHermitian)
    (hKZ : SupportedOn Z K) (hPZ : SupportedOn Z P) : SupportedOn Z (stepV K P) :=
  supportedOn_step rapid_F hK hP hKZ hPZ 1

theorem supportedOn_stepVi {K P : Op V q} (hK : K.IsHermitian) (hP : P.IsHermitian)
    (hKZ : SupportedOn Z K) (hPZ : SupportedOn Z P) : SupportedOn Z (stepVi K P) :=
  (supportedOn_stepV hK hP hKZ hPZ).of_mul_eq_one (stepV_mul_stepVi hK hP)

end Support

end GibbsDepth
