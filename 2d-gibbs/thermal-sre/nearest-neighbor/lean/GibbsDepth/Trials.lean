import GibbsDepth.ThermalAux
import GibbsDepth.Registers

/-!
# Section 14.2: detaching small squares by repeated trials

Write `Z(K) = Tr e^{-K}` (`partFn`). At a candidate position one wants to delete the terms `V₀` that cross
the boundary of a small square. A trial replaces `Z(K)` by two positive terms, a success
`t Z(K - V₀)` and a failure `Z(K + t T₀)`, where the positive test `T₀` depends only on the terms near the
square. The candidates at a mark are tried in order until the first success.

* `exact_test`: `Tr e^{-(K - V₀)} = Tr e^{-K} W⁻¹ W⁻†` for the right propagator `W` of Section 7 that restores
  `V₀`. The test `W⁻¹ W⁻†` is `cutTest K V₀`.
* `CutData.cut_test`, `Interaction.cut_test`: Eq. (342). The test built from the terms inside a region `Λ`
  is positive, supported on `Λ`, of norm at most `e^{C v}`, and represents the deletion up to the relative
  error `e^{-c s log s}`. The rest of the Hamiltonian is arbitrary off `Λ`. The same estimate for a restored
  boundary, Eq. (372), is `CutData.restored_test`.
* `one_trial`, `trial_success`: Eqs. (343)-(345). The upper bound is the Golden-Thompson inequality, so the
  constant is `1/2` and no bound on `t ‖T₀‖` is needed.
* `abs_sum_trials_sub_le_trialError`, `start_ge_of_done`: the bookkeeping for lists of trials at many marks,
  for real functions on the configurations. The success at a candidate can be a positive combination of
  several terms, and the failure can have a coefficient, as in Section 15.2.
* `pressure_ge_of_trials`, `pressure_ge_of_tests`: the comparison of two pressures by trials.
* `Interaction.SquareTrials.pressure_ge`: the result of Section 14.2 on the torus, with the parameters of
  Eq. (346). It combines all of the above.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Partition functions -/

section Matrices
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The partition function `Z(K) = Tr e^{-K}`. The pressure `Reg.pressure K` is its logarithm. -/
def partFn (K : Matrix n n ℂ) : ℝ := (NormedSpace.exp (-K)).trace.re

namespace Trials

theorem exp_neg_posDef {K : Matrix n n ℂ} (hK : K.IsHermitian) : (NormedSpace.exp (-K)).PosDef := by
  rw [Reg.exp_neg_eq hK]; exact CkgGap.hermFn_posDef_exp hK.neg

theorem trace_exp_neg {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    (NormedSpace.exp (-K)).trace = (partFn K : ℂ) := by
  rw [partFn, Reg.trace_exp_neg hK, Complex.ofReal_re]

theorem partFn_nonneg {K : Matrix n n ℂ} (hK : K.IsHermitian) : 0 ≤ partFn K :=
  (Complex.nonneg_iff.mp (exp_neg_posDef hK).posSemidef.trace_nonneg).1

theorem partFn_pos [Nonempty n] {K : Matrix n n ℂ} (hK : K.IsHermitian) : 0 < partFn K :=
  (Complex.lt_def.mp (exp_neg_posDef hK).trace_pos).1

theorem exp_pressure [Nonempty n] {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    Real.exp (Reg.pressure K) = partFn K := Real.exp_log (partFn_pos hK)

/-- A trace against a Gibbs weight is bounded by the operator norm. -/
theorem abs_trace_exp_mul_le {K : Matrix n n ℂ} (hK : K.IsHermitian) (A : Matrix n n ℂ) :
    |(NormedSpace.exp (-K) * A).trace.re| ≤ ‖A‖ * partFn K := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [trace_mul_comm]
  refine (CkgGap.norm_trace_mul_le_opNorm_mul_trNorm A _).trans_eq ?_
  rw [CkgGap.trNorm_of_posSemidef (exp_neg_posDef hK).posSemidef]
  rfl

/-- The trace of a Gibbs weight against a positive matrix is nonnegative. -/
theorem trace_exp_mul_nonneg {K : Matrix n n ℂ} (hK : K.IsHermitian) {A : Matrix n n ℂ}
    (hA : A.PosSemidef) : 0 ≤ (NormedSpace.exp (-K) * A).trace.re := by
  have h := hA.mul_mul_conjTranspose_same (gibbsRoot K)
  have e : (NormedSpace.exp (-K) * A).trace = (gibbsRoot K * A * (gibbsRoot K)ᴴ).trace := by
    rw [Restoration.gibbsRoot_isHermitian hK, ← Restoration.gibbsRoot_mul_self, Matrix.mul_assoc,
      trace_mul_comm]
  rw [e]
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

omit [Fintype n] [DecidableEq n] in
theorem isHermitian_real_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) :
    ((t : ℂ) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

end Trials

open Trials

/-! ### The exact test -/

/-- The test `W⁻¹ W⁻†` of Section 14.2. Here `W` is the right propagator of Section 7 that restores `V₀`
linearly, from `K - V₀` to `K`. -/
def cutTest (K V₀ : Matrix n n ℂ) : Matrix n n ℂ := stepVi (K - V₀) V₀ * (stepVi (K - V₀) V₀)ᴴ

theorem cutTest_posSemidef (K V₀ : Matrix n n ℂ) : (cutTest K V₀).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

/-- The Gibbs weight after the deletion is similar to the original one, `e^{-(K - V₀)} = W⁻† e^{-K} W⁻¹`. -/
theorem exp_cut_eq {K V₀ : Matrix n n ℂ} (hK : K.IsHermitian) (hV : V₀.IsHermitian) :
    NormedSpace.exp (-(K - V₀)) =
      (stepVi (K - V₀) V₀)ᴴ * NormedSpace.exp (-K) * stepVi (K - V₀) V₀ := by
  have hC : (K - V₀).IsHermitian := hK.sub hV
  have h := step_relation hC hV
  rw [sub_add_cancel] at h
  set U := stepU (K - V₀) V₀
  set W := stepV (K - V₀) V₀
  set Wi := stepVi (K - V₀) V₀
  have hU : Uᴴ * U = 1 := (Unitary.mem_iff.mp (stepU_mem_unitary hC hV)).1
  have hW : W * Wi = 1 := stepV_mul_stepVi hC hV
  have e : gibbsRoot (K - V₀) = U * gibbsRoot K * Wi := by
    rw [h, Matrix.mul_assoc, hW, Matrix.mul_one]
  have h1 := Restoration.gibbsRoot_isHermitian hC
  have h2 := Restoration.gibbsRoot_isHermitian hK
  rw [← Restoration.gibbsRoot_mul_self (K - V₀), ← Restoration.gibbsRoot_mul_self K]
  nth_rewrite 1 [← h1]
  rw [e, conjTranspose_mul, conjTranspose_mul, h2]
  calc Wiᴴ * (gibbsRoot K * Uᴴ) * (U * gibbsRoot K * Wi)
      = Wiᴴ * (gibbsRoot K * (Uᴴ * U) * gibbsRoot K) * Wi := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one]

/-- **The exact test, Section 14.2.** Let `W` be the right propagator of the flow of Section 7 that
restores `V₀`, from `K - V₀` to `K`. Then `Tr e^{-(K - V₀)} = Tr e^{-K} W⁻¹ W⁻†`. -/
theorem exact_test {K V₀ : Matrix n n ℂ} (hK : K.IsHermitian) (hV : V₀.IsHermitian) :
    (NormedSpace.exp (-(K - V₀))).trace = (NormedSpace.exp (-K) * cutTest K V₀).trace := by
  rw [exp_cut_eq hK hV, cutTest, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

theorem norm_cutTest_le {K V₀ : Matrix n n ℂ} (hK : K.IsHermitian) (hV : V₀.IsHermitian) {v : ℝ}
    (hv : ‖V₀‖ ≤ v) : ‖cutTest K V₀‖ ≤ Real.exp (2 * flowConst * v) := by
  have h := norm_stepVi_le (hK.sub hV) hV
  have h1 : Real.exp (flowConst * ‖V₀‖) ≤ Real.exp (flowConst * v) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv flowConst_nonneg)
  calc ‖cutTest K V₀‖ ≤ ‖stepVi (K - V₀) V₀‖ * ‖(stepVi (K - V₀) V₀)ᴴ‖ := norm_mul_le _ _
    _ = ‖stepVi (K - V₀) V₀‖ * ‖stepVi (K - V₀) V₀‖ := by rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ Real.exp (flowConst * v) * Real.exp (flowConst * v) :=
        mul_le_mul (h.trans h1) (h.trans h1) (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-! ### Two tests with close generators -/

namespace Trials

/-- The ratio of two right propagators whose generators differ by `δ`. -/
theorem norm_ratio_sub_one_le {K K' V₀ : Matrix n n ℂ} (hK : K.IsHermitian) (hK' : K'.IsHermitian)
    (hV : V₀.IsHermitian) {v δ : ℝ} (hv : ‖V₀‖ ≤ v) (hδ : 0 ≤ δ)
    (h : ∀ w ∈ Set.Icc (0 : ℝ) 1, ‖stepGen Kernel.nuF (K - V₀) V₀ w -
      stepGen Kernel.nuF (K' - V₀) V₀ w‖ ≤ δ)
    (hy : Real.exp (4 * (flowConst * v)) * δ ≤ 1) :
    ‖stepVi (K - V₀) V₀ * stepV (K' - V₀) V₀ - 1‖ ≤ 2 * (Real.exp (4 * (flowConst * v)) * δ) := by
  have hC' := hK'.sub hV
  have hy0 : 0 ≤ Real.exp (4 * (flowConst * v)) * δ := by positivity
  have hr := (Restoration.ratio_sub_one_le (MatNorm.op n) (continuous_stepGen rapid_F (hK.sub hV) hV)
    (continuous_stepGen rapid_F hC' hV) (M := flowConst * v) (fun w _ =>
      (norm_flowGen_le_const rapid_F (isHermitian_path hC' hV w) V₀).trans
        (mul_le_mul_of_nonneg_left hv flowConst_nonneg)) hδ h).2
  rw [MatNorm.op_apply] at hr
  refine hr.trans ((le_abs_self _).trans ?_)
  have h1 := Real.abs_exp_sub_one_le (x := Real.exp (4 * (flowConst * v)) * δ)
    (by rwa [abs_of_nonneg hy0])
  rwa [abs_of_nonneg hy0] at h1

/-- A similarity close to the identity. -/
theorem norm_conj_sub_le {E T : Matrix n n ℂ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hE : ‖E‖ ≤ 2 * y) :
    ‖(1 + E) * T * (1 + E)ᴴ - T‖ ≤ 8 * y * ‖T‖ := by
  have e : (1 + E) * T * (1 + E)ᴴ - T = E * T + T * Eᴴ + E * T * Eᴴ := by
    rw [conjTranspose_add, conjTranspose_one]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hEh : ‖Eᴴ‖ = ‖E‖ := Matrix.l2_opNorm_conjTranspose E
  have hx0 := norm_nonneg E
  have hT0 := norm_nonneg T
  rw [e]
  calc ‖E * T + T * Eᴴ + E * T * Eᴴ‖ ≤ ‖E‖ * ‖T‖ + ‖T‖ * ‖E‖ + ‖E‖ * ‖T‖ * ‖E‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          (norm_mul_le _ _) ((norm_mul_le _ _).trans_eq (by rw [hEh])))) ?_)
        exact (norm_mul_le _ _).trans (by rw [hEh]; gcongr; exact norm_mul_le _ _)
    _ = (2 * ‖E‖ + ‖E‖ * ‖E‖) * ‖T‖ := by ring
    _ ≤ (2 * (2 * y) + 2 * y * (2 * y)) * ‖T‖ := by gcongr
    _ ≤ 8 * y * ‖T‖ := by
        refine mul_le_mul_of_nonneg_right ?_ hT0
        nlinarith

/-- Two tests in terms of the ratio of their propagators. -/
theorem cutTest_eq_conj {K K' V₀ : Matrix n n ℂ} (hK' : K'.IsHermitian) (hV : V₀.IsHermitian) :
    cutTest K V₀ = (1 + (stepVi (K - V₀) V₀ * stepV (K' - V₀) V₀ - 1)) * cutTest K' V₀ *
      (1 + (stepVi (K - V₀) V₀ * stepV (K' - V₀) V₀ - 1))ᴴ := by
  have hY : stepV (K' - V₀) V₀ * stepVi (K' - V₀) V₀ = 1 := stepV_mul_stepVi (hK'.sub hV) hV
  have e : stepVi (K - V₀) V₀ =
      stepVi (K - V₀) V₀ * stepV (K' - V₀) V₀ * stepVi (K' - V₀) V₀ := by
    rw [Matrix.mul_assoc, hY, Matrix.mul_one]
  rw [add_sub_cancel, cutTest, cutTest]
  conv_lhs => rw [e]
  rw [conjTranspose_mul _ (stepVi (K' - V₀) V₀)]
  simp only [Matrix.mul_assoc]

/-- The trace after a restoration, in terms of the ratio of the exact and an approximate propagator. -/
theorem trace_restored_eq {K K' V₀ : Matrix n n ℂ} (hK : K.IsHermitian) (hV : V₀.IsHermitian) :
    (NormedSpace.exp (-(K - V₀)) * (stepV (K' - V₀) V₀ * (stepV (K' - V₀) V₀)ᴴ)).trace =
      (NormedSpace.exp (-K) * ((1 + (stepVi (K - V₀) V₀ * stepV (K' - V₀) V₀ - 1)) * 1 *
        (1 + (stepVi (K - V₀) V₀ * stepV (K' - V₀) V₀ - 1))ᴴ)).trace := by
  rw [exp_cut_eq hK hV, add_sub_cancel, Matrix.mul_one, conjTranspose_mul]
  set Wi := stepVi (K - V₀) V₀
  set Y := stepV (K' - V₀) V₀
  calc (Wiᴴ * NormedSpace.exp (-K) * Wi * (Y * Yᴴ)).trace
      = (Wiᴴ * (NormedSpace.exp (-K) * (Wi * Y * Yᴴ))).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

end Trials

end Matrices

/-! ### One trial, Eqs. (343)-(345) -/

section OneTrial
variable {n : Type*} [Fintype n] [DecidableEq n]
open Trials

namespace Trials

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun y => 1 - y + y ^ 2 / 2 - Real.exp (-y))
      (-1 + y + Real.exp (-y)) (Set.Ici 0) y := by
    intro y _
    have h1 := (((hasDerivAt_id' y).const_sub 1).add (((hasDerivAt_id' y).pow 2).div_const 2)).sub
      ((hasDerivAt_id' y).neg.exp)
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    simp
  have hm : MonotoneOn (fun y => 1 - y + y ^ 2 / 2 - Real.exp (-y)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y hy => ?_
    rw [interior_Ici] at hy
    have h1 := (h y (Set.mem_Ici.mpr (le_of_lt hy))).hasDerivAt (Ici_mem_nhds hy)
    rw [h1.deriv]
    have := Real.add_one_le_exp (-y)
    linarith
  have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [neg_zero, Real.exp_zero] at this
  norm_num at this
  linarith

end Trials

/-- The tangent of the partition function is a lower bound, by convexity of the pressure, Eq. (54). -/
theorem partFn_add_ge {K T : Matrix n n ℂ} (hK : K.IsHermitian) (hT : T.IsHermitian) (t : ℝ) :
    partFn K - t * (NormedSpace.exp (-K) * T).trace.re ≤ partFn (K + (t : ℂ) • T) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [partFn, trace]
  have hK' : (K + (t : ℂ) • T).IsHermitian := hK.add (isHermitian_real_smul hT t)
  have hZ := partFn_pos hK
  have h := Reg.pressure_ge hK hK'
  have e : ((K + (t : ℂ) • T - K) * Reg.gibbsState K).trace.re =
      t * (NormedSpace.exp (-K) * T).trace.re / partFn K := by
    rw [add_sub_cancel_left, Reg.gibbsState, trace_exp_neg hK, Matrix.mul_smul, Matrix.smul_mul,
      trace_smul, trace_smul, trace_mul_comm, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  rw [e] at h
  set x := t * (NormedSpace.exp (-K) * T).trace.re / partFn K with hx
  have h1 := Real.exp_le_exp.mpr h
  rw [exp_pressure hK', sub_eq_add_neg, Real.exp_add, exp_pressure hK] at h1
  have h2 := Real.add_one_le_exp (-x)
  have h3 : partFn K * (1 - x) = partFn K - t * (NormedSpace.exp (-K) * T).trace.re := by
    rw [hx]; field_simp
  rw [← h3]
  refine le_trans (mul_le_mul_of_nonneg_left (by linarith) hZ.le) h1

/-- The second-order upper bound for a positive addition, by the Golden-Thompson inequality. -/
theorem partFn_add_le {K T : Matrix n n ℂ} (hK : K.IsHermitian) (hT : T.PosSemidef) {t : ℝ}
    (ht : 0 ≤ t) : partFn (K + (t : ℂ) • T) ≤
      partFn K - t * (NormedSpace.exp (-K) * T).trace.re + (t * ‖T‖) ^ 2 / 2 * partFn K := by
  have hT' := hT.isHermitian
  set S := NormedSpace.exp (-K) with hS
  -- the positive matrix `1 - t T + t² T² / 2 - e^{-t T}`
  let g : ℝ → ℝ := fun x => 1 - t * x + (t * x) ^ 2 / 2 - Real.exp (-t * x)
  have hD : (CkgGap.hermFn hT' g).PosSemidef := CkgGap.hermFn_posSemidef hT' fun i => by
    have h0 : 0 ≤ t * hT'.eigenvalues i := mul_nonneg ht (hT.eigenvalues_nonneg i)
    have := exp_neg_le_quadratic h0
    simp only [g, neg_mul]
    linarith
  have hneg : (-((t : ℂ) • T)).IsHermitian := (isHermitian_real_smul hT' t).neg
  have hexp : CkgGap.hermFn hneg Real.exp = CkgGap.hermFn hT' fun x => Real.exp (-t * x) := by
    have e : -((t : ℂ) • T) = ((-t : ℝ) : ℂ) • T := by push_cast; rw [neg_smul]
    rw [CkgGap.hermFn_congr hneg (isHermitian_real_smul hT' (-t)) e]
    exact CkgGap.hermFn_smul_real hT' (-t) Real.exp
  have hDe : CkgGap.hermFn hT' g = 1 - (t : ℂ) • T + ((t ^ 2 / 2 : ℝ) : ℂ) • (T * T) -
      CkgGap.hermFn hneg Real.exp := by
    have hid : CkgGap.hermFn hT' id = T := CkgGap.hermFn_eq_spectral hT'
    have hsm : ∀ (c : ℝ) (f : ℝ → ℝ), CkgGap.hermFn hT' (fun x => c * f x) =
        (c : ℂ) • CkgGap.hermFn hT' f := fun c f => by
      rw [← CkgGap.hermFn_mul hT' (fun _ => c) f, CkgGap.hermFn_const, Matrix.smul_mul, Matrix.one_mul]
    have h1 : CkgGap.hermFn hT' (fun _ => 1) = 1 := by
      rw [CkgGap.hermFn_const, Complex.ofReal_one, one_smul]
    have h2 : CkgGap.hermFn hT' (fun x => id x * id x) = T * T := by rw [← CkgGap.hermFn_mul, hid]
    rw [hexp, ← h2, ← hsm]
    nth_rewrite 2 [← hid]
    rw [← hsm, ← h1, ← hermFn_sub, ← CkgGap.hermFn_add, ← hermFn_sub]
    congr 1
    funext x
    simp only [g, id]
    ring
  have hGT := CkgGap.golden_thompson hK.neg hneg
  have e1 : CkgGap.hermFn (hK.neg.add hneg) Real.exp = NormedSpace.exp (-(K + (t : ℂ) • T)) := by
    rw [← CkgGap.hermFn_exp_eq_normedExp, neg_add]
  rw [e1, ← CkgGap.hermFn_exp_eq_normedExp hK.neg, ← hS] at hGT
  have h1 := trace_exp_mul_nonneg hK hD
  rw [hDe, ← hS, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_smul, trace_sub, trace_add, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
    Complex.sub_re, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h1
  have h2 : (S * (T * T)).trace.re ≤ ‖T‖ ^ 2 * partFn K := by
    refine (le_abs_self _).trans ((abs_trace_exp_mul_le hK _).trans ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (partFn_nonneg hK)
  have h3 : t ^ 2 / 2 * (S * (T * T)).trace.re ≤ t ^ 2 / 2 * (‖T‖ ^ 2 * partFn K) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : S.trace.re = partFn K := rfl
  have h5 : (t * ‖T‖) ^ 2 / 2 * partFn K = t ^ 2 / 2 * (‖T‖ ^ 2 * partFn K) := by ring
  rw [h5]
  rw [h4] at h1
  change (NormedSpace.exp (-(K + (t : ℂ) • T))).trace.re ≤ _
  linarith

/-- **Eqs. (343), (344).** The partition function is linear in a positive addition `t T`, up to the
relative error `(t ‖T‖)² / 2`. No bound on `t ‖T‖` is needed. -/
theorem abs_partFn_add_sub_le {K T : Matrix n n ℂ} (hK : K.IsHermitian) (hT : T.PosSemidef) {t Θ : ℝ}
    (ht : 0 ≤ t) (hΘ : ‖T‖ ≤ Θ) :
    |partFn (K + (t : ℂ) • T) - partFn K + t * (NormedSpace.exp (-K) * T).trace.re| ≤
      (t * Θ) ^ 2 / 2 * partFn K := by
  have h1 := partFn_add_ge hK hT.isHermitian t
  have h2 := partFn_add_le hK hT ht
  have hZ := partFn_nonneg hK
  have h3 : (t * ‖T‖) ^ 2 / 2 * partFn K ≤ (t * Θ) ^ 2 / 2 * partFn K := by gcongr
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- The partition function changes by a factor at least `e^{-‖V₀‖}`. -/
theorem partFn_sub_ge {K V₀ : Matrix n n ℂ} (hK : K.IsHermitian) (hV : V₀.IsHermitian) :
    Real.exp (-‖V₀‖) * partFn K ≤ partFn (K - V₀) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [partFn, trace]
  have h := (abs_le.mp (Reg.abs_pressure_sub_le hK (hK.sub hV))).2
  rw [sub_sub_cancel] at h
  rw [← exp_pressure hK, ← exp_pressure (hK.sub hV), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- The relative error of one trial, Eq. (345). Here `δ₀` is the error of the test and `Θ` bounds its
norm. -/
def oneTrialError (t δ₀ Θ : ℝ) : ℝ := t * δ₀ + (t * Θ) ^ 2 / 2

theorem oneTrialError_nonneg {t δ₀ Θ : ℝ} (ht : 0 ≤ t) (hδ₀ : 0 ≤ δ₀) : 0 ≤ oneTrialError t δ₀ Θ := by
  unfold oneTrialError; positivity

/-- **One trial, Eq. (345).** Let the test `T₀` represent the deletion of `V₀` up to a relative error
`δ₀`, Eq. (342). Then `t Z(K - V₀) + Z(K + t T₀)` is `Z(K)` up to a relative error `t δ₀ + (t Θ)² / 2`. -/
theorem one_trial {K V₀ T₀ : Matrix n n ℂ} (hK : K.IsHermitian) (hT : T₀.PosSemidef) {t Θ δ₀ : ℝ}
    (ht : 0 ≤ t) (hΘ : ‖T₀‖ ≤ Θ)
    (h : |partFn (K - V₀) - (NormedSpace.exp (-K) * T₀).trace.re| ≤ δ₀ * partFn K) :
    |t * partFn (K - V₀) + partFn (K + (t : ℂ) • T₀) - partFn K| ≤
      oneTrialError t δ₀ Θ * partFn K := by
  have h1 := abs_partFn_add_sub_le hK hT ht hΘ
  have e : t * partFn (K - V₀) + partFn (K + (t : ℂ) • T₀) - partFn K =
      t * (partFn (K - V₀) - (NormedSpace.exp (-K) * T₀).trace.re) +
        (partFn (K + (t : ℂ) • T₀) - partFn K + t * (NormedSpace.exp (-K) * T₀).trace.re) := by ring
  rw [e, oneTrialError]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg ht]
  have h2 := mul_le_mul_of_nonneg_left h ht
  linarith

/-- The weight of the success in a trial. -/
theorem trial_success {K V₀ : Matrix n n ℂ} (hK : K.IsHermitian) (hV : V₀.IsHermitian) {t v : ℝ}
    (ht : 0 ≤ t) (hv : ‖V₀‖ ≤ v) :
    t * Real.exp (-v) * partFn K ≤ t * partFn (K - V₀) := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (partFn_sub_ge hK hV)) ht
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (partFn_nonneg hK)

/-- The success is at least the fraction `(t / 2) e^{-‖V₀‖}` of the two terms of a trial. -/
theorem trial_success_fraction {K V₀ T₀ : Matrix n n ℂ} (hK : K.IsHermitian) (hV : V₀.IsHermitian)
    (hT : T₀.PosSemidef) {t Θ δ₀ : ℝ} (ht : 0 ≤ t) (hΘ : ‖T₀‖ ≤ Θ)
    (h : |partFn (K - V₀) - (NormedSpace.exp (-K) * T₀).trace.re| ≤ δ₀ * partFn K)
    (hδ : oneTrialError t δ₀ Θ ≤ 1) :
    t / 2 * Real.exp (-‖V₀‖) * (t * partFn (K - V₀) + partFn (K + (t : ℂ) • T₀)) ≤
      t * partFn (K - V₀) := by
  have hZ := partFn_nonneg hK
  have h1 := (abs_le.mp (one_trial hK hT ht hΘ h)).2
  have h2 : oneTrialError t δ₀ Θ * partFn K ≤ 1 * partFn K := mul_le_mul_of_nonneg_right hδ hZ
  have h3 : t * partFn (K - V₀) + partFn (K + (t : ℂ) • T₀) ≤ 2 * partFn K := by linarith
  calc t / 2 * Real.exp (-‖V₀‖) * (t * partFn (K - V₀) + partFn (K + (t : ℂ) • T₀))
      ≤ t / 2 * Real.exp (-‖V₀‖) * (2 * partFn K) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = t * Real.exp (-‖V₀‖) * partFn K := by ring
    _ ≤ _ := trial_success hK hV ht le_rfl

end OneTrial

/-! ### Lists of trials at many marks -/

/-- The state of a mark that has a list of `N` candidates, tried in order. A success can be of several
kinds `i : ι`. -/
inductive TrialState (N : ℕ) (ι : Type*)
  /-- The first `k` candidates have failed and the later ones are untouched. -/
  | fail (k : ℕ)
  /-- Success of kind `i` at the candidate `k`, after the failure of all candidates before it. The later
  candidates are untouched. -/
  | hit (k : Fin N) (i : ι)

/-- A partial configuration: the state of every mark. -/
abbrev TrialConfig (μ : Type*) (N : ℕ) (ι : Type*) := μ → TrialState N ι

section Lists
variable {μ ι : Type*} {N : ℕ}

/-- No candidate has been tried. -/
def TrialConfig.start : TrialConfig μ N ι := fun _ => .fail 0

/-- The complete assignment with the success `σ j` at the mark `j`. -/
def TrialConfig.done (σ : μ → Fin N × ι) : TrialConfig μ N ι := fun j => .hit (σ j).1 (σ j).2

/-- The coefficient of a complete assignment. At each mark it is the product of the coefficients `f` of
the failures before the success and of the coefficient `a` of the success. -/
def trialCoeff [Fintype μ] (a : μ → Fin N → ι → ℝ) (f : μ → Fin N → ℝ) (σ : μ → Fin N × ι) : ℝ :=
  ∏ j, (∏ k with k < (σ j).1, f j k) * a j (σ j).1 (σ j).2

theorem trialCoeff_nonneg [Fintype μ] {a : μ → Fin N → ι → ℝ} {f : μ → Fin N → ℝ}
    (ha : ∀ j k i, 0 ≤ a j k i) (hf : ∀ j k, 0 ≤ f j k) (σ : μ → Fin N × ι) : 0 ≤ trialCoeff a f σ :=
  prod_nonneg fun j _ => mul_nonneg (prod_nonneg fun k _ => hf j k) (ha _ _ _)

/-- If every success has the coefficient `t` and every failure the coefficient `1`, all complete
assignments of `M` marks have the coefficient `t^M`. -/
theorem trialCoeff_const [Fintype μ] (t : ℝ) (σ : μ → Fin N × ι) :
    trialCoeff (fun _ _ _ => t) (fun _ _ => 1) σ = t ^ Fintype.card μ := by
  simp [trialCoeff, card_univ]

/-- **The hypotheses on single trials.** `Z c` stands for the partition function after the changes
recorded in the partial configuration `c`. At the next candidate of any unfinished mark the successes with
coefficients `a` and the failure with coefficient `f` reproduce `Z c` up to a relative error `δ`, and the
successes carry at least the fraction `p` of it. -/
structure TrialEstimates [DecidableEq μ] [Fintype ι] (a : μ → Fin N → ι → ℝ) (f : μ → Fin N → ℝ)
    (δ p : ℝ) (Z : TrialConfig μ N ι → ℝ) : Prop where
  nonneg : ∀ c, 0 ≤ Z c
  step : ∀ (c : TrialConfig μ N ι) (j : μ) (k : Fin N), c j = .fail k →
    |∑ i, a j k i * Z (Function.update c j (.hit k i)) +
      f j k * Z (Function.update c j (.fail (k + 1))) - Z c| ≤ δ * Z c
  success : ∀ (c : TrialConfig μ N ι) (j : μ) (k : Fin N), c j = .fail k →
    p * Z c ≤ ∑ i, a j k i * Z (Function.update c j (.hit k i))

/-- The relative error of `M` lists of `N` trials. The two terms are the accumulated errors `δ` of the
trials and the weight of the exhausted lists. -/
def trialError (M N : ℕ) (δ p : ℝ) : ℝ := 2 * (M * (N * δ + (1 - p / 2) ^ N))

theorem trialError_nonneg {M N : ℕ} {δ p : ℝ} (hδ : 0 ≤ δ) (hp : p ≤ 1) : 0 ≤ trialError M N δ p :=
  mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (by positivity) (pow_nonneg (by linarith) _)))

namespace Trials

/-- One list. `F k` is the weight that is left after `k` failures and `S k` is the weight of the success
at the candidate `k`. -/
theorem list_sum {F S : ℕ → ℝ} {δ p : ℝ} (hδ : 0 ≤ δ) (hδp : δ ≤ p) (hp : p ≤ 1)
    (hF : ∀ k ≤ N, 0 ≤ F k) (h : ∀ k < N, |S k + F (k + 1) - F k| ≤ δ * F k)
    (hS : ∀ k < N, p * F k ≤ S k) :
    |∑ k ∈ range N, S k - F 0| ≤ (N * δ + (1 - p + δ) ^ N) * F 0 := by
  have h0 : 0 ≤ 1 - p + δ := by linarith
  have h1 : 1 - p + δ ≤ 1 := by linarith
  have hdec : ∀ k ≤ N, F k ≤ (1 - p + δ) ^ k * F 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h2 := (abs_le.mp (h k (by omega))).2
      have h3 := hS k (by omega)
      calc F (k + 1) ≤ (1 - p + δ) * F k := by linarith
        _ ≤ (1 - p + δ) * ((1 - p + δ) ^ k * F 0) := mul_le_mul_of_nonneg_left (ih (by omega)) h0
        _ = _ := by ring
  have hF0 := hF 0 (Nat.zero_le _)
  have hle : ∀ k ≤ N, F k ≤ F 0 := fun k hk =>
    (hdec k hk).trans (mul_le_of_le_one_left hF0 (pow_le_one₀ h0 h1))
  have e : ∑ k ∈ range N, S k - F 0 = ∑ k ∈ range N, (S k + F (k + 1) - F k) - F N := by
    have h2 : ∑ k ∈ range N, (S k + F (k + 1) - F k) =
        ∑ k ∈ range N, S k + ∑ k ∈ range N, (F (k + 1) - F k) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
    rw [h2, sum_range_sub]; ring
  have h3 : |∑ k ∈ range N, (S k + F (k + 1) - F k)| ≤ N * (δ * F 0) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have := sum_le_card_nsmul (range N) (fun k => |S k + F (k + 1) - F k|) (δ * F 0) fun k hk => by
      have hk' := mem_range.mp hk
      exact (h k hk').trans (mul_le_mul_of_nonneg_left (hle k hk'.le) hδ)
    rwa [card_range, nsmul_eq_mul] at this
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (hF N le_rfl)]
  have h4 := hdec N le_rfl
  linarith

/-- Expansion over all marks, for abstract states and weights. If replacing the start state `s₀` at one
mark by the weighted states `e x` costs a relative error `ε`, then doing so at `M` marks costs
`(1 + ε)^M - 1`. -/
theorem sum_marks_fin {α St : Type*} [Fintype α] (s₀ : St) (e : α → St) {ε : ℝ} (hε : 0 ≤ ε) {M : ℕ}
    (W : Fin M → α → ℝ) (hW : ∀ j x, 0 ≤ W j x) (Z : (Fin M → St) → ℝ) (hZ : ∀ c, 0 ≤ Z c)
    (h : ∀ (c : Fin M → St) (j : Fin M), c j = s₀ →
      |∑ x, W j x * Z (Function.update c j (e x)) - Z c| ≤ ε * Z c) :
    |∑ σ : Fin M → α, (∏ j, W j (σ j)) * Z (fun j => e (σ j)) - Z fun _ => s₀| ≤
      ((1 + ε) ^ M - 1) * Z fun _ => s₀ := by
  induction M with
  | zero =>
    have e1 : ∀ σ : Fin 0 → α, (fun j => e (σ j)) = fun _ => s₀ := fun σ => funext fun j => j.elim0
    simp [e1]
  | succ M ih =>
    set z := Z fun _ => s₀ with hz
    have hz0 : 0 ≤ z := hZ _
    -- the sum over the marks after the first one, and the value before these marks are treated
    let S : α → ℝ := fun x => ∑ σ : Fin M → α, (∏ j, W j.succ (σ j)) *
      Z (Fin.cons (e x) fun j => e (σ j))
    let G : α → ℝ := fun x => Z (Fin.cons (e x) fun _ => s₀)
    have h1 : ∀ x, |S x - G x| ≤ ((1 + ε) ^ M - 1) * G x := fun x =>
      ih (fun j => W j.succ) (fun j y => hW _ y) (fun c => Z (Fin.cons (e x) c)) (fun c => hZ _)
        fun c j hc => by
          have h2 := h (Fin.cons (e x) c) j.succ (by rw [Fin.cons_succ]; exact hc)
          simp only [← Fin.cons_update] at h2
          exact h2
    have hst : (fun _ : Fin (M + 1) => s₀) = Fin.cons s₀ fun _ => s₀ := by
      funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
    have h2 : |∑ x, W 0 x * G x - z| ≤ ε * z := by
      have h3 := h (fun _ => s₀) 0 rfl
      rw [hst] at h3
      simp only [Fin.update_cons_zero] at h3
      rw [← hst] at h3
      exact h3
    have e2 : ∑ σ : Fin (M + 1) → α, (∏ j, W j (σ j)) * Z (fun j => e (σ j)) = ∑ x, W 0 x * S x := by
      rw [← (Fin.consEquiv fun _ : Fin (M + 1) => α).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      have e3 : (fun j => e ((Fin.consEquiv fun _ : Fin (M + 1) => α) (x, σ) j)) =
          (Fin.cons (e x) fun j => e (σ j) : Fin (M + 1) → St) := by
        funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.consEquiv]
      rw [e3, Fin.prod_univ_succ, mul_assoc]
      simp [Fin.consEquiv]
    have h3 : |∑ x, W 0 x * S x - ∑ x, W 0 x * G x| ≤ ((1 + ε) ^ M - 1) * ∑ x, W 0 x * G x := by
      rw [← sum_sub_distrib, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (hW 0 x)]
      calc W 0 x * |S x - G x| ≤ W 0 x * (((1 + ε) ^ M - 1) * G x) :=
            mul_le_mul_of_nonneg_left (h1 x) (hW 0 x)
        _ = _ := by ring
    have h4 : 0 ≤ (1 + ε) ^ M - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have h5 : ∑ x, W 0 x * G x ≤ (1 + ε) * z := by linarith [(abs_le.mp h2).2]
    rw [e2]
    calc |∑ x, W 0 x * S x - z|
        = |(∑ x, W 0 x * S x - ∑ x, W 0 x * G x) + (∑ x, W 0 x * G x - z)| := by congr 1; ring
      _ ≤ ((1 + ε) ^ M - 1) * ((1 + ε) * z) + ε * z :=
          (abs_add_le _ _).trans (add_le_add (h3.trans (mul_le_mul_of_nonneg_left h5 h4)) h2)
      _ = _ := by ring

/-- The same for any finite set of marks. -/
theorem sum_marks {α St : Type*} [Fintype α] [Fintype μ] [DecidableEq μ] (s₀ : St) (e : α → St) {ε : ℝ}
    (hε : 0 ≤ ε) (W : μ → α → ℝ) (hW : ∀ j x, 0 ≤ W j x) (Z : (μ → St) → ℝ) (hZ : ∀ c, 0 ≤ Z c)
    (h : ∀ (c : μ → St) (j : μ), c j = s₀ →
      |∑ x, W j x * Z (Function.update c j (e x)) - Z c| ≤ ε * Z c) :
    |∑ σ : μ → α, (∏ j, W j (σ j)) * Z (fun j => e (σ j)) - Z fun _ => s₀| ≤
      ((1 + ε) ^ Fintype.card μ - 1) * Z fun _ => s₀ := by
  let E := Fintype.equivFin μ
  have h1 := sum_marks_fin s₀ e hε (fun j => W (E.symm j)) (fun j x => hW _ x)
    (fun c => Z (c ∘ E)) (fun c => hZ _) fun c j hc => by
      have h2 := h (c ∘ E) (E.symm j) (by simpa using hc)
      have e1 : ∀ x, Function.update (c ∘ E) (E.symm j) (e x) = Function.update c j (e x) ∘ E :=
        fun x => (Function.update_comp_equiv c E j (e x)).symm
      simp only [e1] at h2
      exact h2
  have e2 : ∑ σ : μ → α, (∏ j, W j (σ j)) * Z (fun j => e (σ j)) =
      ∑ σ : Fin (Fintype.card μ) → α, (∏ j, W (E.symm j) (σ j)) * Z ((fun j => e (σ j)) ∘ E) := by
    refine Fintype.sum_equiv (E.arrowCongr (Equiv.refl α)) _ _ fun σ => ?_
    congr 1
    · rw [← E.symm.prod_comp]; rfl
    · congr 1; funext j; simp [Equiv.arrowCongr]
  rw [e2]
  exact h1

variable [Fintype μ] [DecidableEq μ] [Fintype ι] {a : μ → Fin N → ι → ℝ} {f : μ → Fin N → ℝ}
  {δ p : ℝ} {Z : TrialConfig μ N ι → ℝ}

omit [Fintype μ] in
/-- All trials at one mark. -/
theorem sum_one_mark (h : TrialEstimates a f δ p Z) (hf : ∀ j k, 0 ≤ f j k)
    (hδ : 0 ≤ δ) (hδp : δ ≤ p) (hp : p ≤ 1) {c : TrialConfig μ N ι} {j : μ} (hc : c j = .fail 0) :
    |∑ x : Fin N × ι, ((∏ k with k < x.1, f j k) * a j x.1 x.2) *
        Z (Function.update c j (.hit x.1 x.2)) - Z c| ≤ (N * δ + (1 - p + δ) ^ N) * Z c := by
  -- the coefficient of `k` failures
  let P : ℕ → ℝ := fun k => ∏ m : Fin N with m.val < k, f j m
  have hP : ∀ k, 0 ≤ P k := fun k => prod_nonneg fun m _ => hf j m
  have hPs : ∀ k : Fin N, P (k + 1) = P k * f j k := by
    intro k
    have e1 : ({m : Fin N | m.val < k.val + 1} : Finset (Fin N)) =
        insert k ({m : Fin N | m.val < k.val} : Finset (Fin N)) := by
      ext m
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    change ∏ m ∈ ({m : Fin N | m.val < k.val + 1} : Finset (Fin N)), f j m = _
    rw [e1, prod_insert (by simp), mul_comm]
  let F : ℕ → ℝ := fun k => P k * Z (Function.update c j (.fail k))
  let S : ℕ → ℝ := fun k => if hk : k < N then P k * ∑ i, a j ⟨k, hk⟩ i *
    Z (Function.update c j (.hit ⟨k, hk⟩ i)) else 0
  have hstep : ∀ k (hk : k < N), |S k + F (k + 1) - F k| ≤ δ * F k ∧ p * F k ≤ S k := by
    intro k hk
    have hj : Function.update c j (.fail k) j = .fail (⟨k, hk⟩ : Fin N).val := by
      rw [Function.update_self]
    have h1 := h.step _ j ⟨k, hk⟩ hj
    have h2 := h.success _ j ⟨k, hk⟩ hj
    simp only [Function.update_idem] at h1 h2
    have e1 : S k = P k * ∑ i, a j ⟨k, hk⟩ i * Z (Function.update c j (.hit ⟨k, hk⟩ i)) := dif_pos hk
    have e2 : P (k + 1) = P k * f j ⟨k, hk⟩ := hPs ⟨k, hk⟩
    constructor
    · have e3 : S k + F (k + 1) - F k = P k * (∑ i, a j ⟨k, hk⟩ i *
          Z (Function.update c j (.hit ⟨k, hk⟩ i)) + f j ⟨k, hk⟩ *
            Z (Function.update c j (.fail (k + 1))) - Z (Function.update c j (.fail k))) := by
        change S k + P (k + 1) * _ - P k * _ = _
        rw [e1, e2]; ring
      rw [e3, abs_mul, abs_of_nonneg (hP k)]
      calc P k * _ ≤ P k * (δ * Z (Function.update c j (.fail k))) :=
            mul_le_mul_of_nonneg_left h1 (hP k)
        _ = _ := by change _ = δ * (P k * _); ring
    · rw [e1]
      calc p * F k = P k * (p * Z (Function.update c j (.fail k))) := by
            change p * (P k * _) = _; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (hP k)
  have hl := list_sum hδ hδp hp (F := F) (S := S) (fun k _ => mul_nonneg (hP k) (h.nonneg _))
    (fun k hk => (hstep k hk).1) (fun k hk => (hstep k hk).2)
  have hF0 : F 0 = Z c := by
    change P 0 * Z (Function.update c j (.fail 0)) = _
    rw [← hc, Function.update_eq_self]
    simp [P]
  have hS : ∑ k ∈ range N, S k = ∑ x : Fin N × ι, ((∏ k with k < x.1, f j k) * a j x.1 x.2) *
      Z (Function.update c j (.hit x.1 x.2)) := by
    rw [← Fin.sum_univ_eq_sum_range, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    change (if hk : k.val < N then _ else _) = _
    rw [dif_pos k.isLt, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc]
    rfl
  rwa [hF0, hS] at hl

end Trials

open Trials

variable [Fintype μ] [DecidableEq μ] [Fintype ι] {a : μ → Fin N → ι → ℝ} {f : μ → Fin N → ℝ}
  {δ p : ℝ} {Z : TrialConfig μ N ι → ℝ}

/-- **Repeated trials, without a condition on the number of marks.** The start value is a sum over the
complete assignments, with coefficients that do not depend on `Z`. The relative error is
`(1 + ε)^M - 1`, where `ε = N δ + (1 - p + δ)^N` is the error of one list. -/
theorem abs_sum_trials_sub_le (h : TrialEstimates a f δ p Z) (ha : ∀ j k i, 0 ≤ a j k i)
    (hf : ∀ j k, 0 ≤ f j k) (hδ : 0 ≤ δ) (hδp : δ ≤ p) (hp : p ≤ 1) :
    |∑ σ : μ → Fin N × ι, trialCoeff a f σ * Z (TrialConfig.done σ) - Z TrialConfig.start| ≤
      ((1 + (N * δ + (1 - p + δ) ^ N)) ^ Fintype.card μ - 1) * Z TrialConfig.start :=
  sum_marks (TrialState.fail 0) (fun x : Fin N × ι => TrialState.hit x.1 x.2)
    (add_nonneg (by positivity) (pow_nonneg (by linarith) _))
    (fun j x => (∏ k with k < x.1, f j k) * a j x.1 x.2)
    (fun j x => mul_nonneg (prod_nonneg fun k _ => hf j k) (ha _ _ _)) Z h.nonneg
    fun _ _ hc => sum_one_mark h hf hδ hδp hp hc

/-- **Repeated trials, Section 14.2 and Eq. (390).** If the relative error `δ` of one trial is at most
half of the success fraction `p`, the start value is the sum over the complete assignments with common
coefficients, up to the relative error `2 M (N δ + (1 - p / 2)^N)`. -/
theorem abs_sum_trials_sub_le_trialError (h : TrialEstimates a f δ p Z) (ha : ∀ j k i, 0 ≤ a j k i)
    (hf : ∀ j k, 0 ≤ f j k) (hδ : 0 ≤ δ) (hδp : δ ≤ p / 2) (hp : p ≤ 1)
    (hsmall : trialError (Fintype.card μ) N δ p ≤ 2) :
    |∑ σ : μ → Fin N × ι, trialCoeff a f σ * Z (TrialConfig.done σ) - Z TrialConfig.start| ≤
      trialError (Fintype.card μ) N δ p * Z TrialConfig.start := by
  refine (abs_sum_trials_sub_le h ha hf hδ (by linarith) hp).trans
    (mul_le_mul_of_nonneg_right ?_ (h.nonneg _))
  set M := Fintype.card μ
  set y : ℝ := M * (N * δ + (1 - p / 2) ^ N) with hy
  have h1 : (0 : ℝ) ≤ N * δ + (1 - p + δ) ^ N :=
    add_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have h2 : (1 - p + δ) ^ N ≤ (1 - p / 2) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h3 : trialError M N δ p = 2 * y := rfl
  have hy0 : 0 ≤ y := by
    have := trialError_nonneg (M := M) (N := N) hδ hp
    rw [h3] at this; linarith
  have hy1 : y ≤ 1 := by rw [h3] at hsmall; linarith
  have h4 : (1 + (N * δ + (1 - p + δ) ^ N)) ^ M ≤ Real.exp y := by
    calc (1 + (N * δ + (1 - p + δ) ^ N)) ^ M ≤ Real.exp (N * δ + (1 - p / 2) ^ N) ^ M := by
          refine pow_le_pow_left₀ (by linarith) ?_ _
          have := Real.add_one_le_exp (N * δ + (1 - p / 2) ^ N)
          linarith
      _ = _ := by rw [← Real.exp_nat_mul]
  have h5 := Real.abs_exp_sub_one_le (x := y) (by rwa [abs_of_nonneg hy0])
  rw [abs_of_nonneg hy0] at h5
  rw [h3]
  linarith [(abs_le.mp h5).2]

/-- **Comparison of two partition functions.** Two functions satisfy the hypotheses on the trials with the
same coefficients. If they are ordered on every complete assignment with a positive coefficient, up to the
factor `e^{-η}`, then they are ordered at the start, up to the error of the trials. -/
theorem start_ge_of_done {Z₁ Z₂ : TrialConfig μ N ι → ℝ} (h₁ : TrialEstimates a f δ p Z₁)
    (h₂ : TrialEstimates a f δ p Z₂) (ha : ∀ j k i, 0 ≤ a j k i) (hf : ∀ j k, 0 ≤ f j k) (hδ : 0 ≤ δ)
    (hδp : δ ≤ p / 2) (hp : p ≤ 1) {η : ℝ}
    (hcmp : ∀ σ, 0 < trialCoeff a f σ →
      Real.exp (-η) * Z₂ (TrialConfig.done σ) ≤ Z₁ (TrialConfig.done σ))
    (herr : trialError (Fintype.card μ) N δ p ≤ 1 / 4) :
    Real.exp (-η - 4 * trialError (Fintype.card μ) N δ p) * Z₂ TrialConfig.start ≤
      Z₁ TrialConfig.start := by
  set e := trialError (Fintype.card μ) N δ p with he
  have he0 : 0 ≤ e := trialError_nonneg hδ hp
  have b₁ := (abs_le.mp (abs_sum_trials_sub_le_trialError h₁ ha hf hδ hδp hp (by linarith))).2
  have b₂ := (abs_le.mp (abs_sum_trials_sub_le_trialError h₂ ha hf hδ hδp hp (by linarith))).1
  rw [← he] at b₁ b₂
  have h3 : Real.exp (-η) * ∑ σ, trialCoeff a f σ * Z₂ (TrialConfig.done σ) ≤
      ∑ σ, trialCoeff a f σ * Z₁ (TrialConfig.done σ) := by
    rw [mul_sum]
    refine sum_le_sum fun σ _ => ?_
    rcases (trialCoeff_nonneg ha hf σ).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · calc Real.exp (-η) * (trialCoeff a f σ * Z₂ (TrialConfig.done σ))
          = trialCoeff a f σ * (Real.exp (-η) * Z₂ (TrialConfig.done σ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hcmp σ h0) h0.le
  have hz := h₂.nonneg TrialConfig.start
  have hE := Real.exp_pos (-η)
  have h4 : (1 + e) * Real.exp (-(4 * e)) ≤ 1 - e := by
    have h5 := exp_neg_le_quadratic (x := 4 * e) (by linarith)
    calc (1 + e) * Real.exp (-(4 * e)) ≤ (1 + e) * (1 - 4 * e + (4 * e) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h5 (by linarith)
      _ ≤ 1 - e := by nlinarith [mul_nonneg he0 he0, mul_nonneg he0 (sub_nonneg.mpr herr)]
  have h6 : Real.exp (-η) * ((1 - e) * Z₂ TrialConfig.start) ≤ (1 + e) * Z₁ TrialConfig.start :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hE.le) (h3.trans (by linarith))
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 1 + e)
  calc (1 + e) * (Real.exp (-η - 4 * e) * Z₂ TrialConfig.start)
      = Real.exp (-η) * ((1 + e) * Real.exp (-(4 * e)) * Z₂ TrialConfig.start) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ Real.exp (-η) * ((1 - e) * Z₂ TrialConfig.start) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hz) hE.le
    _ ≤ _ := h6

end Lists

/-! ### Trials for Hamiltonians -/

/-- The changes of a Hamiltonian in the trials. -/
structure TrialChanges (μ : Type*) (N : ℕ) (ι n : Type*) where
  /-- `hit j k i` is added at a success of kind `i` at the candidate `k` of the mark `j`. -/
  hit : μ → Fin N → ι → Matrix n n ℂ
  /-- `fail j k` is added at a failure of the candidate `k` of the mark `j`. -/
  fail : μ → Fin N → Matrix n n ℂ

namespace TrialChanges
variable {μ ι n : Type*} {N : ℕ}

/-- The total change at one mark. -/
def atMark (D : TrialChanges μ N ι n) (j : μ) : TrialState N ι → Matrix n n ℂ
  | .fail k => ∑ m : Fin N with m.val < k, D.fail j m
  | .hit k i => ∑ m : Fin N with m < k, D.fail j m + D.hit j k i

/-- The Hamiltonian `K` after the changes recorded in a partial configuration. -/
def ham [Fintype μ] (D : TrialChanges μ N ι n) (K : Matrix n n ℂ) (c : TrialConfig μ N ι) :
    Matrix n n ℂ := K + ∑ j, D.atMark j (c j)

theorem atMark_fail_succ (D : TrialChanges μ N ι n) (j : μ) (k : Fin N) :
    D.atMark j (.fail (k + 1)) = D.atMark j (.fail k) + D.fail j k := by
  have e1 : ({m : Fin N | m.val < k.val + 1} : Finset (Fin N)) =
      insert k ({m : Fin N | m.val < k.val} : Finset (Fin N)) := by
    ext m
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  change ∑ m ∈ ({m : Fin N | m.val < k.val + 1} : Finset (Fin N)), D.fail j m = _
  rw [e1, sum_insert (by simp), add_comm]
  rfl

theorem atMark_hit (D : TrialChanges μ N ι n) (j : μ) (k : Fin N) (i : ι) :
    D.atMark j (.hit k i) = D.atMark j (.fail k) + D.hit j k i := rfl

/-- A property that is stable under sums holds for the total change at a mark, if it holds for the changes
that have occurred there. -/
theorem atMark_induction (D : TrialChanges μ N ι n) (Q : Matrix n n ℂ → Prop) (h0 : Q 0)
    (hadd : ∀ A B, Q A → Q B → Q (A + B)) (j : μ) (s : TrialState N ι)
    (hf : ∀ m : Fin N, (∀ k, s = .fail k → m.val < k) → Q (D.fail j m))
    (hh : ∀ k i, s = .hit k i → Q (D.hit j k i)) : Q (D.atMark j s) := by
  cases s with
  | fail k =>
    refine sum_induction _ Q hadd h0 fun m hm => hf m fun k' h => ?_
    rw [TrialState.fail.injEq] at h
    rw [← h]
    exact (mem_filter.mp hm).2
  | hit k i =>
    exact hadd _ _ (sum_induction _ Q hadd h0 fun m _ => hf m (by simp)) (hh k i rfl)

variable [Fintype μ]

theorem ham_start (D : TrialChanges μ N ι n) (K : Matrix n n ℂ) : D.ham K TrialConfig.start = K := by
  have e : ∀ j, D.atMark j (TrialConfig.start j) = 0 := fun j => by
    change ∑ m ∈ ({m : Fin N | m.val < 0} : Finset (Fin N)), D.fail j m = 0
    simp
  simp [ham, e]

theorem ham_isHermitian (D : TrialChanges μ N ι n) (hh : ∀ j k i, (D.hit j k i).IsHermitian)
    (hf : ∀ j k, (D.fail j k).IsHermitian) {K : Matrix n n ℂ} (hK : K.IsHermitian)
    (c : TrialConfig μ N ι) : (D.ham K c).IsHermitian := by
  refine hK.add (EvoAux.isHermitian_sum fun j _ => ?_)
  exact D.atMark_induction IsHermitian isHermitian_zero (fun _ _ h1 h2 => h1.add h2) j _
    (fun k _ => hf j k) (fun k i _ => hh j k i)

variable [DecidableEq μ]

theorem ham_update (D : TrialChanges μ N ι n) (K : Matrix n n ℂ) (c : TrialConfig μ N ι) (j : μ)
    (s : TrialState N ι) (P : Matrix n n ℂ) (h : D.atMark j s = D.atMark j (c j) + P) :
    D.ham K (Function.update c j s) = D.ham K c + P := by
  rw [ham, ham, ← add_sum_erase _ _ (mem_univ j),
    ← add_sum_erase _ (fun j => D.atMark j (c j)) (mem_univ j), Function.update_self, h,
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]]
  abel

theorem ham_hit (D : TrialChanges μ N ι n) (K : Matrix n n ℂ) {c : TrialConfig μ N ι} {j : μ}
    {k : Fin N} (h : c j = .fail k) (i : ι) :
    D.ham K (Function.update c j (.hit k i)) = D.ham K c + D.hit j k i :=
  D.ham_update K c j _ _ (by rw [h, atMark_hit])

theorem ham_fail (D : TrialChanges μ N ι n) (K : Matrix n n ℂ) {c : TrialConfig μ N ι} {j : μ}
    {k : Fin N} (h : c j = .fail k) :
    D.ham K (Function.update c j (.fail (k + 1))) = D.ham K c + D.fail j k :=
  D.ham_update K c j _ _ (by rw [h, atMark_fail_succ])

/-- The hypotheses on the trials for the partition functions of the modified Hamiltonians. They have to
be checked for the Hamiltonian `D.ham K c` of every partial configuration `c`. -/
theorem trialEstimates [Fintype ι] [Fintype n] [DecidableEq n] (D : TrialChanges μ N ι n)
    (hh : ∀ j k i, (D.hit j k i).IsHermitian) (hf : ∀ j k, (D.fail j k).IsHermitian)
    {K : Matrix n n ℂ} (hK : K.IsHermitian) {a : μ → Fin N → ι → ℝ} {f : μ → Fin N → ℝ} {δ p : ℝ}
    (step : ∀ (c : TrialConfig μ N ι) (j : μ) (k : Fin N), c j = .fail k →
      |∑ i, a j k i * partFn (D.ham K c + D.hit j k i) + f j k * partFn (D.ham K c + D.fail j k) -
        partFn (D.ham K c)| ≤ δ * partFn (D.ham K c))
    (success : ∀ (c : TrialConfig μ N ι) (j : μ) (k : Fin N), c j = .fail k →
      p * partFn (D.ham K c) ≤ ∑ i, a j k i * partFn (D.ham K c + D.hit j k i)) :
    TrialEstimates a f δ p fun c => partFn (D.ham K c) where
  nonneg c := Trials.partFn_nonneg (D.ham_isHermitian hh hf hK c)
  step c j k h := by simpa only [D.ham_hit K h, D.ham_fail K h] using step c j k h
  success c j k h := by simpa only [D.ham_hit K h] using success c j k h

end TrialChanges

/-- **Comparison of two pressures by trials**, in the form needed for Sections 14.2, 15.2 and 15.4. The
trials for the two Hamiltonians have the same coefficients. The success at a candidate can be a positive
combination of several Hamiltonians, and the failure can have a coefficient as well. If the pressures are
ordered on every complete assignment, up to `η`, then they are ordered at the start, up to `η` and four
times the error of the trials. -/
theorem pressure_ge_of_trials {μ ι n n' : Type*} {N : ℕ} [Fintype μ] [DecidableEq μ] [Fintype ι]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype n'] [DecidableEq n'] [Nonempty n']
    {D₁ : TrialChanges μ N ι n} {D₂ : TrialChanges μ N ι n'} {K₁ : Matrix n n ℂ} {K₂ : Matrix n' n' ℂ}
    (hK₁ : ∀ c, (D₁.ham K₁ c).IsHermitian) (hK₂ : ∀ c, (D₂.ham K₂ c).IsHermitian)
    {a : μ → Fin N → ι → ℝ} {f : μ → Fin N → ℝ} (ha : ∀ j k i, 0 ≤ a j k i) (hf : ∀ j k, 0 ≤ f j k)
    {δ p η : ℝ} (hδ : 0 ≤ δ) (hδp : δ ≤ p / 2) (hp : p ≤ 1)
    (h₁ : TrialEstimates a f δ p fun c => partFn (D₁.ham K₁ c))
    (h₂ : TrialEstimates a f δ p fun c => partFn (D₂.ham K₂ c))
    (herr : trialError (Fintype.card μ) N δ p ≤ 1 / 4)
    (hcmp : ∀ σ, 0 < trialCoeff a f σ → Reg.pressure (D₂.ham K₂ (TrialConfig.done σ)) - η ≤
      Reg.pressure (D₁.ham K₁ (TrialConfig.done σ))) :
    Reg.pressure K₂ - η - 4 * trialError (Fintype.card μ) N δ p ≤ Reg.pressure K₁ := by
  have h := start_ge_of_done h₁ h₂ ha hf hδ hδp hp (η := η) (fun σ hσ => by
    have h1 := Real.exp_le_exp.mpr (hcmp σ hσ)
    rw [sub_eq_neg_add, Real.exp_add, Trials.exp_pressure (hK₂ _), Trials.exp_pressure (hK₁ _)] at h1
    exact h1) herr
  have e₁ := hK₁ TrialConfig.start
  have e₂ := hK₂ TrialConfig.start
  rw [TrialChanges.ham_start] at e₁ e₂
  simp only [TrialChanges.ham_start] at h
  rw [← Trials.exp_pressure e₁, ← Trials.exp_pressure e₂, ← Real.exp_add] at h
  have := Real.exp_le_exp.mp h
  linarith

/-! ### Trials with tests, Section 14.2 -/

section Tests
variable {μ n : Type*} {N : ℕ}

/-- The changes in the trials of Section 14.2. A success removes `V j k`, and a failure adds the positive
operator `t T j k`. -/
def testChanges (V T : μ → Fin N → Matrix n n ℂ) (t : ℝ) : TrialChanges μ N Unit n where
  hit j k _ := -V j k
  fail j k := (t : ℂ) • T j k

variable [Fintype μ]

/-- The Hamiltonian `K - ∑ V + t ∑ T` after the successes `σ`. At the mark `j` the operator `V j (σ j)` is
removed, and `t T j k` is added for the candidates `k < σ j`, which have failed. -/
def successHam (K : Matrix n n ℂ) (V T : μ → Fin N → Matrix n n ℂ) (t : ℝ) (σ : μ → Fin N) :
    Matrix n n ℂ := K - ∑ j, V j (σ j) + (t : ℂ) • ∑ j, ∑ k with k < σ j, T j k

theorem testChanges_ham_done (K : Matrix n n ℂ) (V T : μ → Fin N → Matrix n n ℂ) (t : ℝ)
    (σ : μ → Fin N × Unit) :
    (testChanges V T t).ham K (TrialConfig.done σ) = successHam K V T t fun j => (σ j).1 := by
  have e : ∀ j, (testChanges V T t).atMark j (TrialConfig.done σ j) =
      (t : ℂ) • ∑ k with k < (σ j).1, T j k + -V j (σ j).1 := fun j => by
    rw [smul_sum]; rfl
  rw [TrialChanges.ham, successHam, sum_congr rfl fun j _ => e j, sum_add_distrib, sum_neg_distrib,
    smul_sum]
  abel

theorem testChanges_isHermitian {K : Matrix n n ℂ} (hK : K.IsHermitian)
    {V T : μ → Fin N → Matrix n n ℂ} (hV : ∀ j k, (V j k).IsHermitian) (hT : ∀ j k, (T j k).PosSemidef)
    (t : ℝ) (c : TrialConfig μ N Unit) : ((testChanges V T t).ham K c).IsHermitian :=
  (testChanges V T t).ham_isHermitian (fun j k _ => (hV j k).neg)
    (fun j k => Trials.isHermitian_real_smul (hT j k).isHermitian t) hK c

theorem successHam_isHermitian {K : Matrix n n ℂ} (hK : K.IsHermitian)
    {V T : μ → Fin N → Matrix n n ℂ} (hV : ∀ j k, (V j k).IsHermitian) (hT : ∀ j k, (T j k).PosSemidef)
    (t : ℝ) (σ : μ → Fin N) : (successHam K V T t σ).IsHermitian := by
  have h := testChanges_isHermitian hK hV hT t (TrialConfig.done fun j => (σ j, ()))
  rwa [testChanges_ham_done] at h

variable [DecidableEq μ] [Fintype n] [DecidableEq n]

/-- The hypothesis (342) of the trials with tests: at every Hamiltonian that occurs in the trials, the
test of the next candidate represents its deletion, up to the relative error `δ₀`. -/
def TestsValid (K : Matrix n n ℂ) (V T : μ → Fin N → Matrix n n ℂ) (t δ₀ : ℝ) : Prop :=
  ∀ (c : TrialConfig μ N Unit) (j : μ) (k : Fin N), c j = .fail k →
    |partFn ((testChanges V T t).ham K c - V j k) -
      (NormedSpace.exp (-(testChanges V T t).ham K c) * T j k).trace.re| ≤
        δ₀ * partFn ((testChanges V T t).ham K c)

theorem testChanges_trialEstimates {K : Matrix n n ℂ} (hK : K.IsHermitian)
    {V T : μ → Fin N → Matrix n n ℂ} (hV : ∀ j k, (V j k).IsHermitian) (hT : ∀ j k, (T j k).PosSemidef)
    {t v Θ δ₀ : ℝ} (ht : 0 ≤ t) (hVv : ∀ j k, ‖V j k‖ ≤ v) (hTΘ : ∀ j k, ‖T j k‖ ≤ Θ)
    (test : TestsValid K V T t δ₀) :
    TrialEstimates (fun _ _ _ => t) (fun _ _ => 1) (oneTrialError t δ₀ Θ) (t * Real.exp (-v))
      fun c => partFn ((testChanges V T t).ham K c) := by
  have hc := testChanges_isHermitian hK hV hT t
  refine TrialChanges.trialEstimates _ (fun j k _ => (hV j k).neg)
    (fun j k => Trials.isHermitian_real_smul (hT j k).isHermitian t) hK (fun c j k hj => ?_)
    fun c j k hj => ?_
  · have h3 := one_trial (hc c) (hT j k) ht (hTΘ j k) (test c j k hj)
    simpa [testChanges, sub_eq_add_neg] using h3
  · have h3 := trial_success (hc c) (hV j k) ht (hVv j k)
    simpa [testChanges, sub_eq_add_neg] using h3

/-- **The partition function as a sum over the assignments of successes, Section 14.2.** All coefficients
are `t^M`, whatever `K`, `V` and `T` are. -/
theorem abs_sum_tests_sub_le {K : Matrix n n ℂ} (hK : K.IsHermitian)
    {V T : μ → Fin N → Matrix n n ℂ} (hV : ∀ j k, (V j k).IsHermitian) (hT : ∀ j k, (T j k).PosSemidef)
    {t v Θ δ₀ : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hv : 0 ≤ v) (hδ₀ : 0 ≤ δ₀) (hVv : ∀ j k, ‖V j k‖ ≤ v)
    (hTΘ : ∀ j k, ‖T j k‖ ≤ Θ) (test : TestsValid K V T t δ₀)
    (hsmall : oneTrialError t δ₀ Θ ≤ t * Real.exp (-v) / 2)
    (herr : trialError (Fintype.card μ) N (oneTrialError t δ₀ Θ) (t * Real.exp (-v)) ≤ 2) :
    |∑ σ : μ → Fin N, t ^ Fintype.card μ * partFn (successHam K V T t σ) - partFn K| ≤
      trialError (Fintype.card μ) N (oneTrialError t δ₀ Θ) (t * Real.exp (-v)) * partFn K := by
  have h := abs_sum_trials_sub_le_trialError (testChanges_trialEstimates hK hV hT ht hVv hTΘ test)
    (fun _ _ _ => ht) (fun _ _ => zero_le_one) (oneTrialError_nonneg ht hδ₀) hsmall
    (mul_le_one₀ ht1 (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))) herr
  simp only [trialCoeff_const, testChanges_ham_done, TrialChanges.ham_start] at h
  have e : ∑ σ : μ → Fin N × Unit, t ^ Fintype.card μ * partFn (successHam K V T t fun j => (σ j).1) =
      ∑ σ : μ → Fin N, t ^ Fintype.card μ * partFn (successHam K V T t σ) :=
    Fintype.sum_equiv ((Equiv.refl μ).arrowCongr (Equiv.prodPUnit (Fin N))) _ _ fun σ => rfl
  rwa [e] at h

/-- **Trials with tests for two Hamiltonians, Eqs. (343)-(346).** The Hamiltonians `K₁` and `K₂` have
common deleted terms `V` and common tests `T`, and the tests are valid for every Hamiltonian that occurs
in the trials. If the pressures are ordered on every assignment `σ` of successes, up to `η`, then
`P(K₁) ≥ P(K₂) - η - 4 err`, where `err` is the error of the trials. -/
theorem pressure_ge_of_tests [Nonempty n] {K₁ K₂ : Matrix n n ℂ} (hK₁ : K₁.IsHermitian)
    (hK₂ : K₂.IsHermitian) {V T : μ → Fin N → Matrix n n ℂ} (hV : ∀ j k, (V j k).IsHermitian)
    (hT : ∀ j k, (T j k).PosSemidef) {t v Θ δ₀ η : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hv : 0 ≤ v)
    (hδ₀ : 0 ≤ δ₀) (hVv : ∀ j k, ‖V j k‖ ≤ v) (hTΘ : ∀ j k, ‖T j k‖ ≤ Θ)
    (test₁ : TestsValid K₁ V T t δ₀) (test₂ : TestsValid K₂ V T t δ₀)
    (hsmall : oneTrialError t δ₀ Θ ≤ t * Real.exp (-v) / 2)
    (herr : trialError (Fintype.card μ) N (oneTrialError t δ₀ Θ) (t * Real.exp (-v)) ≤ 1 / 4)
    (hcmp : ∀ σ : μ → Fin N, Reg.pressure (successHam K₂ V T t σ) - η ≤
      Reg.pressure (successHam K₁ V T t σ)) :
    Reg.pressure K₂ - η -
        4 * trialError (Fintype.card μ) N (oneTrialError t δ₀ Θ) (t * Real.exp (-v)) ≤
      Reg.pressure K₁ := by
  refine pressure_ge_of_trials (testChanges_isHermitian hK₁ hV hT t) (testChanges_isHermitian hK₂ hV hT t)
    (fun _ _ _ => ht) (fun _ _ => zero_le_one) (oneTrialError_nonneg ht hδ₀) hsmall
    (mul_le_one₀ ht1 (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)))
    (testChanges_trialEstimates hK₁ hV hT ht hVv hTΘ test₁)
    (testChanges_trialEstimates hK₂ hV hT ht hVv hTΘ test₂) herr fun σ _ => ?_
  rw [testChanges_ham_done, testChanges_ham_done]
  exact hcmp _

end Tests

/-! ### The localized test, Eq. (342) -/

/-- The rate `c` in Eq. (342). It depends only on the range. -/
def cutRate (r₀ : ℕ) : ℝ := Restoration.tailRate r₀ / 2

/-- The threshold `B` in Eq. (342), for `log s / (1 + b)` and for `s log s / v`. It depends only on the
range. -/
def cutThreshold (r₀ : ℕ) : ℝ :=
  Restoration.tailThreshold r₀ + (28 * flowConst + 16) / Restoration.tailRate r₀ + r₀

theorem cutRate_pos (r₀ : ℕ) : 0 < cutRate r₀ := half_pos (Restoration.tailRate_pos r₀)

namespace Trials

theorem extra_nonneg (r₀ : ℕ) : 0 ≤ (28 * flowConst + 16) / Restoration.tailRate r₀ :=
  div_nonneg (by have := flowConst_nonneg; linarith) (Restoration.tailRate_pos r₀).le

theorem tailThreshold_le (r₀ : ℕ) : Restoration.tailThreshold r₀ ≤ cutThreshold r₀ := by
  have h1 := extra_nonneg r₀
  have h2 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  unfold cutThreshold; linarith

theorem range_le_cutThreshold (r₀ : ℕ) : (r₀ : ℝ) + 1 ≤ cutThreshold r₀ := by
  have h1 := extra_nonneg r₀
  have h2 := Restoration.one_le_tailThreshold r₀
  unfold cutThreshold; linarith

end Trials

theorem one_le_cutThreshold (r₀ : ℕ) : 1 ≤ cutThreshold r₀ :=
  (Restoration.one_le_tailThreshold r₀).trans (Trials.tailThreshold_le r₀)

/-- A sufficient condition for `v ≤ s log s / B`, the hypothesis on the total norm `v` of the deleted
terms. -/
theorem cost_le_of_le_sqrt {r₀ : ℕ} {s v : ℝ} (hs0 : 0 < s) (hs : cutThreshold r₀ ≤ Real.log s)
    (hv : v ≤ √s) : cutThreshold r₀ * v ≤ s * Real.log s := by
  have h1 := one_le_cutThreshold r₀
  have h2 : 1 ≤ s := by have := Real.log_le_sub_one_of_pos hs0; linarith
  have h3 : √s ≤ s := by
    rw [Real.sqrt_le_left hs0.le, sq]
    exact le_mul_of_one_le_left hs0.le h2
  calc cutThreshold r₀ * v ≤ Real.log s * √s :=
        (mul_le_mul_of_nonneg_left hv (by linarith)).trans
          (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg s))
    _ ≤ Real.log s * s := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = _ := mul_comm _ _

section Local
variable {V I : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- **Ordinary data near a cut.** `F` is a finite family of Hermitian terms `h a` with supports `S a`, and
`X ⊆ F` lists the terms to be deleted. In the region `Λ` the family has strength at most `b`, the terms
contained in `Λ` act on at most `(2 r₀ + 1)²` sites, and every chain of terms inside `Λ` from a deleted
term to a term of `F` that leaves `Λ` has more than `m` members. -/
structure CutData (h : I → Op V q) (S : I → Finset V) (F X : Finset I) (Λ : Finset V) (b : ℝ)
    (r₀ m : ℕ) : Prop where
  sub : X ⊆ F
  inside : ∀ a ∈ X, S a ⊆ Λ
  herm : ∀ a ∈ F, (h a).IsHermitian
  supp : ∀ a ∈ F, SupportedOn (S a) (h a)
  size : ∀ a ∈ F, S a ⊆ Λ → h a ≠ 0 → #(S a) ≤ (2 * r₀ + 1) ^ 2
  nonneg : 0 ≤ b
  strength : ∀ x ∈ Λ, ∑ a ∈ F with x ∈ S a, ‖h a‖ ≤ b
  far : ∀ a ∈ X, ∀ c ∈ F, h c ≠ 0 → ¬ S c ⊆ Λ → ∀ k ≤ m,
    pathSum {a ∈ F | S a ⊆ Λ} (fun a => ‖h a‖) S (S c) k (S a) = 0

namespace Trials

omit [Fintype V] in
theorem pathSum_map {I' : Type*} (e : I ↪ I') (J : Finset I) (w : I' → ℝ) (S : I' → Finset V)
    (Y : Finset V) (k : ℕ) (X : Finset V) :
    pathSum (J.map e) w S Y k X = pathSum J (fun a => w (e a)) (fun a => S (e a)) Y k X := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    rw [pathSum_succ, pathSum_succ, filter_map, sum_map]
    exact sum_congr rfl fun a _ => by rw [ih]

/-- The factorial tail absorbs the cost of the test. -/
theorem cost_absorbed {c L M : ℝ} (hM : 0 ≤ M) (h1 : 16 ≤ c * L) (h2 : 28 * M ≤ c * L) :
    8 * (Real.exp (4 * M) * (3 * M * Real.exp (-c * L))) * Real.exp (2 * M) ≤
      Real.exp (-(c / 2) * L) := by
  have h3 : M ≤ Real.exp M := by have := Real.add_one_le_exp M; linarith
  have h4 : (24 : ℝ) ≤ Real.exp 4 := by
    have h5 := Real.exp_one_gt_d9
    have h6 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    calc (24 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ _ := by gcongr; linarith
  calc 8 * (Real.exp (4 * M) * (3 * M * Real.exp (-c * L))) * Real.exp (2 * M)
      = 24 * M * Real.exp (4 * M) * Real.exp (2 * M) * Real.exp (-c * L) := by ring
    _ ≤ Real.exp 4 * Real.exp M * Real.exp (4 * M) * Real.exp (2 * M) * Real.exp (-c * L) := by gcongr
    _ = Real.exp (4 + M + 4 * M + 2 * M + -c * L) := by simp only [Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

section Scaled
variable [DecidableEq I] {h : I → Op V q} {X : Finset I}

/-- The terms along the restoration: the deleted terms are multiplied by `w`. -/
def scaled (h : I → Op V q) (X : Finset I) (w : ℝ) (a : I) : Op V q :=
  if a ∈ X then (w : ℂ) • h a else h a

omit [Fintype V] [DecidableEq V] in
theorem sum_scaled {G : Finset I} (hX : X ⊆ G) (w : ℝ) :
    ∑ a ∈ G, scaled h X w a = ∑ a ∈ G, h a - ∑ a ∈ X, h a + (w : ℂ) • ∑ a ∈ X, h a := by
  have e : ∀ f : I → Op V q, ∑ a ∈ G, f a = ∑ a ∈ G \ X, f a + ∑ a ∈ X, f a := fun f =>
    (sum_sdiff hX).symm
  rw [e, e h, add_sub_cancel_right, smul_sum]
  congr 1
  · exact sum_congr rfl fun a ha => if_neg (mem_sdiff.mp ha).2
  · exact sum_congr rfl fun a ha => if_pos ha

theorem norm_scaled_le {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (a : I) : ‖scaled h X w a‖ ≤ ‖h a‖ := by
  unfold scaled
  split_ifs
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hw.2
  · exact le_rfl

end Scaled

end Trials

namespace CutData
variable {h : I → Op V q} {S : I → Finset V} {F X : Finset I} {Λ : Finset V} {b : ℝ} {r₀ m : ℕ}

theorem isHermitian_total (hD : CutData h S F X Λ b r₀ m) : (∑ a ∈ F, h a).IsHermitian :=
  EvoAux.isHermitian_sum hD.herm

theorem isHermitian_deleted (hD : CutData h S F X Λ b r₀ m) : (∑ a ∈ X, h a).IsHermitian :=
  EvoAux.isHermitian_sum fun a ha => hD.herm a (hD.sub ha)

theorem isHermitian_local (hD : CutData h S F X Λ b r₀ m) :
    (∑ a ∈ F with S a ⊆ Λ, h a).IsHermitian :=
  EvoAux.isHermitian_sum fun a ha => hD.herm a (mem_filter.mp ha).1

theorem supportedOn_deleted (hD : CutData h S F X Λ b r₀ m) : SupportedOn Λ (∑ a ∈ X, h a) :=
  SupportedOn.sum fun a ha => (hD.supp a (hD.sub ha)).mono (hD.inside a ha)

/-- The test is supported on `Λ`. By definition it depends only on the terms inside `Λ`. -/
theorem supportedOn_cutTest (hD : CutData h S F X Λ b r₀ m) :
    SupportedOn Λ (cutTest (∑ a ∈ F with S a ⊆ Λ, h a) (∑ a ∈ X, h a)) := by
  have h1 := hD.supportedOn_deleted
  have h2 : SupportedOn Λ (∑ a ∈ F with S a ⊆ Λ, h a) := SupportedOn.sum fun a ha =>
    (hD.supp a (mem_filter.mp ha).1).mono (mem_filter.mp ha).2
  have h3 := supportedOn_stepVi (hD.isHermitian_local.sub hD.isHermitian_deleted) hD.isHermitian_deleted
    (h2.sub h1) h1
  exact h3.mul h3.conjTranspose

/-- The norm of the test, Eq. (342). The constant `2 * flowConst` is absolute. -/
theorem norm_cutTest_le (hD : CutData h S F X Λ b r₀ m) {v : ℝ} (hv : ∑ a ∈ X, ‖h a‖ ≤ v) :
    ‖cutTest (∑ a ∈ F with S a ⊆ Λ, h a) (∑ a ∈ X, h a)‖ ≤ Real.exp (2 * flowConst * v) :=
  GibbsDepth.norm_cutTest_le hD.isHermitian_local hD.isHermitian_deleted ((norm_sum_le _ _).trans hv)

variable [DecidableEq I]

open Trials in
/-- **Restriction of the real-time evolution** along the restoration of the deleted terms. The operator
`R` off `Λ` is arbitrary, and the terms that leave `Λ` are far from the deleted term `h a`. -/
theorem evo_sub_le (hD : CutData h S F X Λ b r₀ m) {R : Op V q} (hR : R.IsHermitian)
    (hRs : SupportedOn Λᶜ R) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) {a : I} (ha : a ∈ X) (t : ℝ) :
    ‖evo (∑ a ∈ F, h a + R - ∑ a ∈ X, h a + (w : ℂ) • ∑ a ∈ X, h a) t (h a) -
        evo (∑ a ∈ F with S a ⊆ Λ, h a - ∑ a ∈ X, h a + (w : ℂ) • ∑ a ∈ X, h a) t (h a)‖ ≤
      ‖h a‖ * ((2 * r₀ + 1) ^ 2 * ((2 * (2 * r₀ + 1) ^ 2 * b * |t|) ^ (m + 2) / (m + 2).factorial *
        Real.exp (2 * (2 * r₀ + 1) ^ 2 * b * |t|))) := by
  have haF := hD.sub ha
  set J : Finset I := {a ∈ F | S a ⊆ Λ} with hJ
  have hXJ : X ⊆ J := fun c hc => mem_filter.mpr ⟨hD.sub hc, hD.inside c hc⟩
  -- the family with one more term for `R`
  let h' : Option I → Op V q := fun o => o.elim R (scaled h X w)
  let S' : Option I → Finset V := fun o => o.elim Λᶜ S
  have e1 : ∑ a ∈ insertNone F, h' a =
      ∑ a ∈ F, h a + R - ∑ a ∈ X, h a + (w : ℂ) • ∑ a ∈ X, h a := by
    rw [sum_insertNone]
    change R + ∑ a ∈ F, scaled h X w a = _
    rw [sum_scaled hD.sub]
    abel
  have e2 : ∑ a ∈ J.map Function.Embedding.some, h' a =
      ∑ a ∈ J, h a - ∑ a ∈ X, h a + (w : ℂ) • ∑ a ∈ X, h a := by
    rw [sum_map]
    exact sum_scaled hXJ w
  have hne : ∀ c, scaled h X w c ≠ 0 → h c ≠ 0 := fun c h0 h1 => h0 (by
    unfold scaled; rw [h1, smul_zero, ite_self])
  have hJF : J ⊆ F := filter_subset _ _
  have hmain := evo_restrict_exp (J := J.map Function.Embedding.some) (K := insertNone F) (h := h')
    (S := S') (X := S a) (A := h a) (W := Λ) (b := b) (κ := (2 * r₀ + 1) ^ 2) (k₀ := m + 1)
    (fun o ho => by
      obtain ⟨c, hc, rfl⟩ := mem_map.mp ho
      exact mem_insertNone.mpr fun d hd => by
        rw [Function.Embedding.some_apply, Option.mem_some_iff] at hd
        rw [← hd]; exact hJF hc)
    (fun o ho => by
      cases o with
      | none => exact hR
      | some c =>
        have hc := hD.herm c (mem_insertNone.mp ho c rfl)
        change (scaled h X w c).IsHermitian
        unfold scaled
        split_ifs
        exacts [isHermitian_real_smul hc w, hc])
    (fun o ho => by
      cases o with
      | none => exact hRs
      | some c =>
        have hc := hD.supp c (mem_insertNone.mp ho c rfl)
        change SupportedOn (S c) (scaled h X w c)
        unfold scaled
        split_ifs
        exacts [hc.smul _, hc])
    (hD.supp a haF) (hD.inside a ha)
    (fun o ho _ => by
      obtain ⟨c, hc, rfl⟩ := mem_map.mp ho
      exact (mem_filter.mp hc).2)
    (fun x hx => by
      refine le_trans (le_of_eq ?_) ((sum_le_sum fun c _ => norm_scaled_le (X := X) (h := h) hw c).trans
        (hD.strength x hx))
      rw [sum_filter, sum_insertNone, sum_filter]
      have h1 : ¬ x ∈ S' none := by
        change ¬ x ∈ Λᶜ
        rw [mem_compl, not_not]; exact hx
      rw [if_neg h1, zero_add]
      rfl)
    (Nat.one_le_pow _ _ (by omega))
    (fun o ho h0 => by
      obtain ⟨c, hc, rfl⟩ := mem_map.mp ho
      exact hD.size c (hJF hc) (mem_filter.mp hc).2 (hne c h0))
    (fun o ho h0 k hk => by
      obtain ⟨ho1, ho2⟩ := mem_sdiff.mp ho
      cases o with
      | none =>
        refine pathSum_eq_zero_of_disjoint ?_ (fun d hd _ => ?_) k
        · exact disjoint_compl_right.mono_left (hD.inside a ha)
        · obtain ⟨c, hc, rfl⟩ := mem_map.mp hd
          exact disjoint_compl_right.mono_left (mem_filter.mp hc).2
      | some c =>
        have hcF := mem_insertNone.mp ho1 c rfl
        have hcΛ : ¬ S c ⊆ Λ := fun h1 => ho2 (mem_map.mpr ⟨c, mem_filter.mpr ⟨hcF, h1⟩, rfl⟩)
        have h1 := hD.far a ha c hcF (hne c h0) hcΛ k (Nat.lt_succ_iff.mp hk)
        rw [pathSum_map]
        exact le_antisymm (le_trans (pathSum_mono (Subset.refl J)
          (fun d _ => norm_nonneg (scaled h X w d)) (fun d _ => norm_scaled_le hw d)
          (fun d _ => norm_nonneg (h d)) k (S a)) h1.le)
          (pathSum_nonneg (fun d _ => norm_nonneg (scaled h X w d)) k (S a)))
    t
  rw [e1, e2] at hmain
  refine hmain.trans ?_
  by_cases h0 : h a = 0
  · rw [h0, norm_zero, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hb := hD.nonneg
  have hc : (#(S a) : ℝ) ≤ (2 * r₀ + 1) ^ 2 := by
    exact_mod_cast hD.size a haF (hD.inside a ha) h0
  push_cast
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- The change of the generator when its Hamiltonian is restricted to the terms inside `Λ`. -/
theorem stepGen_sub_le (hD : CutData h S F X Λ b r₀ m) {ν : ℝ → ℂ} (hν : RapidKernel ν)
    {R : Op V q} (hR : R.IsHermitian) (hRs : SupportedOn Λᶜ R) {s v : ℝ} (hs0 : 0 < s)
    (hs : Restoration.tailThreshold r₀ * (1 + b) ≤ Real.log s) (hm : s ≤ 200 * (r₀ + 1) * (m + 1))
    (hv : ∑ a ∈ X, ‖h a‖ ≤ v) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    ‖stepGen ν (∑ a ∈ F, h a + R - ∑ a ∈ X, h a) (∑ a ∈ X, h a) w -
        stepGen ν (∑ a ∈ F with S a ⊆ Λ, h a - ∑ a ∈ X, h a) (∑ a ∈ X, h a) w‖ ≤
      3 * (flowConst * v) * Real.exp (-Restoration.tailRate r₀ * (s * Real.log s)) := by
  have hb := hD.nonneg
  have hv0 : 0 ≤ v := (sum_nonneg fun a _ => norm_nonneg (h a)).trans hv
  have hVh := hD.isHermitian_deleted
  have hA := isHermitian_path ((hD.isHermitian_total.add hR).sub hVh) hVh w
  have hA' := isHermitian_path (hD.isHermitian_local.sub hVh) hVh w
  have hl : 1 ≤ Real.log s := by
    refine le_trans ?_ hs
    have := Restoration.one_le_tailThreshold r₀
    nlinarith
  have hs1 : 1 ≤ s := by have := Real.log_le_sub_one_of_pos hs0; linarith
  set ε := Real.exp (-Restoration.tailRate r₀ * (s * Real.log s)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hnV : ‖∑ a ∈ X, h a‖ ≤ v := (norm_sum_le _ _).trans hv
  have hmain := norm_map_flowGen_sub_le hν (ContinuousLinearMap.id ℂ (Op V q)) hA hA' (∑ a ∈ X, h a)
    (T := √s) (δ := v * ε) (M := 2 * v) (Real.sqrt_nonneg s) (by positivity) (by positivity)
    (fun t ht => by
      rw [ContinuousLinearMap.id_apply, evo_sum, evo_sum, ← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun a ha => ?_)
        (le_trans (le_of_eq (sum_mul X (fun a => ‖h a‖) ε).symm)
          (mul_le_mul_of_nonneg_right hv hε0.le)))
      refine (hD.evo_sub_le hR hRs hw ha t).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact Restoration.factorial_tail_le hb hs0 hs hm ht)
    (fun t => by
      rw [ContinuousLinearMap.id_apply]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_evo hA, norm_evo hA']
      linarith)
  rw [ContinuousLinearMap.id_apply] at hmain
  refine hmain.trans ?_
  have h1 := Restoration.kernel_tail_le r₀ hs1
  have h2 := flowConst_nonneg
  calc flowConst * (v * ε + 2 * v * Real.exp (-(1 / 5) * Real.exp √s))
      ≤ flowConst * (v * ε + 2 * v * ε) := by gcongr
    _ = _ := by ring

/-- The ratio of the exact and the restricted right propagator. The factorial tail also absorbs the norms
of both propagators. -/
theorem ratio_le (hD : CutData h S F X Λ b r₀ m) {s v : ℝ} (hs0 : 0 < s)
    (hs : cutThreshold r₀ * (1 + b) ≤ Real.log s) (hm : s ≤ 200 * (r₀ + 1) * (m + 1))
    (hv : ∑ a ∈ X, ‖h a‖ ≤ v) (hvs : cutThreshold r₀ * v ≤ s * Real.log s) {R : Op V q}
    (hR : R.IsHermitian) (hRs : SupportedOn Λᶜ R) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧
      8 * y * Real.exp (2 * flowConst * v) ≤ Real.exp (-cutRate r₀ * (s * Real.log s)) ∧
      ‖stepVi (∑ a ∈ F, h a + R - ∑ a ∈ X, h a) (∑ a ∈ X, h a) *
        stepV (∑ a ∈ F with S a ⊆ Λ, h a - ∑ a ∈ X, h a) (∑ a ∈ X, h a) - 1‖ ≤ 2 * y := by
  have hb := hD.nonneg
  have hv0 : 0 ≤ v := (sum_nonneg fun a _ => norm_nonneg (h a)).trans hv
  have hB1 := one_le_cutThreshold r₀
  have hl : cutThreshold r₀ ≤ Real.log s := le_trans (by nlinarith) hs
  have hs1 : 1 ≤ s := by have := Real.log_le_sub_one_of_pos hs0; linarith
  have hc := Restoration.tailRate_pos r₀
  have hA := flowConst_nonneg
  have hts : Restoration.tailThreshold r₀ * (1 + b) ≤ Real.log s :=
    le_trans (mul_le_mul_of_nonneg_right (Trials.tailThreshold_le r₀) (by linarith)) hs
  have hgen := fun w hw => hD.stepGen_sub_le (w := w) rapid_F hR hRs hs0 hts hm hv hw
  have hB2 : (28 * flowConst + 16) / Restoration.tailRate r₀ ≤ cutThreshold r₀ := by
    have h1 := Restoration.one_le_tailThreshold r₀
    have h2 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
    unfold cutThreshold; linarith
  rw [div_le_iff₀ hc] at hB2
  unfold cutRate
  set c := Restoration.tailRate r₀
  set L := s * Real.log s
  have hLl : Real.log s ≤ L := le_mul_of_one_le_left (by linarith) hs1
  have n1 : 16 ≤ c * L := by
    have h1 : cutThreshold r₀ * c ≤ L * c := mul_le_mul_of_nonneg_right (hl.trans hLl) hc.le
    linarith
  have n2 : 28 * (flowConst * v) ≤ c * L := by
    have h1 : 28 * flowConst * v ≤ cutThreshold r₀ * c * v :=
      mul_le_mul_of_nonneg_right (by linarith) hv0
    have h2 : cutThreshold r₀ * v * c ≤ L * c := mul_le_mul_of_nonneg_right hvs hc.le
    linarith
  rw [mul_assoc 2 flowConst v]
  have hM0 : 0 ≤ flowConst * v := by positivity
  have habs := Trials.cost_absorbed hM0 n1 n2
  have hy0 : 0 ≤ Real.exp (4 * (flowConst * v)) * (3 * (flowConst * v) * Real.exp (-c * L)) := by
    positivity
  have hy1 : Real.exp (4 * (flowConst * v)) * (3 * (flowConst * v) * Real.exp (-c * L)) ≤ 1 := by
    have h1 : 1 ≤ Real.exp (2 * (flowConst * v)) := Real.one_le_exp (by positivity)
    have h2 : Real.exp (-(c / 2) * L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  exact ⟨_, hy0, hy1, habs, Trials.norm_ratio_sub_one_le (hD.isHermitian_total.add hR)
    hD.isHermitian_local hD.isHermitian_deleted ((norm_sum_le _ _).trans hv) (by positivity) hgen hy1⟩

/-- **The localized test, Eq. (342).** The Hamiltonian is `∑ h a + R`, where `R` is an arbitrary Hermitian
operator off `Λ`. The test is built from the terms inside `Λ` only. It represents the deletion of the
terms in `X` up to the relative error `e^{-c s log s}`, if `log s ≥ B (1 + b)`, the deleted terms have total
norm at most `v ≤ s log s / B`, and the collar has `m ≥ c' s` steps. -/
theorem cut_test (hD : CutData h S F X Λ b r₀ m) {s v : ℝ} (hs0 : 0 < s)
    (hs : cutThreshold r₀ * (1 + b) ≤ Real.log s) (hm : s ≤ 200 * (r₀ + 1) * (m + 1))
    (hv : ∑ a ∈ X, ‖h a‖ ≤ v) (hvs : cutThreshold r₀ * v ≤ s * Real.log s) {R : Op V q}
    (hR : R.IsHermitian) (hRs : SupportedOn Λᶜ R) :
    |partFn (∑ a ∈ F, h a + R - ∑ a ∈ X, h a) - (NormedSpace.exp (-(∑ a ∈ F, h a + R)) *
        cutTest (∑ a ∈ F with S a ⊆ Λ, h a) (∑ a ∈ X, h a)).trace.re| ≤
      Real.exp (-cutRate r₀ * (s * Real.log s)) * partFn (∑ a ∈ F, h a + R) := by
  obtain ⟨y, hy0, hy1, hy, hE⟩ := hD.ratio_le hs0 hs hm hv hvs hR hRs
  have hK := hD.isHermitian_total.add hR
  have hV := hD.isHermitian_deleted
  have h1 := Trials.norm_conj_sub_le (T := cutTest (∑ a ∈ F with S a ⊆ Λ, h a) (∑ a ∈ X, h a)) hy0 hy1 hE
  rw [← Trials.cutTest_eq_conj hD.isHermitian_local hV] at h1
  have e : partFn (∑ a ∈ F, h a + R - ∑ a ∈ X, h a) - (NormedSpace.exp (-(∑ a ∈ F, h a + R)) *
        cutTest (∑ a ∈ F with S a ⊆ Λ, h a) (∑ a ∈ X, h a)).trace.re =
      (NormedSpace.exp (-(∑ a ∈ F, h a + R)) * (cutTest (∑ a ∈ F, h a + R) (∑ a ∈ X, h a) -
        cutTest (∑ a ∈ F with S a ⊆ Λ, h a) (∑ a ∈ X, h a))).trace.re := by
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re, ← exact_test hK hV]
    rfl
  rw [e]
  refine (Trials.abs_trace_exp_mul_le hK _).trans (mul_le_mul_of_nonneg_right ?_
    (Trials.partFn_nonneg hK))
  exact h1.trans ((mul_le_mul_of_nonneg_left (hD.norm_cutTest_le hv) (by positivity)).trans hy)

/-- **The localized restoration, Eq. (372).** The deleted terms are restored by the right propagator `G`
with generators restricted to the terms inside `Λ`: up to the relative error `e^{-c s log s}` the partition
function of the full Hamiltonian is `Tr e^{-K} G G†`, where `K` is the Hamiltonian without the terms in
`X`. -/
theorem restored_test (hD : CutData h S F X Λ b r₀ m) {s v : ℝ} (hs0 : 0 < s)
    (hs : cutThreshold r₀ * (1 + b) ≤ Real.log s) (hm : s ≤ 200 * (r₀ + 1) * (m + 1))
    (hv : ∑ a ∈ X, ‖h a‖ ≤ v) (hvs : cutThreshold r₀ * v ≤ s * Real.log s) {R : Op V q}
    (hR : R.IsHermitian) (hRs : SupportedOn Λᶜ R) :
    let G := stepV (∑ a ∈ F with S a ⊆ Λ, h a - ∑ a ∈ X, h a) (∑ a ∈ X, h a)
    |(NormedSpace.exp (-(∑ a ∈ F, h a + R - ∑ a ∈ X, h a)) * (G * Gᴴ)).trace.re -
        partFn (∑ a ∈ F, h a + R)| ≤
      Real.exp (-cutRate r₀ * (s * Real.log s)) * partFn (∑ a ∈ F, h a + R) := by
  intro G
  obtain ⟨y, hy0, hy1, hy, hE⟩ := hD.ratio_le hs0 hs hm hv hvs hR hRs
  have hv0 : 0 ≤ v := (sum_nonneg fun a _ => norm_nonneg (h a)).trans hv
  have hK := hD.isHermitian_total.add hR
  have h1 := Trials.norm_conj_sub_le (T := 1) hy0 hy1 hE
  have e : partFn (∑ a ∈ F, h a + R) = (NormedSpace.exp (-(∑ a ∈ F, h a + R)) * 1).trace.re := by
    rw [Matrix.mul_one]; rfl
  rw [Trials.trace_restored_eq hK hD.isHermitian_deleted]
  nth_rewrite 1 [e]
  rw [← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub]
  refine (Trials.abs_trace_exp_mul_le hK _).trans (mul_le_mul_of_nonneg_right ?_
    (Trials.partFn_nonneg hK))
  have h2 : 1 ≤ Real.exp (2 * flowConst * v) :=
    Real.one_le_exp (by have := flowConst_nonneg; positivity)
  exact h1.trans ((mul_le_mul_of_nonneg_left (norm_one_matrix_le.trans h2) (by positivity)).trans hy)

end CutData

end Local

/-! ### Trials in disjoint regions of a spin system -/

section Regions
variable {V I μ : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {N : ℕ} {h : I → Op V q}
  {S : I → Finset V} {F : Finset I} {X : μ → Fin N → Finset I} {Λ : μ → Fin N → Finset V} {b : ℝ}
  {r₀ m : ℕ}

/-- The deleted terms `V` at the candidate `k` of the mark `j`. -/
def cutTerms (h : I → Op V q) (X : μ → Fin N → Finset I) (j : μ) (k : Fin N) : Op V q :=
  ∑ a ∈ X j k, h a

/-- The localized test `T` at the candidate `k` of the mark `j`. It depends only on the terms of the
family `F` inside the region `Λ j k`. -/
def cutTests (h : I → Op V q) (S : I → Finset V) (F : Finset I) (X : μ → Fin N → Finset I)
    (Λ : μ → Fin N → Finset V) (j : μ) (k : Fin N) : Op V q :=
  cutTest (∑ a ∈ F with S a ⊆ Λ j k, h a) (∑ a ∈ X j k, h a)

variable [Fintype μ]

/-- The changes at the other candidates do not reach the region of a candidate that has not been tried. -/
theorem Trials.supportedOn_changes (hD : ∀ j k, CutData h S F (X j k) (Λ j k) b r₀ m)
    (hΛ : ∀ j k j' k', (j, k) ≠ (j', k') → Disjoint (Λ j k) (Λ j' k')) (t : ℝ)
    {c : TrialConfig μ N Unit} {j : μ} {k : Fin N} (hc : c j = .fail k) :
    SupportedOn (Λ j k)ᶜ
      (∑ j', (testChanges (cutTerms h X) (cutTests h S F X Λ) t).atMark j' (c j')) := by
  refine SupportedOn.sum fun j' _ => ?_
  refine TrialChanges.atMark_induction _ (SupportedOn (Λ j k)ᶜ) (supportedOn_zero _)
    (fun _ _ h1 h2 => h1.add h2) j' _ (fun k' hk' => ?_) fun k' i hk' => ?_
  · refine SupportedOn.smul _ ((hD j' k').supportedOn_cutTest.compl_of_disjoint (hΛ _ _ _ _ ?_))
    rintro heq
    rw [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact lt_irrefl _ (hk' _ hc)
  · refine SupportedOn.neg ((hD j' k').supportedOn_deleted.compl_of_disjoint (hΛ _ _ _ _ ?_))
    rintro heq
    rw [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [hc] at hk'
    cases hk'

variable [DecidableEq I] [DecidableEq μ]

omit [DecidableEq μ] in
/-- **The localized tests are valid for every Hamiltonian that occurs in the trials**, since the regions of
different candidates are disjoint. -/
theorem testsValid_cuts (hD : ∀ j k, CutData h S F (X j k) (Λ j k) b r₀ m)
    (hΛ : ∀ j k j' k', (j, k) ≠ (j', k') → Disjoint (Λ j k) (Λ j' k')) {s v : ℝ} (hs0 : 0 < s)
    (hs : cutThreshold r₀ * (1 + b) ≤ Real.log s) (hm : s ≤ 200 * (r₀ + 1) * (m + 1))
    (hv : ∀ j k, ∑ a ∈ X j k, ‖h a‖ ≤ v) (hvs : cutThreshold r₀ * v ≤ s * Real.log s)
    {R : Op V q} (hR : R.IsHermitian) (hRs : ∀ j k, SupportedOn (Λ j k)ᶜ R) (t : ℝ) :
    TestsValid (∑ a ∈ F, h a + R) (cutTerms h X) (cutTests h S F X Λ) t
      (Real.exp (-cutRate r₀ * (s * Real.log s))) := by
  intro c j k hc
  set D := testChanges (cutTerms h X) (cutTests h S F X Λ) t with hDdef
  have h1 : (∑ j', D.atMark j' (c j')).IsHermitian := EvoAux.isHermitian_sum fun j' _ =>
    D.atMark_induction IsHermitian isHermitian_zero (fun _ _ h1 h2 => h1.add h2) j' _
      (fun k' _ => Trials.isHermitian_real_smul (cutTest_posSemidef _ _).isHermitian t)
      (fun k' _ _ => (hD j' k').isHermitian_deleted.neg)
  have h2 := Trials.supportedOn_changes hD hΛ t hc
  have h3 := (hD j k).cut_test hs0 hs hm (hv j k) hvs (hR.add h1) ((hRs j k).add h2)
  have e : D.ham (∑ a ∈ F, h a + R) c = ∑ a ∈ F, h a + (R + ∑ j', D.atMark j' (c j')) := by
    rw [TrialChanges.ham, add_assoc]
  rw [e]
  exact h3

/-- **Detaching squares, Section 14.2, for one Hamiltonian `∑ h a + R`.** The operator `R` is arbitrary off
the pairwise disjoint regions `Λ j k`. The partition function is a sum over the assignments of successes,
with coefficients `t^M` that do not depend on `R`. -/
theorem abs_sum_cuts_sub_le (hF : ∀ a ∈ F, (h a).IsHermitian)
    (hD : ∀ j k, CutData h S F (X j k) (Λ j k) b r₀ m)
    (hΛ : ∀ j k j' k', (j, k) ≠ (j', k') → Disjoint (Λ j k) (Λ j' k')) {s v t : ℝ} (hs0 : 0 < s)
    (hs : cutThreshold r₀ * (1 + b) ≤ Real.log s) (hm : s ≤ 200 * (r₀ + 1) * (m + 1)) (hv0 : 0 ≤ v)
    (hv : ∀ j k, ∑ a ∈ X j k, ‖h a‖ ≤ v) (hvs : cutThreshold r₀ * v ≤ s * Real.log s)
    {R : Op V q} (hR : R.IsHermitian) (hRs : ∀ j k, SupportedOn (Λ j k)ᶜ R)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) {δ : ℝ}
    (hδ : δ = oneTrialError t (Real.exp (-cutRate r₀ * (s * Real.log s))) (Real.exp (2 * flowConst * v)))
    (hsmall : δ ≤ t * Real.exp (-v) / 2)
    (herr : trialError (Fintype.card μ) N δ (t * Real.exp (-v)) ≤ 2) :
    |∑ σ : μ → Fin N, t ^ Fintype.card μ *
        partFn (successHam (∑ a ∈ F, h a + R) (cutTerms h X) (cutTests h S F X Λ) t σ) -
          partFn (∑ a ∈ F, h a + R)| ≤
      trialError (Fintype.card μ) N δ (t * Real.exp (-v)) * partFn (∑ a ∈ F, h a + R) := by
  subst hδ
  exact abs_sum_tests_sub_le ((EvoAux.isHermitian_sum hF).add hR)
    (fun j k => (hD j k).isHermitian_deleted) (fun j k => cutTest_posSemidef _ _) ht ht1 hv0
    (Real.exp_pos _).le (fun j k => (norm_sum_le _ _).trans (hv j k))
    (fun j k => (hD j k).norm_cutTest_le (hv j k)) (testsValid_cuts hD hΛ hs0 hs hm hv hvs hR hRs t)
    hsmall herr

/-- **Detaching squares, Section 14.2, for two Hamiltonians `∑ h a + R₁` and `∑ h a + R₂`** with common
ordinary terms. The operators `R₁` and `R₂` are arbitrary off the pairwise disjoint regions `Λ j k`. If
the pressures are ordered on every assignment of successes, up to `η`, then they are ordered up to `η` and
four times the error of the trials. -/
theorem pressure_ge_of_cuts [Nonempty (Word V q)] (hF : ∀ a ∈ F, (h a).IsHermitian)
    (hD : ∀ j k, CutData h S F (X j k) (Λ j k) b r₀ m)
    (hΛ : ∀ j k j' k', (j, k) ≠ (j', k') → Disjoint (Λ j k) (Λ j' k')) {s v t η : ℝ} (hs0 : 0 < s)
    (hs : cutThreshold r₀ * (1 + b) ≤ Real.log s) (hm : s ≤ 200 * (r₀ + 1) * (m + 1)) (hv0 : 0 ≤ v)
    (hv : ∀ j k, ∑ a ∈ X j k, ‖h a‖ ≤ v) (hvs : cutThreshold r₀ * v ≤ s * Real.log s)
    {R₁ R₂ : Op V q} (hR₁ : R₁.IsHermitian) (hR₂ : R₂.IsHermitian)
    (hRs₁ : ∀ j k, SupportedOn (Λ j k)ᶜ R₁) (hRs₂ : ∀ j k, SupportedOn (Λ j k)ᶜ R₂)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) {δ : ℝ}
    (hδ : δ = oneTrialError t (Real.exp (-cutRate r₀ * (s * Real.log s))) (Real.exp (2 * flowConst * v)))
    (hsmall : δ ≤ t * Real.exp (-v) / 2)
    (herr : trialError (Fintype.card μ) N δ (t * Real.exp (-v)) ≤ 1 / 4)
    (hcmp : ∀ σ : μ → Fin N,
      Reg.pressure (successHam (∑ a ∈ F, h a + R₂) (cutTerms h X) (cutTests h S F X Λ) t σ) - η ≤
        Reg.pressure (successHam (∑ a ∈ F, h a + R₁) (cutTerms h X) (cutTests h S F X Λ) t σ)) :
    Reg.pressure (∑ a ∈ F, h a + R₂) - η -
        4 * trialError (Fintype.card μ) N δ (t * Real.exp (-v)) ≤
      Reg.pressure (∑ a ∈ F, h a + R₁) := by
  subst hδ
  have hFs := EvoAux.isHermitian_sum hF
  exact pressure_ge_of_tests (hFs.add hR₁) (hFs.add hR₂) (fun j k => (hD j k).isHermitian_deleted)
    (fun j k => cutTest_posSemidef _ _) ht ht1 hv0 (Real.exp_pos _).le
    (fun j k => (norm_sum_le _ _).trans (hv j k)) (fun j k => (hD j k).norm_cutTest_le (hv j k))
    (testsValid_cuts hD hΛ hs0 hs hm hv hvs hR₁ hRs₁ t)
    (testsValid_cuts hD hΛ hs0 hs hm hv hvs hR₂ hRs₂ t) hsmall herr hcmp

end Regions

/-! ### The choice of the parameters, Eq. (346) -/

/-- The exponent `D₁` in the weight `t₀ = e^{-D₁ v}` of a trial, for losses below `s^{-a}`. -/
def trialCost (a : ℕ) : ℝ := 4 * flowConst + 2 * a + 4

/-- The threshold for `log s / (1 + b)` and for `s log s / v` in the trials. It depends only on the range
and on `a`. -/
def trialThreshold (r₀ a : ℕ) : ℝ := cutThreshold r₀ + (4 * a + 8) / cutRate r₀ + (8 * a + 8)

theorem trialCost_nonneg (a : ℕ) : 0 ≤ trialCost a := by
  have := flowConst_nonneg
  unfold trialCost; positivity

theorem cutThreshold_le_trialThreshold (r₀ a : ℕ) : cutThreshold r₀ ≤ trialThreshold r₀ a := by
  have h1 : 0 ≤ (4 * (a : ℝ) + 8) / cutRate r₀ := div_nonneg (by positivity) (cutRate_pos r₀).le
  have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  unfold trialThreshold; linarith

theorem le_trialThreshold (r₀ a : ℕ) : 8 * (a : ℝ) + 8 ≤ trialThreshold r₀ a := by
  have h1 : 0 ≤ (4 * (a : ℝ) + 8) / cutRate r₀ := div_nonneg (by positivity) (cutRate_pos r₀).le
  have h2 := one_le_cutThreshold r₀
  unfold trialThreshold; linarith

namespace Trials

theorem exp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ two_pos (by have := Real.add_one_le_exp (1 : ℝ); linarith)

theorem exp_sub_one_le (y : ℝ) : Real.exp (y - 1) ≤ Real.exp y / 2 := by
  rw [sub_eq_add_neg, Real.exp_add]
  have := mul_le_mul_of_nonneg_left exp_neg_one_le (Real.exp_pos y).le
  linarith

/-- The error of one trial with `t = e^{-D v}`. -/
theorem oneTrialError_eq (a : ℕ) (v y : ℝ) :
    oneTrialError (Real.exp (-trialCost a * v)) (Real.exp (-y)) (Real.exp (2 * flowConst * v)) =
      Real.exp (-trialCost a * v) * Real.exp (-y) +
        Real.exp (-trialCost a * v) * Real.exp (-(2 * a + 4) * v) / 2 := by
  have e : (Real.exp (-trialCost a * v) * Real.exp (2 * flowConst * v)) ^ 2 =
      Real.exp (-trialCost a * v) * Real.exp (-(2 * a + 4) * v) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    unfold trialCost
    push_cast
    ring
  rw [oneTrialError, e]

theorem oneTrialError_le (a : ℕ) {v y : ℝ} (hv : 1 ≤ v) (hy : v + 2 ≤ y) :
    oneTrialError (Real.exp (-trialCost a * v)) (Real.exp (-y)) (Real.exp (2 * flowConst * v)) ≤
      Real.exp (-trialCost a * v) * Real.exp (-v) / 2 := by
  have ha : (0 : ℝ) ≤ a * v := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have e1 : Real.exp (-y) ≤ Real.exp (-v) / 4 := by
    have h1 : Real.exp (-y) ≤ Real.exp (-v - 1 - 1) := Real.exp_le_exp.mpr (by linarith)
    have h2 := exp_sub_one_le (-v - 1)
    have h3 := exp_sub_one_le (-v)
    linarith
  have e2 : Real.exp (-(2 * a + 4) * v) ≤ Real.exp (-v) / 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans (exp_sub_one_le (-v))
  have ht := (Real.exp_pos (-trialCost a * v)).le
  rw [oneTrialError_eq]
  have h1 := mul_le_mul_of_nonneg_left e1 ht
  have h2 := mul_le_mul_of_nonneg_left e2 ht
  linarith

/-- The accumulated error of a list. -/
theorem accumulated_le {a N : ℕ} {x v y : ℝ} (hxv : x ≤ v)
    (hy : 2 * v + (2 * a + 2) * x + 1 ≤ y) (hN : N ≤ Real.exp ((trialCost a + 2) * v)) :
    N * oneTrialError (Real.exp (-trialCost a * v)) (Real.exp (-y)) (Real.exp (2 * flowConst * v)) ≤
      Real.exp (-(2 * a + 2) * x) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have h0 : 0 ≤ oneTrialError (Real.exp (-trialCost a * v)) (Real.exp (-y))
      (Real.exp (2 * flowConst * v)) := by unfold oneTrialError; positivity
  refine (mul_le_mul_of_nonneg_right hN h0).trans ?_
  have h2 : Real.exp ((trialCost a + 2) * v) * oneTrialError (Real.exp (-trialCost a * v)) (Real.exp (-y))
      (Real.exp (2 * flowConst * v)) = Real.exp (2 * v - y) + Real.exp (-(2 * a + 2) * v) / 2 := by
    rw [oneTrialError_eq, mul_add, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    · ring
    · congr 1; ring
  have h3 : Real.exp (2 * v - y) ≤ Real.exp (-(2 * a + 2) * x) / 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans (exp_sub_one_le _)
  have h4 : Real.exp (-(2 * a + 2) * v) ≤ Real.exp (-(2 * a + 2) * x) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hxv (by positivity : 0 ≤ 2 * (a : ℝ) + 2)
    linarith
  rw [h2]; linarith

/-- The weight of an exhausted list. -/
theorem exhausted_le {a N : ℕ} {x v : ℝ} (hv : 0 ≤ v)
    (hN : (4 * a + 4) * x * Real.exp ((trialCost a + 1) * v) ≤ N) :
    (1 - Real.exp (-trialCost a * v) * Real.exp (-v) / 2) ^ N ≤ Real.exp (-(2 * a + 2) * x) := by
  have hp : Real.exp (-trialCost a * v) * Real.exp (-v) = Real.exp (-((trialCost a + 1) * v)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h0 : 0 ≤ (trialCost a + 1) * v := mul_nonneg (by linarith [trialCost_nonneg a]) hv
  rw [hp]
  set p := Real.exp (-((trialCost a + 1) * v)) with hpdef
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc (1 - p / 2) ^ N ≤ Real.exp (-(p / 2)) ^ N := by
        refine pow_le_pow_left₀ (by linarith) ?_ _
        have := Real.add_one_le_exp (-(p / 2)); linarith
    _ = Real.exp (N * -(p / 2)) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have h1 := mul_le_mul_of_nonneg_right hN (Real.exp_pos (-((trialCost a + 1) * v))).le
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← hpdef] at h1
        linarith

/-- **The parameters, Eq. (346).** Let `D = trialCost a`. With the weight `t = e^{-D v}`, at most `s^a` marks
and `N` candidates at each mark, where `N` is between `(4 a + 4) (log s) e^{(D + 1) v}` and `e^{(D + 2) v}`,
all losses are below `s^{-a}`. -/
theorem trial_parameters {r₀ a M N : ℕ} {s v : ℝ} (hs0 : 0 < s)
    (hs : trialThreshold r₀ a ≤ Real.log s) (hsv : Real.log s ≤ v)
    (hvs : trialThreshold r₀ a * v ≤ s * Real.log s) (hM : (M : ℝ) ≤ s ^ a)
    (hN₁ : (4 * a + 4) * Real.log s * Real.exp ((trialCost a + 1) * v) ≤ N)
    (hN₂ : N ≤ Real.exp ((trialCost a + 2) * v)) {t δ : ℝ} (ht : t = Real.exp (-trialCost a * v))
    (hδ : δ = oneTrialError t (Real.exp (-cutRate r₀ * (s * Real.log s))) (Real.exp (2 * flowConst * v))) :
    δ ≤ t * Real.exp (-v) / 2 ∧ trialError M N δ (t * Real.exp (-v)) ≤ 1 / 4 ∧
      4 * trialError M N δ (t * Real.exp (-v)) ≤ 1 / s ^ a := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hc := cutRate_pos r₀
  have hx8 : 8 * (a : ℝ) + 8 ≤ Real.log s := (le_trialThreshold r₀ a).trans hs
  have hBc : 4 * (a : ℝ) + 8 ≤ trialThreshold r₀ a * cutRate r₀ := by
    have h1 : (4 * (a : ℝ) + 8) / cutRate r₀ ≤ trialThreshold r₀ a := by
      have := one_le_cutThreshold r₀
      unfold trialThreshold; linarith
    rwa [div_le_iff₀ hc] at h1
  have hsx : s = Real.exp (Real.log s) := (Real.exp_log hs0).symm
  have hsge : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
  generalize Real.log s = x at *
  generalize trialThreshold r₀ a = B at *
  generalize cutRate r₀ = c at *
  have hx0 : 0 ≤ x := by linarith
  have hv0 : 0 ≤ v := by linarith
  -- the threshold gives `(4 a + 8) v ≤ c s log s` and `(4 a + 8) log s ≤ c s log s`
  have k1 : (4 * (a : ℝ) + 8) * v ≤ c * (s * x) := by
    calc (4 * (a : ℝ) + 8) * v ≤ B * c * v := mul_le_mul_of_nonneg_right hBc hv0
      _ = c * (B * v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvs hc.le
  have k2 : (4 * (a : ℝ) + 8) * x ≤ c * (s * x) := by
    calc (4 * (a : ℝ) + 8) * x ≤ B * c * x := mul_le_mul_of_nonneg_right hBc hx0
      _ ≤ s * c * x := by gcongr; linarith
      _ = _ := by ring
  have k3 : 0 ≤ (a : ℝ) * v := by positivity
  have k4 : 0 ≤ (a : ℝ) * x := by positivity
  rw [neg_mul] at hδ
  subst ht hδ
  refine ⟨oneTrialError_le a (by linarith) (by linarith), ?_⟩
  have e1 := accumulated_le (N := N) (y := c * (s * x)) hsv (by linarith) hN₂
  have e2 := exhausted_le hv0 hN₁
  have h0 : 0 ≤ oneTrialError (Real.exp (-trialCost a * v)) (Real.exp (-(c * (s * x))))
      (Real.exp (2 * flowConst * v)) := by unfold oneTrialError; positivity
  generalize oneTrialError (Real.exp (-trialCost a * v)) (Real.exp (-(c * (s * x))))
    (Real.exp (2 * flowConst * v)) = δ at *
  have hp1 : Real.exp (-trialCost a * v) * Real.exp (-v) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by have := mul_nonneg (trialCost_nonneg a) hv0; linarith)
  generalize Real.exp (-trialCost a * v) * Real.exp (-v) = p at *
  have hsa : s ^ a = Real.exp (a * x) := by rw [Real.exp_nat_mul, ← hsx]
  have herr : trialError M N δ p ≤ 4 * (Real.exp (-2 * x) * Real.exp (-(a * x))) := by
    have h1 : trialError M N δ p ≤
        2 * (s ^ a * (Real.exp (-(2 * a + 2) * x) + Real.exp (-(2 * a + 2) * x))) := by
      have h2 : 0 ≤ N * δ + (1 - p / 2) ^ N := add_nonneg (by positivity) (pow_nonneg (by linarith) _)
      exact mul_le_mul_of_nonneg_left (mul_le_mul hM (add_le_add e1 e2) h2 (by positivity)) zero_le_two
    refine h1.trans (le_of_eq ?_)
    have h2 : Real.exp (-2 * x) * Real.exp (-(a * x)) =
        Real.exp (a * x) * Real.exp (-(2 * a + 2) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h2, hsa]; ring
  have h16 : Real.exp (-2 * x) ≤ 1 / 16 := by
    calc Real.exp (-2 * x) ≤ Real.exp ((4 : ℕ) * (-1)) := Real.exp_le_exp.mpr (by push_cast; linarith)
      _ = Real.exp (-1) ^ 4 := Real.exp_nat_mul _ _
      _ ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le 4
      _ = _ := by norm_num
  have hq0 := Real.exp_pos (-((a : ℝ) * x))
  have hq : Real.exp (-(a * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 : 1 / s ^ a = Real.exp (-(a * x)) := by rw [hsa, Real.exp_neg, one_div]
  have h2 := mul_le_mul_of_nonneg_right h16 hq0.le
  rw [h1]
  exact ⟨by linarith, by linarith⟩

end Trials

/-- There is a number `N` of candidates that satisfies the two conditions of Eq. (346). -/
theorem exists_trial_count {r₀ a : ℕ} {s v : ℝ} (hs : trialThreshold r₀ a ≤ Real.log s)
    (hsv : Real.log s ≤ v) : ∃ N : ℕ,
      (4 * a + 4) * Real.log s * Real.exp ((trialCost a + 1) * v) ≤ N ∧
        N ≤ Real.exp ((trialCost a + 2) * v) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hx8 : 8 * (a : ℝ) + 8 ≤ Real.log s := (le_trialThreshold r₀ a).trans hs
  generalize Real.log s = x at *
  have hx0 : 0 ≤ x := by linarith
  refine ⟨⌈(4 * a + 4) * x * Real.exp ((trialCost a + 1) * v)⌉₊, Nat.le_ceil _, ?_⟩
  have h1 := (Nat.ceil_lt_add_one (a := (4 * a + 4) * x * Real.exp ((trialCost a + 1) * v))
    (by positivity)).le
  refine h1.trans ?_
  have h2 : 1 ≤ Real.exp ((trialCost a + 1) * v) :=
    Real.one_le_exp (mul_nonneg (by linarith [trialCost_nonneg a]) (by linarith))
  have h3 : (4 * a + 4) * x + 1 ≤ Real.exp v := by
    refine le_trans ?_ (Real.exp_le_exp.mpr hsv)
    have h4 := Real.quadratic_le_exp_of_nonneg hx0
    nlinarith
  calc (4 * a + 4) * x * Real.exp ((trialCost a + 1) * v) + 1
      ≤ (4 * a + 4) * x * Real.exp ((trialCost a + 1) * v) + Real.exp ((trialCost a + 1) * v) := by
        linarith
    _ = ((4 * a + 4) * x + 1) * Real.exp ((trialCost a + 1) * v) := by ring
    _ ≤ Real.exp v * Real.exp ((trialCost a + 1) * v) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-! ### The torus -/

section Torus
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b)

/-- The terms of a local interaction satisfy the hypotheses at a cut, if the region `Λ` contains the ball
of radius `s` about every deleted term. -/
theorem Interaction.cutData {F X : Finset (Finset (Site L))} {Λ : Finset (Site L)} {s : ℕ}
    (hs : r₀ + 1 ≤ s) (hX : X ⊆ F) (hΛ : ∀ Z ∈ X, ∀ x ∈ Z, ∀ y, Site.dist x y ≤ s → y ∈ Λ) :
    CutData H.term id F X Λ b r₀ (s / (r₀ + 1) - 1) where
  sub := hX
  inside Z hZ x hx := hΛ Z hZ x hx x (by rw [EvoAux.site_dist_self]; exact Nat.zero_le _)
  herm Z _ := H.hermitian Z
  supp Z _ := H.support Z
  size Z _ _ h0 := EvoAux.card_le_of_diamLE (H.range Z h0)
  nonneg := Restoration.strength_nonneg H
  strength x _ := (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ F))
    fun Z _ _ => norm_nonneg _).trans (H.strength x)
  far Z hZ Y _ hY0 hYΛ k hk := by
    refine pathSum_eq_zero_of_dist EvoAux.site_dist_self EvoAux.site_dist_triangle
      (fun Z' _ h0 => H.range Z' (norm_ne_zero_iff.mp h0)) fun x hx y hy => ?_
    obtain ⟨y', hy', hy'Λ⟩ := not_subset.mp hYΛ
    have h1 : s < Site.dist x y' := lt_of_not_ge fun h => hy'Λ (hΛ Z hZ x hx y' h)
    have h2 := EvoAux.site_dist_triangle x y y'
    have h3 := H.range Y hY0 y hy y' hy'
    have h4 : s / (r₀ + 1) * (r₀ + 1) ≤ s := Nat.div_mul_le_self _ _
    have h5 : 1 ≤ s / (r₀ + 1) := Nat.div_pos hs (Nat.succ_pos _)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h5
    rw [hm] at h4 hk
    have h6 : k * r₀ ≤ m * r₀ := Nat.mul_le_mul_right _ (by omega)
    have h7 : (m + 1) * (r₀ + 1) = m * r₀ + m + r₀ + 1 := by ring
    omega

namespace Trials

theorem steps_ge {r₀ s : ℕ} (hs : r₀ + 1 ≤ s) :
    (s : ℝ) ≤ 200 * (r₀ + 1) * ((s / (r₀ + 1) - 1 : ℕ) + 1) := by
  have h1 : 1 ≤ s / (r₀ + 1) := Nat.div_pos hs (Nat.succ_pos _)
  have h2 : s < (r₀ + 1) * (s / (r₀ + 1) + 1) := Nat.lt_mul_div_succ s (Nat.succ_pos _)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h1
  rw [hm] at h2 ⊢
  have h3 : s ≤ 200 * (r₀ + 1) * (m + 1) := by nlinarith
  rw [Nat.add_sub_cancel]
  exact_mod_cast h3

/-- The threshold makes the collar longer than the range. -/
theorem collar_facts {r₀ s : ℕ} {b : ℝ} (hb : 0 ≤ b) (hs : cutThreshold r₀ * (1 + b) ≤ Real.log s) :
    (0 : ℝ) < s ∧ r₀ + 1 ≤ s := by
  have h1 := range_le_cutThreshold r₀
  have h2 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  have h3 : cutThreshold r₀ ≤ Real.log s := le_trans (by nlinarith) hs
  have h4 : (0 : ℝ) < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero] at h3; linarith
    · exact_mod_cast h0
  have h5 : (r₀ : ℝ) + 1 ≤ s := by have := Real.log_le_sub_one_of_pos h4; linarith
  exact ⟨h4, by exact_mod_cast h5⟩

end Trials

/-- **The localized test on the torus, Eq. (342).** Let `X` be terms from a finite family `F` of terms of
range `r₀` and strength `b`, with total norm at most `v`, and let `Λ` contain the ball of radius `s` about
each of them. The test is built from the terms of `F` inside `Λ`. It is positive, supported on `Λ` and of
norm at most `e^{C v}`. It represents the deletion of the terms in `X` up to the relative error
`e^{-c s log s}`, for every additional Hermitian operator `R` off `Λ`. -/
theorem Interaction.cut_test {F X : Finset (Finset (Site L))} {Λ : Finset (Site L)} {s : ℕ} {v : ℝ}
    (hX : X ⊆ F) (hΛ : ∀ Z ∈ X, ∀ x ∈ Z, ∀ y, Site.dist x y ≤ s → y ∈ Λ)
    (hs : cutThreshold r₀ * (1 + b) ≤ Real.log s) (hv : ∑ Z ∈ X, ‖H.term Z‖ ≤ v)
    (hvs : cutThreshold r₀ * v ≤ s * Real.log s) :
    let T₀ := cutTest (∑ Z ∈ F with Z ⊆ Λ, H.term Z) (∑ Z ∈ X, H.term Z)
    T₀.PosSemidef ∧ SupportedOn Λ T₀ ∧ ‖T₀‖ ≤ Real.exp (2 * flowConst * v) ∧
      ∀ R : Op (Site L) q, R.IsHermitian → SupportedOn Λᶜ R →
        |partFn (∑ Z ∈ F, H.term Z + R - ∑ Z ∈ X, H.term Z) -
            (NormedSpace.exp (-(∑ Z ∈ F, H.term Z + R)) * T₀).trace.re| ≤
          Real.exp (-cutRate r₀ * (s * Real.log s)) * partFn (∑ Z ∈ F, H.term Z + R) := by
  obtain ⟨hs0, hrs⟩ := Trials.collar_facts (Restoration.strength_nonneg H) hs
  have hD := H.cutData hrs hX hΛ
  exact ⟨cutTest_posSemidef _ _, hD.supportedOn_cutTest, hD.norm_cutTest_le hv, fun R hR hRs =>
    hD.cut_test hs0 hs (Trials.steps_ge hrs) hv hvs hR hRs⟩

variable {μ : Type*} [Fintype μ] {N : ℕ}

/-- **The data of Section 14.2 on the torus.** The ordinary terms form a finite family `F`. At the
candidate `k : Fin N` of the mark `j` the terms in `X j k`, of total norm at most `v`, are deleted. The
region `Λ j k` contains their balls of radius `s`, for example a small square with its collar, and the
regions of different candidates are disjoint. The other hypotheses fix the scales. With
`B = trialThreshold r₀ a` and `D = trialCost a` they are `log s ≥ B (1 + b)` and `log s ≤ v ≤ s log s / B`,
at most `s^a` marks, and a number of candidates between `(4 a + 4) (log s) e^{(D + 1) v}` and
`e^{(D + 2) v}` as in Eq. (346), see `exists_trial_count`. -/
structure Interaction.SquareTrials (a : ℕ) (F : Finset (Finset (Site L)))
    (X : μ → Fin N → Finset (Finset (Site L))) (Λ : μ → Fin N → Finset (Site L)) (s : ℕ) (v : ℝ) :
    Prop where
  terms : ∀ j k, X j k ⊆ F
  collar : ∀ j k, ∀ Z ∈ X j k, ∀ x ∈ Z, ∀ y, Site.dist x y ≤ s → y ∈ Λ j k
  disjoint : ∀ j k j' k', (j, k) ≠ (j', k') → Disjoint (Λ j k) (Λ j' k')
  norm_le : ∀ j k, ∑ Z ∈ X j k, ‖H.term Z‖ ≤ v
  threshold : trialThreshold r₀ a * (1 + b) ≤ Real.log s
  log_le : Real.log s ≤ v
  cost_le : trialThreshold r₀ a * v ≤ s * Real.log s
  marks : (Fintype.card μ : ℝ) ≤ (s : ℝ) ^ a
  count_ge : (4 * a + 4) * Real.log s * Real.exp ((trialCost a + 1) * v) ≤ N
  count_le : N ≤ Real.exp ((trialCost a + 2) * v)

namespace Interaction.SquareTrials
variable {H} {a : ℕ} {F : Finset (Finset (Site L))} {X : μ → Fin N → Finset (Finset (Site L))}
  {Λ : μ → Fin N → Finset (Site L)} {s : ℕ} {v : ℝ}

theorem cutThreshold_le (h : H.SquareTrials a F X Λ s v) : cutThreshold r₀ * (1 + b) ≤ Real.log s :=
  (mul_le_mul_of_nonneg_right (cutThreshold_le_trialThreshold r₀ a)
    (by linarith [Restoration.strength_nonneg H])).trans h.threshold

theorem trialThreshold_le (h : H.SquareTrials a F X Λ s v) : trialThreshold r₀ a ≤ Real.log s := by
  have h1 := Restoration.strength_nonneg H
  have h2 := (one_le_cutThreshold r₀).trans (cutThreshold_le_trialThreshold r₀ a)
  exact le_trans (by nlinarith) h.threshold

theorem v_nonneg (h : H.SquareTrials a F X Λ s v) : 0 ≤ v := by
  have h1 := le_trialThreshold r₀ a
  have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  linarith [h.trialThreshold_le, h.log_le]

theorem cut_cost_le (h : H.SquareTrials a F X Λ s v) : cutThreshold r₀ * v ≤ s * Real.log s :=
  (mul_le_mul_of_nonneg_right (cutThreshold_le_trialThreshold r₀ a) h.v_nonneg).trans h.cost_le

theorem scale_facts (h : H.SquareTrials a F X Λ s v) : (0 : ℝ) < s ∧ r₀ + 1 ≤ s :=
  Trials.collar_facts (Restoration.strength_nonneg H) h.cutThreshold_le

theorem cutData (h : H.SquareTrials a F X Λ s v) (j : μ) (k : Fin N) :
    CutData H.term id F (X j k) (Λ j k) b r₀ (s / (r₀ + 1) - 1) :=
  H.cutData h.scale_facts.2 (h.terms j k) (h.collar j k)

theorem weight_le_one (h : H.SquareTrials a F X Λ s v) : Real.exp (-trialCost a * v) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith [mul_nonneg (trialCost_nonneg a) h.v_nonneg])

/-- Every addition of a failure is positive, supported on its region and of norm at most one. -/
theorem failure (h : H.SquareTrials a F X Λ s v) (j : μ) (k : Fin N) :
    (((Real.exp (-trialCost a * v) : ℝ) : ℂ) • cutTests H.term id F X Λ j k).PosSemidef ∧
      SupportedOn (Λ j k)
        (((Real.exp (-trialCost a * v) : ℝ) : ℂ) • cutTests H.term id F X Λ j k) ∧
      ‖((Real.exp (-trialCost a * v) : ℝ) : ℂ) • cutTests H.term id F X Λ j k‖ ≤ 1 := by
  refine ⟨CkgGap.posSemidef_smul_nonneg (cutTest_posSemidef _ _) (Real.exp_pos _).le,
    (h.cutData j k).supportedOn_cutTest.smul _, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left ((h.cutData j k).norm_cutTest_le (h.norm_le j k))
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_one_iff.mpr ?_
  have h1 : 0 ≤ (a : ℝ) * v := mul_nonneg (Nat.cast_nonneg _) h.v_nonneg
  have h2 := mul_nonneg flowConst_nonneg h.v_nonneg
  have h3 := h.v_nonneg
  unfold trialCost
  linarith

variable [DecidableEq μ]

/-- **Eq. (346) on the torus.** The partition function is a sum over the assignments `σ` of successes, with
the coefficients `t^M`, up to the relative error `s^{-a} / 4`. The coefficients do not depend on the
operator `R` off the regions. -/
theorem abs_sum_sub_le (h : H.SquareTrials a F X Λ s v) {R : Op (Site L) q} (hR : R.IsHermitian)
    (hRs : ∀ j k, SupportedOn (Λ j k)ᶜ R) :
    |∑ σ : μ → Fin N, Real.exp (-trialCost a * v) ^ Fintype.card μ *
        partFn (successHam (∑ Z ∈ F, H.term Z + R) (cutTerms H.term X) (cutTests H.term id F X Λ)
          (Real.exp (-trialCost a * v)) σ) - partFn (∑ Z ∈ F, H.term Z + R)| ≤
      1 / (4 * (s : ℝ) ^ a) * partFn (∑ Z ∈ F, H.term Z + R) := by
  obtain ⟨h1, h2, h3⟩ := Trials.trial_parameters (r₀ := r₀) (M := Fintype.card μ) h.scale_facts.1
    h.trialThreshold_le h.log_le h.cost_le h.marks h.count_ge h.count_le rfl rfl
  refine (abs_sum_cuts_sub_le (fun Z _ => H.hermitian Z) h.cutData h.disjoint h.scale_facts.1
    h.cutThreshold_le (Trials.steps_ge h.scale_facts.2) h.v_nonneg h.norm_le h.cut_cost_le hR hRs
    (Real.exp_pos _).le h.weight_le_one rfl h1 (h2.trans (by norm_num))).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Trials.partFn_nonneg
    ((EvoAux.isHermitian_sum fun Z _ => H.hermitian Z).add hR))
  have e : 1 / (4 * (s : ℝ) ^ a) = 1 / (s : ℝ) ^ a / 4 := by rw [mul_comm, div_mul_eq_div_div]
  rw [e]
  linarith

/-- **Detaching small squares on the torus, Section 14.2.** Two Hamiltonians `∑ H.term Z + R₁` and
`∑ H.term Z + R₂` have the same ordinary terms `F`, and `R₁`, `R₂` are arbitrary Hermitian operators off
the regions of the candidates. If their pressures are ordered on every assignment `σ` of successes, up to
`η`, then they are ordered up to `η + s^{-a}`. -/
theorem pressure_ge [NeZero q] (h : H.SquareTrials a F X Λ s v) {R₁ R₂ : Op (Site L) q}
    (hR₁ : R₁.IsHermitian) (hR₂ : R₂.IsHermitian) (hRs₁ : ∀ j k, SupportedOn (Λ j k)ᶜ R₁)
    (hRs₂ : ∀ j k, SupportedOn (Λ j k)ᶜ R₂) {η : ℝ}
    (hcmp : ∀ σ : μ → Fin N,
      Reg.pressure (successHam (∑ Z ∈ F, H.term Z + R₂) (cutTerms H.term X)
        (cutTests H.term id F X Λ) (Real.exp (-trialCost a * v)) σ) - η ≤
      Reg.pressure (successHam (∑ Z ∈ F, H.term Z + R₁) (cutTerms H.term X)
        (cutTests H.term id F X Λ) (Real.exp (-trialCost a * v)) σ)) :
    Reg.pressure (∑ Z ∈ F, H.term Z + R₂) - η - 1 / (s : ℝ) ^ a ≤
      Reg.pressure (∑ Z ∈ F, H.term Z + R₁) := by
  obtain ⟨h1, h2, h3⟩ := Trials.trial_parameters (r₀ := r₀) (M := Fintype.card μ) h.scale_facts.1
    h.trialThreshold_le h.log_le h.cost_le h.marks h.count_ge h.count_le rfl rfl
  have h4 := pressure_ge_of_cuts (fun Z _ => H.hermitian Z) h.cutData h.disjoint h.scale_facts.1
    h.cutThreshold_le (Trials.steps_ge h.scale_facts.2) h.v_nonneg h.norm_le h.cut_cost_le hR₁ hR₂ hRs₁ hRs₂
    (Real.exp_pos _).le h.weight_le_one rfl h1 h2 hcmp
  linarith

end Interaction.SquareTrials

end Torus

end GibbsDepth
