import GibbsDepth.LocalProjection
import GibbsDepth.OrderCriterion
import GibbsDepth.ThermalAux
import GibbsDepth.FlowProducts
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Time averages as finite sums with positive weights

The generators of the restoration, Eq. (87), and the localized projections, Eq. (527), are averages of
real-time evolutions with weights that are entire functions with fast decay. For circuits these averages are
replaced by finite sums. The number of terms is polynomial in the length of the time interval, in the norm of
the Hamiltonian and in the logarithm of the accuracy, and the sum of the absolute values of the coefficients
is bounded by a constant. The nodes and coefficients do not depend on the Hamiltonian.

* `Quadrature.exists_rule`: a rule on `[0, 1]` with positive weights and at most `N + 1` nodes that is exact
  for polynomials of degree less than `N`. This is Carathéodory's theorem for the moment curve.
* `Quadrature.norm_integral_sub_rule_le`: the error `O(M 2^{-N})` for entire functions bounded by `M` near the
  interval.
* `Quadrature.exists_strip_rule`: the rule on `[-T, T]`, composed of unit intervals.
* `exists_flow_rule`: the generators `flowGen ν K P` as sums `∑ c_i e^{i t_i K} P e^{-i t_i K}`.
* `exists_gauss_rule`: the Gaussian averages of the unitaries `e^{i t H}`.
-/

noncomputable section
open Matrix MeasureTheory Set Finset
open scoped Matrix.Norms.L2Operator Topology Interval

namespace GibbsDepth

namespace Quadrature

/-! ### Taylor polynomials of entire functions -/

section Taylor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The Taylor polynomial of degree less than `N` of an entire function `f` with `‖f‖ ≤ M` on the disk of
radius `R` has error at most `2 M 2^{-N}` on the disk of radius `R / 2`. -/
theorem exists_poly {f : ℂ → E} (hf : Differentiable ℂ f) {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z, ‖z - c‖ ≤ R → ‖f z‖ ≤ M) (N : ℕ) :
    ∃ a : ℕ → E, ∀ z, ‖z - c‖ ≤ R / 2 →
      ‖(∑ i ∈ Finset.range N, (z - c) ^ i • a i) - f z‖ ≤ 2 * M * (1 / 2) ^ N := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (by simpa using hR.le))
  refine ⟨fun i => ((i.factorial : ℂ)⁻¹) • iteratedDeriv i f c, fun z hz => ?_⟩
  have h1 := Complex.hasSum_taylorSeries_on_ball (f := f) (c := c) (r := R) (z := z) hf.differentiableOn
    (mem_ball_iff_norm.mpr (by linarith))
  have h2 : ∀ n : ℕ, ‖((n.factorial : ℂ)⁻¹) • (z - c) ^ n • iteratedDeriv n f c‖ ≤
      M * (1 / 2) ^ n := fun n => by
    have h3 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR (f := f) (c := c)
      hf.diffContOnCl fun w hw => hM w (mem_sphere_iff_norm.mp hw).le
    have h4 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [norm_smul, norm_smul, norm_inv, Complex.norm_natCast, norm_pow]
    calc (n.factorial : ℝ)⁻¹ * (‖z - c‖ ^ n * ‖iteratedDeriv n f c‖)
        ≤ (n.factorial : ℝ)⁻¹ * ((R / 2) ^ n * (n.factorial * M / R ^ n)) := by
          gcongr
      _ = M * (1 / 2) ^ n := by
          have e : (R / 2) ^ n = R ^ n * (1 / 2) ^ n := by rw [← mul_pow]; congr 1; ring
          have h5 : R ^ n ≠ 0 := (pow_pos hR n).ne'
          rw [e]; field_simp
  have h5 := norm_sub_le_of_geometric_bound_of_hasSum (by norm_num) h2 h1 N
  have e : ∑ i ∈ Finset.range N, (z - c) ^ i • ((i.factorial : ℂ)⁻¹ • iteratedDeriv i f c) =
      ∑ i ∈ Finset.range N, ((i.factorial : ℂ)⁻¹) • (z - c) ^ i • iteratedDeriv i f c :=
    Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [e]
  refine h5.trans_eq ?_
  norm_num
  ring

end Taylor

/-! ### Positive quadrature -/

/-- **A quadrature rule on `[0, 1]`** with positive weights and total weight one, which is exact for
polynomials of degree less than `N`. -/
structure Rule (N : ℕ) where
  m : ℕ
  x : Fin m → ℝ
  p : Fin m → ℝ
  card_le : m ≤ N + 1
  mem : ∀ i, x i ∈ Icc (0 : ℝ) 1
  pos : ∀ i, 0 ≤ p i
  sum_eq : ∑ i, p i = 1
  exact : ∀ P : Polynomial ℝ, P.natDegree < N → ∑ i, p i * P.eval (x i) = ∫ t in (0 : ℝ)..1, P.eval t

theorem exists_rule (N : ℕ) : Nonempty (Rule N) := by
  classical
  -- the moment curve
  let φ : ℝ → (Fin N → ℝ) := fun t k => t ^ (k : ℕ)
  have hφ : Continuous φ := by fun_prop
  set S : Set (Fin N → ℝ) := φ '' Icc 0 1 with hS
  have hSc : IsCompact S := isCompact_Icc.image hφ
  have hconv : IsCompact (convexHull ℝ S) := OrderCriterion.isCompact_convexHull hSc
  haveI : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hmem : ∫ t in Ioc (0 : ℝ) 1, φ t ∈ convexHull ℝ S := by
    refine (convex_convexHull ℝ S).integral_mem hconv.isClosed ?_ ?_
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
      exact subset_convexHull ℝ S ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
    · exact (hφ.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  obtain ⟨ι, hι, z, w, hz, hind, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  have hz' : ∀ i, ∃ t ∈ Icc (0 : ℝ) 1, φ t = z i := fun i => hz ⟨i, rfl⟩
  choose t ht htz using hz'
  have hcard : Fintype.card ι ≤ N + 1 := by
    have h1 := hind.card_le_finrank_succ
    have h2 := (Submodule.finrank_le (vectorSpan ℝ (Set.range z)))
    rw [Module.finrank_fin_fun] at h2
    omega
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨Fintype.card ι, fun i => t (e i), fun i => w (e i), hcard, fun i => ht _, fun i => (hw _).le, ?_,
    fun P hP => ?_⟩⟩
  · rw [e.sum_comp w, hw1]
  · -- polynomials are combinations of the moments
    have key : ∀ k < N, ∑ i, w i * t i ^ k = ∫ s in (0 : ℝ)..1, s ^ k := fun k hk => by
      have h1 := congrFun hsum ⟨k, hk⟩
      rw [Finset.sum_apply] at h1
      have h2 : (∫ s in Ioc (0 : ℝ) 1, φ s) ⟨k, hk⟩ = ∫ s in Ioc (0 : ℝ) 1, s ^ k := by
        have hint : Integrable φ (volume.restrict (Ioc (0 : ℝ) 1)) :=
          (hφ.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ)
          ⟨k, hk⟩).integral_comp_comm hint).symm
      rw [h2, ← intervalIntegral.integral_of_le zero_le_one] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← htz i]
    rw [(e.sum_comp fun i => w i * P.eval (t i))]
    have h3 : ∀ s : ℝ, P.eval s = ∑ k ∈ Finset.range N, P.coeff k * s ^ k := fun s =>
      Polynomial.eval_eq_sum_range' hP s
    simp only [h3]
    rw [intervalIntegral.integral_finset_sum fun k _ => (by fun_prop : Continuous fun s : ℝ =>
      P.coeff k * s ^ k).intervalIntegrable _ _]
    simp only [intervalIntegral.integral_const_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← key k (Finset.mem_range.mp hk), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

section Error
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **The error of a rule.** For an entire function that is bounded by `M` in the unit disk around the center
of the interval `[a, a + 1]`, the integral over the interval agrees with the sum up to `4 M 2^{-N}`. -/
theorem Rule.norm_integral_sub_le {N : ℕ} (r : Rule N) {f : ℂ → E} (hf : Differentiable ℂ f) {a M : ℝ}
    (hM : ∀ z : ℂ, ‖z - ((a + 1 / 2 : ℝ) : ℂ)‖ ≤ 1 → ‖f z‖ ≤ M) :
    ‖(∫ t in a..(a + 1), f t) - ∑ i, (r.p i : ℂ) • f ((a + r.x i : ℝ) : ℂ)‖ ≤ 4 * M * (1 / 2) ^ N := by
  set c : ℝ := a + 1 / 2 with hc
  obtain ⟨A, hA⟩ := exists_poly hf one_pos hM N
  set g : ℝ → E := fun t => ∑ i ∈ Finset.range N, ((t : ℂ) - (c : ℂ)) ^ i • A i with hg
  have hgc : Continuous g := by fun_prop
  have hfc : Continuous fun t : ℝ => f t := hf.continuous.comp Complex.continuous_ofReal
  have hdist : ∀ t ∈ Icc a (a + 1), ‖g t - f t‖ ≤ 2 * M * (1 / 2) ^ N := fun t ht => by
    refine hA t ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- exactness for the Taylor polynomial
  have hexact : ∫ t in a..(a + 1), g t = ∑ i, (r.p i : ℂ) • g (a + r.x i) := by
    have h1 : ∀ k < N, ((∑ i, r.p i * (a + r.x i - c) ^ k : ℝ) : ℂ) =
        ∫ t in a..(a + 1), ((t : ℂ) - (c : ℂ)) ^ k := by
      intro k hk
      have h2 := r.exact ((Polynomial.X + Polynomial.C (a - c)) ^ k) (by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]; exact hk)
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h2
      have h3 : ∫ t in (0 : ℝ)..1, (t + (a - c)) ^ k = ∫ t in a..(a + 1), (t - c) ^ k := by
        have h4 := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1)
          (fun t : ℝ => (t - c) ^ k) a
        rw [zero_add, add_comm 1 a] at h4
        rw [← h4]
        exact intervalIntegral.integral_congr fun t _ => by ring_nf
      have h5 : ∑ i, r.p i * (a + r.x i - c) ^ k = ∑ i, r.p i * (r.x i + (a - c)) ^ k :=
        Finset.sum_congr rfl fun i _ => by ring_nf
      rw [h5, h2, h3, ← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun t _ => by push_cast; rfl
    rw [hg]
    rw [intervalIntegral.integral_finset_sum fun k _ => (by fun_prop : Continuous fun t : ℝ =>
      ((t : ℂ) - (c : ℂ)) ^ k • A k).intervalIntegrable _ _]
    simp only [intervalIntegral.integral_smul_const, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    refine (congrArg (· • A k) (h1 k (Finset.mem_range.mp hk)).symm).trans ?_
    push_cast
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm
  have hM' : 0 ≤ 2 * M * (1 / 2) ^ N := (norm_nonneg _).trans (hdist a ⟨le_rfl, by linarith⟩)
  have h1 : ‖(∫ t in a..(a + 1), f t) - ∫ t in a..(a + 1), g t‖ ≤ 2 * M * (1 / 2) ^ N := by
    rw [← intervalIntegral.integral_sub (hfc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M * (1 / 2) ^ N)
      fun t ht => ?_).trans ?_
    · rw [uIoc_of_le (by linarith)] at ht
      rw [norm_sub_rev]
      exact hdist t ⟨ht.1.le, ht.2⟩
    · rw [add_sub_cancel_left, abs_one, mul_one]
  have h2 : ‖∑ i, (r.p i : ℂ) • g (a + r.x i) - ∑ i, (r.p i : ℂ) • f ((a + r.x i : ℝ) : ℂ)‖ ≤
      2 * M * (1 / 2) ^ N := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i, r.p i * (2 * M * (1 / 2) ^ N) := norm_sum_le_of_le _ fun i _ => by
          rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (r.pos i)]
          refine mul_le_mul_of_nonneg_left (hdist _ ⟨?_, ?_⟩) (r.pos i)
          · linarith [(r.mem i).1]
          · linarith [(r.mem i).2]
      _ = _ := by rw [← Finset.sum_mul, r.sum_eq, one_mul]
  calc _ = ‖((∫ t in a..(a + 1), f t) - ∫ t in a..(a + 1), g t) +
        (∑ i, (r.p i : ℂ) • g (a + r.x i) - ∑ i, (r.p i : ℂ) • f ((a + r.x i : ℝ) : ℂ))‖ := by
        rw [hexact]; congr 1; abel
    _ ≤ 2 * M * (1 / 2) ^ N + 2 * M * (1 / 2) ^ N := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

/-- **The rule on `[-T, T]`**, one rule on every unit interval. -/
theorem Rule.norm_integral_sub_le_of_strip {N : ℕ} (r : Rule N) (T : ℕ) {f : ℂ → E} (hf : Differentiable ℂ f)
    {M : ℝ} (hM : ∀ z : ℂ, |z.im| ≤ 1 → |z.re| ≤ T + 1 → ‖f z‖ ≤ M) :
    ‖(∫ t in (-(T : ℝ))..T, f t) -
        ∑ k : Fin (2 * T), ∑ i, (r.p i : ℂ) • f ((-(T : ℝ) + k + r.x i : ℝ) : ℂ)‖ ≤
      8 * T * M * (1 / 2) ^ N := by
  have hfc : Continuous fun t : ℝ => f t := hf.continuous.comp Complex.continuous_ofReal
  have h1 : ∫ t in (-(T : ℝ))..T, f t =
      ∑ k ∈ Finset.range (2 * T), ∫ t in (-(T : ℝ) + k)..(-(T : ℝ) + k + 1), f t := by
    have h2 := intervalIntegral.sum_integral_adjacent_intervals (f := fun t : ℝ => f t) (μ := volume)
      (a := fun k : ℕ => -(T : ℝ) + k) (n := 2 * T) fun k _ => hfc.intervalIntegrable _ _
    have e1 : -(T : ℝ) + ((2 * T : ℕ) : ℝ) = T := by push_cast; ring
    simp only [Nat.cast_zero, add_zero, e1] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_add, Nat.cast_one, add_assoc]
  rw [h1, Fin.sum_univ_eq_sum_range (fun k : ℕ => ∑ i, (r.p i : ℂ) •
    f ((-(T : ℝ) + k + r.x i : ℝ) : ℂ)) (2 * T),
    ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k ∈ Finset.range (2 * T), 4 * M * (1 / 2) ^ N := norm_sum_le_of_le _ fun k hk => by
        refine r.norm_integral_sub_le hf fun z hz => ?_
        have hk' : (k : ℝ) + 1 ≤ 2 * T := by exact_mod_cast Finset.mem_range.mp hk
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have h3 := (Complex.abs_re_le_norm _).trans hz
        have h4 := (Complex.abs_im_le_norm _).trans hz
        rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h3
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h4
        exact hM z h4 (abs_le.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- The tail of the rule: the sum of the absolute weights for a function that decays exponentially. -/
theorem Rule.sum_abs_le {N : ℕ} (r : Rule N) (T : ℕ) {w : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ t, w t ≤ D * Real.exp (-|t|)) :
    ∑ k : Fin (2 * T), ∑ i, r.p i * w (-(T : ℝ) + k + r.x i) ≤ 9 * D := by
  have h1 : ∀ k : ℕ, ∑ i, r.p i * w (-(T : ℝ) + k + r.x i) ≤
      D * Real.exp 1 * Real.exp (-|(-(T : ℝ) + k)|) := fun k => by
    calc _ ≤ ∑ i, r.p i * (D * Real.exp 1 * Real.exp (-|(-(T : ℝ) + k)|)) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hw _).trans ?_) (r.pos i)
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD
          have h2 := abs_sub_abs_le_abs_sub (-(T : ℝ) + k) (-(T : ℝ) + k + r.x i)
          have h3 : |(-(T : ℝ) + k) - (-(T : ℝ) + k + r.x i)| ≤ 1 := by
            rw [show (-(T : ℝ) + k) - (-(T : ℝ) + k + r.x i) = -r.x i by ring, abs_neg,
              abs_of_nonneg (r.mem i).1]
            exact (r.mem i).2
          linarith
      _ = _ := by rw [← Finset.sum_mul, r.sum_eq, one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ∑ i, r.p i * w (-(T : ℝ) + k + r.x i)) (2 * T)]
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [← Finset.mul_sum]
  -- two geometric series
  have hgeo : ∀ n : ℕ, ∑ k ∈ Finset.range n, Real.exp (-(k : ℝ)) ≤ 1 / (1 - Real.exp (-1)) := fun n => by
    have h2 : ∀ k : ℕ, Real.exp (-(k : ℝ)) = Real.exp (-1) ^ k := fun k => by
      rw [← Real.exp_nat_mul]; congr 1; ring
    simp only [h2]
    have h3 : Real.exp (-1) < 1 := by have := Real.exp_neg_one_lt_d9; linarith
    rw [geom_sum_eq h3.ne, one_div, div_eq_mul_inv, ← neg_sub (1 : ℝ) (Real.exp (-1)), inv_neg, mul_neg,
      ← neg_mul]
    refine mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) ?_
    have := pow_pos (Real.exp_pos (-1)) n
    linarith
  have h4 : ∑ k ∈ Finset.range (2 * T), Real.exp (-|(-(T : ℝ) + k)|) ≤ 2 * (1 / (1 - Real.exp (-1))) := by
    rw [two_mul T, Finset.sum_range_add, two_mul]
    refine add_le_add ?_ ?_
    · rw [← Finset.sum_range_reflect]
      refine (Finset.sum_le_sum fun k hk => ?_).trans (hgeo T)
      have hk' := Finset.mem_range.mp hk
      have h5 : ((T - 1 - k : ℕ) : ℝ) = T - 1 - k := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [h5]
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [show -(T : ℝ) + (T - 1 - k) = -(1 + k) by ring, abs_neg, abs_of_nonneg (by positivity)]
      linarith
    · refine (Finset.sum_le_sum fun k _ => ?_).trans (hgeo T)
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [show -(T : ℝ) + ((T + k : ℕ) : ℝ) = k by push_cast; ring, abs_of_nonneg (Nat.cast_nonneg k)]
  have h6 : Real.exp 1 * (2 * (1 / (1 - Real.exp (-1)))) ≤ 9 := by
    have h7 := Real.exp_neg_one_lt_d9
    have h8 := Real.exp_one_lt_d9
    have h9 : 1 / (1 - Real.exp (-1)) ≤ 1.6 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h10 := Real.exp_pos (1 : ℝ)
    calc Real.exp 1 * (2 * (1 / (1 - Real.exp (-1)))) ≤ Real.exp 1 * (2 * 1.6) :=
          mul_le_mul_of_nonneg_left (by linarith) h10.le
      _ ≤ 9 := by linarith
  calc _ ≤ D * Real.exp 1 * (2 * (1 / (1 - Real.exp (-1)))) :=
        mul_le_mul_of_nonneg_left h4 (mul_nonneg hD (Real.exp_pos _).le)
    _ = D * (Real.exp 1 * (2 * (1 / (1 - Real.exp (-1))))) := by ring
    _ ≤ D * 9 := mul_le_mul_of_nonneg_left h6 hD
    _ = 9 * D := mul_comm _ _

end Error

/-! ### Evolutions at complex times -/

section Exp
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The evolution at a complex time. -/
def evoC (K P : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  NormedSpace.exp ((Complex.I * z) • K) * P * NormedSpace.exp (-(Complex.I * z) • K)

theorem evoC_ofReal (K P : Matrix n n ℂ) (t : ℝ) : evoC K P t = evo K t P := rfl

theorem differentiable_exp_smul (K : Matrix n n ℂ) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ fun z => NormedSpace.exp (g z • K) := by
  have h1 : Differentiable ℂ (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) := fun x =>
    (NormedSpace.exp_analytic (𝕂 := ℂ) x).differentiableAt
  exact h1.comp (hg.smul_const K)

theorem differentiable_evoC (K P : Matrix n n ℂ) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ fun z => evoC K P (g z) := by
  have h1 := differentiable_exp_smul K (g := fun z => Complex.I * g z) (hg.const_mul _)
  have h2 := differentiable_exp_smul K (g := fun z => -(Complex.I * g z)) (hg.const_mul _).neg
  exact (h1.mul (differentiable_const P)).mul h2

theorem norm_exp_smul_le (K : Matrix n n ℂ) {κ R : ℝ} (hκ : ‖K‖ ≤ κ) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖NormedSpace.exp (z • K)‖ ≤ Real.exp (R * κ) := by
  refine (Restoration.norm_exp_le_exp _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul]
  exact mul_le_mul hz hκ (norm_nonneg _) ((norm_nonneg _).trans hz)

theorem norm_evoC_le (K P : Matrix n n ℂ) {κ R : ℝ} (hκ : ‖K‖ ≤ κ) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖evoC K P z‖ ≤ Real.exp (2 * R * κ) * ‖P‖ := by
  have h1 : ‖Complex.I * z‖ ≤ R := by rwa [norm_mul, Complex.norm_I, one_mul]
  have h2 := norm_exp_smul_le K hκ h1
  have h3 := norm_exp_smul_le K hκ (R := R) (z := -(Complex.I * z)) (by rwa [norm_neg])
  calc ‖evoC K P z‖ ≤ Real.exp (R * κ) * ‖P‖ * Real.exp (R * κ) :=
        (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) h3 (norm_nonneg _) (by positivity))
    _ = Real.exp (R * κ) * Real.exp (R * κ) * ‖P‖ := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

end Exp

/-! ### The kernels as entire functions -/

/-- The kernels `ν` as entire functions: `σ = 0` is `nuA`, and `σ = 1` is `nuF`. -/
def kerC (σ : Bool) (z : ℂ) : ℂ :=
  (Kernel.mass : ℂ)⁻¹ * Kernel.bump (z + (if σ then (1 / 2 : ℝ) else (0 : ℝ) : ℝ) * Complex.I)

/-- The two kernels. -/
def ker (σ : Bool) : ℝ → ℂ := if σ then Kernel.nuF else Kernel.nuA

theorem rapid_ker (σ : Bool) : RapidKernel (ker σ) := by
  cases σ
  exacts [rapid_A, rapid_F]

theorem kerC_ofReal (σ : Bool) (t : ℝ) : kerC σ t = ker σ t := by
  cases σ <;> simp [kerC, ker, Kernel.nuA, Kernel.nuF]

theorem differentiable_kerC (σ : Bool) : Differentiable ℂ (kerC σ) :=
  (Kernel.differentiable_bump.comp (differentiable_id.add_const _)).const_mul _

theorem norm_kerC_le (σ : Bool) {z : ℂ} (hz : |z.im| ≤ 1) : ‖kerC σ z‖ ≤ Kernel.mass⁻¹ := by
  rw [kerC, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Kernel.mass_pos.le]
  refine mul_le_of_le_one_right (inv_nonneg.mpr Kernel.mass_pos.le) ?_
  rw [Kernel.bump, Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, neg_nonpos]
  set w : ℂ := z + (if σ then (1 / 2 : ℝ) else (0 : ℝ) : ℝ) * Complex.I with hw
  have h1 : (Complex.cosh w).re = Real.cosh w.re * Real.cos w.im := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    simp [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : |w.im| ≤ 3 / 2 := by
    have h3 : w.im = z.im + (if σ then (1 / 2 : ℝ) else (0 : ℝ) : ℝ) := by simp [hw]
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    cases σ <;> norm_num <;> linarith
  rw [h1]
  refine mul_nonneg (Real.cosh_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · have := Real.pi_gt_three; linarith [(abs_le.mp h2).1]
  · have := Real.pi_gt_three; linarith [(abs_le.mp h2).2]

/-- The first moment of a kernel decays exponentially. -/
theorem norm_ker_mul_le (σ : Bool) (t : ℝ) : ‖ker σ t‖ * |t| ≤ 26 * Kernel.mass⁻¹ * Real.exp (-|t|) := by
  have h0 := (rapid_ker σ).bound t
  have hm : 0 ≤ Kernel.mass⁻¹ := inv_nonneg.mpr Kernel.mass_pos.le
  have h1 : |t| ≤ Real.exp (|t| - 1) := by linarith [Real.add_one_le_exp (|t| - 1)]
  have h2 : Real.exp (-(4 / 5) * Real.cosh t) * |t| ≤ 26 * Real.exp (-|t|) := by
    have h3 : Real.exp 3.2 ≤ 26 := by
      have h4 := Real.exp_one_lt_d9
      have h5 : Real.exp 0.2 ≤ 1.26 := by
        have h6 := Real.exp_bound_div_one_sub_of_interval (x := 0.2) (by norm_num) (by norm_num)
        norm_num at h6 ⊢
        linarith
      have e : Real.exp 3.2 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.2 := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
      have h7 := Real.exp_pos (1 : ℝ)
      calc Real.exp 3.2 ≤ 2.7183 * 2.7183 * 2.7183 * 1.26 := by rw [e]; gcongr <;> linarith
        _ ≤ 26 := by norm_num
    have h8 := Kernel.one_add_sq_le_cosh t
    calc Real.exp (-(4 / 5) * Real.cosh t) * |t| ≤ Real.exp (-(4 / 5) * Real.cosh t) * Real.exp (|t| - 1) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-(4 / 5) * Real.cosh t + (|t| - 1)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (3.2 + -|t|) := by
          refine Real.exp_le_exp.mpr ?_
          have h9 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
          nlinarith [sq_nonneg (|t| - 5)]
      _ = Real.exp 3.2 * Real.exp (-|t|) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  calc ‖ker σ t‖ * |t| ≤ Kernel.mass⁻¹ * Real.exp (-(4 / 5) * Real.cosh t) * |t| :=
        mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
    _ = Kernel.mass⁻¹ * (Real.exp (-(4 / 5) * Real.cosh t) * |t|) := by ring
    _ ≤ Kernel.mass⁻¹ * (26 * Real.exp (-|t|)) := mul_le_mul_of_nonneg_left h2 hm
    _ = _ := by ring

/-- The length scale in the moments of the kernels. -/
def momentLength (k : ℕ) : ℝ := 4 * Real.log (k + 2) + 4

theorem four_le_momentLength (k : ℕ) : 4 ≤ momentLength k := by
  have : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  unfold momentLength
  linarith

/-- The powers of the time are controlled by a part of the kernel. -/
theorem exp_cosh_mul_pow_le (k : ℕ) (t : ℝ) :
    Real.exp (-(1 / 5) * Real.cosh t) * |t| ^ k ≤ momentLength k ^ k := by
  have h4 := four_le_momentLength k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases le_total |t| (momentLength k) with h | h
  · refine le_trans ?_ (pow_le_pow_left₀ (abs_nonneg t) h k)
    refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr ?_)
    have := Real.cosh_pos t
    linarith
  · refine le_trans ?_ (one_le_pow₀ (by linarith : 1 ≤ momentLength k))
    set τ := |t| with hτ
    have hτ0 : 0 < τ := by linarith
    have h1 : τ ^ k = Real.exp (k * Real.log τ) := by rw [Real.exp_nat_mul, Real.exp_log hτ0]
    have h2 : Real.exp τ / 2 ≤ Real.cosh t := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      have := Real.exp_pos (-|t|)
      rw [← hτ] at this ⊢
      linarith
    have h3 : ((k : ℝ) + 2) ^ 2 * Real.exp 2 ≤ Real.exp (τ / 2) := by
      have e1 : ((k : ℝ) + 2) ^ 2 * Real.exp 2 = Real.exp (2 * Real.log (k + 2) + 2) := by
        rw [Real.exp_add, two_mul (Real.log _), Real.exp_add, Real.exp_log (by linarith)]; ring
      rw [e1]
      refine Real.exp_le_exp.mpr ?_
      unfold momentLength at h
      linarith
    have h5 : τ / 2 ≤ Real.exp (τ / 2) := by linarith [Real.add_one_le_exp (τ / 2)]
    have h6 : (5 : ℝ) ≤ Real.exp 2 := by
      have h7 := Real.quadratic_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num)
      norm_num at h7 ⊢
      linarith
    have h7 : (k : ℝ) * τ ≤ Real.exp τ / 10 := by
      have e2 : Real.exp τ = Real.exp (τ / 2) * Real.exp (τ / 2) := by rw [← Real.exp_add]; congr 1; ring
      have h8 : ((k : ℝ) + 2) ^ 2 * 5 * (τ / 2) ≤ Real.exp τ := by
        rw [e2]
        refine mul_le_mul (le_trans ?_ h3) h5 (by positivity) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left h6 (by positivity)
      have h10 : (4 : ℝ) * k ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
      have h9 : (k : ℝ) * τ * 10 ≤ ((k : ℝ) + 2) ^ 2 * 5 * (τ / 2) := by
        calc (k : ℝ) * τ * 10 = 4 * k * (5 * (τ / 2)) := by ring
          _ ≤ ((k : ℝ) + 2) ^ 2 * (5 * (τ / 2)) := mul_le_mul_of_nonneg_right h10 (by positivity)
          _ = _ := by ring
      linarith
    have h8 : Real.log τ ≤ τ := (Real.log_le_sub_one_of_pos hτ0).trans (by linarith)
    rw [h1, ← Real.exp_add]
    refine Real.exp_le_one_iff.mpr ?_
    have h9 := mul_le_mul_of_nonneg_left h8 hk
    linarith

/-- The moments of a kernel decay exponentially. -/
theorem norm_ker_mul_pow_le (σ : Bool) (k : ℕ) (t : ℝ) :
    ‖ker σ t‖ * |t| * |t| ^ k ≤ 160 * Kernel.mass⁻¹ * momentLength k ^ k * Real.exp (-|t|) := by
  have h0 := (rapid_ker σ).bound t
  have hm : 0 ≤ Kernel.mass⁻¹ := inv_nonneg.mpr Kernel.mass_pos.le
  have h1 : |t| ≤ Real.exp (|t| - 1) := by linarith [Real.add_one_le_exp (|t| - 1)]
  have h2 : Real.exp (-(3 / 5) * Real.cosh t) * |t| ≤ 160 * Real.exp (-|t|) := by
    have h3 : Real.exp 5.07 ≤ 160 := by
      have h4 := Real.exp_one_lt_d9
      have h5 : Real.exp 0.07 ≤ 1.076 := by
        have h6 := Real.exp_bound_div_one_sub_of_interval (x := 0.07) (by norm_num) (by norm_num)
        norm_num at h6 ⊢
        linarith
      have e : Real.exp 5.07 = Real.exp 1 ^ 5 * Real.exp 0.07 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      have h7 := Real.exp_pos (1 : ℝ)
      calc Real.exp 5.07 ≤ 2.71829 ^ 5 * 1.076 := by rw [e]; gcongr; linarith
        _ ≤ 160 := by norm_num
    have h8 := Kernel.one_add_sq_le_cosh t
    calc Real.exp (-(3 / 5) * Real.cosh t) * |t| ≤ Real.exp (-(3 / 5) * Real.cosh t) * Real.exp (|t| - 1) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-(3 / 5) * Real.cosh t + (|t| - 1)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (5.07 + -|t|) := by
          refine Real.exp_le_exp.mpr ?_
          have h9 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
          nlinarith [sq_nonneg (|t| - 20 / 3)]
      _ = Real.exp 5.07 * Real.exp (-|t|) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have h3 := exp_cosh_mul_pow_le k t
  have h4 : 0 ≤ momentLength k := by linarith [four_le_momentLength k]
  have e : Real.exp (-(4 / 5) * Real.cosh t) =
      Real.exp (-(3 / 5) * Real.cosh t) * Real.exp (-(1 / 5) * Real.cosh t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖ker σ t‖ * |t| * |t| ^ k ≤ Kernel.mass⁻¹ * Real.exp (-(4 / 5) * Real.cosh t) * |t| * |t| ^ k := by
        gcongr
    _ = Kernel.mass⁻¹ * ((Real.exp (-(3 / 5) * Real.cosh t) * |t|) *
          (Real.exp (-(1 / 5) * Real.cosh t) * |t| ^ k)) := by rw [e]; ring
    _ ≤ Kernel.mass⁻¹ * ((160 * Real.exp (-|t|)) * momentLength k ^ k) := by
        gcongr
    _ = _ := by ring

/-! ### The generators of the restoration -/

section Flow
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The part of a generator from times beyond `T`. -/
theorem norm_flow_tail_le (σ : Bool) {K : Matrix n n ℂ} (hK : K.IsHermitian) (P : Matrix n n ℂ) (T : ℕ) :
    ‖(∫ u : ℝ, ker σ u • timeInt K P u) - ∫ u in (-(T : ℝ))..T, ker σ u • timeInt K P u‖ ≤
      ‖P‖ * (flowConst * Real.exp (-(1 / 5) * Real.exp T)) := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hint := integrable_flow (rapid_ker σ).flow hK P
  have h1 := integral_add_compl (measurableSet_Icc (a := -(T : ℝ)) (b := T)) hint
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc, ← h1,
    add_sub_cancel_left]
  set bd : ℝ → ℝ := fun u => ‖P‖ * Real.exp (-(1 / 5) * Real.exp T) *
    (Kernel.mass⁻¹ * (|u| * Real.exp (-(2 / 5) * Real.cosh u))) with hbd
  have hbi : Integrable bd := integrable_moment.const_mul _
  have hbn : ∀ u, 0 ≤ bd u := fun u => by
    have := inv_nonneg.mpr Kernel.mass_pos.le
    simp only [hbd]; positivity
  refine (norm_integral_le_of_norm_le hbi.integrableOn ?_).trans ?_
  · refine (ae_restrict_iff' measurableSet_Icc.compl).mpr (Filter.Eventually.of_forall fun u hu => ?_)
    have hu' : (T : ℝ) < |u| := by
      by_contra h
      exact hu (abs_le.mp (not_lt.mp h))
    rw [norm_smul]
    have h2 := (rapid_ker σ).pointwise (T := T) (δ := 0) (M := ‖P‖) (g := ‖timeInt K P u‖) hT le_rfl
      (norm_nonneg _) (u := u) (fun h => absurd h (not_le.mpr hu')) (norm_timeInt_le hK P u)
    simpa only [zero_add] using h2
  · refine (setIntegral_le_integral hbi (Filter.Eventually.of_forall hbn)).trans_eq ?_
    simp only [hbd]
    rw [integral_const_mul, ← flowConst]
    ring

/-- The inner time integral as a sum. -/
theorem norm_timeInt_sub_le {N : ℕ} (r : Rule N) (K P : Matrix n n ℂ) {κ : ℝ} (hκ : ‖K‖ ≤ κ) {T : ℕ} {u : ℝ}
    (hu : |u| ≤ T) : ‖timeInt K P u - ∑ j, ((r.p j : ℂ) * u) • evo K (u * r.x j) P‖ ≤
      4 * (T * (Real.exp (3 * T * κ) * ‖P‖)) * (1 / 2) ^ N := by
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ
  have h1 := r.norm_integral_sub_le (f := fun z => evoC K P (u * z)) (a := 0)
    (M := Real.exp (3 * T * κ) * ‖P‖) (differentiable_evoC K P (differentiable_id.const_mul _)) fun z hz => by
      have h2 : ‖z‖ ≤ 3 / 2 := by
        have h3 := norm_le_norm_add_norm_sub' z (((0 : ℝ) + 1 / 2 : ℝ) : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at h3
        linarith
      have h4 : ‖(u : ℂ) * z‖ ≤ T * (3 / 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hu h2 (norm_nonneg _) (Nat.cast_nonneg _)
      refine (norm_evoC_le K P hκ h4).trans_eq ?_
      congr 2; ring
  have h5 : timeInt K P u = (u : ℂ) • ∫ t in (0 : ℝ)..(0 + 1), evoC K P (u * (t : ℝ)) := by
    have h6 := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (fun t : ℝ => evo K t P) u
    rw [mul_zero, mul_one] at h6
    rw [timeInt, ← h6, zero_add, Complex.coe_smul]
    congr 1
    exact intervalIntegral.integral_congr fun t _ => by
      rw [← evoC_ofReal]; push_cast; rfl
  have h7 : ∑ j, ((r.p j : ℂ) * u) • evo K (u * r.x j) P =
      (u : ℂ) • ∑ j, (r.p j : ℂ) • evoC K P (u * ((0 + r.x j : ℝ) : ℂ)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← evoC_ofReal, zero_add, smul_smul, mul_comm (u : ℂ)]
    push_cast; rfl
  have h9 : timeInt K P u - ∑ j, ((r.p j : ℂ) * u) • evo K (u * r.x j) P = (u : ℂ) •
      ((∫ t in (0 : ℝ)..(0 + 1), evoC K P (u * (t : ℝ))) -
        ∑ j, (r.p j : ℂ) • evoC K P (u * ((0 + r.x j : ℝ) : ℂ))) := by
    rw [h5, h7]; exact (smul_sub _ _ _).symm
  rw [h9, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc |u| * _ ≤ T * (4 * (Real.exp (3 * T * κ) * ‖P‖) * (1 / 2) ^ N) :=
        mul_le_mul hu h1 (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- One point of the rule in the outer time integral. -/
theorem norm_outer_sub_le (σ : Bool) {N : ℕ} (r : Rule N) (K P : Matrix n n ℂ) {κ : ℝ} (hκ : ‖K‖ ≤ κ) (T : ℕ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖(∫ u in (-(T : ℝ))..T, (ker σ u * u) • evo K (u * x) P) - ∑ k : Fin (2 * T), ∑ i,
        ((r.p i : ℂ) * (ker σ (-(T : ℝ) + k + r.x i) * (-(T : ℝ) + k + r.x i : ℝ))) •
          evo K ((-(T : ℝ) + k + r.x i) * x) P‖ ≤
      8 * T * (Kernel.mass⁻¹ * (T + 2) * (Real.exp (2 * (T + 2) * κ) * ‖P‖)) * (1 / 2) ^ N := by
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ
  have h1 := r.norm_integral_sub_le_of_strip T (f := fun z => (kerC σ z * z) • evoC K P (z * x))
    (M := Kernel.mass⁻¹ * (T + 2) * (Real.exp (2 * (T + 2) * κ) * ‖P‖))
    (((differentiable_kerC σ).mul differentiable_id).smul
      (differentiable_evoC K P (differentiable_id.mul_const _))) fun z h1 h2 => by
      have h3 : ‖z‖ ≤ T + 2 := by
        have := Complex.norm_le_abs_re_add_abs_im z
        linarith
      have h4 : ‖z * x‖ ≤ T + 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
        calc ‖z‖ * x ≤ (T + 2) * 1 := mul_le_mul h3 hx.2 hx.1 (by positivity)
          _ = _ := mul_one _
      rw [norm_smul, norm_mul]
      have h5 := norm_evoC_le K P hκ h4
      have h6 := norm_kerC_le σ h1
      have h7 : 0 ≤ Kernel.mass⁻¹ := inv_nonneg.mpr Kernel.mass_pos.le
      exact mul_le_mul (mul_le_mul h6 h3 (norm_nonneg _) h7) h5 (norm_nonneg _) (by positivity)
  have e1 : ∀ u : ℝ, (kerC σ u * u) • evoC K P (u * x) = (ker σ u * u) • evo K (u * x) P := fun u => by
    rw [kerC_ofReal, ← evoC_ofReal]; push_cast; rfl
  simp only [e1, smul_smul] at h1
  exact h1

/-- **The generators of Eq. (87) as finite sums of evolutions**, with bounds for all moments of the
coefficients: `∑ ‖c i‖ |t i|^k ≤ C (4 log (k + 2) + 4)^k`. The kernels are so small at large times that a
factor `|t|^k` costs only a power of `log k`. See `exists_flow_rule`. -/
theorem _root_.GibbsDepth.exists_flow_rule_moments (σ : Bool) (T N : ℕ) :
    ∃ (m : ℕ) (t : Fin m → ℝ) (c : Fin m → ℂ), m ≤ 2 * T * (N + 1) ^ 2 ∧ (∀ i, |t i| ≤ T) ∧
      (∀ k : ℕ, ∑ i, ‖c i‖ * |t i| ^ k ≤ 1440 * Kernel.mass⁻¹ * momentLength k ^ k) ∧
      ∀ {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ} (P : Matrix n n ℂ) {κ : ℝ}, K.IsHermitian →
        ‖K‖ ≤ κ → ‖flowGen (ker σ) K P - ∑ i, c i • evo K (t i) P‖ ≤
          ‖P‖ * (16 * Kernel.mass⁻¹ * (T + 2) ^ 2 * Real.exp (4 * (T + 2) * κ) * (1 / 2) ^ N +
            flowConst * Real.exp (-(1 / 5) * Real.exp T)) := by
  obtain ⟨r⟩ := exists_rule N
  let ι := Fin (2 * T) × Fin r.m × Fin r.m
  let U : Fin (2 * T) → Fin r.m → ℝ := fun k i => -(T : ℝ) + k + r.x i
  let t : ι → ℝ := fun a => U a.1 a.2.1 * r.x a.2.2
  let c : ι → ℂ := fun a => -Complex.I * ((r.p a.2.2 : ℂ) * ((r.p a.2.1 : ℂ) * (ker σ (U a.1 a.2.1) *
    (U a.1 a.2.1 : ℝ))))
  have hU : ∀ k i, |U k i| ≤ T := fun k i => by
    have h1 : (k : ℝ) + 1 ≤ 2 * T := by exact_mod_cast k.isLt
    have h2 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    have h3 := r.mem i
    exact abs_le.mpr ⟨by simp only [U]; linarith [h3.1], by simp only [U]; linarith [h3.2]⟩
  have hcard : Fintype.card ι ≤ 2 * T * (N + 1) ^ 2 := by
    simp only [ι, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul r.card_le r.card_le)
  let e := (Fintype.equivFin ι).symm
  have htU : ∀ a : ι, |t a| ≤ |U a.1 a.2.1| := fun a => by
    simp only [t, abs_mul]
    rw [abs_of_nonneg (r.mem _).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (r.mem _).2
  refine ⟨Fintype.card ι, fun i => t (e i), fun i => c (e i), hcard, fun i => (htU _).trans (hU _ _), ?_, ?_⟩
  · -- the moments of the weights
    intro l
    rw [e.sum_comp fun a => ‖c a‖ * |t a| ^ l]
    have h0 : 0 ≤ momentLength l := by linarith [four_le_momentLength l]
    have h1 := r.sum_abs_le T (w := fun t => ‖ker σ t‖ * |t| * |t| ^ l)
      (D := 160 * Kernel.mass⁻¹ * momentLength l ^ l)
      (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr Kernel.mass_pos.le)) (pow_nonneg h0 l))
      (norm_ker_mul_pow_le σ l)
    refine le_trans ?_ (h1.trans_eq (by ring))
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 : ∀ j, ‖c (k, i, j)‖ * |t (k, i, j)| ^ l ≤
        r.p j * (r.p i * (‖ker σ (U k i)‖ * |U k i| * |U k i| ^ l)) := fun j => by
      have e1 : ‖c (k, i, j)‖ = r.p j * (r.p i * (‖ker σ (U k i)‖ * |U k i|)) := by
        simp only [c]
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (r.pos _), Real.norm_of_nonneg (r.pos _),
          Real.norm_eq_abs]
      have p1 := r.pos i
      have p2 := r.pos j
      rw [e1]
      calc _ ≤ r.p j * (r.p i * (‖ker σ (U k i)‖ * |U k i|)) * |U k i| ^ l := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (htU _) l) (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum fun j _ => h2 j).trans_eq ?_
    rw [← Finset.sum_mul, r.sum_eq, one_mul]
  · intro n _ _ K P κ hK hκ
    have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ
    have hm : 0 ≤ Kernel.mass⁻¹ := inv_nonneg.mpr Kernel.mass_pos.le
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have h1 := norm_flow_tail_le σ hK P T
    -- the inner integral
    set I₀ := ∫ u in (-(T : ℝ))..T, ker σ u • timeInt K P u with hI₀
    set J : Fin r.m → Matrix n n ℂ := fun j =>
      ∫ u in (-(T : ℝ))..T, (ker σ u * u) • evo K (u * r.x j) P with hJ
    have hkc : Continuous (ker σ) := (rapid_ker σ).cont
    have hc1 : Continuous fun u : ℝ => ker σ u • timeInt K P u := hkc.smul (continuous_timeInt K P)
    have hc2 : ∀ j, Continuous fun u : ℝ => (ker σ u * u) • evo K (u * r.x j) P := fun j =>
      (hkc.mul Complex.continuous_ofReal).smul
        ((continuous_evo K P).comp (continuous_id.mul continuous_const))
    have h2 : ‖I₀ - ∑ j, (r.p j : ℂ) • J j‖ ≤
        Kernel.mass⁻¹ * (4 * (T * (Real.exp (3 * T * κ) * ‖P‖)) * (1 / 2) ^ N) * (2 * T) := by
      have e1 : I₀ - ∑ j, (r.p j : ℂ) • J j = ∫ u in (-(T : ℝ))..T, ker σ u • (timeInt K P u -
          ∑ j, ((r.p j : ℂ) * u) • evo K (u * r.x j) P) := by
        have e2 : ∑ j, (r.p j : ℂ) • J j = ∫ u in (-(T : ℝ))..T, ∑ j, (r.p j : ℂ) •
            ((ker σ u * u) • evo K (u * r.x j) P) := by
          rw [intervalIntegral.integral_finset_sum fun j _ => ((hc2 j).const_smul _).intervalIntegrable _ _]
          exact Finset.sum_congr rfl fun j _ => (intervalIntegral.integral_smul _ _).symm
        rw [e2, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
          ((continuous_finset_sum _ fun j _ => (hc2 j).const_smul _).intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun u _ => ?_
        beta_reduce
        rw [smul_sub, Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, smul_smul]; congr 1; ring
      rw [e1]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Kernel.mass⁻¹ *
        (4 * (T * (Real.exp (3 * T * κ) * ‖P‖)) * (1 / 2) ^ N)) fun u hu => ?_).trans_eq ?_
      · rw [uIoc_of_le (by linarith)] at hu
        rw [norm_smul]
        have h3 : ‖ker σ u‖ ≤ Kernel.mass⁻¹ := by
          rw [← kerC_ofReal]; exact norm_kerC_le σ (by simp)
        exact mul_le_mul h3 (norm_timeInt_sub_le r K P hκ (abs_le.mpr ⟨hu.1.le, hu.2⟩)) (norm_nonneg _) hm
      · rw [show (T : ℝ) - -(T : ℝ) = 2 * T by ring, abs_of_nonneg (by positivity)]
    -- the outer integral
    have h3 : ‖∑ j, (r.p j : ℂ) • J j - ∑ j, (r.p j : ℂ) • ∑ k : Fin (2 * T), ∑ i,
        ((r.p i : ℂ) * (ker σ (U k i) * (U k i : ℝ))) • evo K (U k i * r.x j) P‖ ≤
        8 * T * (Kernel.mass⁻¹ * (T + 2) * (Real.exp (2 * (T + 2) * κ) * ‖P‖)) * (1 / 2) ^ N := by
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ j, r.p j * (8 * T * (Kernel.mass⁻¹ * (T + 2) * (Real.exp (2 * (T + 2) * κ) * ‖P‖)) *
            (1 / 2) ^ N) := norm_sum_le_of_le _ fun j _ => by
              rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (r.pos j)]
              exact mul_le_mul_of_nonneg_left (norm_outer_sub_le σ r K P hκ T (r.mem j)) (r.pos j)
        _ = _ := by rw [← Finset.sum_mul, r.sum_eq, one_mul]
    -- the sum in the statement
    have h4 : ∑ i, c (e i) • evo K (t (e i)) P = -Complex.I • ∑ j, (r.p j : ℂ) • ∑ k : Fin (2 * T), ∑ i,
        ((r.p i : ℂ) * (ker σ (U k i) * (U k i : ℝ))) • evo K (U k i * r.x j) P := by
      rw [e.sum_comp fun a => c a • evo K (t a) P, Fintype.sum_prod_type]
      have e3 : ∀ k : Fin (2 * T), ∑ a : Fin r.m × Fin r.m, c (k, a) • evo K (t (k, a)) P =
          ∑ j, ∑ i, c (k, i, j) • evo K (t (k, i, j)) P := fun k => by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [e3]
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, smul_smul]
      congr 1
      simp only [c]; ring
    set S₁ := ∑ j, (r.p j : ℂ) • ∑ k : Fin (2 * T), ∑ i,
      ((r.p i : ℂ) * (ker σ (U k i) * (U k i : ℝ))) • evo K (U k i * r.x j) P with hS₁
    have h5 : flowGen (ker σ) K P - ∑ i, c (e i) • evo K (t (e i)) P =
        -Complex.I • ((∫ u : ℝ, ker σ u • timeInt K P u) - S₁) := by
      rw [h4, flowGen]; exact (smul_sub _ _ _).symm
    rw [h5, norm_smul, norm_neg, Complex.norm_I, one_mul]
    have h6 : (∫ u : ℝ, ker σ u • timeInt K P u) - S₁ = ((∫ u : ℝ, ker σ u • timeInt K P u) - I₀) +
        (I₀ - ∑ j, (r.p j : ℂ) • J j) + (∑ j, (r.p j : ℂ) • J j - S₁) := by abel
    have h7 : Real.exp (3 * T * κ) ≤ Real.exp (4 * (T + 2) * κ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hκ0)
    have h8 : Real.exp (2 * (T + 2) * κ) ≤ Real.exp (4 * (T + 2) * κ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hκ0)
    have h9 : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
    have h10 : 0 ≤ ‖P‖ := norm_nonneg P
    set X := Real.exp (4 * (T + 2) * κ) with hX
    have hX0 : 0 < X := Real.exp_pos _
    have h11 : Kernel.mass⁻¹ * (4 * (T * (Real.exp (3 * T * κ) * ‖P‖)) * (1 / 2) ^ N) * (2 * T) ≤
        8 * Kernel.mass⁻¹ * (T + 2) ^ 2 * X * (1 / 2) ^ N * ‖P‖ := by
      calc _ = 8 * Kernel.mass⁻¹ * ((T : ℝ) * T) * Real.exp (3 * T * κ) * (1 / 2) ^ N * ‖P‖ := by ring
        _ ≤ 8 * Kernel.mass⁻¹ * ((T + 2) * (T + 2)) * X * (1 / 2) ^ N * ‖P‖ := by gcongr <;> linarith
        _ = _ := by ring
    have h12 : 8 * T * (Kernel.mass⁻¹ * (T + 2) * (Real.exp (2 * (T + 2) * κ) * ‖P‖)) * (1 / 2) ^ N ≤
        8 * Kernel.mass⁻¹ * (T + 2) ^ 2 * X * (1 / 2) ^ N * ‖P‖ := by
      calc _ = 8 * Kernel.mass⁻¹ * ((T : ℝ) * (T + 2)) * Real.exp (2 * (T + 2) * κ) * (1 / 2) ^ N * ‖P‖ := by
            ring
        _ ≤ 8 * Kernel.mass⁻¹ * ((T + 2) * (T + 2)) * X * (1 / 2) ^ N * ‖P‖ := by gcongr; linarith
        _ = _ := by ring
    rw [h6]
    calc _ ≤ ‖P‖ * (flowConst * Real.exp (-(1 / 5) * Real.exp T)) +
          8 * Kernel.mass⁻¹ * (T + 2) ^ 2 * X * (1 / 2) ^ N * ‖P‖ +
          8 * Kernel.mass⁻¹ * (T + 2) ^ 2 * X * (1 / 2) ^ N * ‖P‖ :=
          (norm_add₃_le).trans (add_le_add (add_le_add h1 (h2.trans h11)) (h3.trans h12))
      _ = _ := by ring

/-- **The generators of Eq. (87) as finite sums of evolutions.** The times `t i` and the coefficients `c i`
depend only on the kernel, on the cut-off time `T` and on the order `N`. The sum of the absolute coefficients
is bounded by a constant. If `N` is a large multiple of `T ‖K‖ + log (1/ε)` and `T` of `log log (1/ε)`, the
error is at most `ε ‖P‖`. -/
theorem _root_.GibbsDepth.exists_flow_rule (σ : Bool) (T N : ℕ) :
    ∃ (m : ℕ) (t : Fin m → ℝ) (c : Fin m → ℂ), m ≤ 2 * T * (N + 1) ^ 2 ∧ (∀ i, |t i| ≤ T) ∧
      ∑ i, ‖c i‖ ≤ 1440 * Kernel.mass⁻¹ ∧
      ∀ {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ} (P : Matrix n n ℂ) {κ : ℝ}, K.IsHermitian →
        ‖K‖ ≤ κ → ‖flowGen (ker σ) K P - ∑ i, c i • evo K (t i) P‖ ≤
          ‖P‖ * (16 * Kernel.mass⁻¹ * (T + 2) ^ 2 * Real.exp (4 * (T + 2) * κ) * (1 / 2) ^ N +
            flowConst * Real.exp (-(1 / 5) * Real.exp T)) := by
  obtain ⟨m, t, c, h1, h2, h3, h4⟩ := exists_flow_rule_moments σ T N
  refine ⟨m, t, c, h1, h2, ?_, h4⟩
  have h5 := h3 0
  simpa only [pow_zero, mul_one] using h5

end Flow

/-! ### Gaussian averages -/

section Gauss
open LocalProjection

/-- The normalized Gaussian weight in `LocalProjection.gauss_eq_integral`, as an entire function. -/
def gaussC (s : ℝ) (z : ℂ) : ℂ := ((√(4 * Real.pi * s))⁻¹ : ℝ) * Complex.exp (-(z ^ 2 / (4 * s : ℝ)))

/-- The same weight at real times. -/
def gaussW (s t : ℝ) : ℝ := (√(4 * Real.pi * s))⁻¹ * Real.exp (-(t ^ 2 / (4 * s)))

theorem gaussC_ofReal (s t : ℝ) : gaussC s t = (gaussW s t : ℂ) := by
  rw [gaussC, gaussW]; push_cast; rfl

theorem gaussW_nonneg (s t : ℝ) : 0 ≤ gaussW s t := by unfold gaussW; positivity

theorem differentiable_gaussC (s : ℝ) : Differentiable ℂ (gaussC s) := by unfold gaussC; fun_prop

theorem norm_gaussC_le {s : ℝ} (hs : 1 ≤ s) {z : ℂ} (hz : |z.im| ≤ 1) : ‖gaussC s z‖ ≤ 2 := by
  have h1 : (√(4 * Real.pi * s))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ?_)
    have := Real.pi_gt_three
    nlinarith
  have h2 : ‖Complex.exp (-(z ^ 2 / (4 * s : ℝ)))‖ ≤ 2 := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.div_ofReal_re]
    have h3 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Complex.mul_re]; ring
    have h4 : z.im ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hz
    have h5 : -((z ^ 2).re / (4 * s)) ≤ 1 / 2 := by
      rw [h3, ← neg_div, div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg z.re]
    have h6 : Real.exp (1 / 2) ≤ 2 := by
      have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
      norm_num at this ⊢
      linarith
    exact (Real.exp_le_exp.mpr h5).trans h6
  rw [gaussC, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ 1 * 2 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 2 := one_mul _

theorem integrable_gaussW {s : ℝ} (hs : 0 < s) : Integrable (gaussW s) := (integrable_gauss hs).const_mul _

theorem integral_gaussW {s : ℝ} (hs : 0 < s) : ∫ t, gaussW s t = 1 := by
  have h1 := integral_gaussian (4 * s)⁻¹
  have e : ∀ t : ℝ, -(4 * s)⁻¹ * t ^ 2 = -(t ^ 2 / (4 * s)) := fun t => by ring
  simp only [e] at h1
  simp only [gaussW]
  rw [integral_const_mul, h1, div_inv_eq_mul, show Real.pi * (4 * s) = 4 * Real.pi * s by ring]
  exact inv_mul_cancel₀ (by positivity)

/-- The Gaussian weight of the times beyond `T`. -/
theorem integral_gaussW_tail_le {s : ℝ} (hs : 0 < s) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (Icc (-T) T)ᶜ, gaussW s t ≤ 2 * Real.exp (-(T ^ 2 / (8 * s))) := by
  have h2 : ∀ t ∈ (Icc (-T) T)ᶜ, gaussW s t ≤ 2 * Real.exp (-(T ^ 2 / (8 * s))) * gaussW (2 * s) t := by
    intro t ht
    have h3 : T ^ 2 ≤ t ^ 2 := by
      have h4 : T < |t| := by
        by_contra h
        exact ht (abs_le.mp (not_lt.mp h))
      rw [← sq_abs t]
      exact pow_le_pow_left₀ hT h4.le 2
    have h5 : √(4 * Real.pi * (2 * s)) ≤ 2 * √(4 * Real.pi * s) := by
      rw [show 4 * Real.pi * (2 * s) = 2 * (4 * Real.pi * s) by ring, Real.sqrt_mul (by norm_num)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h6 : (√(4 * Real.pi * s))⁻¹ ≤ 2 * (√(4 * Real.pi * (2 * s)))⁻¹ := by
      have h7 : 0 < √(4 * Real.pi * s) := by positivity
      have h8 : 0 < √(4 * Real.pi * (2 * s)) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ h8, inv_mul_le_iff₀ h7]
      linarith
    have h9 : Real.exp (-(t ^ 2 / (4 * s))) ≤
        Real.exp (-(T ^ 2 / (8 * s))) * Real.exp (-(t ^ 2 / (4 * (2 * s)))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have e1 : t ^ 2 / (4 * s) = t ^ 2 / (8 * s) + t ^ 2 / (4 * (2 * s)) := by field_simp; ring
      have e2 : T ^ 2 / (8 * s) ≤ t ^ 2 / (8 * s) := div_le_div_of_nonneg_right h3 (by linarith)
      rw [e1]; linarith
    calc gaussW s t ≤ 2 * (√(4 * Real.pi * (2 * s)))⁻¹ *
          (Real.exp (-(T ^ 2 / (8 * s))) * Real.exp (-(t ^ 2 / (4 * (2 * s))))) :=
          mul_le_mul h6 h9 (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [gaussW]; ring
  have h2s : 0 < 2 * s := by linarith
  calc _ ≤ ∫ t in (Icc (-T) T)ᶜ, 2 * Real.exp (-(T ^ 2 / (8 * s))) * gaussW (2 * s) t :=
        setIntegral_mono_on (integrable_gaussW hs).integrableOn
          ((integrable_gaussW h2s).const_mul _).integrableOn measurableSet_Icc.compl h2
    _ ≤ ∫ t, 2 * Real.exp (-(T ^ 2 / (8 * s))) * gaussW (2 * s) t :=
        setIntegral_le_integral ((integrable_gaussW h2s).const_mul _)
          (Filter.Eventually.of_forall fun t => mul_nonneg (by positivity) (gaussW_nonneg _ _))
    _ = _ := by rw [integral_const_mul, integral_gaussW h2s, mul_one]

/-- **Gaussian averages as finite sums of unitaries**, for Eq. (527). The coefficients are positive, and their
sum is close to one. -/
theorem _root_.GibbsDepth.exists_gauss_rule {s : ℝ} (hs : 1 ≤ s) (T N : ℕ) :
    ∃ (m : ℕ) (t c : Fin m → ℝ), m ≤ 2 * T * (N + 1) ∧ (∀ i, |t i| ≤ T) ∧ (∀ i, 0 ≤ c i) ∧
      ∑ i, c i ≤ 1 + 16 * T * (1 / 2) ^ N ∧
      ∀ {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {κ : ℝ}, ‖H‖ ≤ κ →
        ‖gauss hH s - ∑ i, (c i : ℂ) • NormedSpace.exp ((Complex.I * t i) • H)‖ ≤
          16 * T * Real.exp ((T + 2) * κ) * (1 / 2) ^ N + 2 * Real.exp (-((T : ℝ) ^ 2 / (8 * s))) := by
  obtain ⟨r⟩ := exists_rule N
  have hs0 : 0 < s := by linarith
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  let ι := Fin (2 * T) × Fin r.m
  let U : Fin (2 * T) → Fin r.m → ℝ := fun k i => -(T : ℝ) + k + r.x i
  let t : ι → ℝ := fun a => U a.1 a.2
  let c : ι → ℝ := fun a => r.p a.2 * gaussW s (U a.1 a.2)
  have hU : ∀ k i, |U k i| ≤ T := fun k i => by
    have h1 : (k : ℝ) + 1 ≤ 2 * T := by exact_mod_cast k.isLt
    have h2 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    have h3 := r.mem i
    exact abs_le.mpr ⟨by simp only [U]; linarith [h3.1], by simp only [U]; linarith [h3.2]⟩
  have hc0 : ∀ a, 0 ≤ c a := fun a => mul_nonneg (r.pos _) (gaussW_nonneg _ _)
  have hcard : Fintype.card ι ≤ 2 * T * (N + 1) := by
    simp only [ι, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ r.card_le
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => t (e i), fun i => c (e i), hcard, fun i => hU _ _, fun i => hc0 _, ?_, ?_⟩
  · -- the total weight
    rw [e.sum_comp c]
    have h1 := r.norm_integral_sub_le_of_strip T (differentiable_gaussC s) (M := 2) fun z h1 _ =>
      norm_gaussC_le hs h1
    have h2 : (∫ u in (-(T : ℝ))..T, gaussC s u) = ((∫ u in (-(T : ℝ))..T, gaussW s u : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun u _ => gaussC_ofReal s u
    have h3 : ∑ k : Fin (2 * T), ∑ i, (r.p i : ℂ) • gaussC s ((-(T : ℝ) + k + r.x i : ℝ) : ℂ) =
        ((∑ a, c a : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      rw [gaussC_ofReal, smul_eq_mul, ← Complex.ofReal_mul]
    rw [h2, h3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h1
    have h4 : ∫ u in (-(T : ℝ))..T, gaussW s u ≤ 1 := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_gaussW hs0]
      exact setIntegral_le_integral (integrable_gaussW hs0) (Filter.Eventually.of_forall (gaussW_nonneg s))
    have h5 := (le_abs_self _).trans h1
    linarith
  · intro n _ _ H hH κ hκ
    have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ
    have h1 := r.norm_integral_sub_le_of_strip T (f := fun z => gaussC s z •
      NormedSpace.exp ((Complex.I * z) • H)) (M := 2 * Real.exp ((T + 2) * κ))
      ((differentiable_gaussC s).smul (differentiable_exp_smul H (differentiable_id.const_mul _)))
      fun z h1 h2 => by
        have h3 : ‖Complex.I * z‖ ≤ T + 2 := by
          rw [norm_mul, Complex.norm_I, one_mul]
          have := Complex.norm_le_abs_re_add_abs_im z
          linarith
        rw [norm_smul]
        exact mul_le_mul (norm_gaussC_le hs h1) (norm_exp_smul_le H hκ h3) (norm_nonneg _) (by norm_num)
    have hcont : Continuous fun u : ℝ => NormedSpace.exp ((Complex.I * u) • H) := continuous_exp_time H
    have hnorm : ∀ u : ℝ, ‖NormedSpace.exp ((Complex.I * u) • H)‖ ≤ 1 := fun u =>
      norm_unitary_le_one (exp_I_smul_mem_unitary hH u)
    have hint : Integrable fun u : ℝ => (gaussW s u : ℂ) • NormedSpace.exp ((Complex.I * u) • H) := by
      refine (integrable_gaussW hs0).mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
      · refine (Continuous.smul ?_ hcont).aestronglyMeasurable
        unfold gaussW; fun_prop
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (gaussW_nonneg s u)]
        exact mul_le_of_le_one_right (gaussW_nonneg s u) (hnorm u)
    have h2 : gauss hH s = ∫ u : ℝ, (gaussW s u : ℂ) • NormedSpace.exp ((Complex.I * u) • H) := by
      rw [gauss_eq_integral hH hs0, ← integral_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      beta_reduce
      rw [smul_smul, gaussW]; push_cast; rfl
    have h3 := integral_add_compl (measurableSet_Icc (a := -(T : ℝ)) (b := T)) hint
    have h4 : ‖∫ u in (Icc (-(T : ℝ)) T)ᶜ, (gaussW s u : ℂ) • NormedSpace.exp ((Complex.I * u) • H)‖ ≤
        2 * Real.exp (-((T : ℝ) ^ 2 / (8 * s))) := by
      refine le_trans (norm_integral_le_of_norm_le (integrable_gaussW hs0).integrableOn
        (Filter.Eventually.of_forall fun u => ?_)) (integral_gaussW_tail_le hs0 hT)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (gaussW_nonneg s u)]
      exact mul_le_of_le_one_right (gaussW_nonneg s u) (hnorm u)
    have h5 : ∑ i, (c (e i) : ℂ) • NormedSpace.exp ((Complex.I * t (e i)) • H) = ∑ k : Fin (2 * T), ∑ i,
        (r.p i : ℂ) • gaussC s ((-(T : ℝ) + k + r.x i : ℝ) : ℂ) •
          NormedSpace.exp ((Complex.I * ((-(T : ℝ) + k + r.x i : ℝ) : ℂ)) • H) := by
      rw [e.sum_comp fun a => (c a : ℂ) • NormedSpace.exp ((Complex.I * t a) • H), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      rw [gaussC_ofReal, smul_smul, ← Complex.ofReal_mul]
    have h6 : ∫ u in Icc (-(T : ℝ)) T, (gaussW s u : ℂ) • NormedSpace.exp ((Complex.I * u) • H) =
        ∫ u in (-(T : ℝ))..T, gaussC s u • NormedSpace.exp ((Complex.I * (u : ℝ)) • H) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
      simp only [gaussC_ofReal]
    rw [h2, ← h3, h5, h6]
    calc _ = ‖((∫ u in (-(T : ℝ))..T, gaussC s u • NormedSpace.exp ((Complex.I * (u : ℝ)) • H)) -
          ∑ k : Fin (2 * T), ∑ i, (r.p i : ℂ) • gaussC s ((-(T : ℝ) + k + r.x i : ℝ) : ℂ) •
            NormedSpace.exp ((Complex.I * ((-(T : ℝ) + k + r.x i : ℝ) : ℂ)) • H)) +
          ∫ u in (Icc (-(T : ℝ)) T)ᶜ, (gaussW s u : ℂ) • NormedSpace.exp ((Complex.I * u) • H)‖ := by
          congr 1; abel
      _ ≤ 8 * T * (2 * Real.exp ((T + 2) * κ)) * (1 / 2) ^ N + 2 * Real.exp (-((T : ℝ) ^ 2 / (8 * s))) :=
          (norm_add_le _ _).trans (add_le_add h1 h4)
      _ = _ := by ring

end Gauss

end Quadrature

end GibbsDepth
