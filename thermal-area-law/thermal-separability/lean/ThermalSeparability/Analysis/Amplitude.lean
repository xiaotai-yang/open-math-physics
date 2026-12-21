import ThermalSeparability.Analysis.Hilbert
import ThermalSeparability.Analysis.Parameter

/-! Basic norm and integration rules for rectangular amplitudes. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Matrix CkgGap Real Finset MeasureTheory
variable {A B : Type} [Fintype A] [Fintype B] {X Y : Matrix A B ℂ}

section
open scoped Matrix.Norms.Frobenius

theorem frob (X : Matrix A B ℂ) : matHsNorm X = ‖X‖ := by
  rw [matHsNorm,matHsNormSq_eq_sum,frobenius_norm_def,sqrt_eq_rpow]
  norm_num

theorem hs_scale (c : ℂ) (X : Matrix A B ℂ) :
    matHsNorm (c • X) = ‖c‖ * matHsNorm X := by rw [frob,norm_smul,frob]

theorem hs_flip (X Y : Matrix A B ℂ) : matHsNorm (X-Y) = matHsNorm (Y-X) := by
  rw [frob,frob,norm_sub_rev]

theorem hs_difference (X Y : Matrix A B ℂ) :
    |matHsNorm X - matHsNorm Y| ≤ matHsNorm (X-Y) := by
  simp only [frob];exact abs_norm_sub_norm_le _ _

theorem hs_add (X Y : Matrix A B ℂ) :
    matHsNorm (X+Y) ≤ matHsNorm X + matHsNorm Y := by simp only [frob];exact norm_add_le _ _

theorem hs_sub (X Y : Matrix A B ℂ) :
    matHsNorm (X-Y) ≤ matHsNorm X + matHsNorm Y := by simp only [frob];exact norm_sub_le _ _

theorem hs_cont : Continuous (matHsNorm : Matrix A B ℂ → ℝ) := by
  simp only [funext (@frob A B _ _)]
  exact continuous_norm

@[simp] theorem hzero : matHsNorm (0 : Matrix A B ℂ) = 0 := by rw [frob,norm_zero]

end

open scoped Matrix.Norms.L2Operator
variable [DecidableEq B] {a b : ℝ} {f : ℝ → Matrix A B ℂ} {k : ℝ → ℝ}

theorem hs_integral (h : a ≤ b) (hf : Continuous f) (hk : Continuous k)
    (e : ∀ t ∈ Set.Icc a b, matHsNorm (f t) ≤ k t) :
    matHsNorm (∫ t in a..b, f t) ≤ ∫ t in a..b, k t := by
  apply hs_dual
  · exact intervalIntegral.integral_nonneg h fun t ht => (matHsNorm_nonneg _).trans (e _ ht)
  intro V
  change ‖pairCLM V _‖ ≤ _
  rw [←(pairCLM V).intervalIntegral_comp_comm (hf.intervalIntegrable _ _),
    ←intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm h).trans
    (intervalIntegral.integral_mono_on h (((pairCLM V).continuous.comp hf).norm.intervalIntegrable _ _)
      ((hk.const_mul _).intervalIntegrable _ _) (fun t ht => (inner_bound V (f t)).trans
        (mul_le_mul_of_nonneg_left (e _ ht) (matHsNorm_nonneg _))))

theorem hs_integral_const (hf : Continuous f) (K : ℝ)
    (e : ∀ t ∈ Set.uIcc a b, matHsNorm (f t) ≤ K) :
    matHsNorm (∫ t in a..b, f t) ≤ K*|b-a| := by
  rcases le_total a b with h|h
  · rw [Set.uIcc_of_le h] at e
    apply (hs_integral h hf continuous_const e).trans_eq
    rw [intervalIntegral.integral_const,smul_eq_mul,abs_of_nonneg (sub_nonneg.mpr h),mul_comm]
  · rw [Set.uIcc_of_ge h] at e
    rw [intervalIntegral.integral_symm]
    have hz (U : Matrix A B ℂ) : matHsNorm (-U) = matHsNorm U := by
      simpa using hs_scale (-1) U
    rw [hz]
    apply (hs_integral h hf continuous_const e).trans_eq
    rw [intervalIntegral.integral_const,smul_eq_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),mul_comm]

def coef (i : A) (j : B) : Matrix A B ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => M i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem entry_integral (hf : Continuous f) (i : A) (j : B) :
    (∫ t in a..b, f t) i j = ∫ t in a..b, f t i j :=
  ((coef i j).intervalIntegral_comp_comm (hf.intervalIntegrable _ _)).symm

theorem entire_integral {F : ℂ → ℝ → Matrix A B ℂ} (hab : a ≤ b)
    (d : ∀ t, JointAreaLaws.Entire fun z => F z t) (c : Continuous (Function.uncurry F)) :
    JointAreaLaws.Entire (fun z => ∫ t in a..b, F z t) := by
  intro i j
  have ct (z : ℂ) : Continuous (F z) := c.comp (continuous_const.prodMk continuous_id)
  simp_rw [entry_integral (ct _) i j]
  exact interval_entire hab (fun t => d t i j) ((coef i j).continuous.comp c)

end ThermalSeparability.Analysis
