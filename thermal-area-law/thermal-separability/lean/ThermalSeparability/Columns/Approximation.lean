import ThermalSeparability.Columns.Gauss

/-! Real-time locality controls the analytic average, including in
the interior. The two-norm comparison is applied before integration. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

open MeasureTheory Powers
variable {V W : ℂ → I → Op X} {r t v : ℝ} {z : ℂ}
variable {δ T E : ℝ} {L : ℝ → Op X} {P Q : Powers.Site X}

def costG (δ : ℝ) := exp (((1/2)/δ)^2)
def tolerance (δ T E : ℝ) := 4 * costG δ * (E*T) + (T+1)*edgeTail δ T

theorem costG_pos (δ : ℝ) : 0 < costG δ := exp_pos _
theorem tolerance_nonneg (hd : 0 < δ) (ht : 0 ≤ T) (he : 0 ≤ E) :
    0 ≤ tolerance δ T E :=
  add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (costG_pos _).le) (mul_nonneg he ht))
    (mul_nonneg (by positivity) (tail_pos hd _).le)

theorem kernel_bound (hd : 0 < δ) (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) (t : ℝ) :
    ‖kernel δ (t+z*Complex.I)‖ ≤ smooth δ (t-z.im) * costG δ := by
  rw [kernel_size hd,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_I_re,Complex.mul_I_im,zero_add,←sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by gcongr)) (smooth_pos hd _).le

omit [DecidableEq I] in
theorem through_kernel {F : ℝ → Matrix (I × X) X ℂ} (hf : Continuous F)
    {k : ℝ} (hk : 0 ≤ k) (h : ∀ t, |t| ≤ T → matHsNorm (F t) ≤ k)
    (hd : 0 < δ) (ht : 0 ≤ T) (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) :
    matHsNorm (∫ t in -T..T, kernel δ (t+z*Complex.I) • F t) ≤ 4*costG δ*k := by
  have c : Continuous fun t : ℝ => kernel δ (t+z*Complex.I) :=
    (kernel_diff _).continuous.comp (by fun_prop)
  have e : Continuous (fun t => smooth δ (t-z.im)*costG δ*k) :=
    (((smooth_cont _).comp (continuous_id.sub continuous_const)).mul continuous_const).mul continuous_const
  apply (hs_integral (neg_le_self ht) (c.smul hf) e _).trans
  · rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_right]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (smooth_mass hd (by linarith)) (costG_pos _).le) hk
  intro t h'
  erw [Analysis.hs_scale]
  exact mul_le_mul (kernel_bound hd hl hr t) (h _ (abs_le.mpr h')) (matHsNorm_nonneg _)
    (mul_nonneg (smooth_pos hd _).le (costG_pos _).le)

omit [DecidableEq I] in
theorem time_weigh_cont (ρ : State X) (hw : Field W) (hc : Continuous L) (v : ℝ) (z : ℂ) :
    Continuous (fun t : ℝ => weigh ρ (rotate (L t) (W (axis (v+t)-z))) z) := by
  have k : Continuous fun t : ℝ => W (axis (v+t)-z) := hw.cont.comp (by unfold axis;fun_prop)
  have e : Continuous fun t : ℝ => rotate (L t) (W (axis (v+t)-z)) :=
    continuous_pi fun i => (hc.mul ((continuous_apply i).comp k)).mul hc.matrix_conjTranspose
  exact (weighMap I ρ z).continuous.comp e

theorem crude (hp : ρ.Faithful) (hw : Balanced W) (hc : Continuous L)
    (hu : ∀ t, L t ∈ unitaryGroup X ℂ) (hd : 0 < δ) (ht : 0 ≤ T)
    (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) (v : ℝ) :
    matHsNorm (amplitude ρ W δ T L v z) ≤ 4*costG δ := by
  rw [amplitude_eq ρ hw.toField hc]
  apply le_trans _ (mul_one (4*costG δ)).le
  refine through_kernel (time_weigh_cont _ hw.toField hc _ _) zero_le_one ?_ hd ht hl hr
  intro t _
  refine interpolate hp ((hw.toField.shift (axis (v+t))).rotate _) zero_le_one ?_ ?_ hl hr
  · intro s
    rw [show axis (v+t)-axis s = axis (v+t-s) by simp [axis, sub_mul]]
    exact ((hw.left _).rotate (hu t)).size_eq ρ |>.le
  · intro s
    rw [show axis (v+t)-edge s = axis (v+t-s) - 1/2 by unfold axis edge line;push_cast;ring,reverse_rotate]
    exact ((hw.right _).rotate (hu t)).size_eq ρ |>.le

theorem close_point (hp : ρ.Faithful) (hw : Balanced W) (h : SupportedField P W)
    (k : Local ρ P t U E) (he : 0 ≤ E)
    (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) (v : ℝ) :
    matHsNorm (weigh ρ (rotate U (W (axis v-z))) z -
      weigh ρ (rotate (dynamics ρ t) (W (axis v-z))) z) ≤ E := by
  rw [hs_flip,←weigh_sub]
  have f := hw.toField.shift (axis v)
  refine interpolate hp ((f.rotate (dynamics ρ t)).sub (f.rotate U)) he ?_ ?_ hl hr
  · intro s
    rw [show axis v-axis s = axis (v-s) by simp [axis,sub_mul],size,amp_sub]
    exact k.left he (h _) (hw.left _)
  · intro s
    rw [show axis v-edge s = axis (v-s) - 1/2 by unfold axis edge line;push_cast;ring,
      ← right_size,rightAmp]
    have r := k.right he (h (axis (v-s)-1/2)) (hw.right _)
    simp only [rightAmp,←col_sub] at r
    simp only [Pi.sub_apply,Matrix.mul_sub]
    exact r

theorem physical_error (hp : ρ.Faithful) (hw : Balanced W) (h : SupportedField P W)
    (k : FlowOn ρ P Q L T E) (hd : 0 < δ) (ht : 0 ≤ T)
    (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) (v : ℝ) :
    matHsNorm (amplitude ρ W δ T L v z - amplitude ρ W δ T (dynamics ρ) v z) ≤
      4*costG δ*(E*T) := by
  let F := fun t => weigh ρ (rotate (L t) (W (axis (v+t)-z))) z
  let G := fun t => weigh ρ (rotate (dynamics ρ t) (W (axis (v+t)-z))) z
  have a : Continuous F := time_weigh_cont _ hw.toField k.cont _ _
  have b : Continuous G := time_weigh_cont _ hw.toField (dynamics_cont hp) _ _
  have c : Continuous fun t : ℝ => kernel δ (t+z*Complex.I) :=
    (kernel_diff _).continuous.comp (by fun_prop)
  rw [amplitude_eq ρ hw.toField k.cont,amplitude_eq ρ hw.toField (dynamics_cont hp)]
  erw [←intervalIntegral.integral_sub ((c.smul a).intervalIntegrable _ _)
    ((c.smul b).intervalIntegrable _ _)]
  simp only [←smul_sub]
  refine through_kernel (F:=fun t => F t-G t) (a.sub b) (mul_nonneg k.rate ht)
    (fun t e => ?_) hd ht hl hr
  exact (close_point hp hw h (k.bound t e) (mul_nonneg k.rate (abs_nonneg _))
    hl hr (v+t)).trans (mul_le_mul_of_nonneg_left e k.rate)

theorem approximation (hp : ρ.Faithful) (hw : Balanced W) (h : SupportedField P W)
    (k : FlowOn ρ P Q L T E) (hd : 0 < δ) (ht : 0 ≤ T)
    (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) (hi : |z.im| ≤ T/2) (v : ℝ) :
    matHsNorm (amplitude ρ W δ T L v z - target ρ W δ T v) ≤ tolerance δ T E :=
  (hs_triangle _ _ _).trans (add_le_add (physical_error hp hw h k hd ht hl hr v)
    (full_shift hp hw hd ht hl hr hi v))

end ThermalSeparability.Columns
