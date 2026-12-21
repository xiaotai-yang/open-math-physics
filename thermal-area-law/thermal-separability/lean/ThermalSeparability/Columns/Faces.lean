import ThermalSeparability.Columns.Weight
import ThermalSeparability.Analysis.Swap

/-! The two scalar analytic functions in the time-domain comparison.
They are the same orbit observed from the two ends of the modular
strip. The extra half-shift in the Gaussian is essential. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

open MeasureTheory
variable {V W : ℂ → I → Op X} {r t v : ℝ} {z : ℂ}

def density (ρ : State X) (V W : ℂ → I → Op X) (r : ℝ) (z : ℂ) (v : ℝ) :=
  kernel 1 (line v r) * matInner (orbit ρ V v r) (orbit ρ W v ((r:ℂ)-z))

def face (ρ : State X) (V W : ℂ → I → Op X) (r : ℝ) (z : ℂ) :=
  ∫ v, density ρ V W r z v

theorem kernel_angle (v r : ℝ) : ‖kernel 1 (line v r)‖ = weightG v * exp (r^2) := by
  rw [kernel_size zero_lt_one,line_re,line_im,smooth,div_one,div_one,div_one]

omit [DecidableEq I] in
theorem orbit_cont (ρ : State X) (h : Field W) (z : ℂ) :
    Continuous (fun v => orbit ρ W v z) := by
  have k : Continuous fun v : ℝ => W (axis v-z) :=
    h.cont.comp (by unfold axis;fun_prop)
  have e : Continuous (fun v => fun i => cp ρ z * W (axis v-z) i * cp ρ (1/2-z)) := by
    apply continuous_pi;intro i
    exact (continuous_const.mul ((continuous_apply i).comp k)).mul continuous_const
  exact (stack I X).continuous.comp e

omit [DecidableEq I] [DecidableEq X] in
theorem continuous_pair {Y : Type} [TopologicalSpace Y]
    {A B : Y → Matrix (I × X) X ℂ} (a : Continuous A) (b : Continuous B) :
    Continuous fun t => matInner (A t) (B t) :=
  (a.matrix_conjTranspose.matrix_mul b).matrix_trace

omit [DecidableEq I] in
theorem density_cont (ρ : State X) (g : Field V) (h : Field W) (r : ℝ) (z : ℂ) :
    Continuous (density ρ V W r z) :=
  ((kernel_diff 1).continuous.comp (by unfold line;fun_prop : Continuous fun v => line v r)).mul
    (continuous_pair (orbit_cont ρ g _) (orbit_cont ρ h _))

omit [DecidableEq I] in
theorem density_analytic (hp : ρ.Faithful) (V : ℂ → I → Op X) (h : Field W)
    (r v : ℝ) : Differentiable ℂ (fun z => density ρ V W r z v) := by
  have he := ((Entire.const (orbit ρ V v r)ᴴ).mul (orbit_entire hp h v)).trace
  exact (differentiable_const _).mul (he.comp (differentiable_id.const_sub _))

theorem integrable_angle {f : ℝ → ℂ} (hc : Continuous f) {b : ℝ}
    (h : ∀ v, ‖f v‖ ≤ weightG v * b) : Integrable f :=
  (weightG_int.mul_const _).mono' hc.aestronglyMeasurable (.of_forall h)

theorem angle_bound {f : ℝ → ℂ} (hc : Continuous f) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v, ‖f v‖ ≤ weightG v * b) : ‖∫ v, f v‖ ≤ 2*b := by
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (integrable_angle hc h).norm (weightG_int.mul_const _) h).trans
  rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right weightG_mass hb

theorem density_bound (hp : ρ.Faithful) (g : Balanced V) (h : Balanced W)
    (hr : r ∈ Set.Icc (0:ℝ) (1/2)) (hz : r-z.re ∈ Set.Icc (0:ℝ) (1/2)) (v : ℝ) :
    ‖density ρ V W r z v‖ ≤ weightG v*exp (r^2) := by
  rw [density,norm_mul,kernel_angle]
  apply mul_le_of_le_one_right (by have := weightG_pos v;positivity)
  apply (inner_bound _ _).trans
  refine mul_le_one₀ (orbit_strip hp g _ hr.1 hr.2) (matHsNorm_nonneg _)
    (orbit_strip hp h _ (by simpa only [Complex.sub_re,Complex.ofReal_re] using hz.1)
      (by simpa only [Complex.sub_re,Complex.ofReal_re] using hz.2))

theorem face_bound (hp : ρ.Faithful) (g : Balanced V) (h : Balanced W)
    (hr : r ∈ Set.Icc (0:ℝ) (1/2)) (hz : r-z.re ∈ Set.Icc (0:ℝ) (1/2)) :
    ‖face ρ V W r z‖ ≤ 4 := by
  apply (angle_bound (density_cont ρ g.toField h.toField r z) (exp_pos _).le
    (density_bound hp g h hr hz)).trans
  have hn : (1:ℝ)/2 ≤ exp (-(r^2)) := weightG_floor (by rw [abs_of_nonneg hr.1];exact hr.2)
  rw [exp_neg] at hn
  have v := (le_inv_comm₀ (by norm_num : (0:ℝ)<1/2) (exp_pos _)).mp hn
  norm_num at v
  linarith

theorem face_diff (hp : ρ.Faithful) (g : Balanced V) (h : Field W)
    (hr : r ∈ Set.Icc (0:ℝ) (1/2)) : Differentiable ℂ (face ρ V W r) := by
  refine parametric (density_analytic hp V h r) (density_cont _ g.toField h r) ?_
  intro z
  obtain ⟨K,hK,hb⟩ := orbit_max hp h (|r-z.re|+1) (by positivity)
  refine ⟨fun t => weightG t * (exp (r^2)*K),weightG_int.mul_const _,?_⟩
  refine .of_forall fun t w hw => ?_
  dsimp only
  rw [density,norm_mul,kernel_angle,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (weightG_pos _).le (exp_pos _).le)
  apply (inner_bound _ _).trans
  apply (mul_le_of_le_one_left (matHsNorm_nonneg _) (orbit_strip hp g _ hr.1 hr.2)).trans
  apply hb
  rw [Complex.sub_re,Complex.ofReal_re,Complex.add_re,←sub_sub]
  exact (abs_sub _ _).trans (add_le_add le_rfl ((Complex.abs_re_le_norm _).trans (by linarith)))

end ThermalSeparability.Columns
