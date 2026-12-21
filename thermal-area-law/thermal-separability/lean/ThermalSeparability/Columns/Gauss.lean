import ThermalSeparability.Columns.Average

/-! In the full dynamics the compensating rotation turns the time
integral into a horizontal contour. Its two short end segments are the
only error in replacing it by the real Gaussian average. -/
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

def wave (ρ : State X) (W : ℂ → I → Op X) (δ v : ℝ) (s : ℂ) :=
  kernel δ s • orbit ρ W v (-(s * Complex.I))

def target (ρ : State X) (W : ℂ → I → Op X) (δ T v : ℝ) :=
  ∫ t in -T..T, wave ρ W δ v t

def dynamics (ρ : State X) (t : ℝ) := cp ρ (-axis t)

def massG (δ T : ℝ) := ∫ t in -T..T, smooth δ t

theorem dynamics_cont (hp : ρ.Faithful) : Continuous (dynamics ρ) := by
  have hc : Continuous (cp ρ) := (show Differentiable ℂ (cp ρ) from
    fun z => (cp_deriv hp z).differentiableAt).continuous
  exact hc.comp (by unfold axis;fun_prop)

omit [DecidableEq I] [Fintype I] in
theorem wave_entire (hp : ρ.Faithful) (hw : Field W) (δ v : ℝ) :
    Entire (wave ρ W δ v) := by
  intro i j
  exact (kernel_diff δ).mul ((orbit_entire hp hw v _ _).comp
    (by fun_prop : Differentiable ℂ (fun z : ℂ => -(z*Complex.I))))

omit [Fintype I] [DecidableEq I] in
theorem wave_formula (ρ : State X) (W : ℂ → I → Op X) (v t δ : ℝ) (z : ℂ) :
    wave ρ W δ v (t+z*Complex.I) =
      kernel δ (t+z*Complex.I) • weigh ρ (rotate (dynamics ρ t) (W (axis (v+t)-z))) z := by
  have e : -(((t:ℂ)+z*Complex.I)*Complex.I) = z-axis t := by
    rw [add_mul, mul_assoc,←sq,Complex.I_sq,mul_neg_one,axis];ring
  rw [wave,e,orbit,show axis v-(z-axis t) = axis (v+t)-z by simp [axis];ring]
  change _ = _ • weigh ρ (act ρ t _) z
  rw [act_eq,weigh,weigh]
  congr 2;funext i
  rw [sub_eq_add_neg z,←cp_mul,show 1/2-(z+ -axis t)=axis t+(1/2-z) by ring,←cp_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
theorem full_amplitude (hp : ρ.Faithful) (hw : Field W) (δ T v : ℝ) (z : ℂ) :
    amplitude ρ W δ T (dynamics ρ) v z =
      ∫ t in -T..T, wave ρ W δ v (t+z*Complex.I) := by
  rw [amplitude_eq ρ hw (dynamics_cont hp)]
  simp_rw [wave_formula]

theorem full_shift (hp : ρ.Faithful) (hw : Balanced W) (hd : 0 < δ) (ht : 0 ≤ T)
    (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) (hi : |z.im| ≤ T/2) (v : ℝ) :
    matHsNorm (amplitude ρ W δ T (dynamics ρ) v z - target ρ W δ T v)
      ≤ (T+1)*edgeTail δ T := by
  rw [full_amplitude hp hw.toField,target]
  apply slide_raw (wave_entire hp hw.toField _ _) ht (tail_pos hd _).le _ hl hr hi
  intro w ha hb he
  rw [wave,Analysis.hs_scale]
  exact (mul_le_of_le_one_right (norm_nonneg _) (orbit_strip hp hw _
    (by simpa using ha) (by simpa using hb))).trans (kernel_tail hd ht ha hb he)

theorem target_bound (hp : ρ.Faithful) (hw : Balanced W) (hd : 0 < δ) (ht : 0 ≤ T) (v : ℝ) :
    matHsNorm (target ρ W δ T v) ≤ massG δ T := by
  have hc : Continuous (fun t : ℝ => wave ρ W δ v t) :=
    (entire_cont (wave_entire hp hw.toField _ _)).comp Complex.continuous_ofReal
  apply hs_integral (neg_le_self ht) hc (smooth_cont _) _
  intro t _
  rw [wave,Analysis.hs_scale,kernel_real,Complex.norm_real,norm_of_nonneg (smooth_pos hd _).le]
  exact mul_le_of_le_one_right (smooth_pos hd _).le (orbit_strip hp hw _ (by simp) (by simp))

end ThermalSeparability.Columns
