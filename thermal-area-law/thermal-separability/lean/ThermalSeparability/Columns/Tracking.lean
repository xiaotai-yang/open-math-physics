import ThermalSeparability.Columns.Stability

/-! Compare the smoothed vector with one time translate of the
original reset. Both comparisons use the same outer reset. -/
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

theorem orbit_unit (hp : ρ.Faithful) (hw : Balanced W) (v t : ℝ) :
    matHsNorm (orbit ρ W v (-axis t)) = 1 := by
  rw [orbit_left]
  exact ((hw.left _).rotate (cp_negative_unit hp t)).size_eq _

omit [DecidableEq I] in
theorem orbit_zero (hp : ρ.Faithful) (hw : Balanced W) (v : ℝ) :
    matHsNorm (orbit ρ W v 0) = 1 := by rw [orbit_start hp];exact (hw.left _).size_eq _

omit [DecidableEq I] in
theorem defect_time (hp : ρ.Faithful) (g : Field V) (h : Field W) (v : ℝ) :
    Continuous (defect ρ V W v) := by
  simpa only [Function.comp_def,Function.uncurry] using
    (defect_cont hp g h).comp (show Continuous (fun t : ℝ => (v,t)) by fun_prop)

omit [DecidableEq I] in
theorem target_pair (hp : ρ.Faithful) (g : Field V) (h : Field W) (v δ T : ℝ) :
    (matInner (orbit ρ V v 0) (target ρ W δ T v)).re =
      massG δ T - short ρ V W δ T v := by
  let Z := orbit ρ V v 0
  let X := fun t : ℝ => wave ρ W δ v t
  have c : Continuous X := (entire_cont (wave_entire hp h δ v)).comp Complex.continuous_ofReal
  let f := fun t : ℝ => matInner Z (X t)
  have cf : Continuous f := (pairCLM Z).continuous.comp c
  have e : matInner Z (target ρ W δ T v) = ∫ t in -T..T, f t :=
    ((pairCLM Z).intervalIntegral_comp_comm (c.intervalIntegrable _ _)).symm
  have q (t : ℝ) : (f t).re = smooth δ t - smooth δ t * defect ρ V W v t := by
    unfold f X
    rw [wave,kernel_real,matInner,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    change smooth δ t * (matInner Z (orbit ρ W v (-axis t))).re = _
    unfold Z defect
    ring
  change (matInner Z _).re = _
  rw [e,←interval_re cf]
  simp_rw [q]
  exact intervalIntegral.integral_sub ((smooth_cont _).intervalIntegrable _ _)
    (((smooth_cont _).mul (defect_time hp g h v)).intervalIntegrable _ _)

theorem gap_to_target (hp : ρ.Faithful) (g : Balanced V) (h : Balanced W)
    (hd : 0 < δ) (ht : δ ≤ T) (v : ℝ) :
    matHsNorm ((massG δ T:ℂ) • orbit ρ V v 0 - target ρ W δ T v)^2 ≤
      8*short ρ V W δ T v := by
  have a : 1/2 ≤ massG δ T := mass_floor hd ht
  have b : massG δ T ≤ 4 := smooth_mass hd (neg_le_self (hd.le.trans ht))
  have ht' := hd.le.trans ht
  have c := target_bound hp h hd ht' v
  have p : 0 ≤ massG δ T := by linarith
  have e : (trace ((orbit ρ V v 0)ᴴ * target ρ W δ T v)).re =
      massG δ T - short ρ V W δ T v := target_pair hp g.toField h.toField _ _ _
  rw [hs_diff,Analysis.hs_scale,Complex.norm_real,norm_of_nonneg p,orbit_zero hp g,
    conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,trace_smul,smul_eq_mul,
    Complex.re_ofReal_mul,e]
  linarith only [pow_le_pow_left₀ (matHsNorm_nonneg _) c 2,
    mul_le_mul_of_nonneg_right b (short_nonneg hp g h hd ht' v)]

theorem tracking (hp : ρ.Faithful) (g : Balanced V) (h : Balanced W)
    (hd : 0 < δ) (ht : δ ≤ T) (v t : ℝ) :
    matHsNorm ((massG δ T:ℂ) • orbit ρ W v (-axis t) - target ρ W δ T v)^2 ≤
      16*short ρ V W δ T v + 64*defect ρ V W v t := by
  apply (hs_split _ _ ((massG δ T:ℂ) • orbit ρ V v 0)).trans
  rw [←smul_sub,Analysis.hs_scale,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    hs_diff_unit _ _ (orbit_zero hp g v) (orbit_unit hp h v t)]
  have b : massG δ T ≤ 4 := smooth_mass hd (neg_le_self (hd.le.trans ht))
  have a : 1/2 ≤ massG δ T := mass_floor hd ht
  have q := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ massG δ T) b 2) (defect_range hp g h v t).1
  change 2*((massG δ T)^2 * (2*defect ρ V W v t)) + _ ≤ _
  linarith only [q,gap_to_target hp g h hd ht v]

end ThermalSeparability.Columns
