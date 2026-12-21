import ThermalSeparability.Columns.Jump

/-! A short real-time comparison with the outer reset. The jump
controls a time average with an explicit Cauchy density. -/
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

def defect (ρ : State X) (V W : ℂ → I → Op X) (v t : ℝ) :=
  1 - (matInner (orbit ρ V v 0) (orbit ρ W v (-axis t))).re

def average (ρ : State X) (V W : ℂ → I → Op X) (t : ℝ) :=
  ∫ v, weightG v * defect ρ V W v t

omit [DecidableEq I] in
theorem orbit_joint (hp : ρ.Faithful) (h : Field W) :
    Continuous fun a : ℝ × ℂ => orbit ρ W a.1 a.2 := by
  have hc : Continuous (cp ρ) := (show Differentiable ℂ (cp ρ) from
    fun z => (cp_deriv hp z).differentiableAt).continuous
  have k : Continuous fun a : ℝ × ℂ => W (axis a.1-a.2) :=
    h.cont.comp (by unfold axis;fun_prop)
  have e : Continuous fun a : ℝ × ℂ => fun i =>
      cp ρ a.2 * W (axis a.1-a.2) i * cp ρ (1/2-a.2) :=
    continuous_pi fun i => ((hc.comp continuous_snd).mul ((continuous_apply i).comp k)).mul
      (hc.comp (continuous_const.sub continuous_snd))
  exact (stack I X).continuous.comp e

omit [DecidableEq I] in
theorem defect_cont (hp : ρ.Faithful) (g : Field V) (h : Field W) :
    Continuous (Function.uncurry (defect ρ V W)) := by
  have hv : Continuous (fun p : ℝ × ℝ => orbit ρ V p.1 0) :=
    (orbit_cont ρ g 0).comp continuous_fst
  have ha : Continuous (fun p : ℝ × ℝ => (p.1,-axis p.2)) := by unfold axis; fun_prop
  have hw : Continuous (fun p : ℝ × ℝ => orbit ρ W p.1 (-axis p.2)) :=
    by simpa only [Function.comp_def] using (orbit_joint hp h).comp ha
  have hh := (continuous_const (y:=(1:ℝ))).sub (Complex.continuous_re.comp (continuous_pair hv hw))
  simpa only [Function.uncurry,defect,Function.comp_def,Pi.sub_apply] using hh

theorem defect_range (hp : ρ.Faithful) (g : Balanced V) (h : Balanced W) (v t : ℝ) :
    0 ≤ defect ρ V W v t ∧ defect ρ V W v t ≤ 2 := by
  unfold defect
  have k := (Complex.abs_re_le_norm (matInner (orbit ρ V v 0)
    (orbit ρ W v (-axis t)))).trans ((inner_bound _ _).trans
    (mul_le_one₀ (orbit_strip hp g _ (by simp) (by simp)) (matHsNorm_nonneg _)
      (orbit_strip hp h _ (by simp) (by simp))))
  constructor <;> linarith only [(abs_le.mp k).1,(abs_le.mp k).2]

theorem defect_integrable (hp : ρ.Faithful) (g : Balanced V) (h : Balanced W) (t : ℝ) :
    Integrable (fun v => weightG v * defect ρ V W v t) := by
  have hc : Continuous fun v => defect ρ V W v t :=
    by simpa only [Function.comp_def,Function.uncurry] using
      (defect_cont hp g.toField h.toField).comp (show Continuous (fun v : ℝ => (v,t)) by fun_prop)
  have hd : Continuous (fun v => weightG v * defect ρ V W v t) := weightG_cont.mul hc
  apply (weightG_int.mul_const 2).mono' hd.aestronglyMeasurable
  refine .of_forall fun v => ?_
  obtain ⟨a,b⟩ := defect_range hp g h v t
  rw [Real.norm_of_nonneg (mul_nonneg (weightG_pos v).le a)]
  exact mul_le_mul_of_nonneg_left b (weightG_pos v).le

theorem average_range (hp : ρ.Faithful) (g : Balanced V) (h : Balanced W) (t : ℝ) :
    0 ≤ average ρ V W t ∧ average ρ V W t ≤ 4 := by
  constructor
  · exact integral_nonneg fun v => mul_nonneg (weightG_pos v).le (defect_range hp g h v t).1
  apply (integral_mono (defect_integrable hp g h t) (weightG_int.mul_const 2)
    (fun v => mul_le_mul_of_nonneg_left (defect_range hp g h v t).2 (weightG_pos v).le)).trans
  rw [integral_mul_const]
  linarith [weightG_mass]

theorem average_eq (hp : ρ.Faithful) (g : Balanced V) (h : Balanced W) (t : ℝ) :
    average ρ V W t = (∫ v, weightG v) - (face ρ V W 0 (axis t)).re := by
  have hc := integrable_angle (density_cont ρ g.toField h.toField 0 (axis t))
    (density_bound hp g h (by simp) (by simp))
  have he (v : ℝ) : weightG v * defect ρ V W v t =
      weightG v - (density ρ V W 0 (axis t) v).re := by
    rw [density,show line v 0 = v by simp [line],kernel_real,smooth,div_one,div_one,
      Complex.ofReal_zero,zero_sub,Complex.re_ofReal_mul,defect,mul_sub,mul_one]
  unfold average face
  simp_rw [he]
  erw [integral_sub weightG_int (Complex.reCLM.integrable_comp hc),
    Complex.reCLM.integral_comp_comm hc]
  rfl

theorem average_cont (hp : ρ.Faithful) (g : Balanced V) (h : Balanced W) :
    Continuous (average ρ V W) := by
  rw [funext (average_eq hp g h)]
  exact continuous_const.sub (Complex.continuous_re.comp
    ((face_diff hp g h.toField (by simp)).continuous.comp (by unfold axis; fun_prop)))

variable {P Q : Powers.Site X} {δ u T E : ℝ} {L : ℝ → Op X}

theorem short_bound (hp : ρ.Faithful) (g : Balanced V) (h : Balanced W)
    (fv : SupportedField Q V) (cov : Covariant ρ Q V) (f : SupportedField P W)
    (pq : P.Before Q) (k : FlowOn ρ P Q L u E)
    (hu : 0 < u) (hu' : u ≤ 1/2) (hd : 0 < δ) (ht : u ≤ T) :
    (∫ t in -T..T, smooth δ t * average ρ V W t) ≤
      4*average ρ V W 0 + 64*δ/u + 6*E*u := by
  have j (t) (ht : |t| ≤ u) := face_jump hp g h fv cov f pq (k.bound t ht)
    (mul_nonneg k.rate (abs_nonneg _)) (k.inside _)
  have a : face ρ V W 0 0 = face ρ V W (1/2) 0 := by
    have r := j 0 (by simp [hu.le])
    simpa [axis,sub_eq_zero] using r
  have b : (face ρ V W 0 0).re ≤ ∫ v, weightG v := by
    have r := (average_range hp g h 0).1
    rw [average_eq hp g h,show axis 0 = 0 by simp [axis] ] at r
    exact sub_nonneg.mp r
  have l := glue (face_diff hp g h.toField (by simp : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/2)))
    (face_diff hp g h.toField (by norm_num : (1/2:ℝ) ∈ Set.Icc (0:ℝ) (1/2)))
    hd hu (by norm_num : (0:ℝ) ≤ 4) a b
    (fun z hz _ => face_bound hp g h (by simp) (by obtain ⟨a,b⟩ := hz;constructor <;>linarith))
    (fun z hz _ => face_bound hp g h (by norm_num) (by obtain ⟨a,b⟩ := hz;constructor <;>linarith))
    (E:=6*E) (fun t e => by rw [mul_assoc];exact j t e)
  have k' := smooth_glue (average_cont hp g h) (fun t => (average_range hp g h t).1)
    (fun t => (average_range hp g h t).2) hd hu ht
  simp_rw [average_eq hp g h] at k' ⊢
  rw [show axis 0 = 0 by simp [axis] ]
  exact k'.trans ((add_le_add l le_rfl).trans_eq (by ring))

end ThermalSeparability.Columns
