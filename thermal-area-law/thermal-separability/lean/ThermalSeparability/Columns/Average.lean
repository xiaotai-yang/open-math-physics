import ThermalSeparability.Columns.Pass
import ThermalSeparability.Columns.Short
import ThermalSeparability.Analysis.Slide

/-! The finite analytic average. The full and the truncated physical
dynamics have the same operator-valued integrand except for the
conjugating unitary. The modular powers used for comparison come
from the state, independently of that unitary. -/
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

def integrand (W : ℂ → I → Op X) (δ : ℝ) (L : ℝ → Op X) (v : ℝ) (z : ℂ) (t : ℝ) :=
  kernel δ (t+z*Complex.I) • rotate (L t) (W (axis (v+t)-z))

def smoothed (W : ℂ → I → Op X) (δ T : ℝ) (L : ℝ → Op X) (v : ℝ) (z : ℂ) :=
  ∫ t in -T..T, integrand W δ L v z t

def amplitude (ρ : State X) (W : ℂ → I → Op X) (δ T : ℝ) (L : ℝ → Op X) (v : ℝ) (z : ℂ) :=
  weigh ρ (smoothed W δ T L v z) z

def interior (ρ : State X) (Q : Powers.Site X) (W : ℂ → I → Op X)
    (δ T : ℝ) (L : ℝ → Op X) (v : ℝ) (z : ℂ) :=
  weigh (Q.red ρ) (localize Q (smoothed W δ T L v z)) z

def weighMap (I : Type) [Fintype I] (ρ : State X) (z : ℂ) :
    (I → Op X) →L[ℂ] Matrix (I × X) X ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun F => weigh ρ F z
    map_add' := by
      intro F G
      unfold weigh
      ext i j : 1
      simp [col,Matrix.mul_add,Matrix.add_mul]
    map_smul' := by
      intro c F
      unfold weigh
      ext i j : 1
      simp [col] }

def chooseMap (I : Type) [Fintype I] (P : Powers.Site X) :
    (I → Op X) →L[ℂ] (I → Op P.L) :=
  LinearMap.toContinuousLinearMap {
    toFun := localize P
    map_add' := fun _ _ => funext fun _ => map_add _ _ _
    map_smul' := fun _ _ => funext fun _ => by simp [localize] }

def projectMap (I : Type) [Fintype I] (P : Powers.Site X) :
    (I → Op X) →L[ℂ] (I → Op X) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun F => extend P (localize P F)
    map_add' := fun _ _ => funext fun _ => by unfold extend localize; simp
    map_smul' := fun _ _ => funext fun _ => by unfold extend localize; simp }

omit [DecidableEq I] [Fintype I] in
theorem integrand_cont (h : Field W) (hl : Continuous L) (δ v : ℝ) :
    Continuous (Function.uncurry (integrand W δ L v)) := by
  have hb : Continuous (fun p : ℂ × ℝ => W (axis (v+p.2)-p.1)) :=
    h.cont.comp (by unfold axis;fun_prop)
  have hk : Continuous (fun p : ℂ × ℝ => kernel δ (p.2+p.1*Complex.I)) :=
    (kernel_diff _).continuous.comp (by fun_prop)
  apply continuous_pi
  intro i
  exact hk.smul ((((hl.comp continuous_snd).mul ((continuous_apply i).comp hb))).mul
    (hl.comp continuous_snd).matrix_conjTranspose)

omit [DecidableEq I] [Fintype I] in
theorem integrand_time (h : Field W) (hl : Continuous L) (δ v : ℝ) (z : ℂ) :
    Continuous (integrand W δ L v z) :=
  by
    simpa only [Function.comp_def,Function.uncurry] using (integrand_cont h hl δ v).comp
      (show Continuous (fun t : ℝ => (z,t)) by fun_prop)

omit [DecidableEq I] [Fintype I] in
theorem integrand_diff (h : Field W) (δ v : ℝ) (L : ℝ → Op X) (t : ℝ) :
    Differentiable ℂ fun z => integrand W δ L v z t := by
  apply differentiable_pi.mpr
  intro i
  have h₁ := ((h.shift (axis (v+t))).rotate (L t)).diff i
  exact ((kernel_diff _).comp (by fun_prop : Differentiable ℂ
    (fun z : ℂ => (t:ℂ)+z*Complex.I))).smul h₁

omit [DecidableEq I] in
theorem amplitude_eq (ρ : State X) (h : Field W) (hl : Continuous L) (δ T v : ℝ) (z : ℂ) :
    amplitude ρ W δ T L v z = ∫ t in -T..T,
      kernel δ (t+z*Complex.I) • weigh ρ (rotate (L t) (W (axis (v+t)-z))) z := by
  have e := (weighMap I ρ z).intervalIntegral_comp_comm
    ((integrand_time h hl δ v z).intervalIntegrable (-T) T (μ:=volume))
  simp only [integrand,map_smul] at e
  exact e.symm

omit [DecidableEq I] in
theorem interior_entire (hp : ρ.Faithful) (h : Field W) (hl : Continuous L)
    (Q : Powers.Site X) (ht : 0 ≤ T) (δ v : ℝ) : Entire (interior ρ Q W δ T L v) := by
  have k := Q.faithful hp
  have d : Differentiable ℂ (cp (Q.red ρ)) := fun z => (cp_deriv k z).differentiableAt
  have e (i : I) : Entire (fun z => localize Q (smoothed W δ T L v z) i) := by
    let q := ((pull Q).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : I => Op X) i))
    have e' (z : ℂ) : localize Q (smoothed W δ T L v z) i =
        ∫ t in -T..T, q (integrand W δ L v z t) :=
      (q.intervalIntegral_comp_comm ((integrand_time h hl δ v z).intervalIntegrable _ _)).symm
    simp_rw [e']
    exact entire_integral (neg_le_self ht) (fun t =>
      entry_diff (q.differentiable.comp (integrand_diff h δ v L t)))
      (q.continuous.comp (integrand_cont h hl δ v))
  exact fun i j => (((entry_diff d).mul (e i.1)).mul
    (entry_diff (d.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => 1/2-z))))) i.2 j

omit [DecidableEq I] in
theorem smoothed_local (h : Field W) (f : SupportedField P W) (k : P.Before Q)
    (l : FlowOn ρ P Q L T E) (δ v : ℝ) (z : ℂ) : Within Q (smoothed W δ T L v z) := by
  have he (t : ℝ) : projectMap I Q (integrand W δ L v z t) = integrand W δ L v z t := by
    rw [integrand,map_smul]
    exact congrArg _ (((f _).mono k).conjugate (l.inside t)).extend_local
  have g := (projectMap I Q).intervalIntegral_comp_comm
    ((integrand_time h l.cont δ v z).intervalIntegrable (-T) T (μ:=volume))
  simp_rw [he] at g
  exact fun i => ⟨_,(congrFun g i).symm⟩

end ThermalSeparability.Columns
