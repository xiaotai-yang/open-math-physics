import ThermalSeparability.Columns.Deficit

/-! Averaging over a finite interval of small reset angles. In the
inner integral the time window is allowed to be much wider. -/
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

variable {h δ T : ℝ}

def short (ρ : State X) (V W : ℂ → I → Op X) (δ T v : ℝ) :=
  ∫ t in -T..T, smooth δ t * defect ρ V W v t

omit [DecidableEq I] in
theorem short_cont (hp : ρ.Faithful) (g : Field V) (a : Field W) (δ T : ℝ) :
    Continuous (short ρ V W δ T) :=
  interval_cont (f:=fun v t => smooth δ t * defect ρ V W v t)
    (((smooth_cont _).comp continuous_snd).mul (defect_cont hp g a)) _ _

theorem short_nonneg (hp : ρ.Faithful) (g : Balanced V) (a : Balanced W)
    (hd : 0 < δ) (ht : 0 ≤ T) (v : ℝ) : 0 ≤ short ρ V W δ T v :=
  intervalIntegral.integral_nonneg (neg_le_self ht) fun t _ =>
    mul_nonneg (smooth_pos hd _).le (defect_range hp g a v t).1

theorem short_average (hp : ρ.Faithful) (g : Balanced V) (a : Balanced W)
    (hd : 0 < δ) (ht : 0 ≤ T) (hh : 0 ≤ h) (hh' : h ≤ 1/2) :
    (∫ v in -h..h, short ρ V W δ T v) ≤ 2*∫ t in -T..T, smooth δ t * average ρ V W t := by
  let D := defect ρ V W
  have cd : Continuous (Function.uncurry D) := defect_cont hp g.toField a.toField
  have cf : Continuous (Function.uncurry fun v t => smooth δ t * D v t) :=
    ((smooth_cont _).comp continuous_snd).mul cd
  unfold short
  rw [interval_swap cf (neg_le_self hh) (neg_le_self ht),←intervalIntegral.integral_const_mul]
  have c' : Continuous (Function.uncurry fun t v => smooth δ t * D v t) :=
    by simpa only [Function.uncurry,Function.comp_def,Prod.fst_swap,Prod.snd_swap] using
      cf.comp (show Continuous (Prod.swap : ℝ × ℝ → ℝ × ℝ) from continuous_swap)
  have r : Continuous (fun t => 2*(smooth δ t * average ρ V W t)) :=
    ((smooth_cont _).mul (average_cont hp g a)).const_mul _
  apply intervalIntegral.integral_mono_on (neg_le_self ht)
    ((interval_cont c' _ _).intervalIntegrable _ _) (r.intervalIntegrable _ _)
  intro t _
  have hv : Continuous (fun v => D v t) := by
    simpa only [Function.comp_def,Function.uncurry] using
      cd.comp (show Continuous fun v : ℝ => (v,t) by fun_prop)
  have k := intervalIntegral.integral_mono_on (neg_le_self hh) (μ:=volume)
    (hv.intervalIntegrable _ _) (((weightG_cont.mul hv).const_mul 2).intervalIntegrable _ _)
    (fun v hv => by
      have x := weightG_floor ((abs_le.mpr hv).trans hh')
      have hn : 0 ≤ D v t := (defect_range hp g a v t).1
      dsimp only [Pi.mul_apply]
      nlinarith)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le (neg_le_self hh)] at k
  have u : (∫ v in -h..h, D v t) ≤ 2*average ρ V W t := by
    rw [intervalIntegral.integral_of_le (neg_le_self hh)]
    apply k.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [intervalIntegral.integral_of_le (neg_le_self hh)]
    exact setIntegral_le_integral (defect_integrable hp g a t)
      (.of_forall fun v => mul_nonneg (weightG_pos v).le (defect_range hp g a v t).1)
  rw [intervalIntegral.integral_const_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left u (smooth_pos hd _).le

end ThermalSeparability.Columns

namespace ThermalSeparability.Rotation
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Columns MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
  {ρ : State (A × B)} {P Q : Powers.Site B}

theorem initial_average (hp : ρ.Faithful) (k : P.Before Q) :
    average ρ (reset ρ Q) (reset ρ P) 0 ≤
      gaussCost*(Typical.residue ρ P - Typical.residue ρ Q) := by
  have g := reset_balanced hp Q
  have a := reset_balanced hp P
  have h := defect_integrable hp g a 0
  apply le_of_tendsto (intervalIntegral_tendsto_integral h tendsto_neg_atTop_atBot tendsto_id)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have c : Continuous (fun t => cost (score ρ Q [P]) (-t)) :=
    (cost_cont (local_profile hp k).diff).comp continuous_neg
  have he (v : ℝ) : defect ρ (reset ρ Q) (reset ρ P) v 0 = discrepancy ρ P Q v := by
    rw [defect,show axis 0 = 0 by simp [axis],neg_zero,orbit_start hp,orbit_start hp];rfl
  have u := intervalIntegral.integral_mono_on (neg_le_self ht) (h.intervalIntegrable)
    ((c.const_mul gaussCost).intervalIntegrable _ _) (fun v _ => by rw [he];exact weighted_discrepancy hp k _)
  apply u.trans
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg,neg_neg]
  exact mul_le_mul_of_nonneg_left ((local_profile hp k).bound ht) gaussCost_pos.le

end ThermalSeparability.Rotation
