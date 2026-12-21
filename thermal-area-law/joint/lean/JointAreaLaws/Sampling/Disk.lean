import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Taylor approximation for bounded functions on the disk. We do
not require a continuation at the point corresponding to infinity. -/
noncomputable section
namespace JointAreaLaws.Sampling
open Real Finset Filter
open scoped Topology
set_option maxHeartbeats 600000

structure Disk (f : ℂ → ℂ) (M : ℝ) : Prop where
  hol : DifferentiableOn ℂ f (Metric.ball 0 1)
  bound : ∀ z,‖z‖ < 1 → ‖f z‖ ≤ M

def term (f : ℂ → ℂ) (n : ℕ) := ((n.factorial:ℂ)⁻¹)*iteratedDeriv n f 0
def trunc (f : ℂ → ℂ) (k : ℕ) (w : ℂ) := ∑ n ∈ range k,term f n * w^n

variable {f : ℂ → ℂ} {M r : ℝ} {w : ℂ}
namespace Disk
variable (h : Disk f M)
include h

theorem nonneg : 0 ≤ M := (norm_nonneg _).trans (h.bound 0 (by simp))

theorem coefficient (n : ℕ) : ‖term f n‖ ≤ M := by
  have he : ‖iteratedDeriv n f 0‖ ≤ n.factorial*M := by
    have ht : Tendsto (fun r : ℝ => n.factorial*M/r^n) (𝓝[<] 1) (𝓝 (n.factorial*M)) := by
      have hc : ContinuousAt (fun r : ℝ => n.factorial*M/r^n) 1 := by fun_prop (disch := norm_num)
      simpa using hc.continuousWithinAt (s := Set.Iio 1) |>.tendsto
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hp
    have h₁ : 0 < r := hp
    have h₂ : r < 1 := hr
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n h₁
      (h.hol.mono (by rw [closure_ball _ h₁.ne'];exact Metric.closedBall_subset_ball h₂)).diffContOnCl ?_
    intro z hz
    exact h.bound _ (by simpa only [dist_zero_right] using
      (show dist z 0 < 1 from (Metric.mem_sphere.mp hz).trans_lt h₂))
  have hp : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [term,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hp]
  exact he

theorem series (hw : ‖w‖ < 1) :
    HasSum (fun i => term f i * w^i) (f w) := by
  have he := Complex.hasSum_taylorSeries_on_ball h.hol
    (show w ∈ Metric.ball 0 1 by simpa using hw)
  convert he using 1
  funext n
  rw [term,sub_zero,smul_eq_mul,smul_eq_mul];ring

theorem remainder (k : ℕ) (hw : ‖w‖ ≤ r) (hr : r < 1) :
    ‖f w - trunc f k w‖ ≤ M*r^k*(1-r)⁻¹ := by
  have ht : HasSum (fun n => term f (n+k)*w^(n+k)) (f w-trunc f k w) := by
    apply (hasSum_nat_add_iff (f := fun n => term f n * w^n) k).mpr
    rw [trunc,sub_add_cancel]
    exact h.series (hw.trans_lt hr)
  have hl := (norm_nonneg _).trans hw
  apply ht.norm_le_of_bounded ((hasSum_geometric_of_lt_one hl hr).mul_left _)
  intro i
  rw [norm_mul,norm_pow,add_comm i,pow_add,mul_assoc]
  exact mul_le_mul (h.coefficient _) (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) hw _) (pow_le_pow_left₀ (norm_nonneg _) hw _)
    (by positivity) (by positivity)) (by positivity) h.nonneg

end Disk
end JointAreaLaws.Sampling
