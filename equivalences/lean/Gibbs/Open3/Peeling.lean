import Gibbs.Open3.Orders
import Gibbs.Open3.Path

/-! # Estimates preserved by successive division by Blaschke factors -/
noncomputable section
open Real Metric Filter
open scoped ComplexConjugate Classical Topology
namespace Gibbs.Open3.Zeros
variable {f g : ℂ → ℂ} {x z : ℂ} {A B C K L T : ℝ} {M : Multiset ℂ}

structure Bounds (f : ℂ → ℂ) (L T B A : ℝ) : Prop where
  diff : DifferentiableOn ℂ f (ball 0 5)
  base : exp T ≤ ‖f 0‖
  small : ∀ z ∈ ball (0:ℂ) (1/2), ‖f z‖ ≤ exp L
  outer : ∀ z : ℂ, ‖z‖ = rim → ‖f z‖ ≤ exp B
  far : exp A ≤ ‖f turn‖
  strip : ∀ z : ℂ, ‖z‖ < 9/2 → f z = 0 → 1 < ‖z‖

namespace Bounds
variable (h : Bounds f L T B A)
include h

lemma large (j : ‖z‖ < 9/2) : ‖f z‖ ≤ exp B := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (h.diff.diffContOnCl_ball (closedBall_subset_ball (by norm_num [rim] : rim < 5)))
    (fun w i => h.outer w (by
      simpa using mem_sphere_iff_norm.mp (frontier_ball_subset_sphere i))) (subset_closure ?_)
  exact mem_ball_zero_iff.mpr (j.trans (by norm_num [rim]))

lemma budget : T ≤ B :=
  exp_le_exp.mp (h.base.trans (h.large (by norm_num)))

variable (i : ‖x‖ < 9/2) (e : f x = 0)
include i e

lemma base_step : exp (T + 1/19) ≤ ‖peel x f 0‖ := by
  have v : exp (1/19) ≤ 19/18 := by
    apply (le_log_iff_exp_le (by norm_num : (0:ℝ)<19/18)).mp
    have t := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<19/18)
    norm_num at t
    linarith
  have u := peel_norm e 0
  rw [reflect_zero,zero_sub,norm_neg,rim] at u
  rw [exp_add]
  apply (mul_le_mul_of_nonneg_left v (exp_pos _).le).trans
  linarith [mul_le_mul_of_nonneg_right i.le (norm_nonneg (peel x f 0)),h.base]

lemma small_step (j : z ∈ ball (0:ℂ) (1/2)) : ‖peel x f z‖ ≤ exp (L+12) := by
  have t := mem_ball_zero_iff.mp j
  have v : 1/2 ≤ ‖z-x‖ := by linarith [h.strip x i e,norm_sub_norm_le x z,norm_sub_rev x z]
  have w := (peel_norm e z).trans_le
    (mul_le_mul (reflect_small i t) (h.small z j) (norm_nonneg _) (by norm_num))
  rw [exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show 12 ≤ exp 12 by linarith [add_one_le_exp 12]) (exp_pos L).le)
  linarith [mul_le_mul_of_nonneg_right v (norm_nonneg (peel x f z))]

lemma outer_step (j : ‖z‖ = rim) : ‖peel x f z‖ ≤ exp B := by
  have k : z ≠ x := by
    intro a
    rw [← a,j,rim] at i
    linarith
  have t := peel_norm e z
  rw [reflect_rim j] at t
  exact (mul_left_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr k)) t).trans_le (h.outer z j)

lemma far_step : exp A ≤ ‖peel x f turn‖ := by
  have j : ‖turn‖ < rim := by rw [turn_norm,rim];linarith [pi_lt_four]
  have k : turn ≠ x := by
    intro u
    have v := h.far
    rw [u,e,norm_zero] at v
    exact (exp_pos A).not_ge v
  exact h.far.trans ((mul_le_mul_iff_right₀ (norm_pos_iff.mpr (sub_ne_zero.mpr k))).mp
    ((mul_le_mul_of_nonneg_right (reflect_gt i j).le (norm_nonneg _)).trans_eq
      (peel_norm e _).symm))

lemma next : Bounds (peel x f) (L+12) (T+1/19) B A := by
  refine ⟨peel_diff i h.diff,h.base_step i e,fun _ => h.small_step i e,
    fun _ => h.outer_step i e,h.far_step i e,?_⟩
  intro z j w
  have a : reflect x z ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (reflect_gt i (j.trans (by norm_num [rim]))))
  have u := peel_eq e z
  rw [w,mul_zero,eq_comm] at u
  exact h.strip z j ((mul_eq_zero.mp u).resolve_left a)

end Bounds
end Gibbs.Open3.Zeros
