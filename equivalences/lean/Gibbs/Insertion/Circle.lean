import Mathlib.Analysis.Complex.AbsMax
import Gibbs.Insertion.Size

/-! # The elementary maximum principle with a quadratic correction -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
variable {f : ℂ → ℂ} {ρ β l₀ τ : ℝ}

def correction (L K : ℝ) (z : ℂ) :=
  Complex.exp (-(L:ℂ)*z+(K:ℂ)*(z*z)/2)

lemma correction_norm (L K : ℝ) (z : ℂ) :
    ‖correction L K z‖ = exp (-L*z.re+K*(z.re^2-z.im^2)/2) := by
  rw [correction,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,sq]

lemma circle (hf : Differentiable ℂ f) (p : 0 < ρ)
    (h : ∀ z : ℂ, ‖z‖ = ρ → ‖f z‖ ≤ M*exp (L*z.re-K*z.re^2+ε)) :
    ‖f 0‖ ≤ M*exp (ε-K*ρ^2/2) := by
  let g (z : ℂ) := f z * correction L K z
  have a : Differentiable ℂ g := by
    unfold g correction
    fun_prop
  have u : ∀ z ∈ frontier (Metric.ball (0:ℂ) ρ), ‖g z‖ ≤ M*exp (ε-K*ρ^2/2) := by
    rw [frontier_ball _ p.ne']
    intro z hz
    rw [Metric.mem_sphere,dist_zero_right] at hz
    have b := Complex.sq_norm_sub_sq_re z
    rw [hz] at b
    unfold g
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right (h z hz) (norm_nonneg _)).trans
    rw [correction_norm,mul_assoc,←exp_add,←b]
    exact le_of_eq (by ring_nf)
  have y := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    a.diffContOnCl u (subset_closure (Metric.mem_ball_self p))
  simpa [g,correction] using y

end Gibbs.Insertion

