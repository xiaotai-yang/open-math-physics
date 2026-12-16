import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Gibbs.Analysis.Absorb

/-! # An analytic disk reaching the end of a thin neighborhood of a segment -/
noncomputable section
open Real Filter Metric Set
open scoped Topology
namespace Gibbs.Continuation
variable {K δ a t R r B C q : ℝ} {w z : ℂ} {f g h : ℂ → ℂ} {m n : ℕ}
def Near (K δ : ℝ) (z : ℂ) := ∃ t : ℝ, 0 ≤ t ∧ t ≤ K ∧ ‖z - t‖ < δ

def arc (a : ℝ) (z : ℂ) := -(a:ℂ) * Complex.log (1-z)
def node (a t : ℝ) := 1 - exp (-t/a)

@[simp] lemma start (a : ℝ) : arc a 0 = 0 := by simp [arc]

lemma endpoint (p : 0 < a) (t : ℝ) : arc a (node a t) = t := by
  have e : 1 - (node a t:ℂ) = (exp (-t/a):ℂ) := by simp [node]
  rw [arc,e,← Complex.ofReal_log (exp_pos _).le,log_exp]
  push_cast
  have j := Complex.ofReal_ne_zero.mpr p.ne'
  field_simp

lemma radius (p : 0 < a) (h : 0 ≤ K) :
    0 ≤ node a K ∧ node a K < node a (K+a) ∧ node a (K+a) < 1 := by
  unfold node
  refine ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr h) p.le)),?_,sub_lt_self _ (exp_pos _)⟩
  exact sub_lt_sub_left (exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) p)) _

lemma holo (h : ‖z‖ < 1) : DifferentiableAt ℂ (arc a) z := by
  have u : 1-z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    exact Or.inl (by rw [Complex.sub_re,Complex.one_re]
                     exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt h))
  exact ((Complex.differentiableAt_log u).comp z
    (show DifferentiableAt ℂ (fun y : ℂ => 1-y) z by fun_prop)).const_mul _

end Gibbs.Continuation
