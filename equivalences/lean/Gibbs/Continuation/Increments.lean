import Gibbs.Continuation.OneSite

/-! # Uniform control of a single quotient on a complex neighborhood -/
noncomputable section
open Real Filter Metric Set
open scoped Topology
namespace Gibbs.Continuation
variable {K δ a t R r B C q : ℝ} {w z : ℂ} {f g h : ℂ → ℂ} {m n : ℕ}
lemma bound_activity (h : Near K δ z) : ‖activity z‖ ≤ exp δ + 1 := by
  obtain ⟨t,l,_,u⟩ := h
  have a := (neg_le_abs _).trans (Complex.abs_re_le_norm (z-t))
  rw [Complex.sub_re,Complex.ofReal_re] at a
  apply (norm_sub_le _ _).trans
  rw [norm_one,Complex.norm_exp,Complex.neg_re]
  exact add_le_add_left (exp_le_exp.mpr (by linarith)) _

lemma bounded_step (p : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ K : ℝ, ∀ z X Y : ℂ, Near K δ z → X ≠ 0 →
      (∀ u : ℂ, ‖u‖ < δ → X + activity u * Y ≠ 0) →
        ‖(X + activity z * Y) / X‖ ≤ B := by
  obtain ⟨C,h,r⟩ := insertion p
  refine ⟨1+(exp δ+1)*C,by positivity,?_⟩
  intro K z X Y t a i
  rw [add_div,div_self a,mul_div_assoc]
  apply (norm_add_le ..).trans
  rw [norm_one,norm_mul]
  exact add_le_add_right (mul_le_mul (bound_activity t) (r _ _ a i) (norm_nonneg _)
    (by positivity)) _

lemma Bounded.sub (x : Bounded K δ B f) (y : Bounded K δ B g) :
    Bounded K δ (2*B) (fun z => f z - g z) := by
  intro z i
  refine ⟨(x z i).1.sub (y z i).1,?_⟩
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add (x z i).2 (y z i).2)

end Gibbs.Continuation
