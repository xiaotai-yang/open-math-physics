import Gibbs.Insertion.Logarithm

/-! # A uniform loss at every interior point of a strip -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
variable {f : ℂ → ℂ} {ρ β l₀ τ : ℝ}

def spread (β ρ : ℝ) := β*ρ^2/36

lemma gain (b : 0 < M) (p : 0 < β) (j : 0 < ρ) (i : ρ ≤ 1/2) (l : 0 ≤ τ)
    (m : 0 ≤ K) (w : 1 ≤ L) (a : Differentiable ℂ f)
    (h : ∀ z : ℂ, ‖z‖ = ρ → ∃ u : ℝ, 0 ≤ u ∧ u ≤ τ+step M τ*z.re ∧
      ‖f z‖ ≤ K*exp ((height M β u+spread β ρ)*L)) :
    ‖f 0‖ ≤ exp (-spread β ρ) * (K*exp (height M β τ*L)) := by
  have e : ∀ z : ℂ, ‖z‖ = ρ →
      ‖f z‖ ≤ (K*exp (height M β τ*L)) *
        exp ((β*L)*z.re-(β/9*L)*z.re^2+spread β ρ*L) := by
    intro z y
    obtain ⟨u,k,g,o⟩ := h z y
    apply o.trans
    rw [mul_assoc,←exp_add]
    apply mul_le_mul_of_nonneg_left _ m
    have t := height_gain b p l k g ((Complex.abs_re_le_norm _).trans (y.le.trans i))
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right t (zero_le_one.trans w)]
  apply (circle a j e).trans
  rw [mul_comm (exp _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  unfold spread
  nlinarith [mul_nonneg (show 0 ≤ β*ρ^2 by positivity) (sub_nonneg.mpr w)]

end Gibbs.Insertion

