import Gibbs.Response.Variance

/-! # A linear response bound on one subinterval -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Response
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ W t : ℝ} {D K : Energy μ}

variable [Nonempty μ]

lemma signed_cost (D K : Energy μ) (z : K.mat - D.mat = (t:ℂ) • A) (p : 0 ≤ t) :
    D.gibbs.entropy K.gibbs ≤ t * ‖D.gibbs.mean A - K.gibbs.mean A‖ := by
  have q := D.symmetrized K
  rw [z,State.mean_smul,State.mean_smul,← mul_sub,Complex.re_ofReal_mul] at q
  exact (le_add_of_nonneg_right (K.gibbs.entropy_nonneg D.gibbs D.faithful)).trans
    (q.le.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) p))

lemma absorb {m : ℝ} (p : 0 ≤ t) (q : 0 ≤ W) (u : 0 ≤ m)
    (small : 4*t*m ≤ 1) (b : m^2 ≤ t*m*(2*(W+m^2))) :
    m ≤ 4*t*W := by
  rcases u.eq_or_lt with w|w
  · rw [← w]; positivity
  have g : m ≤ t*(2*(W+m^2)) := by
    apply le_of_mul_le_mul_left _ w
    linarith only [b]
  linarith only [g,mul_le_mul_of_nonneg_right small u]

lemma step (D K : Energy μ) (z : K.mat - D.mat = (t:ℂ) • A) (x : A.IsHermitian)
    (p : 0 ≤ t) (s : 8*t*‖A‖ ≤ 1)
    (a : ‖covariance D.gibbs A A‖ ≤ W) (b : ‖covariance K.gibbs A A‖ ≤ W) :
    ‖D.gibbs.mean A - K.gibbs.mean A‖ ≤ 4*t*W := by
  have q := (norm_nonneg _).trans a
  apply absorb p q (norm_nonneg _)
  · have u := (norm_sub_le _ _).trans (add_le_add (D.gibbs.mean_bound A) (K.gibbs.mean_bound A))
    linarith only [s,mul_le_mul_of_nonneg_left u p]
  exact (variance K.faithful x a b).trans
    (mul_le_mul_of_nonneg_right (signed_cost D K z p) (by positivity))

end Gibbs.Response
