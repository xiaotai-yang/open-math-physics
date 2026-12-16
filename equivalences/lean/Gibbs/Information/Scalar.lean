import Gibbs.Skew.Pair
import Gibbs.Twins.Read

/-! # An additive unit of error for the scalar logarithmic weight -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

lemma tangent (p : 0 < x) (q : 0 < y) : (log y-log x)*x ≤ y-x := by
  have h := Real.log_le_sub_one_of_pos (div_pos q p)
  rw [log_div q.ne' p.ne',show y/x-1=(y-x)/x by rw [sub_div,div_self p.ne']] at h
  exact (le_div_iff₀ p).mp h

lemma smaller (p : 0 < x) (q : 0 < y) (h : y ≤ x) :
    log (x+y)-log x ≤ y * slope x y ∧ y * slope x y ≤ 1 := by
  have r := tangent p (add_pos p q)
  rcases h.eq_or_lt with e|e
  · subst y
    rw [Loewner.slope,if_pos rfl,mul_inv_cancel₀ p.ne']
    exact ⟨le_of_mul_le_mul_right (by linarith) p,le_rfl⟩
  have g : y/x ≤ y*slope x y := by
    rw [Loewner.slope,if_neg (ne_of_gt e),show y/x=y*(1/x) by ring]
    apply mul_le_mul_of_nonneg_left _ q.le
    rw [div_le_div_iff₀ p (sub_pos.mpr e)]
    linarith [tangent p q]
  refine ⟨(show log (x+y)-log x ≤ y/x from (le_div_iff₀ p).mpr (by linarith)).trans g,?_⟩
  rw [Loewner.slope,if_neg (ne_of_gt e),←mul_div_assoc,div_le_iff₀ (sub_pos.mpr e)]
  linarith [tangent q p]

end Gibbs.Information
