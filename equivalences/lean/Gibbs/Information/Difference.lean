import Gibbs.Information.Scalar

/-! # A uniform bound which also covers the kernel of the column state -/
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

lemma weight (p : 0 < x) (q : 0 ≤ y) :
    log (x+y)-log x ≤ y * Loewner.slope x y ∧
    y * Loewner.slope x y ≤ log (x+y)-log x + 1 := by
  rcases q.eq_or_lt with e|e
  · simp [←e]
  rcases le_total y x with h|h
  · obtain ⟨l,t⟩ := smaller p e h
    exact ⟨l,t.trans (le_add_of_nonneg_left
      (sub_nonneg.mpr (log_le_log p (le_add_of_nonneg_right q))))⟩
  have a := smaller e p h
  rw [add_comm y x,Loewner.symmetric y x] at a
  have k : (x-y)*Loewner.slope x y = log x-log y := by
    by_cases n : x=y
    · simp [n]
    rw [Loewner.slope,if_neg n,mul_div_cancel₀ _ (sub_ne_zero.mpr n)]
  have b := log_le_log e (le_add_of_nonneg_left (a:=y) p.le)
  constructor <;> linarith [a.1,a.2]

end Gibbs.Information
