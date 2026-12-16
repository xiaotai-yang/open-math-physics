import Gibbs.Trim.Band

/-! # A common localization estimate on rows and columns -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Trim
open Parent Rows FinitePatch Register Purity Alignment Double Remote Sandwich
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {f : Op μ →⋆ₐ[ℂ] Op κ} {b c C K J δ ε T r : ℝ}
  {d n p q R : ℕ} {F : Family d} {H : Sample d} {x : Site d} {Λ : Region d}

def leg (l : Bool) (P : Op μ) := if l then leftOp μ μ P else rightOp μ μ Pᵀ

lemma leg_le (l : Bool) (P : Op μ) : ‖leg l P‖ ≤ ‖P‖ := by
  cases l
  · exact (embed_norm _ _).trans (transpose_le P)
  exact embed_norm _ _

lemma leg_diff (l : Bool) (P A : Op μ) : leg l (P-A) = leg l P-leg l A := by
  unfold leg
  split
  · rw [map_sub]
  rw [transpose_sub,map_sub]

lemma leg_both (l : Bool) (a : RealForm f) (P : Op μ) : both f (leg l P) = leg l (f P) := by
  unfold leg both
  split
  · rw [left_test,tensor_test,map_one,left_test]
  rw [right_test,tensor_test,map_one,right_test,a]

def rest (l : Bool) (T : ℝ) : Seed := fun D P => leg l (P-cut D P T)

lemma stable (l : Bool) (r : ℝ) (a : 0 ≤ T) : FinitePatch.Stable (rest l T) r (1+rate*T) := by
  intro μ κ _ _ _ _ D P G Q f b h
  change ‖both f (leg l (P-cut D P T)) - leg l (Q-cut G Q T)‖ ≤ _
  rw [leg_both _ h.real,←leg_diff]
  exact (leg_le _ _).trans (error h.close h.nonneg a)

lemma rest_norm (j : Bounds F R J) (i : H ∈ F) (z : H.sites) (a : Axis) (l : Bool) (T : ℝ)
    (e : 0 ≤ T) :
    ‖atSeed (rest l T) H z a‖ ≤ tailCost (width d R J)*exp (-(width d R J/2)*T) := by
  refine (leg_le l _).trans ?_
  rw [norm_sub_rev]
  simpa only [Rows.tail,abs_of_nonneg e] using
    cut_close (width_pos d R j.nonneg) e
      (seed_decay H.energy_mat (j.range _ i) (j.incident _ i) j.nonneg (z,a))

end Gibbs.Trim
