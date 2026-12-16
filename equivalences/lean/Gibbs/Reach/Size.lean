import Gibbs.Reach.Drift

/-! # An absolute drift bound by switching off the seed -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Reach
open Alignment CkgGap Double CKG Parent Rows Register FinitePatch Direct Sandwich
variable {d R p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {J K b c a r u v : ℝ} {G : Layout d}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {E : Energy κ} {Q : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ}

lemma drift_zero (D : Energy μ) : Synthesis.driftOp D 0 = 0 := by
  have l : (D.modes 0).loss = 0 := by
    simp [Modes.loss,Modes.form,Energy.modes,Energy.toBasis,Energy.fromBasis]
  simp [Synthesis.driftOp,l,Lift.row,Lift.cross,jump,band,piece_zero]

theorem drift_bound [Nonempty μ] (a : Parent.Decay D P r) (p : 0 < r)
    (h : P.IsHermitian) (k : ‖P‖ ≤ 1) :
    ‖Synthesis.driftOp D P‖ ≤ cost r := by
  have w : Parent.Decay D 0 r := by
    intro u
    simpa only [band,piece_zero,smul_zero,sum_const_zero,norm_zero] using
      (show 0 ≤ front r * exp (-r*|u|) from mul_nonneg (front_pos _).le (exp_nonneg _))
  have e : Orbit (idOp μ) D 0 D P 1 := by
    intro t
    rw [show D.rotate t 0 = 0 from map_zero (flow (ham 1 D.mat) t),map_zero,zero_sub,
      norm_neg,one_mul]
    exact (D.rotate_norm t _).trans (k.trans (Real.one_le_exp (abs_nonneg _)))
  have v : Parent.Pair (idOp μ) D 0 D P r 1 :=
    ⟨fun _ => rfl,isHermitian_zero,h,w,a,p,zero_le_one,e⟩
  simpa only [drift_zero,map_zero,zero_sub,norm_neg,mul_one] using
    drift_change v (by simp) k


end Gibbs.Reach
