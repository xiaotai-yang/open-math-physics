import Magnets.Rare.Prescribe
import Magnets.Rare.Time
import Magnets.Dilution.Planar

/-! # Reduction to a robust obstruction of finite width -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open Filter
namespace Rare
variable {k n i j M : ℕ} {a : Site 2} {p A β c δ : ℝ}


/-- A prescription on the bonds of one square, including any desired collar. -/
def obstruct (β δ c : ℝ) (k : ℕ) : Prop :=
  ∀ (n : ℕ) (a : Site 2), cube a k ⊆ box 2 n →
    sufficient (axial (box 2 n)) (axial (cube a k)) δ fun F j =>
      ¬Lower (squareSample n β F j) (exp (c*Contour.area 2 k))

lemma exchange_trials (hp : 0 < p) (r : p ≤ 1/2) (b : 0 < δ) (h : δ ≤ 1)
    (g : M*(k+1) ≤ n+1) (q : obstruct β δ c k) {v : ℝ}
    (w : v ≤ (p*δ)^((k+1)^2*2)) :
    joint p (axial (box 2 n)) (fun F j =>
      ¬Lower (squareSample n β F j) (exp (c*Contour.area 2 k))) ≤ exp (-(M:ℝ)*v) := by
  let l := fun i => axial (cube (start 2 k i) k)
  have f (i) (e : i ∈ range M) := fits (d:=2) g (mem_range.mp e)
  have t (i) (_ : i ∈ range M) (j) (_ : j ∈ range M) (e : i ≠ j) :
      Disjoint (l i) (l j) := by
    simpa [l] using separate (by decide : 2 ≤ 2) k .iid e
  have y (i) (_ : i ∈ range M) : v ≤ (p*δ)^(l i).card := by
    apply w.trans
    apply pow_le_pow_of_le_one (by positivity) (mul_le_one₀ (by linarith) b.le h)
    simpa [l,cube_card] using Contour.axial_count (cube (start 2 k i) k)
  simpa only [card_range] using prescribe hp.le r b.le h
    (fun i e => axial_mono (f i e)) t y (fun i e => q _ _ (f i e))

lemma stretch_le (z : 0 < p) (w : p ≤ 1) (q : 0 < c) (n : ℕ) :
    stretch n (c * gain 2 2 (cost 2 p)) ≤
    exp (c * Contour.area 2 (width 2 (cost 2 p) n)) := by
  simpa [threshold,stretch,Real.sqrt_eq_rpow,directions,side] using
    threshold_le (by decide : 2 ≤ 2) z w q .iid n

theorem square_lower (hp : 0 < p) (r : p ≤ 1/2) (b : 0 < δ) (h : δ ≤ 1)
    (o : 0 < c) (q : ∀ᶠ k in atTop, obstruct β δ c k) : SquareLower p β := by
  have z := mul_pos hp b
  have w := mul_le_one₀ (show p ≤ 1 by linarith) b.le h
  have y := cost_one 2 z w
  have e := width_grows (by decide : 0 < 2) (zero_lt_one.trans_le y)
  intro A _
  refine ⟨_,mul_pos o (gain_pos (by decide : 2 ≤ 2) 2 (zero_lt_one.trans_le y)),?_⟩
  filter_upwards [failure 2 A,e.eventually_ge_atTop 1,e.eventually q] with n f k u
  refine le_trans (joint_mono ⟨hp.le,by linarith⟩ ?_)
    ((exchange_trials hp r b h (room (by decide : 0 < 2) y k) u
      (trial_draw (by decide : 0 < 2) z w k)).trans f)
  exact fun _ _ _ _ g H => g (H.mono (stretch_le z w o n))

end Rare
end Magnets
