import Gibbs.Direct.Admissibility

/-! # The scalar conditions hold at every sufficiently large radius -/
noncomputable section
open Real Finset Filter
namespace Gibbs
open Iteration
namespace Direct

variable {d n r s k m N M R : ℕ} {a b c e C D J ε δ : ℝ} {F : Family d}

theorem available (d R : ℕ) (j : 0 ≤ J) {A α : ℝ}
    (h : 0 < A) (l : 0 < α) (p : 0 < C) (q : 0 < c) (v : 0 < D) (u : 0 < e) :
    ∀ᶠ s : ℕ in atTop, Ready d R s J (profile d A α s) C c D e := by
  obtain ⟨k,w⟩ := wide_exists d
  let a := min c e / 3
  have t : 0 < a := div_pos (lt_min q u) (by norm_num)
  have y : 3*a = min c e := by unfold a; ring
  have x := w.smooth R j p u v t (y.le.trans (min_le_left _ _)) (y.le.trans (min_le_right _ _))
  obtain ⟨K,b⟩ := eventually_atTop.mp (allowed d t)
  obtain ⟨L,z⟩ := exists_nat_gt (Rows.minimum d R J 1)
  filter_upwards [x,budget_small d k p q h l,eventually_ge_atTop K,eventually_ge_atTop L]
    with s f g i m
  refine ⟨z.le.trans (Nat.cast_le.mpr m),3*s^k,envelope d a,f,b _ ?_ _ ?_ g⟩
  · have := f.1
    omega
  · unfold budget profile
    positivity

end Direct
end Gibbs
