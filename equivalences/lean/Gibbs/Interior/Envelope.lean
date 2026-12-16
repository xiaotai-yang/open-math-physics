import Gibbs.Interior.Collar

/-! # Keep the decay envelope explicit in the choice of a test radius -/
noncomputable section
open Real Finset Filter
namespace Gibbs.Interior
open Direct
variable {d M m n r s k R α : ℕ} {a b c C D e J δ ε : ℝ} {Λ I S T : Region d}

theorem explicit (d R : ℕ) (j : 0 ≤ J) {A α : ℝ}
    (h : 0 < A) (l : 0 < α) (p : 0 < C) (q : 0 < c) (v : 0 < D) (u : 0 < e) :
    ∀ᶠ s : ℕ in atTop, Rows.minimum d R J 1 ≤ s ∧ ∃ (M : ℕ) (a : ℝ),
      0 < a ∧ Smooth d s (Direct.weight d R J (countAt d s)) C c D e M (envelope d a) ∧
      Admissible d M (budget d s (profile d A α s) C c) (envelope d a) := by
  obtain ⟨k,w⟩ := wide_exists d
  let a := min c e / 3
  have t : 0 < a := div_pos (lt_min q u) (by norm_num)
  have y : 3*a = min c e := by unfold a; ring
  have x := w.smooth R j p u v t (y.le.trans (min_le_left _ _)) (y.le.trans (min_le_right _ _))
  obtain ⟨K,b⟩ := eventually_atTop.mp (allowed d t)
  obtain ⟨L,z⟩ := exists_nat_gt (Rows.minimum d R J 1)
  filter_upwards [x,budget_small d k p q h l,eventually_ge_atTop K,eventually_ge_atTop L]
    with s f g i m
  refine ⟨z.le.trans (Nat.cast_le.mpr m),3*s^k,a,t,f,b _ ?_ _ ?_ g⟩
  · have := f.1
    omega
  · unfold budget profile
    positivity


end Gibbs.Interior
