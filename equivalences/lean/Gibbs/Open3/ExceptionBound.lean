import Gibbs.Open3.Sublevel
import Gibbs.Open3.Obstruction

/-! # The set of real side parameters with no path zero -/
noncomputable section
open Real Metric Filter MeasureTheory
open scoped ENNReal Classical
namespace Gibbs.Open3
variable {d n : ℕ} {K A L Γ B m c b ρ : ℝ} {E : Set ℝ} {F : ℂ → ℂ → ℂ}

namespace Interpolation

def spacing (K B m : ℝ) := 4*K / exp (B*m)

lemma room (m₀ : 1 ≤ m) (l : 1 ≤ L) (u : 0 < B) (g : 2*A ≤ Γ)
    (s : (13*B+10)*m*L < A) :
    exp A * exp (B*m) ^ count L ≤ exp (Γ-L) / 8 := by
  have t : 0 < m := zero_lt_one.trans_le m₀
  have j : L ≤ m*L := le_mul_of_one_le_left (by linarith) m₀
  have v := mul_le_mul_of_nonneg_right (count_le l) (mul_pos u t).le
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),← exp_nat_mul,← exp_add]
  apply (mul_le_mul_of_nonneg_left (show 8 ≤ exp 7 by linarith [add_one_le_exp 7])
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

end Interpolation

open Interpolation
lemma Pressure.at_side (a : Pressure F m K L A c Γ) (j : 1 ≤ c)
    (w : 1 ≤ m) (s : cost K c*m*L < A) (i : |b| ≤ 1) (v : exp A ≤ ‖F turn b‖) :
    ∃ z : ℂ, ‖z‖ < 5 ∧ F z b = 0 := by
  have p := a.error_pos
  have l : L ≤ A := le_trans (le_mul_of_one_le_left p.le
    (one_le_mul_of_one_le_of_one_le (by linarith [cost_two K c]) w)) s.le
  have k := l.trans (le_mul_of_one_le_left (p.le.trans l) j)
  exact path_zero (f := fun z => F z b) p k (path_gap j w p s) (a.path_diff b i)
    (a.base b i) (a.small b i) (a.large b i) v

theorem Pressure.exceptional (a : Pressure F m K L A c Γ) (w : 1 ≤ m)
    (u : 0 < B) (k : 1 ≤ K) (l : 1 ≤ L) (s : (13*B+10)*m*L < A)
    (x : ∀ b ∈ E, |b| ≤ 1/4) (no : ∀ b ∈ E, ¬ exp A ≤ ‖F turn b‖) :
    volume E ≤ ENNReal.ofReal (Interpolation.count L*(2*spacing K B m)) := by
  have m₀ := zero_lt_one.trans_le w
  have q := zero_lt_one.trans_le k
  have h := room w l u a.gain s
  have t : 4*K ≤ spacing K B m * exp (B*m) := (div_mul_cancel₀ _ (exp_pos _).ne').symm.le
  exact Interpolation.exceptional q (by unfold spacing;positivity) t
    (one_le_exp (mul_pos u m₀).le) l h a.side_diff a.side_upper a.flip
    (fun b i => by linarith [x b i]) (fun b i => le_of_not_ge (no b i))

end Gibbs.Open3
