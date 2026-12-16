import Gibbs.Direct.TailEstimate

/-! # The cutoff is polynomial in the tested radius -/
noncomputable section
open Real Finset Filter
namespace Gibbs
open Iteration
namespace Direct

variable {d n r s k m N M R : ℕ} {a b c e C D J ε δ : ℝ} {F : Family d}

def envelope (d : ℕ) (a : ℝ) (r : ℕ) := exp (-a*((r/3:ℕ):ℝ)^power d)

lemma Wide.smooth (w : Wide d k) (R : ℕ) (h : 0 ≤ J) (p : 0 < C) (u : 0 < e)
    (v : 0 < D) (q : 0 < a) (i : 3*a ≤ c) (j : 3*a ≤ e) :
    ∀ᶠ s : ℕ in atTop, Smooth d s (weight d R J (countAt d s))
      C c D e (3*s^k) (envelope d a) := by
  obtain ⟨N,t⟩ := eventually_atTop.mp (tail_eventually d p u q i j)
  have z := w.dominate q ((Rows.energyRate d R J 1+D)*(1+15^d)^2)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 7,z] with s y f m
  have l := w.large f
  refine ⟨l,fun r o => ?_⟩
  have g : s^k ≤ r/3 := by omega
  apply t (r/3) (by omega)
  · unfold weight
    positivity
  · exact (price_bound d R h (by omega : 1 ≤ s) v).trans (exp_le_exp.mpr (m _ g))

lemma envelope_decreasing (d : ℕ) (q : 0 < a) : Antitone (envelope d a) := by
  intro r s h
  have t : s/3 ≥ r/3 := by omega
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (rpow_le_rpow (by positivity) (Nat.cast_le.mpr t) (power_pos d).le)
    (neg_nonpos.mpr q.le))

end Direct
end Gibbs
