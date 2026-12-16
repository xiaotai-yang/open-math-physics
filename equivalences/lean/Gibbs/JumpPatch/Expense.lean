import Gibbs.JumpPatch.Length
import Gibbs.Sandwich.Late

/-! # Uniform estimates at the interpolation length -/
noncomputable section
open Real Finset Filter
namespace Gibbs.JumpPatch
open GramLine Direct Sandwich
open Iteration (power power_pos)
variable {d R n s k r p : ℕ} {a b u Q C c J D ε δ t T e : ℝ}


lemma good (d R : ℕ) (j : 0 ≤ J) (i : 1 ≤ s)
    (v : 0 < D) (f : 0 < C) (a : 0 ≤ δ) (c : ℝ) :
    Resolvent.scale d R s J δ C c *
      ((countAt d s:ℝ) * (3*offset (Rows.width d R J) (spanAt d R s J D))) ≤ 1 :=
  absorb v (Resolvent.scale_pos d R s J a f c).le (Nat.cast_nonneg _)
    (Sandwich.pay d R j i (base_pos _ v) f a c)

lemma expense (d R : ℕ) (j : 0 ≤ J) (i : 1 ≤ s)
    (v : 0 < D) (f : 0 < C) (a : 0 ≤ δ) (c : ℝ) :
    height d R s J D δ C c * (countAt d s * D) ≤
      exp ((25*(exponent d R J (fee d R J D))^2+3)*(((s^2:ℕ):ℝ)^((d+1)*2))) :=
  (charge v (Resolvent.scale_pos d R s J a f c).le (Nat.cast_nonneg _)
    (Sandwich.pay d R j i (base_pos _ v) f a c)).trans
      (exp_le_exp.mpr (polynomial _ i _))

lemma late (w : Wide d k) (R p : ℕ) (j : 0 ≤ J)
    (f : 0 < C) (q : 0 < c) (h : 0 < D) (l : 0 < e) (b : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ δ : ℝ, 0 ≤ δ → ∀ r : ℕ, s^(2*k) ≤ r →
      tailAt d s r C c D e (height d R s J D δ C c) * (r:ℝ)^p ≤ ε := by
  obtain ⟨N,y⟩ := eventually_atTop.mp ((decay_small d p f q (half_pos b)).and
    (poly_profile d p (show (0:ℝ)<2 by norm_num) (half_pos l) (half_pos b)))
  filter_upwards [eventually_ge_atTop 7,eventually_ge_atTop N,
    large_square w (half_pos l) (exponent d R J (fee d R J D))] with s v z m δ a r g
  have i := (wide_square w).large v
  obtain ⟨t,u⟩ := y r (by omega)
  have x := paid l (show 1 ≤ r by omega)
    ((expense d R j (by omega : 1 ≤ s) h f a c).trans (exp_le_exp.mpr (m _ g)))
  have o := mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ (r:ℝ)^p)
  unfold tailAt
  linarith only [t,u,o]

end Gibbs.JumpPatch
