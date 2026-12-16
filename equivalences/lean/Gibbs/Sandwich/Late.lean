import Gibbs.Sandwich.Price

/-! # Uniform decay beyond a polynomial enlargement -/
noncomputable section
open Real Finset
namespace Gibbs.Sandwich

open Filter Direct Iteration
variable {d n k u p r s R : ℕ} {a b c e C D J A ε δ : ℝ}

def tailAt (d s r : ℕ) (C c D e t : ℝ) :=
  Interchange.decay d 0 r C c + t*(2*((countAt d s * D)*exp (-e*(r:ℝ))))

lemma late (w : Wide d k) (R p : ℕ) (j : 0 ≤ J)
    (f : 0 < C) (q : 0 < c) (h : 0 < D) (l : 0 < e) (b : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ δ : ℝ, 0 ≤ δ → ∀ r : ℕ, s^k ≤ r →
      tailAt d s r C c D e (Resolvent.scale d R s J δ C c) * (r:ℝ)^p ≤ ε := by
  obtain ⟨N,y⟩ := eventually_atTop.mp ((decay_small d p f q (half_pos b)).and
    (poly_profile d p (show (0:ℝ)<2 by norm_num) (half_pos l) (half_pos b)))
  filter_upwards [eventually_ge_atTop 7,eventually_ge_atTop N,
    w.dominate (half_pos l) (exponent d R J D)] with s v z m δ a r g
  have i := w.large v
  obtain ⟨t,u⟩ := y r (by omega)
  have x := paid l (show 1 ≤ r by omega)
    ((pay d R j (by omega : 1 ≤ s) h f a c).trans (exp_le_exp.mpr (m _ g)))
  have o := mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ (r:ℝ)^p)
  unfold tailAt
  linarith only [t,u,o]

lemma root_error (l : 0 < ε) (p k s : ℕ)
    (h : b^2 ≤ a) (v : a * (s:ℝ)^(k*(2*p)) ≤ ε^2) :
    b * ((s^k:ℕ):ℝ)^p ≤ ε := by
  apply le_of_sq_le_sq _ l.le
  rw [mul_pow,←pow_mul,Nat.cast_pow,←pow_mul,show p*2=2*p by omega]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans v

end Gibbs.Sandwich
