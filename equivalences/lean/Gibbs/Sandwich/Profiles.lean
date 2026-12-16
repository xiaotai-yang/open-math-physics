import Gibbs.Sandwich.Bound
import Gibbs.Direct.Budget

/-! # Uniform decay of the two contributions at the first radius -/
noncomputable section
open Real Finset
namespace Gibbs.Sandwich

open Filter Direct Iteration
variable {d n k u p r s R : ℕ} {a b c e C D J A ε δ : ℝ}

lemma decay_small (d p : ℕ) (v : 0 < C) (q : 0 < c) (t : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, Interchange.decay d 0 s C c * (s:ℝ)^p ≤ ε := by
  have h := poly_profile d (d+p) (show 0 < C*(1+3^d) by positivity) q t
  filter_upwards [h,eventually_ge_atTop 1] with s l y
  have e : (1:ℝ) ≤ s := Nat.one_le_cast.mpr y
  have a : (1+(s:ℝ)+s)^d ≤ 3^d*(s:ℝ)^d := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have b : 1+(1+((s+0+s:ℕ):ℝ))^d ≤ (1+3^d)*(s:ℝ)^d := by
    push_cast
    rw [add_zero,←add_assoc,add_mul,one_mul]
    exact add_le_add (one_le_pow₀ e) a
  unfold Interchange.decay Interchange.loss
  rw [←mul_add,Nat.cast_zero,add_zero,one_pow]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b
    (profile_pos _ v _ _).le) (by positivity : 0 ≤ (s:ℝ)^p)).trans
  apply le_trans _ l
  unfold profile
  rw [pow_add]
  exact le_of_eq (by ring)

lemma cost_small (d p : ℕ) (v : 0 < C) (q : 0 < c) (l : 0 < A) (y : 0 < a) (t : 0 < ε) :
    ∀ᶠ s : ℕ in atTop,
      residualCost d s C c (budget d s (profile d A a s) C c) * (s:ℝ)^p ≤ ε := by
  let k := min 1 (min c a)
  have i : 0 < k := lt_min zero_lt_one (lt_min q y)
  have z := poly_profile d p (show 0 < 1+A+2*C by positivity) i (half_pos t)
  filter_upwards [eventually_ge_atTop 1,z,decay_small d p v q (show 0 < ε/4 by positivity)]
    with s h j f
  have g := budget_bound d h v l (min_le_left 1 (min c a))
    (le_trans (min_le_right _ _) (min_le_left _ _))
    (le_trans (min_le_right _ _) (min_le_right _ _))
  rw [residualCost,add_mul,mul_assoc]
  have o := mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ (s:ℝ)^p)
  unfold profile at o ⊢
  unfold k at j
  linarith only [o,f,j]

end Gibbs.Sandwich
