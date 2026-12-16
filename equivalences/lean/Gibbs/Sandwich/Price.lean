import Gibbs.Sandwich.Profiles
import Gibbs.Direct.Enlargement

/-! # The resolvent parameter costs at most one exponential in the patch volume squared -/
noncomputable section
open Real Finset
namespace Gibbs.Sandwich

open Filter Direct Iteration
variable {d n k u p r s R : ℕ} {a b c e C D J A ε δ : ℝ}

def exponent (d R : ℕ) (J D : ℝ) :=
  (Rows.energyRate d R J 1+D)*(1+15^d)^2 + (1+15^d)

lemma pay (d R : ℕ) (h : 0 ≤ J) (i : 1 ≤ s) (v : 0 < D) (w : 0 < C)
    (a : 0 ≤ δ) (c : ℝ) :
    Resolvent.scale d R s J δ C c * (countAt d s * D) ≤
    exp (exponent d R J D * (s:ℝ)^((d+1)*2)) := by
  have y := count_bound d i
  have q : (countAt d s:ℝ) ≤ (1+15^d)*(s:ℝ)^((d+1)*2) :=
    y.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.mpr i)
    (by omega)) (by positivity))
  have z := price_bound d R h i v
  have g := Resolvent.scale_bound d R s J a w c
  apply (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ (countAt d s:ℝ)*D)).trans
  rw [exponent,add_mul _ (1+15^d),exp_add,mul_right_comm]
  exact mul_le_mul z (exp_le_exp.mpr q) (exp_pos _).le (exp_pos _).le

lemma paid {t : ℝ} (u : 0 < e) (y : 1 ≤ r)
    (g : t ≤ exp (e/2*(r:ℝ)^power d)) :
    t * exp (-e*(r:ℝ)) ≤ exp (-(e/2)*(r:ℝ)^power d) := by
  apply (mul_le_mul g (from_exp d u le_rfl y) (exp_pos _).le (exp_pos _).le).trans
  rw [←exp_add]
  exact le_of_eq (congrArg _ (by ring))

end Gibbs.Sandwich
