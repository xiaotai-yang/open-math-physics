import Magnets.Ward.Cutoff
import Magnets.Ward.Phase

/-! # Canceling the first derivative of the imaginary phase -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S U : Region 2} {o x y z a b : Site 2}
  {m n r s t : ℕ} {u v K ε : ℝ}


def angle (o : Site 2) (n t : ℕ) (x : Site 2) := -(ridge o n x * invs t)

lemma angle_lip (q : 0 < t) (o : Site 2) (n : ℕ) (m : Near r x y) :
    |angle o n t y - angle o n t x| ≤ invs t*r := by
  rw [angle,angle,neg_sub_neg,abs_sub_comm]
  exact ridge_lip q _ _ m

lemma turn_error (q : 0 < t) (o : Site 2) (n : ℕ) (h : Near s z x)
    (k : Near s z y) (m : Near r x y) :
    let a := angle o n t
    ‖conj (cis (a z))*(cis (a y)-cis (a x)) - Complex.I*((a y-a x:ℝ):ℂ)‖ ≤
      8*(s*invs t)*(invs t*r) := by
  dsimp only
  refine (phase_error _ _ _).trans (mul_le_mul ?_ (angle_lip q _ _ m)
    (abs_nonneg _) (by have := invs_pos q; positivity))
  have d := angle_lip q o n (h.symm.trans k)
  rw [Nat.cast_add] at d
  linarith only [d,angle_lip q o n h]

lemma bias_error (p : 0 < n) (q : 0 < t) (j : t ≤ n) (o : Site 2)
    (h : Near s z x) (k : Near s z y) (m : Near r x y) :
    ‖((cutoff o n t z x:ℂ)-1)*(Complex.I*((angle o n t y-angle o n t x:ℝ):ℂ))‖ ≤
      39*(s*invs t)*(invs t*r) := by
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,norm_eq_abs,norm_eq_abs]
  have a := invs_pos q
  by_cases v : ridge o n x = ridge o n y
  · rw [angle,angle,v,sub_self,abs_zero,mul_zero]
    positivity
  exact mul_le_mul (cutoff_loss p q j v h k) (angle_lip q _ _ m) (abs_nonneg _) (by positivity)

def carrier (o : Site 2) (n t : ℕ) (z x : Site 2) :=
  (cutoff o n t z x:ℂ)*conj (cis (angle o n t z))*cis (angle o n t x)

lemma carrier_error (p : 0 < n) (q : 0 < t) (j : t ≤ n) (o : Site 2)
    (h : Near s z x) (k : Near s z y) (m : Near r x y) :
    ‖carrier o n t z y - carrier o n t z x -
      Complex.I*((angle o n t y-angle o n t x:ℝ):ℂ)‖ ≤
      invs n*r + 155*(s*invs t)*(invs t*r) := by
  let a := angle o n t
  let c := cutoff o n t z
  let D := Complex.I*((a y-a x:ℝ):ℂ)
  have e : carrier o n t z y - carrier o n t z x - D =
      ((c y:ℂ)-c x)*conj (cis (a z))*cis (a y) +
      (c x:ℂ)*(conj (cis (a z))*(cis (a y)-cis (a x))-D) + ((c x:ℂ)-1)*D := by
    unfold carrier D c a; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (b:=invs n*r + 108*(s*invs t)*(invs t*r)) ?_
      (d:=8*(s*invs t)*(invs t*r)) ?_)) (bias_error p q j o h k m)).trans_eq (by ring))
  · rw [norm_mul,norm_mul,RCLike.norm_conj,norm_cis,norm_cis,mul_one,mul_one,
      ←Complex.ofReal_sub,Complex.norm_real,norm_eq_abs]
    exact cutoff_diff p q o h k m
  · rw [norm_mul,Complex.norm_real,norm_of_nonneg (cutoff_unit p q _ _ _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cutoff_unit p q _ _ _).2).trans
      (turn_error q o n h k m)

end Magnets.Ward
