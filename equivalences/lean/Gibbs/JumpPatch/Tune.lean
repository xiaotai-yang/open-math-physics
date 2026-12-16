import Gibbs.GramLine.Physical
import Gibbs.Sandwich.Price

/-! # One choice of interpolation length pays both the additive and multiplicative costs -/
noncomputable section
open Real Finset Filter
namespace Gibbs.JumpPatch
open GramLine Direct Sandwich
open Iteration (power power_pos)
variable {d R n s k r p : ℕ} {a b u Q C c J D ε δ t T e : ℝ}


def base (r D : ℝ) := 3*(GramLine.rate * ceiling r) + D*(GramLine.rate+1)

lemma base_pos (r : ℝ) (v : 0 < D) : 0 < base r D := by
  have h := GramLine.rate_nonneg
  have j := ceiling_nonneg r
  unfold base
  positivity

lemma absorb (v : 0 < D) (w : 0 ≤ t) (a : 0 ≤ u)
    (h : t * (u * base b D) ≤ exp T) :
    t * (u * (3 * offset b T)) ≤ 1 := by
  have h₁ := GramLine.rate_nonneg
  have l : 3*(GramLine.rate*ceiling b) ≤ base b D := le_add_of_nonneg_right (by positivity)
  have q := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l a) w).trans h
  rw [offset,exp_neg]
  calc
    _ = t * (u * (3*(GramLine.rate * ceiling b))) * (exp T)⁻¹ := by ring
    _ ≤ 1 := by rw [←div_eq_mul_inv];exact (div_le_one (exp_pos _)).mpr q

def knob (t T : ℝ) := t * multiplierAt T / 2

lemma knob_nonneg (w : 0 ≤ t) (T : ℝ) : 0 ≤ knob t T :=
  div_nonneg (mul_nonneg w (multiplierAt_nonneg _)) zero_le_two

lemma charge (v : 0 < D) (w : 0 ≤ t) (a : 0 ≤ u)
    (h : t * (u * base b D) ≤ exp T) :
    knob t T * (u * D) ≤ exp (24*T^2+2+2*T) := by
  have h₁ := GramLine.rate_nonneg
  have h₂ := ceiling_nonneg b
  have l : D*GramLine.rate/2 ≤ base b D := by unfold base;nlinarith
  have q := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l a) w).trans h
  apply le_trans _ (show exp T * GramLine.price T ≤ exp (24*T^2+2+2*T) by
    rw [GramLine.price,←exp_add];exact exp_le_exp.mpr (by linarith))
  apply le_trans _ (mul_le_mul_of_nonneg_right q (GramLine.price_pos _).le)
  unfold knob multiplierAt
  exact le_of_eq (by ring)

end Gibbs.JumpPatch
