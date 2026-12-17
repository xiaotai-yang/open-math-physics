import Magnets.Wave.Finish

/-! # Scalar choices for a sequence with m letters and shift cost H

P = exp x dominates m, H, and fixed constants. The small parameter is
P⁻⁸. The comparison at the end costs at most P.
-/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable {n : ℕ} {c w r z δ H : ℝ} {S U V W : Op μ}

open Gibbs.Copy
variable {m : ℕ}

structure Scale (n m : ℕ) (x : ℝ) : Prop where
  large : 1 ≤ x
  basic : 32 ≤ exp x
  degree : ((n+1:ℕ):ℝ) ≤ exp x
  survive : 1 ≤ exp x * survival n
  count : (m:ℝ) ≤ exp x

def charge (n : ℕ) (x : ℝ) := loss n (rate 8 x) (exp x) (rate 8 x)

lemma charge_pos (n : ℕ) (x : ℝ) : 0 ≤ charge n x := by
  unfold charge loss rate
  positivity

lemma Scale.charge_le (h : Scale n m x) :
    charge n x ≤ rate 5 x := by
  let P := exp x
  have p : 0 < P := exp_pos _
  have b : 32 ≤ P := h.basic
  have a : rate 8 x * P^3 = rate 5 x := by
    unfold P rate
    rw [← exp_nat_mul,←exp_add]
    push_cast
    ring_nf
  rw [← a,charge,loss]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.degree
    (by unfold rate; positivity))).trans ?_
  have d : 1 + 2*P^2 ≤ P^3 := by nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg P)]
  linarith only [mul_le_mul_of_nonneg_left d (rate_pos 8 x).le]

lemma Scale.total (h : Scale n m x) :
    16 * (m * charge n x) ≤ survival n := by
  apply le_of_mul_le_mul_left _ (exp_pos x)
  apply le_trans _ h.survive
  have k : 16 ≤ exp x := by linarith [h.basic]
  have a := mul_le_mul k (mul_le_mul h.count h.charge_le (charge_pos _ _) (exp_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (charge_pos _ _)) (exp_nonneg _)
  refine (mul_le_mul_of_nonneg_left a (exp_nonneg _)).trans ?_
  unfold rate
  rw [← exp_add,← exp_add,←exp_add]
  exact exp_le_one_iff.mpr (by linarith [h.large])

lemma Scale.small (h : Scale n m x) (k : (r:ℝ) ≤ m) : r * charge n x ≤ 1 := by
  have a : survival n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith only [a,h.total,mul_le_mul_of_nonneg_right k (charge_pos n x)]

def exponent (n : ℕ) (v : ℝ) := 3 + 8*((n+1:ℕ):ℝ) + v

lemma Scale.pay (h : Scale n m x)
    (k : survival n ≤ 8*(m*charge n x)+2*(m*toll n (rate 8 x) (exp (v*x)*√y))) :
    1 ≤ exp (exponent n v * x)*√y := by
  have o : survival n ≤ 4*(m*toll n (rate 8 x) (exp (v*x)*√y)) := by
    linarith only [k,h.total]
  refine h.survive.trans ((mul_le_mul_of_nonneg_left o (exp_nonneg _)).trans ?_)
  have f : exp x * (32 * m) ≤ exp x * (exp x * exp x) :=
    mul_le_mul_of_nonneg_left (mul_le_mul h.basic h.count (by positivity) (exp_nonneg _))
      (exp_nonneg _)
  rw [toll,rate,← exp_neg,← exp_nat_mul]
  apply le_trans _ ((mul_le_mul_of_nonneg_right f
    (by positivity : 0 ≤ exp (((n+1:ℕ):ℝ) * -(-8*x)) * (exp (v*x)*√y))).trans_eq ?_)
  · exact le_of_eq (by ring)
  rw [← mul_assoc (exp (_*_)),← mul_assoc,← exp_add,←exp_add,←exp_add,←exp_add]
  unfold exponent
  ring_nf

end Magnets.Wave
