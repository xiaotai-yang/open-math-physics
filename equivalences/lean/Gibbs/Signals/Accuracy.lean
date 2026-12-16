import Gibbs.Signals.Average

/-! # Turning decoder errors into quantitative mean and covariance bounds -/
noncomputable section
open Finset
open Gibbs.Parity hiding add_zero zero_add add_self
open Gibbs.Decode hiding total
open scoped Classical symmDiff
namespace Gibbs.Signals
local infixl:64 " ⊻ " => combine
variable {d n R r : ℕ} {Λ A B C S X Y : Region d} {Z : Code Λ}
  {p K : ℝ} {s t u : Bits Λ} {f g : Bits Λ → ℝ}

structure Accurate (Z : Code Λ) (p : ℝ) (n : ℕ) : Prop where
  pos : 0 < p
  error : errors Z p 50 n ≤ (1/16)*Decode.total Z p

lemma Accurate.near (e : Accurate Z p n) (a : test f) (b : test g)
    (k : ∀ s, Good Z 50 n s → f s = g s) : |avg Z p f - avg Z p g| ≤ 1/8 := by
  rw [avg,avg,← sub_div,abs_div,abs_of_pos (total_pos Z e.pos),div_le_iff₀ (total_pos Z e.pos),
    ← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have q : 2 * errors Z p 50 n ≤ 1/8 * Decode.total Z p := by linarith [e.error]
  apply le_trans _ q
  rw [errors,sum_filter,mul_sum]
  refine sum_le_sum fun s _ => ?_
  by_cases m : Good Z 50 n s
  · rw [k _ m,sub_self,abs_zero,if_neg (not_not.mpr m),mul_zero]
  rw [if_pos m,← mul_sub,abs_mul,abs_of_pos (price_pos _ e.pos s),mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [a s,b s]))
    (price_pos _ e.pos s).le

lemma Accurate.lower (e : Accurate Z p n) (a : test f)
    (k : ∀ s, Good Z 50 n s → f s = 1) : 7/8 ≤ avg Z p f := by
  have h := e.near a (test.unit 1 (by norm_num)) k
  rw [avg_const _ e.pos] at h
  linarith [(abs_le.mp h).1]

lemma Accurate.upper (e : Accurate Z p n) (a : test f)
    (k : ∀ s, Good Z 50 n s → f s = -1) : avg Z p f ≤ -(7/8) := by
  have h := e.near a (test.unit (-1) (by norm_num)) k
  rw [avg_const _ e.pos] at h
  linarith [(abs_le.mp h).2]

lemma Accurate.cov {h : Bits Λ → ℝ} (e : Accurate Z p n) (a : test f) (b : test g)
    (j : test h) (v : avg Z p h = 0) (w : ∀ s, h s * h s = 1)
    (k : ∀ s, Good Z 50 n s → f s = h s) (t : ∀ s, Good Z 50 n s → g s = h s) :
    1/2 ≤ |avg Z p (fun s => f s * g s) - avg Z p f * avg Z p g| := by
  have u := e.near a j k
  have l := e.near b j t
  rw [v,sub_zero] at u l
  have r := e.lower (a.mul b) (fun s i => by rw [k s i,t s i,w])
  have m := mul_le_mul u l (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at m
  exact le_trans (by linarith [(le_abs_self _).trans m]) (le_abs_self _)


end Gibbs.Signals
