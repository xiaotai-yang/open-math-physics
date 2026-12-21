import JointAreaLaws.Sampling.Basis

/-! Polynomial reproduction. The extrapolation uses short positive real samples to recover the low Taylor coefficients at a complex target. -/
noncomputable section
namespace JointAreaLaws.Sampling
open Real Finset Filter
open scoped Topology
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Polynomial
variable {n a k : ℕ}

theorem monomial (ha : a ≤ n) (j : ℕ) :
    ∑ i ∈ range (n+1), (i:ℂ)^a * (pol n i).coeff j = if j = a then 1 else 0 := by
  have hi : Set.InjOn (fun i : ℕ => (i:ℂ)) (range (n+1)) :=
    fun _ _ _ _ h => Nat.cast_injective h
  have ht : (X^a : ℂ[X]).degree < (range (n+1)).card := by
    rw [degree_X_pow,card_range];exact_mod_cast Nat.lt_succ_of_le ha
  have h := congrArg (fun p : ℂ[X] => p.coeff j) (Lagrange.eq_interpolate hi ht)
  simp only [Lagrange.interpolate_apply,eval_pow,eval_X,finset_sum_coeff,coeff_C_mul,coeff_X_pow] at h
  simpa [pol,eq_comm] using h.symm

theorem reproduce (hn : 0 < n) (ha : a ≤ n) (k : ℕ) (w : ℂ) :
    ∑ i ∈ range (n+1), (loc n i)^a * factor k n i w =
      if a < k then w^a else 0 := by
  unfold factor loc
  simp only [div_pow,div_mul_eq_mul_div,Finset.mul_sum,← Finset.sum_div]
  rw [sum_comm]
  have he (j : ℕ) : ∑ i ∈ range (n+1),(i:ℂ)^a * ((pol n i).coeff j * (radius*n*w)^j) =
      (if j = a then (1:ℂ) else 0) * (radius*n*w)^j := by
    rw [← monomial ha,Finset.sum_mul];simp only [mul_assoc]
  simp only [he,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_range]
  split
  · rw [mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr radius_pos.ne') (by exact_mod_cast hn.ne')))]
  simp

theorem recover (hn : 0 < n) (hk : k ≤ n+1) (f : ℂ → ℂ) (w : ℂ) :
    ∑ i ∈ range (n+1),trunc f (n+1) (loc n i) * factor k n i w = trunc f k w := by
  simp only [trunc,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  have he (a) (ha : a ∈ range (n+1)) :
      ∑ i ∈ range (n+1), term f a * (loc n i ^ a * factor k n i w) =
        if a < k then term f a * w^a else (0:ℂ) := by
    rw [← Finset.mul_sum,reproduce hn (Nat.le_of_lt_succ (mem_range.mp ha)),mul_ite,mul_zero]
  rw [sum_congr rfl he,← sum_filter,show (range (n+1)).filter (fun a => a < k) = range k by
    ext i;simp;omega]

def operator (k : ℕ) (w : ℂ) (f : ℂ → ℂ) :=
  ∑ i ∈ range (2*k+1),f (loc (2*k) i) * factor k (2*k) i w

theorem weight {w : ℂ} (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ∑ i ∈ range (2*k+1),‖factor k (2*k) i w‖ ≤ (2:ℝ)^(29*k) := by
  have hh := sum_le_sum (s := range (2*k+1)) (fun i hi =>
    factor_size (Nat.le_of_lt_succ (mem_range.mp hi)) hw k)
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  have ha : (↑(2*k+1):ℝ) ≤ 2^(2*k) := by exact_mod_cast Nat.lt_two_pow_self (n := 2*k)
  have hb : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  apply hh.trans
  apply le_trans (b := (2:ℝ)^(2*k) * (2^k * (32^(2*k)*radius^k)))
  · have := radius_pos;gcongr
  apply le_of_eq
  rw [show (32:ℝ) = 2^5 by norm_num,
    show radius = 2^16 by norm_num [radius],← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  congr 1;omega


end JointAreaLaws.Sampling
