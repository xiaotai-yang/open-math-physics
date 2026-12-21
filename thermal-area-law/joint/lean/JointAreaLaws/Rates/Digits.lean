import JointAreaLaws.Rates.Labels

/-! The same polynomial number of digits suffices for input rounding, the entire scan of the line, and the logarithm of the resulting integer trace. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Plan
variable (a : Plan) {x : ℝ} {m : ℕ} {J : Type} [Fintype J]

theorem size_exp : (a.size:ℝ) ≤ exp a.logSize := by
  have h := a.base_exp.trans (exp_le_exp.mpr
    (by linarith [a.base_precR,a.prec_log,a.log_min] : (a.base:ℝ)/100 ≤ a.logSize/100))
  have hu := a.u_base.trans h
  have hl := a.lbase.trans h
  rw [size];push_cast
  exact mul_exp (power_exp hl (by positivity) 14 le_rfl) (power_exp hu (by positivity) 4 le_rfl)
    (by positivity) (by push_cast;linarith [a.log_min])

theorem fp (hx : x ≤ exp (100*a.logSize)) : x / 2^a.size ≤ a.margin := by
  rw [div_le_iff₀ (by positivity)]
  refine hx.trans (le_trans ?_ (mul_le_mul_of_nonneg_left a.room
    (by exact (exp_pos _).le : 0 ≤ a.margin)))
  rw [margin,← exp_add,exp_le_exp]
  linarith [a.prec_log,a.log_min]

theorem four_div : 4 / (2:ℝ)^(4*a.size/2) ≤ exp (-(500*a.logSize)) := by
  rw [div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (a.room.trans (pow_le_pow_right₀ (by norm_num) (by omega : a.size ≤ 4*a.size/2))) (exp_pos _).le)
  rw [← exp_add]
  exact bound_exp (by linarith [a.log_min])

theorem cutoff_bits : a.base ≤ a.size := by
  exact_mod_cast (show (a.base:ℝ) ≤ a.size by
    linarith [a.base_precR,a.prec_log,a.log_size,a.log_min])

theorem pen_bound : (a.pen:ℝ) ≤ exp (2*a.logSize) := by
  rw [pen];push_cast
  exact mul_exp (bound_exp (by norm_num : (10:ℝ) ≤ 1+9)) (bound_exp
    (by linarith [a.prec_log] : (a.prec:ℝ) ≤ 1+a.logSize)) (by positivity)
      (by linarith [a.log_min])

theorem offset (ha : Alphabet J a) [Nonempty J] :
    (2*(a.pen:ℝ) + Numeric.digits (Fintype.card (a.Register J)) + 1) / 2^a.size ≤ a.margin := by
  have ht : (Numeric.digits (Fintype.card (a.Register J)):ℝ) ≤ exp (2*a.logSize) := by
    unfold Numeric.digits
    rw [Nat.cast_add,Nat.cast_one]
    exact add_exp ((Nat.cast_le.mpr (Nat.log2_le_self _)).trans (log_dim ha.register'))
      (le_of_eq exp_zero.symm) (by linarith [a.base_precR,a.prec_log,a.log_min])
      (by linarith [a.log_min])
  apply a.fp
  have he := mul_exp (bound_exp (by norm_num : (2:ℝ) ≤ 1+1)) a.pen_bound
    (Nat.cast_nonneg _) (z := 3*a.logSize) (by linarith [a.log_min])
  exact add_exp (add_exp he ht (z := 4*a.logSize) (by linarith [a.log_min])
    (by linarith [a.log_min])) (le_of_eq exp_zero.symm)
    (by linarith [a.log_min]) (by linarith [a.log_min])

variable {a}
theorem Aux.log (h : a.Aux J) (hm : (m:ℝ) ≤ exp a.prec) :
    Numeric.maxCount J (4*a.size) (4*a.size) m / (2:ℝ)^a.size ≤ a.margin := by
  apply a.fp
  let L := a.logSize
  have hd : (Fintype.card J:ℝ) ≤ exp (3*L) := h.card
  have hL : 1000000 ≤ L := a.log_min
  have hn : 1 ≤ exp (3*L) := one_le_exp (by linarith)
  have hs : (a.size:ℝ) ≤ exp (3*L) := a.size_exp.trans (exp_le_exp.mpr (by unfold L;linarith [a.log_min]))
  have ha : 4*a.size + (Fintype.card J+4+4*(a.size:ℝ)+4*(a.size:ℝ)) ≤ exp (4*L) := by
    have ht := mul_exp (bound_exp (by norm_num : (17:ℝ) ≤ 1+16)) le_rfl
      (exp_pos (3*L)).le (z := 4*L) (by linarith)
    linarith
  have hb : (Fintype.card J:ℝ)+4*a.size+2+1 ≤ exp (4*L) := by linarith [Nat.cast_nonneg (α := ℝ) a.size]
  have hc := mul_exp hm ha (by positivity) (z := 5*L) (by linarith [show (a.prec:ℝ)≤L from a.prec_log])
  have hh := add_exp hc hb (z := 100*L) (by linarith) (by linarith)
  unfold Numeric.maxCount Numeric.Block.stepBits
  push_cast
  exact le_trans (by ring_nf;exact le_rfl) hh

theorem Aux.growth (h : a.Aux J) (hm : (m:ℝ) ≤ exp a.prec)
    (hx : |x| ≤ exp (20*a.logSize)) :
    Numeric.Tree.growth J x (4*a.size) m ≤ a.margin := by
  have hc := power_exp h.card (Nat.cast_nonneg _) 2 (y := 6*a.logSize) (by norm_num;linarith)
  have hd : x^2 ≤ exp (40*a.logSize) := by
    rw [← sq_abs];exact power_exp hx (abs_nonneg _) _ (by norm_num;linarith)
  have hi : Numeric.charge J x (4/(2:ℝ)^(4*a.size/2)) ≤ exp (-(400*a.logSize)) :=
    mul_exp (mul_exp hc a.four_div (by positivity) le_rfl) hd (sq_nonneg _)
      (by linarith [a.log_min])
  have hu : 2*(m:ℝ) ≤ exp (2*a.logSize) :=
    mul_exp (bound_exp (by norm_num : (2:ℝ) ≤ 1+1)) hm (by positivity)
      (by linarith [a.prec_log,a.log_min])
  unfold Numeric.Tree.growth
  apply (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
    (by unfold Numeric.charge;positivity)).trans
  exact mul_exp hu hi (by unfold Numeric.charge;positivity) (by linarith [a.prec_log,a.log_min])

end Plan


end JointAreaLaws.Rates
