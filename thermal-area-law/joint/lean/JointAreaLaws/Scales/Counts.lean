import JointAreaLaws.Scales.Parameters

/-! Counting the auxiliary configurations and paying for their entropy. -/
noncomputable section
namespace JointAreaLaws.Scales
open Real Finset Tree Clock Router Plan
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m n : ℕ} {K t : ℝ}

theorem cards (m : ℕ) :
    (Fintype.card (Record m):ℝ) = 4*copies m^2 ∧
    (Fintype.card (Device.Kit m):ℝ) = 64*copies m^5 := by
  simp only [Record,Device.Kit,Control,Track,Work,Pos,Digit,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,show Fintype.card Rune = 8 by decide,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,copies_eq]
  rw [show (8:ℝ) = 2^3 by norm_num,show (2:ℝ)*2 = 2^2 by norm_num]
  have he (j : ℕ) : ((2:ℝ)^j)^(m+1) = ((2:ℝ)^m)^j *2^j := by
    rw [pow_succ,pow_right_comm (2:ℝ) j m]
  rw [he 2,he 3]
  constructor <;> ring

theorem fringe_size (m : ℕ) :
    (Fintype.card (Device.Fringe (Copies m) m):ℝ) = 2*copies m^2 := by
  rw [Fintype.card_prod,Fintype.card_option,count_nodes,Nat.cast_mul,copies_card]
  rw [copies_eq,Nat.cast_pow,Nat.cast_ofNat,pow_succ];ring

theorem edges_bound (m n : ℕ) :
    (Fintype.card (Joint (Copies m) m n):ℝ) ≤ copies m*(amount n+2*copies m) := by
  have h := Fintype.card_le_of_injective (dst (m := m) (n := n)) dst_inj
  rw [count_vertices] at h
  rw [Fintype.card_prod,Nat.cast_mul,copies_card]
  refine mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr h).trans_eq ?_) (copies_pos _).le
  rw [copies_eq,amount];push_cast;rw [pow_succ,mul_comm ((2:ℝ)^m)]

theorem exp_tiny {A x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : log x + log y ≤ A) :
    x * exp (-A) ≤ 1 / y := by
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hy,one_mul,← log_le_iff_le_exp
    (mul_pos hx hy),log_mul hx.ne' hy.ne'];exact h

namespace Parameters
variable (H : Parameters m n K t)
include H

theorem Klog : log K ≤ K := by linarith [log_le_sub_one_of_pos H.pos]

theorem clog : log (copies m) ≤ K := (log_copies _).trans (by linarith [H.digits])

theorem amount_log : log (amount n) ≤ 31*K := by
  rw [H.volume,log_mul (copies_pos _).ne' (pow_pos H.pos _).ne',log_pow]
  push_cast;linarith [H.clog,H.Klog]

theorem alphabet_fee : Device.unitCost m n ≤ price K := by
  have hn := one_amount n
  have hc := copies_pos m
  have hk := H.pos
  have he : 1 ≤ 4*copies m^2 := by nlinarith [one_le_pow₀ (n := 2) (copies_one m)]
  rw [Device.unitCost,Core.fee,Fintype.card_fin,(cards m).1,Nat.cast_add,Nat.cast_one]
  change log ((amount n+1)*(4*copies m^2+1)) ≤ _
  rw [log_mul (by positivity) (by positivity)]
  have hl := log_times he
  rw [log_mul (by norm_num) (by positivity),log_pow] at hl
  push_cast at hl
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  unfold price
  nlinarith [log_times hn,H.amount_log,H.clog,H.big,H.pow 2 4 (by decide)]

theorem cost_count :
    (Fintype.card (Device.Fringe (Copies m) m):ℝ)*Fintype.card (Record m) +
      Fintype.card (Joint (Copies m) m n)*(Fintype.card (Device.Kit m):ℝ)
      ≤ 200 * copies m^7 * K^30 := by
  have hc := copies_pos m
  have hk := H.pos
  rw [fringe_size,(cards m).1,(cards m).2]
  have hs := edges_bound m n
  rw [H.volume] at hs
  have ha := one_le_pow₀ (n := 30) H.one
  have hb : copies m^4 ≤ copies m^7 := pow_le_pow_right₀ (copies_one _) (by decide)
  have hu : copies m^4 ≤ copies m^7 * K^30 :=
    hb.trans (le_mul_of_one_le_right (by positivity) ha)
  linarith [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 64*copies m^5),
    le_mul_of_one_le_right (by positivity : 0 ≤ copies m^7) ha]

theorem tax_tiny : Device.tax (Copies m) m n (price K) ≤ 1/K^20 := by
  have hc := copies_pos m
  have hk := H.pos
  rw [Device.tax,← add_mul]
  apply (mul_le_mul_of_nonneg_right H.cost_count (exp_pos _).le).trans
  apply exp_tiny (by positivity) (by positivity)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,price]
  push_cast
  nlinarith [H.clog,H.Klog,H.big,H.pow 2 4 (by decide),log_le_sub_one_of_pos (by norm_num : 0 < (200:ℝ))]

end Parameters

end JointAreaLaws.Scales
