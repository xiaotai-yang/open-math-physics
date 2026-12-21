import JointAreaLaws.Numeric.Score

/-! A rational evaluation of log Z using a shared binary exponent and a convergent series on a fixed interval. -/
noncomputable section
namespace JointAreaLaws.Numeric
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def series (n : ℕ) (x : ℚ) : ℚ := ∑ i ∈ range n,x^(i+1)/(i+1:ℚ)

theorem series_bound (n : ℕ) (x : ℚ) (h : |(x:ℝ)| ≤ 1/2) :
    |(series n x : ℝ) + log (1-(x:ℝ))| ≤ 1/2^n := by
  rw [series]
  push_cast
  refine (abs_log_sub_add_sum_range_le (by linarith : |(x:ℝ)| < 1) n).trans ?_
  calc
    _ ≤ ((1:ℝ)/2)^(n+1)/(1/2) := div_le_div₀ (by positivity)
      (pow_le_pow_left₀ (abs_nonneg _) h _) (by norm_num) (by linarith)
    _ = _ := by rw [pow_succ,div_pow,one_pow];ring

theorem two_bound (n : ℕ) : |(series n (1/2):ℝ) - log 2| ≤ 1/2^n := by
  have hh := series_bound n (1/2) (by norm_num)
  norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at hh
  rwa [one_div (2:ℝ),log_inv,← sub_eq_add_neg] at hh

def digits (a : ℕ) := a.log2+1

theorem digits_bounds {a : ℕ} (ha : 0 < a) :
    |1-(a:ℝ)/2^digits a| ≤ 1/2 := by
  have hu : (a:ℝ) < 2^digits a := by exact_mod_cast (Nat.lt_log2_self (n := a))
  have hl : (2:ℝ)^digits a ≤ 2*a := by
    rw [digits,pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.log2_self_le ha.ne') (by norm_num)
  have he := (div_lt_one (by positivity : (0:ℝ) < 2^digits a)).mpr hu
  rw [abs_of_nonneg (by linarith : 0 ≤ 1-(a:ℝ)/2^digits a)]
  linarith [(le_div_iff₀ (by positivity : (0:ℝ) < 2^digits a)).mpr
    (by linarith : (1:ℝ)/2*2^digits a ≤ a)]

def binaryLog (n a : ℕ) (e : ℤ) : ℚ :=
  (e+digits a:ℚ)*series n (1/2) - series n (1-(a:ℚ)/2^digits a)

theorem binary_bound (n : ℕ) {a : ℕ} (ha : 0 < a) (e : ℤ) :
    |(binaryLog n a e:ℝ) - log ((2:ℝ)^e*a)| ≤
      ((e.natAbs:ℝ)+digits a+1)/2^n := by
  have hh := series_bound n (1-(a:ℚ)/2^digits a) (by push_cast;exact digits_bounds ha)
  rw [Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,
    sub_sub_cancel,log_div (by positivity) (by positivity),log_pow] at hh
  have he : |(e:ℝ)+digits a| ≤ (e.natAbs:ℝ)+digits a := by
    rw [Nat.cast_natAbs,Int.cast_abs]
    simpa using abs_add_le (e:ℝ) (digits a)
  have hu := mul_le_mul he (two_bound n) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hu
  rw [binaryLog,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_intCast,Rat.cast_natCast,
    log_mul (by positivity) (by positivity),log_zpow]
  have ht := (abs_sub _ _).trans (add_le_add hu hh)
  convert ht using 1
  · congr 1;ring
  ring

variable {J : Type} [Fintype J] [DecidableEq J] {P : Block J}

def Block.integer (P : Block J) := ∑ i,(P.digits i i).1
def Block.log (P : Block J) (n : ℕ) := binaryLog n P.integer.natAbs P.power

omit [DecidableEq J] in
theorem Block.trace_real (P : Block J) : (trace P.value).re = (2:ℝ)^P.power * P.integer := by
  rw [Block.value,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  simp only [integer,trace,Complex.re_sum,mantissa,Matrix.diag_apply,of_apply,Digit.val,Int.cast_sum]

omit [DecidableEq J] in
theorem log_bound (n : ℕ) (hp : 0 < (trace P.value).re) :
    |(P.log n:ℝ) - log (trace P.value).re| ≤
      (P.power.natAbs + (digits P.integer.natAbs:ℝ)+1)/2^n := by
  rw [Block.trace_real] at hp ⊢
  have he : 0 < (P.integer : ℝ) := pos_of_mul_pos_right hp (by positivity)
  have hu : 0 < P.integer := by exact_mod_cast he
  have hh := binary_bound n (Int.natAbs_pos.mpr hu.ne') P.power
  rwa [Nat.cast_natAbs,Int.cast_abs,abs_of_pos he] at hh


end JointAreaLaws.Numeric
