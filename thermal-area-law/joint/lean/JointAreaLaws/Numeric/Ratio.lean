import JointAreaLaws.Numeric.Scalar

/-! Reading a bounded ratio of two rounded traces. Very negative exponent differences give a negligible contribution. -/
noncomputable section
namespace JointAreaLaws.Numeric
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Bits
variable {I J : Type} [Fintype I] [Fintype J] {n p : ℕ}
    {A : Block I} {B : Block J} {ε δ Z : ℝ} {F : ℂ}

def Block.sumDigit (A : Block I) := ∑ i,A.digits i i

theorem Block.trace_val (A : Block I) : trace A.value =
    (↑((2:ℝ)^A.power):ℂ) * Digit.val A.sumDigit := by
  rw [Block.value,trace_smul,smul_eq_mul,sumDigit,Digit.sum];rfl

def quotient (A : Block I) (B : Block J) :=
    trace A.value / ((trace B.value).re:ℂ)

def rational (n : ℕ) (A : Block I) (B : Block J) : Gaussian :=
  let k := A.power-B.power
  if A.sumDigit = 0 ∨ k < -(n:ℤ) then (0,0)
  else
    let v := (2:ℚ)^k / B.integer
    (v*A.sumDigit.1,v*A.sumDigit.2)

theorem quotient_eq (A : Block I) (B : Block J) :
    quotient A B = ((↑((2:ℝ)^(A.power-B.power)):ℂ)/(B.integer:ℂ)) * Digit.val A.sumDigit := by
  rw [quotient,A.trace_val,B.trace_real,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_intCast]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring

theorem rational_eq (n : ℕ) (A : Block I) (B : Block J) :
    value (rational n A B) =
      if A.power-B.power < -(n:ℤ) then 0 else quotient A B := by
  unfold rational
  dsimp only
  split
  · rename_i h
    rcases h with h|h
    · have he : quotient A B = 0 := by
        rw [quotient,A.trace_val,h]
        rw [show Digit.val (0:Digit) = (0:ℂ) by apply Complex.ext <;> simp [Digit.val],mul_zero,zero_div]
      simp [value,he]
    simp [value,h]
  rename_i h
  rw [if_neg (fun h' => h (Or.inr h')),quotient_eq]
  simp only [value,Rat.cast_mul,Rat.cast_div,Rat.cast_zpow,Rat.cast_ofNat,Rat.cast_intCast,
    Complex.ofReal_zpow,Complex.ofReal_ofNat]
  have hv : (A.sumDigit.1:ℂ) + A.sumDigit.2 * Complex.I = Digit.val A.sumDigit := by
    apply Complex.ext <;> simp [Digit.val]
  rw [← hv];ring

theorem quotient_norm (A : Block I) (B : Block J) :
    ‖quotient A B‖ = (2:ℝ)^(A.power-B.power) / |(B.integer:ℝ)| * ‖Digit.val A.sumDigit‖ := by
  rw [quotient_eq,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    ← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]

theorem ration_error (n : ℕ) (A : Block I) (B : Block J)
    (hb : 0 < (trace B.value).re) :
    ‖value (rational n A B) - quotient A B‖ ≤ 1/2^n * ‖Digit.val A.sumDigit‖ := by
  rw [rational_eq]
  split
  · rename_i hk
    rw [zero_sub,norm_neg,quotient_norm]
    rw [Block.trace_real] at hb
    have hh : (1:ℝ) ≤ |(B.integer:ℝ)| := by
      have hv := pos_of_mul_pos_right hb (by positivity)
      rw [abs_of_pos hv]
      exact_mod_cast (show (1:ℤ) ≤ B.integer by exact_mod_cast (show (0:ℤ) < B.integer by exact_mod_cast hv))
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (div_le_self (by positivity) hh).trans ?_
    rw [one_div,← zpow_natCast,← _root_.zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) hk.le
  rw [sub_self,norm_zero]
  positivity

theorem sum_bound (h : A.Small p) :
    ‖Digit.val A.sumDigit‖ ≤ Fintype.card I*(4*2^p) := by
  rw [Block.sumDigit,Digit.sum]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h i i).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))

theorem zero_cutoff (hb : 0 < (trace B.value).re) (hs : B.Small p)
    (hq : ‖quotient A B‖ ≤ 4) (ha : A.sumDigit ≠ 0) :
    A.power-B.power ≤ ((Fintype.card J+p+4:ℕ):ℤ) := by
  have hu : (1:ℝ) ≤ ‖Digit.val A.sumDigit‖ := by
    apply le_trans _ (Digit.height_le A.sumDigit)
    have he : 1 ≤ A.sumDigit.height := by
      have : A.sumDigit.1 ≠ 0 ∨ A.sumDigit.2 ≠ 0 := by
        by_contra! hh;exact ha (Prod.ext hh.1 hh.2)
      rw [Digit.height];omega
    exact_mod_cast he
  rw [Block.trace_real] at hb
  have hl := pos_of_mul_pos_right hb (by positivity)
  rw [quotient_norm] at hq
  have hh := ((div_le_iff₀ (abs_pos.mpr hl.ne')).mp
    ((le_mul_of_one_le_right (by positivity) hu).trans hq))
  have he : |(B.integer:ℝ)| ≤ Fintype.card J * (4*2^p:ℝ) := by
    apply le_trans _ (sum_bound hs)
    have hk := Complex.abs_re_le_norm (Digit.val B.sumDigit)
    simpa [Block.sumDigit,Digit.val,Block.integer,Prod.fst_sum] using hk
  refine (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp ?_
  rw [zpow_natCast,pow_add,pow_add]
  have ht : (Fintype.card J:ℝ) ≤ 2^Fintype.card J := by exact_mod_cast Nat.lt_two_pow_self.le
  nlinarith [mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ)≤2^p)]


end JointAreaLaws.Numeric
