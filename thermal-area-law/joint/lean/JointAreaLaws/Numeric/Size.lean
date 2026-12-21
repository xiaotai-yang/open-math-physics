import JointAreaLaws.Numeric.Block

/-! Explicit integer ranges for the normalization shift, intermediate digits and the shared exponent. -/
noncomputable section
namespace JointAreaLaws.Numeric
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]

namespace Block
variable {P Q : Block J} {p : ℕ}

def stepBits (J : Type) [Fintype J] (p : ℕ) := Fintype.card J + 4 + p + p

omit [Fintype J] [DecidableEq J] [Nonempty J] in
theorem Small.digit (h : P.Small p) (i j : J) :
    (P.digits i j).height ≤ 2^(p+2) := by
  have ht := (Digit.height_le _).trans (show ‖Digit.val (P.digits i j)‖ ≤ _ from h i j)
  rw [mul_comm,show (4:ℝ) = 2^2 by norm_num,← pow_add] at ht
  exact_mod_cast ht

omit [DecidableEq J] [Nonempty J] in
theorem Small.height (h : P.Small p) : P.height ≤ 2^(p+2) :=
  Finset.sup_le_iff.mpr fun i _ => h.digit i.1 i.2

omit [DecidableEq J] in
theorem Small.multiply (hp : P.Small p) (hq : Q.Small p) :
    (P.rawProduct Q).height < 2^(stepBits J p) := by
  obtain ⟨i,j,he⟩ := (P.rawProduct Q).max_digit
  rw [raw_mantissa,Matrix.mul_apply] at he
  have ht := he.trans ((norm_sum_le _ _).trans (sum_le_sum fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul (hp i k) (hq k j) (norm_nonneg _) (by positivity))))
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  have hu : (Fintype.card J:ℝ) < 2^Fintype.card J := by exact_mod_cast Nat.lt_two_pow_self
  have hv : ((P.rawProduct Q).height:ℝ) < 2^(stepBits J p) := by
    apply ht.trans_lt
    refine (mul_lt_mul_of_pos_right hu (by positivity : 0 < (4*(2:ℝ)^p)*(4*2^p))).trans_eq ?_
    rw [stepBits,pow_add,pow_add,pow_add];ring
  exact_mod_cast hv

theorem shift_le (p m r : ℕ) (hr : 0 < r) (hm : m < 2^r) : Digit.shift p m ≤ r := by
  unfold Digit.shift
  by_cases h : m=0
  · subst m;rw [show Nat.log2 0 = 0 from rfl];omega
  have := (Nat.log2_lt h).mpr hm
  omega

omit [DecidableEq J] in
theorem power_mul (hp : P.Small p) (hq : Q.Small p) :
    (P.mul Q p).power.natAbs ≤ P.power.natAbs+Q.power.natAbs+stepBits J p := by
  have hh := shift_le p _ _ (by unfold stepBits;omega) (hp.multiply hq)
  simp only [mul,rounded,rawProduct] at *
  omega

end Block

variable {P Q : Block J} {L R : List (Source J)} {p : ℕ} {C x y : ℝ}

theorem Close.block (h : Close L P.value C x) (g : Close R Q.value C y)
    (hn : L ++ R ≠ []) (hp : 0 < p) (hc : 0 ≤ C) :
    Close (L++R) (P.mul Q p).value C (x+y+charge J C (4/2^p)) := by
  obtain ⟨i,j,he⟩ := P.mul_error Q hp
  exact (h.mul g hc).round hn (by positivity) he


end JointAreaLaws.Numeric
