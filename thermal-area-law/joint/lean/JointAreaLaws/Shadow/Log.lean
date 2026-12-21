import JointAreaLaws.Shadow.Represent

/-! Stable logarithms via the integer series routine. The number of terms also covers the numerator and denominator bit counts. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Rates
variable {I : Type} {G : Gauge I} {C : Context I} {x : I → ℝ} {p n : I → ℕ} {v : I → ℚ}

def logNat (p n : ℕ) := Numeric.binaryLog (p+Numeric.digits n+1) n 0
def logRat (p : ℕ) (q : ℚ) := logNat p q.num.natAbs-logNat p q.den

theorem calc_logNat (hp : Calc C p) (hs : Small C.r p) (hn : Calc C n) :
    Calc C fun i => logNat (p i) (n i) :=
  (hp.add hn.digits).succ.binaryLog ((hs.add hn.size.digits).add_right 1) hn (Calc.const _ 0)

theorem calc_logRat (hp : Calc C p) (hs : Small C.r p) (hv : Calc C v) :
    Calc C fun i => logRat (p i) (v i) :=
  (calc_logNat hp hs hv.num.abs).qsub (calc_logNat hp hs hv.den)

theorem logNat_error {n : ℕ} (p : ℕ) (hn : 0 < n) : |(logNat p n:ℝ)-log n| ≤ tiny p := by
  have hb := Numeric.binary_bound (p+Numeric.digits n+1) hn 0
  simp only [Int.natAbs_zero,Nat.cast_zero,zero_add,zpow_zero,one_mul] at hb
  apply hb.trans
  rw [tiny,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    Nat.add_assoc,pow_add,one_mul,mul_comm _ ((2:ℝ)^p)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (show Numeric.digits n+1 ≤ 2^(Numeric.digits n+1) from Nat.lt_two_pow_self.le)

theorem logRat_error (p : ℕ) {q : ℚ} (hq : 0 < q) :
    |(logRat p q:ℝ)-log (q:ℝ)| ≤ 2*tiny p := by
  have he := Rat.num_pos.mpr hq
  have hn : (q:ℝ) = q.num.natAbs/(q.den:ℝ) := by
    rw [Rat.cast_def,Nat.cast_natAbs,Int.cast_abs,abs_of_pos (by positivity)]
  have hp : 0 < q.num.natAbs := Int.natAbs_pos.mpr he.ne'
  rw [logRat,Rat.cast_sub,hn,log_div (by positivity) (by positivity),sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add (logNat_error _ hp) (logNat_error _ q.den_pos))

theorem log_size {x : ℝ} (hx : 0 < x) : |log x| ≤ x+x⁻¹ := by
  have ht := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at ht
  rw [abs_le]
  constructor <;> linarith [log_le_sub_one_of_pos hx,inv_pos.mpr hx]

theorem log_continuity {x y : ℝ} (hx : 0 < x) (h : |y-x| * x⁻¹ ≤ 1/2) :
    0 < y ∧ |log y-log x| ≤ 2*(|y-x| *x⁻¹) := by
  have ht := h
  rw [← div_eq_mul_inv,div_le_iff₀ hx] at ht
  have ha : x ≤ 2*y := by linarith [(abs_le.mp ht).1]
  have hy : 0 < y := by linarith
  have he := log_le_sub_one_of_pos (div_pos hy hx)
  have hg := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hy.ne' hx.ne'] at he
  rw [log_div hx.ne' hy.ne'] at hg
  have hi : y/x - 1 ≤ |y-x|/x := by
    rw [show y/x-1 = (y-x)/x by field_simp]
    exact div_le_div_of_nonneg_right (le_abs_self _) hx.le
  have hj : x/y-1 ≤ |y-x|/y := by
    rw [show x/y-1 = (x-y)/y by field_simp]
    exact div_le_div_of_nonneg_right (by rw [abs_sub_comm];exact le_abs_self _) hy.le
  have hk : |y-x|/y ≤ 2*(|y-x|/x) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hy hx]
    linarith [mul_le_mul_of_nonneg_left ha (abs_nonneg (y-x))]
  refine ⟨hy,?_⟩
  rw [abs_le,← div_eq_mul_inv]
  constructor <;> linarith [show 0 ≤ |y-x|/x by positivity]

theorem Acc.log (h : Acc G x) (hp : ∀ i,0 < x i)
    (hm : Moderate G.w (fun i => (x i)⁻¹)) : Acc G fun i => Real.log (x i) := by
  obtain ⟨v,hv,he⟩ := h.compute
  have hb := ((h.bound.mono (x := x) fun _ => le_abs_self _).add hm).mono
    (x := fun i => |Real.log (x i)|) fun i => log_size (hp i)
  have hu := he.mul hm fun i => (inv_pos.mpr (hp i)).le
  obtain ⟨k,hk⟩ := hu.half (G := G)
  apply Acc.of_high (k := k) hb
  refine ⟨hb.pull _,_,(calc_logRat G.precision G.digits hv).restrict _,
    ((((Loss.tiny _ _).scale 2 (by norm_num)).add (hu.scale 2 (by norm_num))).pull _).mono ?_⟩
  intro i
  have ht := log_continuity (hp i.val) (hk i.val i.property)
  exact (abs_sub_le _ (Real.log (v i.val:ℝ)) _).trans
    (add_le_add (logRat_error _ (by exact_mod_cast ht.1)) ht.2)


end JointAreaLaws.Shadow
