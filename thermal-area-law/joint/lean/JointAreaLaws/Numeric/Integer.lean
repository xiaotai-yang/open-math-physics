import JointAreaLaws.Numeric.Rounding

/-! Exact Gaussian integer arithmetic and the error of discarding a common number of low bits. -/
noncomputable section
namespace JointAreaLaws.Numeric
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

abbrev Digit := ℤ × ℤ
namespace Digit

def val (z : Digit) : ℂ := ⟨z.1,z.2⟩
def height (z : Digit) : ℕ := max z.1.natAbs z.2.natAbs
def times (x y : Digit) : Digit :=
  (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)

def drop (k : ℕ) (z : Digit) : Digit := (z.1/2^k,z.2/2^k)

theorem product (x y : Digit) : val (times x y) = val x * val y := by
  apply Complex.ext <;> simp [times,val,Complex.mul_re,Complex.mul_im]

theorem sum {I : Type} (s : Finset I) (f : I → Digit) :
    val (∑ i ∈ s,f i) = ∑ i ∈ s,val (f i) := by
  apply Complex.ext <;> simp [val,Complex.re_sum,Complex.im_sum,Prod.fst_sum,Prod.snd_sum]

theorem height_le (z : Digit) : (height z:ℝ) ≤ ‖val z‖ := by
  have hr := Complex.abs_re_le_norm (val z)
  have hi := Complex.abs_im_le_norm (val z)
  rw [height,Nat.cast_max,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs]
  exact max_le hr hi

theorem norm_le (z : Digit) : ‖val z‖ ≤ 2*height z := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [two_mul,height,Nat.cast_max,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

theorem coordinate (z : ℤ) (k : ℕ) :
    |(2:ℝ)^k*(↑(z/(2:ℤ)^k):ℝ) - z| ≤ (2:ℝ)^k := by
  have he : (0:ℤ)<2^k := by positivity
  have h1 := Int.ediv_mul_le z he.ne'
  have h2 := Int.lt_ediv_add_one_mul_self z he
  have hu : |(2:ℤ)^k*(z/2^k)-z| ≤ 2^k := by rw [abs_le];constructor <;> linarith
  exact_mod_cast hu

theorem drop_error (z : Digit) (k : ℕ) :
    ‖((2:ℝ)^k : ℝ) • val (drop k z) - val z‖ ≤ 2*(2:ℝ)^k := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [two_mul]
  simp only [Complex.sub_re,Complex.sub_im,Complex.real_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,val,drop]
  exact add_le_add (coordinate z.1 k) (coordinate z.2 k)

theorem drop_zero (z : Digit) : drop 0 z = z := by simp [drop]

def shift (p m : ℕ) := m.log2 + 1 - p

theorem room (p m : ℕ) : m < 2^(shift p m + p) :=
  Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold shift;omega))

theorem round_small (p m : ℕ) (hp : 0 < p) (h : 0 < shift p m) :
    2*(2:ℝ)^(shift p m) ≤ 4 / 2^p * m := by
  have hm : m ≠ 0 := by
    intro e;subst m
    simp only [shift,show Nat.log2 0 = 0 from rfl] at h;omega
  have he : shift p m + p = m.log2+1 := by unfold shift at *;omega
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,← pow_add,he,pow_succ]
  have hl : (2:ℝ)^m.log2 ≤ m := by exact_mod_cast Nat.log2_self_le hm
  linarith

theorem small (z : Digit) {p m : ℕ} (hz : height z ≤ m) :
    ‖val (drop (shift p m) z)‖ ≤ 4*2^p := by
  let k := shift p m
  have he : (m:ℝ) ≤ (2:ℝ)^k * 2^p := by rw [← pow_add];exact_mod_cast (room p m).le
  have h := (norm_sub_norm_le (val (drop k z) * (↑((2:ℝ)^k):ℂ)) (val z))
  rw [mul_comm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at h
  rw [← Complex.real_smul] at h
  have ht := h.trans (drop_error z k)
  have hl := (norm_le z).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hz) (by norm_num))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^k)
  change (2:ℝ)^k * ‖val (drop k z)‖ ≤ _
  linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := p) (by norm_num : (1:ℝ)≤2)) (by positivity : (0:ℝ) ≤ 2^k)]

end Digit


end JointAreaLaws.Numeric
