import JointAreaLaws.Numeric.Integer

/-! A shared binary exponent for an entire transfer matrix. The product is formed on Gaussian integers before the common shift is selected. -/
noncomputable section
namespace JointAreaLaws.Numeric
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]

structure Block (J : Type) where
  power : ℤ
  digits : Matrix J J Digit

namespace Block
variable (P Q : Block J) {p : ℕ}

def mantissa : Op J := Matrix.of fun i j => Digit.val (P.digits i j)

def value : Op J := (↑((2:ℝ)^P.power):ℂ) • P.mantissa

def height : ℕ := univ.sup fun i : J × J => (P.digits i.1 i.2).height

def Small (p : ℕ) := ∀ i j, ‖P.mantissa i j‖ ≤ 4*2^p

def rawProduct : Block J where
  power := P.power+Q.power
  digits := Matrix.of fun i j => ∑ k,Digit.times (P.digits i k) (Q.digits k j)

def rounded (p : ℕ) : Block J :=
  let k := Digit.shift p P.height
  ⟨P.power + k,Matrix.of fun i j => Digit.drop k (P.digits i j)⟩

def mul (p : ℕ) := (P.rawProduct Q).rounded p

omit [DecidableEq J] [Nonempty J] in
theorem height_le (i j : J) : (P.digits i j).height ≤ P.height :=
  le_sup (f := fun i : J × J => (P.digits i.1 i.2).height) (mem_univ (i,j))

omit [DecidableEq J] in
theorem max_digit : ∃ i j, (P.height:ℝ) ≤ ‖P.mantissa i j‖ := by
  obtain ⟨⟨i,j⟩,_,hi⟩ := univ.exists_mem_eq_sup univ_nonempty
    (fun i : J × J => (P.digits i.1 i.2).height)
  exact ⟨i,j,by rw [height,hi];exact Digit.height_le _⟩

omit [DecidableEq J] [Nonempty J] in
theorem raw_mantissa : (P.rawProduct Q).mantissa = P.mantissa * Q.mantissa := by
  ext i j
  simp only [mantissa,rawProduct,Matrix.mul_apply,of_apply,Digit.sum,Digit.product]

omit [DecidableEq J] [Nonempty J] in
theorem raw_value : (P.rawProduct Q).value = P.value * Q.value := by
  rw [value,value,value,raw_mantissa,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    show (P.rawProduct Q).power = P.power+Q.power from rfl,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    Complex.ofReal_mul]

omit [DecidableEq J] [Nonempty J] in
theorem small (p : ℕ) : (P.rounded p).Small p :=
  fun i j => Digit.small _ (P.height_le i j)

omit [DecidableEq J] in
theorem err (hp : 0 < p) : ∃ i j,∀ a b,
    ‖((P.rounded p).value-P.value) a b‖ ≤ 4/2^p*‖P.value i j‖ := by
  let k := Digit.shift p P.height
  obtain ⟨i,j,hi⟩ := P.max_digit
  refine ⟨i,j,fun a b => ?_⟩
  have hk : ‖(↑((2:ℝ)^k):ℂ)*Digit.val (Digit.drop k (P.digits a b)) -
      Digit.val (P.digits a b)‖ ≤ 4/2^p * ‖P.mantissa i j‖ := by
    by_cases hz : k = 0
    · rw [hz,pow_zero,Digit.drop_zero,Complex.ofReal_one,one_mul,sub_self,norm_zero];positivity
    rw [← Complex.real_smul]
    exact (Digit.drop_error _ _).trans ((Digit.round_small p _ hp (Nat.pos_of_ne_zero hz)).trans
      (mul_le_mul_of_nonneg_left hi (by positivity)))
  have he : (P.rounded p).value a b - P.value a b =
      (↑((2:ℝ)^P.power):ℂ) * ((↑((2:ℝ)^k):ℂ)*Digit.val (Digit.drop k (P.digits a b)) -
        Digit.val (P.digits a b)) := by
    simp only [rounded,value,mantissa,of_apply,Matrix.smul_apply,smul_eq_mul,k,
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,Complex.ofReal_mul,mul_sub,mul_assoc]
  rw [Matrix.sub_apply,he,norm_mul,value,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_left_comm (4/_)]
  exact mul_le_mul_of_nonneg_left hk (norm_nonneg _)

omit [DecidableEq J] in
theorem mul_error (hp : 0 < p) : ∃ i j,∀ a b,
    ‖((P.mul Q p).value-P.value*Q.value) a b‖ ≤ 4/2^p*‖(P.value*Q.value) i j‖ := by
  rw [← raw_value]
  exact (P.rawProduct Q).err hp

omit [DecidableEq J] [Nonempty J] in
theorem mul_small (p : ℕ) : (P.mul Q p).Small p := small _ _

end Block


end JointAreaLaws.Numeric
