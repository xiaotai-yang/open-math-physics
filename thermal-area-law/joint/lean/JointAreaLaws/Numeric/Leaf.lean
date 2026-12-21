import JointAreaLaws.Numeric.Tree

/-! A local absolute precision specification suffices to supply the input matrices of the relative algorithm. -/
noncomputable section
namespace JointAreaLaws.Numeric
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {P : Block J} {A : Source J} {h : ℕ}

def Fixed (D : Matrix J J Digit) (p : ℕ) : Block J := ⟨-(p:ℤ),D⟩

omit [Fintype J] [DecidableEq J] [Nonempty J] in
theorem fixed_value (D : Matrix J J Digit) (p : ℕ) (i j : J) :
    Digit.val (D i j) = ((2:ℂ)^p) * (Fixed D p).value i j := by
  rw [Block.value,Matrix.smul_apply,smul_eq_mul,Fixed,Complex.ofReal_zpow,Complex.ofReal_ofNat,
    show (Block.mk (-(p:ℤ)) D).power = -(p:ℤ) from rfl,_root_.zpow_neg,zpow_natCast,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul];rfl

structure Estimate (A : Source J) (h : ℕ) (D : Matrix J J Digit) : Prop where
  bounded : ∀ i j, ‖A.matrix i j‖ ≤ 2^h
  pivot : ∃ i j, 1 ≤ 2^h * ‖A.raw i j‖
  close : ∀ i j, ‖((Fixed D (3*h)).value-A.matrix) i j‖ ≤ 4/2^(3*h)

variable {D : Matrix J J Digit}

omit [Nonempty J] in
theorem Estimate.leaf (hD : Estimate A h D) (hh : 0 < h) :
    Leaf (4*h) (4*h) A (Fixed D (3*h)) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    change ‖Digit.val (D i j)‖ ≤ _
    rw [fixed_value D (3*h),norm_mul,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num]
    have hv := hD.close i j
    rw [Matrix.sub_apply] at hv
    have hu := (norm_sub_norm_le _ _).trans hv
    have hl := hD.bounded i j
    have he : (2:ℝ)^(4*h) = 2^(3*h)*2^h := by rw [← pow_add];congr 1;omega
    have ht : (2:ℝ)^2 ≤ 2^(4*h) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hz : (2:ℝ)^(3*h)*‖(Fixed D (3*h)).value i j‖ ≤ 2^(4*h)+4 := by
      have ha := mul_le_mul_of_nonneg_left (show ‖(Fixed D (3*h)).value i j‖ ≤
        2^h+4/2^(3*h) by linarith) (by positivity : 0 ≤ (2:ℝ)^(3*h))
      rwa [mul_add,mul_div_cancel₀ _ (by positivity),← he] at ha
    linarith
  · simp [Fixed];omega
  obtain ⟨i,j,hi⟩ := hD.pivot
  refine ⟨i,j,fun a b => (hD.close a b).trans ?_⟩
  rw [show 4*h/2 = 2*h by omega,show 3*h = 2*h+h by omega,pow_add,div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ 2^(2*h))]


end JointAreaLaws.Numeric
