import JointAreaLaws.Shadow.Refresh
import JointAreaLaws.Process.Expansion
import JointAreaLaws.ProductFormula

/-! A dyadic Euler approximation of the operator exponential. Both the discretization error and the perturbation of the generator are explicit. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Rates
variable {A : Type} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    {x y : A} {a : ℝ} {k p : ℕ}

def beginStep (p : ℕ) (x : A) := 1 + (tiny p:ℂ) • x
def euler (p : ℕ) (x : A) := beginStep p x ^ (2^p)

theorem tiny_mul (p : ℕ) : (↑(2^p:ℕ):ℝ)*tiny p = 1 := by
  unfold tiny;push_cast;field_simp

omit [NormOneClass A] in
theorem begin_bound (h : ‖x‖ ≤ a) (p : ℕ) :
    ‖(tiny p:ℂ) • x‖ ≤ tiny p*a := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (tiny_pos _).le]
  exact mul_le_mul_of_nonneg_left h (tiny_pos _).le

theorem euler_power (h : ‖x‖ ≤ a) (hk : k ≤ p) :
    ‖beginStep p x ^ (2^k)‖ ≤ exp a := by
  have hv := Process.Expansion.euler (begin_bound h p)
  have ht : 0 ≤ a := (norm_nonneg _).trans h
  have hn : (↑(2^k:ℕ):ℝ) ≤ ↑(2^p:ℕ) := Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hk)
  refine (norm_pow_le _ _).trans (power_exp hv.value (norm_nonneg _) _ ?_)
  rw [← mul_assoc]
  exact mul_le_of_le_one_left ht ((mul_le_mul_of_nonneg_right hn (tiny_pos _).le).trans_eq (tiny_mul p))

variable [CompleteSpace A]
theorem euler_error (p : ℕ) (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) :
    ‖euler p y - NormedSpace.exp x‖ ≤
      (‖y-x‖+tiny p*(2*a^2*exp a))*exp a := by
  have ht := (norm_nonneg _).trans hx
  have hb := tiny_pos p
  have hl : tiny p ≤ 1 := Numeric.penalty_le p
  let u := (tiny p:ℂ) • x
  have hu := Process.Expansion.exact_exp (begin_bound hx p)
  have hv := Process.Expansion.euler (begin_bound hy p)
  have he : ‖beginStep p y - NormedSpace.exp u‖ ≤
      tiny p*(‖y-x‖+tiny p*(2*a^2*exp a)) := by
    have hw := (Process.Expansion.euler (begin_bound hx p)).distance hu
    have hd : ‖beginStep p y - (1+u)‖ = tiny p*‖y-x‖ := by
      unfold u
      rw [beginStep,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Complex.norm_real,
        Real.norm_of_nonneg hb.le]
    have hm := exp_le_exp.mpr (mul_le_of_le_one_left ht hl)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (1+u) _).trans
    rw [hd]
    apply (add_le_add le_rfl hw).trans
    linarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*(tiny p*a)^2)]
  have hz : NormedSpace.exp u ^ (2^p) = NormedSpace.exp x := by
    have hf : (↑(2^p:ℕ):ℂ) * ↑(tiny p) = 1 := by exact_mod_cast tiny_mul p
    letI := NormedAlgebra.restrictScalars ℚ ℂ A
    unfold u
    rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,hf,one_smul]
  have hg := telescoping_pow (beginStep p y) (NormedSpace.exp u) (one_le_exp hu.nonneg)
    hv.value hu.value (2^p)
  rw [hz,← Real.exp_nat_mul,← mul_assoc (↑(2^p:ℕ):ℝ) (tiny p),tiny_mul,one_mul] at hg
  apply hg.trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by
    rw [← mul_assoc,tiny_mul,one_mul])


end JointAreaLaws.Shadow
