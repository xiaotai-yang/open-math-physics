import Gibbs.Threshold.Lift

/-! # An exact expansion of the polynomial commutator -/
noncomputable section
open Polynomial Finset Real Filter
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Threshold
open Rotation Detector CkgGap
variable {p q g h : ℝ[X]} {a b c x y z δ ε ζ L M C : ℝ}
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B Y P : Op μ} {D : Energy μ}
  {ρ : State μ} {f g' : μ → ℝ}

def rem (p : ℝ[X]) (A B : Op μ) :=
  brack (act p A) B - brack A B * act (derivative p) A

lemma zero_rem (c : ℝ) (A B : Op μ) : rem (Polynomial.C c) A B = 0 := by
  rw [rem,derivative_C,constant,act,map_zero,Matrix.mul_zero,sub_zero,brack_apply,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,sub_self]

lemma add_brack (A B P : Op μ) : brack (A+B) P = brack A P + brack B P := by
  simp only [brack_apply,Matrix.add_mul,Matrix.mul_add]
  abel

lemma add_rem (p q : ℝ[X]) (A B : Op μ) : rem (p+q) A B = rem p A B + rem q A B := by
  rw [rem,rem,rem,map_add,sum_act,sum_act,add_brack,Matrix.mul_add]
  abel

lemma mul_brack (A B P : Op μ) : brack (A*B) P = brack A P * B + A * brack B P := by
  simp only [brack_apply,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  abel

lemma mul_rem (p : ℝ[X]) (A B : Op μ) :
    rem (p*X) A B = rem p A B * A + brack (act p A) (brack A B) := by
  rw [rem,rem,step,step',mul_brack,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_assoc (brack A B)]
  rw [brack_apply (act p A) (brack A B)]
  abel

structure Cost (p : ℝ[X]) (M : ℝ) : Prop where
  pos : 0 < M
  size : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : Op ι), ‖A‖ ≤ 1 →
    ‖act p A‖ ≤ M
  first : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A B : Op ι), ‖A‖ ≤ 1 →
    ‖brack (act p A) B‖ ≤ M*‖brack A B‖
  second : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A B : Op ι), ‖A‖ ≤ 1 →
    ‖rem p A B‖ ≤ M*‖brack A (brack A B)‖

end Gibbs.Threshold
