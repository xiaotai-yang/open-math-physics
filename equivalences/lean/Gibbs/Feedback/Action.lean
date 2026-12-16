import Gibbs.Nearest.Resolve
import Gibbs.Reduction.Uniform

/-! # Finite systems over noncommuting coefficients -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Feedback
open Direct Register Purity Alignment Double Remote Rotation Sandwich Weight
variable {d n m p q k s r : ℕ} {Λ : Region d} {x y z : Site d}
  {D : Layout d} {a b c u : ℝ}
  {ι μ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

abbrev Kernel (ι μ : Type) := ι → ι → Op μ

def mul (B C : Kernel ι μ) : Kernel ι μ := fun i j => ∑ k, B i k * C k j

def action (B : Kernel ι μ) (Y : ι → Op μ) : ι → Op μ := fun i => ∑ k, B i k * Y k

def diag (ι μ : Type) [DecidableEq ι] [DecidableEq μ] : Kernel ι μ :=
  fun i j => if i = j then 1 else 0

omit [DecidableEq ι] [DecidableEq μ] in
lemma composed (B C : Kernel ι μ) (Y : ι → Op μ) :
    action (mul B C) Y = action B (action C Y) := by
  funext i
  simp only [action,mul,Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc]
  rw [sum_comm]

lemma unit (Y : ι → Op μ) : action (diag ι μ) Y = Y := by
  funext i
  simp [action,diag,ite_mul]

omit [DecidableEq ι] [DecidableEq μ] in
lemma linear (B C : Kernel ι μ) (Y : ι → Op μ) :
    action (B+C) Y = action B Y + action C Y := by
  funext i
  simp only [action,Pi.add_apply,Matrix.add_mul,sum_add_distrib]

def stepMap (B : Kernel ι μ) : (ι → Op μ) →ₗ[ℂ] (ι → Op μ) where
  toFun Y := Y - action B Y
  map_add' U V := by
    funext i
    simp only [action,Pi.sub_apply,Pi.add_apply,Matrix.mul_add,sum_add_distrib]
    abel
  map_smul' z U := by
    funext i
    simp [action,←Finset.smul_sum,smul_sub]

end Gibbs.Feedback
