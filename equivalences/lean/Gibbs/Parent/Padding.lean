import Gibbs.Parent.Sum

/-! # A change of radius absorbs the interaction range uniformly -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
open Alignment Register Purity
variable {d R n m : ℕ} {J : ℝ} {Λ I S T : Region d} {M : Sample d}
  {V : Interaction d} {G : Energy (Bits Λ)} {x₀ : Λ}

def pad (d R : ℕ) (J K : ℝ) := bound d R J * (K+1)*exp (radiusRate d R J*(2*R:ℕ))

lemma pad_nonneg (d R : ℕ) (J : ℝ) (y : 0 < K) : 0 ≤ pad d R J K := by
  have b := bound_nonneg d R J
  unfold pad
  positivity

lemma pad_small (d : ℕ) (J : ℝ) (y : 0 < K) (h : n ≤ 2*R) :
    bound d R J ≤ pad d R J K * exp (-radiusRate d R J*n) := by
  rw [pad,mul_assoc (_ * _),←exp_add]
  have p := bound_nonneg d R J
  have a := le_mul_of_one_le_right p (show 1 ≤ K+1 by linarith)
  exact a.trans (le_mul_of_one_le_right (p.trans a)
    (Real.one_le_exp (by
      linarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h)
        (radiusRate_pos d R J).le])))

lemma pad_large (d R : ℕ) (J K : ℝ) (n : ℕ) :
    bound d R J*K*exp (-radiusRate d R J*n) ≤
      pad d R J K * exp (-radiusRate d R J*(n+R+R:ℕ)) := by
  unfold pad
  rw [mul_assoc (_ * _) (exp _) _,←exp_add]
  push_cast
  rw [show radiusRate d R J*(2*R)+ -radiusRate d R J*(n+R+R) =
    -radiusRate d R J*n by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) (bound_nonneg d R J)) (exp_nonneg _)

end Parent
end Gibbs
