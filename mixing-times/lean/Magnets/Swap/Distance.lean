import Magnets.Swap.Square
import Gibbs.Interfaces.Trace

/-! # Two-copy tests dominate the squared trace discrepancy -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {X Y Z : Doubled Λ}

open CkgGap

lemma trSq {μ : Type} [DecidableEq μ] [Fintype μ] (A : Op μ) :
    trNorm A ^2 ≤ Fintype.card μ * matHsNormSq A := by
  have e := trNorm_mul_le_hsNorm_mul_hsNorm (1:Op μ) A
  rw [one_mul] at e
  apply (pow_le_pow_left₀ (trNorm_nonneg A) e 2).trans_eq
  rw [mul_pow,matHsNorm_sq,matHsNorm_sq,
    show matHsNormSq (1:Op μ) = (Fintype.card μ:ℝ) by
      simp [matHsNormSq,matInner]]

def test (ρ σ : State (Bits Λ)) (l : S ⊆ Λ) :=
  ((ρ.prod σ).mean (swapOp l)).re

def diff (ρ σ : State (Bits Λ)) (l : S ⊆ Λ) :=
  test ρ ρ l - 2*test ρ σ l + test σ σ l

lemma diff_eq (ρ σ : State (Bits Λ)) (l : S ⊆ Λ) :
    diff ρ σ l = matHsNormSq ((reduce l ρ).mat - (reduce l σ).mat) := by
  simp only [diff,test,trace_swap,matHsNormSq,matInner,conjTranspose_sub,
    (reduce l ρ).psd.1.eq,(reduce l σ).psd.1.eq,Matrix.sub_mul,Matrix.mul_sub,trace_sub,
    Complex.sub_re]
  rw [trace_mul_comm (reduce l σ).mat (reduce l ρ).mat]
  ring

lemma diff_pos (ρ σ : State (Bits Λ)) (l : S ⊆ Λ) : 0 ≤ diff ρ σ l := by
  rw [diff_eq]
  exact matHsNormSq_nonneg _

theorem distance (ρ σ : State (Bits Λ)) (l : S ⊆ Λ) (k : S.card ≤ n) :
    trNorm ((reduce l ρ).mat - (reduce l σ).mat)^2 ≤ 2^n * diff ρ σ l := by
  rw [diff_eq]
  apply (trSq _).trans
  apply mul_le_mul_of_nonneg_right _ (matHsNormSq_nonneg _)
  rw [card_bits,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) k

end Magnets.Lee.Flow
