import Gibbs.Equilibrium.RealMean

/-! # Finite variance identities with noncommuting matrices -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery CkgGap Double
namespace Equilibrium

variable {μ κ α : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype α] {A B M L : Op μ} {ρ σ : State μ} {X : α → Op μ} {t δ : ℝ}

def variance (X : α → Op μ) (M : Op μ) := ∑ i, (X i-M)*(X i-M)

def Centered (X : α → Op μ) (M : Op μ) := ∑ i, (X i-M) = 0

omit [Fintype μ] [DecidableEq μ] in
lemma centered_iff : Centered X M ↔ ∑ i, X i = (Fintype.card α : ℂ) • M := by
  simp only [Centered,sum_sub_distrib,Finset.sum_const,card_univ,sub_eq_zero]
  rw [Nat.cast_smul_eq_nsmul]

omit [Fintype μ] [DecidableEq μ] in
lemma centered_mean [Nonempty α] (X : α → Op μ) :
    Centered X ((Fintype.card α : ℂ)⁻¹ • ∑ i, X i) := by
  rw [centered_iff,smul_inv_smul₀]
  exact_mod_cast (Fintype.card_pos (α := α)).ne'

omit [DecidableEq μ] in
lemma Centered.split (p : Centered X M) (B : Op μ) :
    variance X B = variance X M + ∑ _i : α, (M-B)*(M-B) := by
  have h (i : α) : X i - B = (X i - M) + (M-B) := by abel
  have e : ∑ i, ((X i-M)*(M-B)) = 0 := by
    rw [← Finset.sum_mul,show ∑ i, (X i-M) = 0 from p,zero_mul]
  have f : ∑ i, ((M-B)*(X i-M)) = 0 := by
    rw [← Finset.mul_sum,show ∑ i, (X i-M) = 0 from p,Matrix.mul_zero]
  unfold variance
  conv => lhs; arg 2; ext i; rw [h i,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,e,f,zero_add,add_zero]

omit [DecidableEq μ] in
lemma Centered.identity (p : Centered X M) :
    variance X M = (∑ i, X i * X i) - (Fintype.card α : ℂ) • (M*M) := by
  have h := p.split 0
  rw [Nat.cast_smul_eq_nsmul,eq_sub_iff_add_eq]
  simpa only [variance,sub_zero,Finset.sum_const,card_univ] using h.symm

end Equilibrium
end Gibbs
