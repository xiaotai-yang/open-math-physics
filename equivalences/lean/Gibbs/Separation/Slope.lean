import Gibbs.Separation.Linear
import Gibbs.Separation.Criterion

/-! # Linear dependence on the relative entropy -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Separation
open Contraction Recovery Planar
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ : ℝ}
variable {ω : State κ} {M : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {G P : Op ι}
variable {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {j : Op ι₁ →⋆ₐ[ℂ] Op ι₂} {k : Op ι₂ →⋆ₐ[ℂ] Op κ}

lemma rare_linear (h : ν.Covered ρ) (p : 0 < δ) (n : Effect X)
    (w : (ρ.mean (X*Xᴴ)).re ≤ δ) :
    (ν.mean X).re * (-log δ) ≤ ν.entropy ρ + 2 := by
  have v := (Complex.nonneg_iff.mp (ν.mean_nonneg n.1)).1
  rcases v.eq_or_lt with j|j
  · rw [← j,zero_mul]; linarith [ν.covered_nonneg ρ h]
  have t := profile_linear h p n w j
  let m := (ν.mean X).re
  change m * (log (1+δ/m) - log (δ/m)) - 1 ≤ _ at t
  rw [log_div p.ne' j.ne'] at t
  have y := log_le_sub_one_of_pos (inv_pos.mpr j)
  change log m⁻¹ ≤ m⁻¹-1 at y
  rw [log_inv] at y
  have z := mul_le_mul_of_nonneg_left y j.le
  rw [mul_sub,mul_inv_cancel₀ j.ne'] at z
  have a := log_nonneg (show 1 ≤ 1+δ/m by linarith [div_pos p j])
  change m*(-log δ) ≤ _
  linarith [mul_nonneg j.le a]

lemma compression (h : σ.Covered ρ) (s : ∀ Y, σ.mean (g Y) = ν.mean (g Y))
    (p : 0 < δ) (q : 0 < -log δ) (n : Effect P)
    (w : (ρ.mean (g P * (g P)ᴴ)).re ≤ δ) :
    (ν.mean (g P)).re ≤ (σ.entropy ρ + 2) / (-log δ) := by
  rw [← s,le_div_iff₀ q]
  exact rare_linear h p ⟨Channel.embed_positive _ n.1,(embed_norm _ _).trans n.2⟩ w

end Gibbs.Separation
