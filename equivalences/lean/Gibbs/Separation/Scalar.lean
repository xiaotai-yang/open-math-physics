import Gibbs.Separation.Flag

/-! # Combining the regularization and covariance errors -/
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

lemma combine {x y z m t p : ℂ} (h : 0 < δ) (a₁ : ‖y‖ ≤ 1)
    (a₂ : ‖m‖ ≤ ‖p‖) (a₃ : ‖z-y*t‖ ≤ u) (a₄ : t = (δ:ℂ)*(1-p))
    (a₅ : ‖z-(δ:ℂ)*((x+y)/2-m)‖ ≤ v) :
    ‖x-y‖ ≤ 2*((u+v)/δ + 2*‖p‖) := by
  subst t
  have e := (norm_sub_le (z-y*((δ:ℂ)*(1-p))) (z-(δ:ℂ)*((x+y)/2-m))).trans
    (add_le_add a₃ a₅)
  have j : z-y*((δ:ℂ)*(1-p))-(z-(δ:ℂ)*((x+y)/2-m)) =
      (δ:ℂ)*((x-y)/2-(m-y*p)) := by ring
  rw [j,norm_mul,Complex.norm_of_nonneg h.le,mul_comm,← le_div_iff₀ h] at e
  have w : ‖m-y*p‖ ≤ 2*‖p‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,two_mul]
    exact add_le_add a₂ (mul_le_of_le_one_left (norm_nonneg _) a₁)
  have l := (norm_add_le ((x-y)/2-(m-y*p)) (m-y*p)).trans (add_le_add e w)
  rw [sub_add_cancel,norm_div,Complex.norm_ofNat] at l
  linarith

end Gibbs.Separation
