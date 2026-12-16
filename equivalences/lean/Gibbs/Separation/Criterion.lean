import Gibbs.Separation.Rare
import Gibbs.Separation.Error
import Gibbs.Separation.Scalar
import Gibbs.Tables.Spatial

/-! # A local test only requires an extension of the altered shell -/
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

lemma weighted (h : Pair ω M f ν ρ) (e : Equation ω M (f.comp g) G)
    (l : Signal g X) (c : Commute P G) (w : P - G*P = (δ:ℂ) • (1-P))
    (b : Effect P) (p : 0 < δ) (z : (ν.mean (g P)).re ≤ a)
    (m : ‖covariance ρ X (g P)‖ ≤ u)
    (y : ‖ρ.mean (X*g P) - (δ:ℂ)*(ω.mean (f X)-ω.mean (f (X*g P)))‖ ≤ v) :
    ‖ν.mean X - ρ.mean X‖ ≤ 2*((u+v)/δ+a+δ) := by
  have s : Signal (f.comp g) (f X) :=
    ⟨embed_hermitian f l.herm,(embed_norm _ _).trans l.bound,fun V => (l.comm V).map f⟩
  have q := s.weight ω b.1
  rw [StarAlgHom.comp_apply,← map_mul f X] at q
  have t := h.mass e c w 1 (Commute.one_left _)
  rw [mul_one,map_one,map_one,State.mean_one] at t
  rw [h.1 X] at y
  refine (combine p ((ρ.mean_bound _).trans l.bound) q m t y).trans ?_
  have r := (small_mass h e c w p b).1
  have d : (f (g P)).PosSemidef := Channel.embed_positive _ (Channel.embed_positive _ b.1)
  change 2*((u+v)/δ+2*‖ω.mean (f (g P))‖) ≤ _
  rw [pos_norm (ω.mean_nonneg d),h.1,Complex.div_ofNat_re,Complex.add_re]
  linarith

end Gibbs.Separation
