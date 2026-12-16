import Gibbs.Separation.Shell
import Gibbs.Contraction.Amplification

/-! # Uniform covariance and recovery bounds on one annulus -/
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

def price (H : Sample d) (I : Region d) (C c : ℝ) (r : ℕ) :=
  C * ((hood H.sites I (4*r)).card : ℝ)^3 * exp (-c*r)

lemma annular_covariance (h : Covariant F C c) (w : H ∈ F) (p : 0 < C)
    (i : I ⊆ H.sites) (n : I.Nonempty) {X : Op (Bits I)} (x : ‖X‖ ≤ 1)
    {Y : Op (Bits (annulus H.sites I r))} (y : Effect Y) :
    ‖covariance H.target (localOp i X) (localOp (annulus_sub.trans hood_sub :
      annulus H.sites I r ⊆ H.sites) Y)‖ ≤ price H I C c r := by
  have a : Apart r I (annulus H.sites I r) := by
    intro u j v l z
    exact (mem_annulus.mp l).2 (mem_hood.mpr
      ⟨hood_sub (annulus_sub l),u,j,z.mono (by omega)⟩)
  have s := h H w I _ i (annulus_sub.trans hood_sub) n r a X Y
  refine s.trans ?_
  let S := hood H.sites I (4*r)
  have t : (I.card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card (sub_hood i))
  have j : ((annulus H.sites I r).card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card annulus_sub)
  have k : (1:ℝ) ≤ S.card := Nat.one_le_cast.mpr (n.mono (sub_hood i)).card_pos
  have l : (I.card:ℝ) * (annulus H.sites I r).card ≤ (S.card:ℝ)^3 :=
    (mul_le_mul t j (by positivity) (by positivity)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ k (by norm_num))
  have m := y.2
  refine le_trans (mul_le_of_le_one_right (by positivity) m) ?_
  refine le_trans (mul_le_of_le_one_right (by positivity) x) ?_
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l p.le) (exp_pos _).le

end Gibbs.Separation
