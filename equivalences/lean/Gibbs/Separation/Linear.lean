import Gibbs.Separation.Rare

/-! # A linear bound for the weight of any effect -/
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

local instance : CStarAlgebra (Op μ) where

lemma effect_second (n : Effect X) (ν : State μ) :
    (ν.mean (Xᴴ*X)).re ≤ (ν.mean X).re := by
  letI : Nonempty μ := ν.has_index
  have m := n.2
  rw [n.1.isHermitian.eq]
  obtain ⟨Y,rfl⟩ := CKG.psd_factor n.1
  have v : ‖Y*Yᴴ‖ ≤ 1 := by
    change ‖Y*star Y‖ ≤ 1
    change ‖star Y * Y‖ ≤ 1 at m
    rw [CStarRing.norm_self_mul_star]
    rwa [CStarRing.norm_star_mul_self] at m
  have i := (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (posSemidef_self_mul_conjTranspose Y).nonneg).mp v
  have j : (1-Y*Yᴴ).PosSemidef := Matrix.le_iff.mp i
  have z := (Complex.nonneg_iff.mp (ν.mean_nonneg (j.conjTranspose_mul_mul_same Y))).1
  rw [Matrix.mul_sub,mul_one,Matrix.sub_mul,← Matrix.mul_assoc Yᴴ Y,Matrix.mul_assoc (Yᴴ*Y),State.mean_diff,Complex.sub_re,sub_nonneg] at z
  exact z

lemma profile_linear (h : ν.Covered ρ) (p : 0 < δ) (n : Effect X)
    (w : (ρ.mean (X*Xᴴ)).re ≤ δ) (j : 0 < (ν.mean X).re) :
    let m := (ν.mean X).re
    m * (log (1+δ/m)-log (δ/m)) - 1 ≤ ν.entropy ρ := by
  let m := (ν.mean X).re
  have k := div_pos p j
  apply (lower m k).compare (ν.profile ρ h)
  intro t ht
  have a : 1 ≤ ν.flux ρ t := by
    apply le_trans _ (ν.trial_le ρ ht 1)
    simp [State.trial]
    linarith
  have c : t*(ν.mean (Xᴴ*X)).re + (1-t)*(ρ.mean (X*Xᴴ)).re ≤ (t+δ/m)*m := by
    rw [add_mul,div_mul_cancel₀ _ j.ne']
    unfold m
    linarith [mul_le_mul_of_nonneg_left (effect_second n ν) ht.1.le,
      mul_le_mul_of_nonneg_left w (sub_nonneg.mpr ht.2.le),mul_nonneg ht.1.le p.le]
  have l : m/(t+δ/m) ≤ ν.flux ρ t := by
    apply le_trans _ (ν.trial_le ρ ht (((1/(t+δ/m):ℝ):ℂ) • X))
    rw [scaled_trial]
    refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left c (sq_nonneg _)) _)
    change m/(t+δ/m) ≤ 2*(1/(t+δ/m))*m - (1/(t+δ/m))^2*((t+δ/m)*m)
    generalize t+δ/m = s
    rcases eq_or_ne s 0 with r|r
    · simp [r]
    apply le_of_eq
    field_simp
    ring
  change t+(1-t)*(m/(t+δ/m)) ≤ _
  linarith [mul_le_mul_of_nonneg_left a ht.1.le,
    mul_le_mul_of_nonneg_left l (sub_nonneg.mpr ht.2.le)]

end Gibbs.Separation

