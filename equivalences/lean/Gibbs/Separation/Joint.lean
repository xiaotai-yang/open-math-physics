import Gibbs.Separation.Decay

/-! # Exponential error on disconnected sets of bounded aspect -/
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

lemma decay (b : Bounds F R J) (α : ℕ) (p : 0 < C) (q : 0 < c) :
    ∃ K a, 0 < K ∧ 0 < a ∧ ∀ H ∈ F, ∀ (I : Region d) (r : ℕ), I ⊆ H.sites →
      I.Nonempty → Small I (α*r) →
      price H I C c r + predictionError H I R J r ≤ K*exp (-a*r) := by
  have w := windowRate_pos d R b.nonneg
  let L := estimateConstant d R J
  have u : 0 ≤ L := by unfold L estimateConstant; positivity
  let y := min c (windowRate d R J/2/2)
  have t : 0 < y := lt_min q (by positivity)
  obtain ⟨K,m,n⟩ := volume_error d (α+8) (add_pos_of_pos_of_nonneg p u) t
  refine ⟨K,y/2,m,by positivity,?_⟩
  intro H k I r i o f
  let S := hood H.sites I (4*r)
  have z : Small S ((α+8)*r) := by
    rw [show (α+8)*r = 4*r+α*r+4*r by ring]
    exact small_hood f _ _
  apply le_trans _ (n r S z (o.mono (sub_hood i)))
  rw [add_mul,add_mul]
  refine add_le_add ?_ ((prediction_bound b.nonneg (b.incident H k) i o r).trans ?_)
  · exact mul_le_mul_of_nonneg_left (exp_weaken (min_le_left _ _) (Nat.cast_nonneg _))
      (by positivity)
  · exact mul_le_mul_of_nonneg_left (exp_weaken (min_le_right _ _) (Nat.cast_nonneg _))
      (mul_nonneg u (by positivity))

open Filter in
lemma tune (p : 0 < C) (q : 0 < c) (e : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ r : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧ 0 < -log δ ∧
    b*r = (ε/8)*(-log δ) ∧ 2*(C*exp (-c*r)/δ + ε/8 + δ) ≤ ε := by
  have a : 0 < c/2 := by positivity
  obtain ⟨N,l⟩ := exp_eventually_small (show 0 < C+1 by positivity) a
    (show 0 < ε/8 by positivity)
  refine ⟨(ε/8)*(c/2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with r k h
  refine ⟨exp (-(c/2)*r),exp_pos _,?_,?_,?_⟩
  · rw [log_exp,neg_mul,neg_neg]; positivity
  · rw [log_exp]; ring
  · rw [mul_div_assoc,← exp_sub,show -c*r - (-(c/2)*r) = -(c/2)*r by ring]
    linarith [l r k]

end Gibbs.Separation
