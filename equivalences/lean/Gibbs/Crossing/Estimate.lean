import Gibbs.Crossing.Buffer

/-! # Mean discrepancy on arbitrary families of overlapping patches -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Crossing
open Contraction Recovery Separation
variable {d R r s m n α ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C b u v ε δ W t : ℝ}

open Response

lemma coefficient (g : 0 < u) (_n : 0 ≤ J) (m : 0 ≤ C) (_i : 0 ≤ v) (p : v ≤ a)
    (x : W ≤ 4*(J*(a/u^2))) (y : b ≤ W/(1/u) + C*(1/u)*v) :
    b ≤ (4*J+C)/u * a := by
  apply y.trans
  calc
    _ ≤ (4*(J*(a/u^2)))/(1/u) + C*(1/u)*a := by gcongr
    _ = _ := by field_simp

lemma estimate (k : Bounds F R J) (m : H ∈ F) (i : I ⊆ H.sites)
    (b : ResponseAt F ℓ C δ) (u : 0 < C) (p : 0 < n) (q : 1/(n:ℝ) ≤ δ)
    (v : hood H.sites I (ℓ+n^2*R) ⊆ S) (s : S ⊆ H.sites)
    (E : Exterior H.sites S) :
    ∑ x ∈ I, discrepancy ℓ (changed H E) H.target x ≤ (4*J+C)/n * S.card := by
  obtain ⟨σ,w,t⟩ := buffer k m (pow_pos p 2) v s E
  rw [sum_congr rfl w]
  rw [Nat.cast_pow] at t
  exact coefficient (Nat.cast_pos.mpr p) k.nonneg u.le (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (card_le_card ((sub_hood i).trans v))) t
    (b H m I i σ _ (by positivity) q)

theorem _root_.Gibbs.Robust.fixed_patches (h : Robust F) (k : Bounds F R J) (ℓ : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ H ∈ F, ∀ I S : Region d,
    I ⊆ H.sites → hood H.sites I (ℓ+n^2*R) ⊆ S → S ⊆ H.sites →
    ∀ E : Exterior H.sites S,
      ∑ x ∈ I, discrepancy ℓ (changed H E) H.target x ≤ A/n * S.card := by
  obtain ⟨C,δ,a,b,f⟩ := h.response ℓ
  obtain ⟨M,w⟩ := exists_nat_gt (1/δ)
  have u := k.nonneg
  refine ⟨4*J+C,by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop M,Filter.eventually_gt_atTop 0]
    with n z p H m I S i v s E
  have j : 1/(n:ℝ) ≤ δ := (div_le_iff₀ (Nat.cast_pos.mpr p)).mpr
    ((div_le_iff₀' b).mp (w.le.trans (Nat.cast_le.mpr z)))
  exact estimate k m i f a p j v s E

end Gibbs.Crossing
