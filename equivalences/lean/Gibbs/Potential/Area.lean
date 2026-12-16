import Gibbs.Potential.Rim

/-! # A deterministic upper bound on each block, including a coupled bath -/
noncomputable section
open Finset Real
namespace Gibbs.Potential
open Marginals Transport
variable {R r s m n w : ℕ} {Λ I S U Q T V P B W X Y Z Ω : Region 2}
  {ρ ν : State (Bits Λ)} {x y z : Site d} {J a b c u ε δ t η : ℝ}
variable {H₀ : Sample 2} {E : Exterior H₀.sites S}
open Response Recovery Separation
lemma block_bound (p : R ≤ w) (h : RangeOn H₀.sites H₀.D R)
    (i : Incident H₀.sites H₀.D J) (a : 0 ≤ J) (v : W ⊆ H₀.sites)
    {ρ : State H₀.Space} (f : ρ.Faithful) {z : Site 2}
    (g : Ensemble H₀ (hood_sub : patch H₀.sites (2*w) z ⊆ H₀.sites) ρ) :
    block ρ (patch H₀.sites (2*w) z) W ≤ (16*J*R) * (2*w+1:ℝ) := by
  apply (block_mono f v (Subset.refl _) _).trans
  have y : patch H₀.sites (2*w) z ⊆ H₀.sites := hood_sub
  rw [block_full ρ y]
  apply (g.information f).trans
  have q := (rim_edge H₀.sites z p).budget (sdiff_subset.trans y) h i
  have l : ((rim H₀.sites z w R).card : ℝ) ≤ 8*R*(2*w+1:ℝ) := by
    exact_mod_cast rim_count H₀.sites z p
  exact (mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left l a))
    zero_le_two).trans_eq (by ring)

lemma combined_bound (H₀ : Sample 2) (E : Exterior H₀.sites S) (u : S ⊆ H₀.sites)
    (p : R ≤ w) (h : RangeOn H₀.sites H₀.D R) (i : Incident H₀.sites H₀.D J)
    (a : 0 ≤ J) (v : W ⊆ H₀.sites)
    (f : ∀ z ∈ Ω, patch H₀.sites (2*w) z ⊆ S) :
    combined H₀.target (changed H₀ E) Ω w W ≤ (32*J*R) / (2*w+1:ℝ) * Ω.card := by
  rw [combined,score,score,←add_div,←sum_add_distrib,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _z ∈ Ω, (32*J*R)*(2*w+1:ℝ) := by
      refine sum_le_sum fun z t => ?_
      have l := block_bound p h i a v H₀.faithful (z := z) (original H₀ _)
      have r := block_bound p h i a v
        (State.onAlgebra_faithful (E.energy H₀.energy).faithful _) (z := z)
        (disturbed H₀ (f z t) u E)
      exact (add_le_add l r).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply le_of_eq
      field_simp

end Gibbs.Potential
