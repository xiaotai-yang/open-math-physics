import Gibbs.Potential.Block

/-! # Removing sites cannot increase a block information -/
noncomputable section
open Finset Real
namespace Gibbs.Potential
open Marginals Transport
variable {d R r s m n w : ℕ} {Λ I S U Q T V P B W X Y Z Ω : Region d}
  {ρ ν : State (Bits Λ)} {x y z : Site d} {J a b c u ε δ t η : ℝ}
lemma outside (ρ : State (Bits Λ)) (u : Disjoint X B) (W : Region d) :
    block ρ B W - block ρ B (W \ X) = missed ρ X (W \ B) W := by
  have h : (W \ X) ∩ B = W ∩ B := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,fun p => disjoint_left.mp u p t.2⟩,t.2⟩⟩
  have k : (W \ X) \ B = (W \ B) \ X := by
    ext x
    simp only [mem_sdiff]
    tauto
  rw [block,block,h,k,missed]
  ring

lemma block_mono (v : ρ.Faithful) (p : V ⊆ W) (q : W ⊆ Λ) (B : Region d) :
    block ρ B V ≤ block ρ B W := by
  let X := W \ V
  let S := W \ (X \ B)
  have a : X ⊆ W := sdiff_subset
  have b : X ∩ B ⊆ S := by
    intro x h
    obtain ⟨u,w⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨a u,fun e => (mem_sdiff.mp e).2 w⟩
  have h : S \ (X ∩ B) = V := by
    rw [show S = W \ (X \ B) from rfl,sdiff_sdiff_left,
      sup_eq_union,sdiff_union_inter]
    exact Finset.sdiff_sdiff_eq_self p
  have f := chain v (subset_inter b inter_subset_right) inter_subset_left
    (Subset.trans (show S ⊆ W from sdiff_subset) q)
  rw [←inside ρ inter_subset_right S,h] at f
  have g := chain v (sdiff_subset_sdiff a (Subset.refl B)) sdiff_subset q
  rw [←outside ρ sdiff_disjoint] at g
  exact (sub_nonneg.mp f).trans (sub_nonneg.mp g)

lemma block_nonneg (v : ρ.Faithful) (p : W ⊆ Λ) (B : Region d) :
    0 ≤ block ρ B W := (empty ρ B).trans (block_mono v (empty_subset _) p B)

end Gibbs.Potential
