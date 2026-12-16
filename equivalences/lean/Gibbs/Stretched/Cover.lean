import Gibbs.Scale.Improvement

/-! # Joint error for any finite test region, including many components -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Scale
namespace Iteration
variable {d R a k r s n M z L : ℕ} {Λ I S Q T X Y : Region d}
variable {H : Sample d} {F : Family d} {δ ε ζ J : ℝ} {i : I ⊆ H.sites}

open Register.Vacuum

lemma hood_count (Λ I : Region d) (h : 0 < z) (b : r+r ≤ M*z) :
    ((hood Λ I r).image (Grid.index z)).card ≤ I.card * (2*(M+2)+1)^d := by
  let f := fun x : Site d => (hood Λ {x} r).image (Grid.index z)
  have a : (hood Λ I r).image (Grid.index z) ⊆ I.biUnion f := by
    intro t u
    obtain ⟨y,v,rfl⟩ := mem_image.mp u
    obtain ⟨l,x,i,m⟩ := mem_hood.mp v
    exact mem_biUnion.mpr ⟨x,i,mem_image_of_mem _ (mem_hood.mpr
      ⟨l,x,mem_singleton_self _,m⟩)⟩
  apply (card_le_card a).trans
  apply card_biUnion_le.trans
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro x _
  apply index_count h
  intro y u w v
  obtain ⟨_,p,i,g⟩ := mem_hood.mp u
  obtain ⟨_,q,j,m⟩ := mem_hood.mp v
  rw [mem_singleton.mp i] at g
  rw [mem_singleton.mp j] at m
  exact (g.symm.trans m).mono b

variable {D : Layout d} {v : Vacuum D} {ω : State (D.V Λ)} {U : Op (D.V Λ)}

lemma compare_arbitrary (u : Range D U r) (i : I ⊆ Λ) (s : 0 < z)
    (p : 0 ≤ δ) (b : r+r ≤ M*z)
    (k : ∀ ⦃Y : Region d⦄ (a : Y ⊆ hood Λ I r), Y.Nonempty → Small Y (2*z) →
      v.loss (reverseState u ω) (a.trans hood_sub) ≤ δ) :
    Within (ω.onAlgebra (D.incl i)) ((post v u).onAlgebra (D.incl i))
      (sqrt I.card * totalLoss d M δ) := by
  rw [totalLoss,mul_left_comm,← sqrt_mul (by positivity),← mul_assoc _ _ δ,
    ← Nat.cast_mul]
  apply Register.Vacuum.compare
  have h := cover_loss (ω := reverseState u ω) (v := v) (δ := δ) s
    ((hood Λ I r).image (Grid.index z)) hood_sub (fun x i => mem_image_of_mem _ i)
  refine le_trans (h ?_) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hood_count Λ I s b)) p)
  intro Y a c
  rcases Y.eq_empty_or_nonempty with j|j
  · subst Y
    rwa [loss_empty]
  exact k a j c

end Iteration
end Gibbs
