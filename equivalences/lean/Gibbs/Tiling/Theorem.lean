import Gibbs.Tiling.Induction

/-! # Separated pieces protecting all but an arbitrarily small fraction of a planar layer -/
noncomputable section
open Finset
namespace Gibbs.Tiling
variable {r s n t l h N R q a b m L w : ℕ} {Λ I W S D U V Z : Region 2}
  {x y z o : Site 2} {p c ε δ : ℝ}
open Screen Pieces Response Density
variable {A : ℕ} {G : Site 2 → Prop} {l₀ l₁ : List (Region 2)}
theorem uniform (a b r N : ℕ) (u : 0 < ε) : ∃ L, Uniform a b r N L ε := by
  obtain ⟨k,w⟩ := exists_pow_lt_of_lt_one u (ratio_lt b)
  obtain ⟨L,t⟩ := rounds a b r N k
  refine ⟨L,?_⟩
  intro U W G h v g
  obtain ⟨l,p,m,D,q,x,c⟩ := t h v g
  exact ⟨l,p,m,D,q,x.trans (mul_le_mul_of_nonneg_right w.le (Nat.cast_nonneg _)),c⟩

/-- The same maximum scale L works for arbitrary clipped neighborhoods,
arbitrary subsets of the layer, and all assignments of good centers. -/
theorem layer (b r N : ℕ) (k : 0 < h) (u : 0 < ε) :
    ∃ L, ∀ {Λ I U W : Region 2} {G : Site 2 → Prop} {t : ℕ},
      2*L ≤ t → W ⊆ hood Λ I (t+h) \ hood Λ I t → W ⊆ U →
      (∀ x ∈ W, G x) → Packed U W G (20*h) b r N L ε := by
  obtain ⟨L,t⟩ := uniform (20*h) b r N u
  exact ⟨L,fun v w y g => t (thin w k v) y g⟩

end Gibbs.Tiling
