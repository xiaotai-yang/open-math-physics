import Gibbs.Tiling.Margins

/-! # The induction invariant for a hierarchy of scales -/
noncomputable section
open Finset
namespace Gibbs.Tiling
variable {r s n t l h N R q a b m L w : ℕ} {Λ I W S D U V Z : Region 2}
  {x y z o : Site 2} {p c ε δ : ℝ}
open Screen Pieces Response Density
variable {A : ℕ} {G : Site 2 → Prop} {l₀ l₁ : List (Region 2)}
def Packed (U W : Region 2) (G : Site 2 → Prop) (a b r N L : ℕ) (p : ℝ) :=
  ∃ l : List (Region 2), Separated (factor a r) b N L G l ∧ cover l ⊆ hood U W r ∧
    ∃ D ⊆ W, (D.card:ℝ) ≤ p * W.card ∧ Covers U (W \ D) r l

def Uniform (a b r N L : ℕ) (p : ℝ) :=
  ∀ {U W : Region 2} {G : Site 2 → Prop}, Thin W a L → W ⊆ U →
    (∀ x ∈ W, G x) → Packed U W G a b r N L p

lemma empty (a b r N : ℕ) : Uniform a b r N 0 1 := by
  intro U W G _ _ _
  refine ⟨[],.nil,empty_subset _,W,Subset.refl W,by simp,?_⟩
  simp [Covers]

lemma leftover (k : D ⊆ rest W n m q o) (v : (D.card:ℝ) ≤ p * (rest W n m q o).card)
    (t : residual W n m q p o ≤ c * W.card) :
    band W n m q o ∪ D ⊆ W ∧ ((band W n m q o ∪ D).card:ℝ) ≤ c*W.card := by
  refine ⟨union_subset (sdiff_subset.trans hit_subset) (k.trans sdiff_subset),?_⟩
  exact (Nat.cast_le.mpr (card_union_le _ _)).trans (by
    rw [Nat.cast_add];exact (add_le_add le_rfl v).trans t)

lemma covers_join (g : Covers U (hit W n q o) r l₁) (v : Covers U (rest W n m q o \ D) r l₀) :
    Covers U (W \ (band W n m q o ∪ D)) r (l₀ ++ l₁) := by
  intro x h
  obtain ⟨w,u⟩ := mem_sdiff.mp h
  by_cases t : x ∈ hit W n q o
  · obtain ⟨P,i,b⟩ := g _ t
    exact ⟨P,List.mem_append_right _ i,b⟩
  have p : x ∉ hit W (n+m) q o := fun z => u (mem_union_left _ (mem_sdiff.mpr ⟨z,t⟩))
  obtain ⟨P,i,e⟩ := v x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨w,p⟩,fun k => u (mem_union_right _ k)⟩)
  exact ⟨P,List.mem_append_left _ i,e⟩

end Gibbs.Tiling
