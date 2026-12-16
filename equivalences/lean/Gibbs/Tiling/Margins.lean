import Gibbs.Tiling.Centers

/-! # Coverage inside each square and separation across scales -/
noncomputable section
open Finset
namespace Gibbs.Tiling
variable {r s n t l h N R q a b m L w : ℕ} {Λ I W S D U V Z : Region 2}
  {x y z o : Site 2} {p c ε δ : ℝ}
open Screen Pieces Response Density
variable {A : ℕ} {G : Site 2 → Prop} {l₀ l₁ : List (Region 2)}
def Covers (U W : Region 2) (r : ℕ) (l : List (Region 2)) :=
  ∀ x ∈ W, ∃ P ∈ l, patch U r x ⊆ P

lemma grid (k : 0 < n) (v : r ≤ n) (m : N ≤ n) (h : Thin W a n)
    (u : W ⊆ U) (g : ∀ x ∈ W, G x) (b : ℕ) (o : Site 2) :
    ∃ l, Separated (factor a r) b N n G l ∧
      cover l ⊆ hood U (hit W n (period b n) o) r ∧ Covers U (hit W n (period b n) o) r l := by
  obtain ⟨l,p,q⟩ := enumerate k v m h u g (Subset.refl (centers W n (period b n) o))
  refine ⟨l,p,?_,?_⟩
  · intro x v
    obtain ⟨P,t,j⟩ := mem_cover.mp v
    obtain ⟨z,i,rfl⟩ := (q P).mp t
    exact included (mem_centers.mp i).2 j
  · intro x a'
    obtain ⟨w,z,e,i⟩ := mem_hit.mp a'
    have h₁ := mem_inter.mpr ⟨w,mem_ball.mpr e.symm⟩
    have t := mem_centers.mpr ⟨⟨x,h₁⟩,i⟩
    exact ⟨_,(q _).mpr ⟨z,t,rfl⟩,extend (singleton_subset_iff.mpr h₁)⟩

lemma margins (d : b*L+2*r ≤ m) :
    Apart (b*L) (hood U (rest W n m q o) r) (hood U (hit W n q o) r) := by
  intro i h j g e
  obtain ⟨-,x,k,u⟩ := mem_hood.mp h
  obtain ⟨-,y,v,t⟩ := mem_hood.mp g
  obtain ⟨w,f⟩ := mem_sdiff.mp k
  obtain ⟨-,z,s,p⟩ := mem_hit.mp v
  exact f (mem_hit.mpr ⟨w,z,(((u.trans e).trans t.symm).trans s).mono (by omega),p⟩)

end Gibbs.Tiling
