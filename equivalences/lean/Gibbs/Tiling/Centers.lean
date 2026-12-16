import Gibbs.Tiling.Piece

/-! # Finite enumeration of all the occupied squares of one translate -/
noncomputable section
open Finset
namespace Gibbs.Tiling
variable {r s n t l h N R q a b m L w : ℕ} {Λ I W S D U V Z : Region 2}
  {x y z o : Site 2} {p c ε δ : ℝ}
open Screen Pieces Response Density
variable {A : ℕ} {G : Site 2 → Prop} {l₀ l₁ : List (Region 2)}
def centers (W : Region 2) (n q : ℕ) (o : Site 2) :=
  (W.biUnion (fun x => ball x n)).filter fun z => offset q z = o

lemma mem_centers : z ∈ centers W n q o ↔ (W ∩ ball z n).Nonempty ∧ offset q z = o := by
  simp only [centers,mem_filter,mem_biUnion,Finset.Nonempty,mem_inter,mem_ball]
  exact and_congr_left' ⟨fun ⟨x,u,v⟩ => ⟨x,u,v.symm⟩,fun ⟨x,u,v⟩ => ⟨x,u,v.symm⟩⟩

lemma enumerate (k : 0 < n) (v : r ≤ n) (m : N ≤ n) (h : Thin W a n)
    (u : W ⊆ U) (g : ∀ x ∈ W, G x)
    (t : Z ⊆ centers W n (period b n) o) :
    ∃ l, Separated (factor a r) b N n G l ∧
      ∀ P, P ∈ l ↔ ∃ z ∈ Z, P = piece U W r n z := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨[],.nil,by simp⟩
  | @insert z Z e ih =>
    have w := (subset_insert z Z).trans t
    obtain ⟨l,f,d⟩ := ih w
    obtain ⟨⟨x,j⟩,p⟩ := mem_centers.mp (t (mem_insert_self z Z))
    have y := (mem_inter.mp j).1
    have h₁ : x ∈ piece U W r n z :=
      mem_hood.mpr ⟨u y,x,j,near_self _ _⟩
    refine ⟨piece U W r n z :: l,
      .cons h₁ (g x y) m le_rfl (diameter _ v _) (size h k _) ?_ f,?_⟩
    · intro i a' j b'
      obtain ⟨P,l',s⟩ := mem_cover.mp b'
      obtain ⟨z',t',rfl⟩ := (d P).mp l'
      have q := (mem_centers.mp (w t')).2
      exact apart_piece (p.trans q.symm) (by rintro rfl;exact e t') k v _ a' _ s
    · intro P
      simp [d]

end Gibbs.Tiling
