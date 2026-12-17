import Magnets.Wire.Owners

/-! # Disjoint physical cells and the reserved sign measurements -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

namespace Chiral
namespace Tile
namespace Chart

open AxisOrder Tiny
variable {n k N : ℕ} {t u a x y : Site 2} {s s' : Slot} {b b' : Bool}
  {Λ : Region 2}

variable {i j : Two} {l l' : ℕ}

def designated (a : Site 2) (n : ℕ) (x y : Site 2) :=
  ∃ t ∈ tiles n, ∃ s, owner n t s = x ∧ ∃ p ∈ plot s, y = pixel a t p

def block (a : Site 2) (n : ℕ) (x : Site 2) := by
  classical
  exact (ball (pin a x) 160).filter fun y => y = pin a x ∨ designated a n x y

lemma block_mem : y ∈ block a n x ↔ y = pin a x ∨ designated a n x y := by
  classical
  rw [block,mem_filter]
  refine and_iff_right_of_imp fun p => mem_ball.mpr ?_
  rcases p with rfl|⟨t,h,s,rfl,k,u,rfl⟩
  · exact near_self _ _
  exact small_owner (owner_ok h s).2 (small _ _ u).1

lemma reserved (h : designated a n x y) (z : Site 2) : y ≠ pin a z := by
  obtain ⟨t,u,s,e,p,g,rfl⟩ := h
  exact fun v => (small _ _ g).2 (inj (small _ _ g).1 (show valid (0,0) by decide) v).2

lemma block_unique {z : Site 2} (h : z ∈ block a n x) (g : z ∈ block a n y) : x = y := by
  rcases block_mem.mp h with rfl|j <;> rcases block_mem.mp g with l|w
  · exact base_inj (inj (p:=(0,0)) (q:=(0,0)) (by decide) (by decide) l).1
  · exact False.elim (reserved w x rfl)
  · exact False.elim (reserved j y l)
  obtain ⟨t,h,s,rfl,p,k,rfl⟩ := j
  obtain ⟨u,g,l,rfl,q,w,e⟩ := w
  obtain ⟨rfl,rfl⟩ := inj (small _ _ k).1 (small _ _ w).1 e
  have o : s=l := Classical.byContradiction fun d => disjoint_left.mp (apart _ _ d) k w
  rw [o]

lemma block_site (h : x ∈ box 2 n) (g : y ∈ block a n x) :
    ∃ t ∈ tiles n, ∃ p, valid p ∧ y = pixel a t p := by
  rcases block_mem.mp g with rfl|⟨t,u,s,e,p,k,rfl⟩
  · exact ⟨_,base_mem h,(0,0),by decide,rfl⟩
  exact ⟨_,u,_,(small _ _ k).1,rfl⟩

def cells (f : Fits Λ a n) : Cells Λ (box 2 n) where
  part := block a n
  sub := by
    intro x h y g
    obtain ⟨t,i,p,u,rfl⟩ := block_site h g
    exact f _ i _ u
  disjoint := fun _ _ _ _ d => disjoint_left.mpr fun _ j k => d (block_unique j k)
  key := pin a
  loc := fun _ _ => block_mem.mpr (Or.inl rfl)

def capacity : ℕ := (2*160+1)^2

lemma finite (f : Fits Λ a n) (x : Site 2) :
    ((cells f).part x).card ≤ capacity := by
  classical
  exact (card_le_card (show block a n x ⊆ ball (pin a x) 160 from filter_subset _ _)).trans_eq
    (ball_card _ _)

lemma buffer (f : Fits Λ a n) (h : 200*(n+1) ≤ k) :
    Buffered ((cells f).blocks (box 2 n)) (cube a k) := by
  intro x l y v
  obtain ⟨w,t,u⟩ := mem_biUnion.mp l
  obtain ⟨t,j,p,g,rfl⟩ := block_site t (show x ∈ block a n w from u)
  exact insulated h j g v

end Chart
end Tile
end Chiral
end Magnets
