import Magnets.Wire.Place

/-! # Disjoint sets of 39 input spins for the four ports of each logical cell -/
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

variable [Nonempty Λ] {i j : Λ}

variable {F : Λ → Finset Λ}

variable {G : Λ → Λ → Prop} {J : Λ → Finset Λ} {c : Cells Λ (box 2 n)}

variable {v v' : Two} {l l' : ℕ}

def post (Λ : Region 2) [Nonempty Λ] (a x : Site 2) (v : Two) (b : Bool) (l : ℕ) :=
  device Λ a (lineAt x v b l) (b,0)

def strand (Λ : Region 2) [Nonempty Λ] (a x : Site 2) (v : Two) (b : Bool) :=
  (range (width b)).image (post Λ a x v b)

def wiring (Λ : Region 2) [Nonempty Λ] (a x : Site 2) (v : Two) :=
  strand Λ a x v false ∪ strand Λ a x v true

def start (Λ : Region 2) [Nonempty Λ] (a x : Site 2) (v : Two) :=
  post Λ a x v false 0

lemma goes (h : l < width b) : post Λ a x v b l ∈ wiring Λ a x v := by
  have u : post Λ a x v b l ∈ strand Λ a x v b :=
    mem_image_of_mem _ (mem_range.mpr h)
  cases b
  · exact mem_union_left _ u
  exact mem_union_right _ u

lemma start_in (Λ : Region 2) [Nonempty Λ] (a x : Site 2) (v : Two) :
    start Λ a x v ∈ wiring Λ a x v := goes (by decide : 0 < width false)

lemma which (h : i ∈ wiring Λ a x v) :
    ∃ b l, l < width b ∧ i = post Λ a x v b l := by
  rcases mem_union.mp h with p|p
  · obtain ⟨l,t,rfl⟩ := mem_image.mp p
    exact ⟨_,_,mem_range.mp t,rfl⟩
  obtain ⟨l,t,rfl⟩ := mem_image.mp p
  exact ⟨_,_,mem_range.mp t,rfl⟩

lemma wire_roots (h : x ∈ box 2 n) : wiring Λ a x v ⊆ roots (tiles n) (device Λ a) := by
  intro i k
  obtain ⟨b,l,t,rfl⟩ := which k
  exact input (line_in h _ t) b

namespace Fits
variable (f : Fits Λ a n)
include f

lemma decode (h : x ∈ box 2 n) (k : y ∈ box 2 n) (u : l < width b) (w : l' < width b')
    (e : post Λ a x v b l = post Λ a y v' b' l') :
    b=b' ∧ x=y ∧ v=v' ∧ l=l' := by
  obtain ⟨z,t⟩ := f.device_unique (line_in h v u) (line_in k v' w) e
  have r : b=b' := (Prod.mk.inj t).1
  subst b'
  exact ⟨rfl,recover u w z⟩

lemma untangled (h : x ∈ box 2 n) (k : y ∈ box 2 n) (u : i ∈ wiring Λ a x v)
    (w : i ∈ wiring Λ a y v') : x=y ∧ v=v' := by
  obtain ⟨b,l,t,rfl⟩ := which u
  obtain ⟨s,j,r,q⟩ := which w
  obtain ⟨_,g,z,_⟩ := f.decode h k t r q
  exact ⟨g,z⟩

lemma length (h : x ∈ box 2 n) (v : Two) : (wiring Λ a x v).card = 39 := by
  have r (b : Bool) : (strand Λ a x v b).card = width b := by
    rw [strand,card_image_of_injOn,card_range]
    exact fun _ p _ q e => (f.decode h h (mem_range.mp p) (mem_range.mp q) e).2.2.2
  have m : Disjoint (strand Λ a x v false) (strand Λ a x v true) := by
    refine disjoint_left.mpr fun _ p q => ?_
    obtain ⟨l,t,rfl⟩ := mem_image.mp p
    obtain ⟨j,u,e⟩ := mem_image.mp q
    exact Bool.false_ne_true (f.decode h h (mem_range.mp u) (mem_range.mp t) e).1.symm
  rw [wiring,card_union_of_disjoint m,r,r]
  rfl

end Fits
end Chart
end Tile
end Chiral
end Magnets
