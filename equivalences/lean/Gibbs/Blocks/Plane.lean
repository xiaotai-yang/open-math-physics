import Gibbs.Blocks.TwoColors
import Gibbs.Blocks.Refine

/-! # Coordinates of a pair of interactions along the supporting lines -/
noncomputable section
open Finset Real
namespace Gibbs.Blocks
open Exchange

variable {R s k w n : ℕ} {Λ G X Y : Region 2} {K c : ℝ}
  {B C E M N : Finset (Region 2)} {m L : Finset ℤ}
  {f : Finset (Region 2) → ℂ}

def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

lemma axis_or (i j : Fin 2) : i = j ∨ i = other j := by
  unfold other
  split <;> omega

lemma close_axes {u v : Site 2} {i : Fin 2} (a : close s (u i) (v i))
    (b : close s (u (other i)) (v (other i))) : Near s u v := by
  intro j
  rcases axis_or j i with e|e
  · exact e.symm ▸ a
  exact e.symm ▸ b

structure Chart where
  axis : Region 2 → Fin 2
  point : Region 2 → Site 2

namespace Chart

def normal (q : Chart) (X : Region 2) := q.point X (q.axis X)
def along (q : Chart) (X : Region 2) := q.point X (other (q.axis X))

abbrev Label := Fin 2 × ℤ × ℤ

def label (q : Chart) (s : ℕ) (X : Region 2) : Label :=
  (q.axis X,q.normal X,slot s (q.along X))

/-- The strip, the observed region and the actual boundary perturbations
are excluded from G. The point assigned to each pair need only lie
within range of its support. -/
structure Fits (q : Chart) (Λ G : Region 2) (E : Finset (Region 2))
    (m : Finset ℤ) (R w : ℕ) : Prop where
  support : ∀ X ∈ E, ∀ x ∈ X, Near R (q.point X) x
  mark : ∀ X ∈ E, q.normal X ∈ m
  parallel : ∀ X ∈ E, ∀ Y ∈ E, q.axis X = q.axis Y →
    close (17*w) (q.normal X) (q.normal Y) → q.normal X = q.normal Y
  inside : ∀ X ∈ E, ∀ s : ℕ, R ≤ s → s ≤ w → far m (100*s) (q.along X) →
    hood Λ X (15*s) ⊆ G

variable {q : Chart}

lemma same_point (d : q.axis X = q.axis Y) (a : q.normal X = q.normal Y)
    (b : close s (q.along X) (q.along Y)) : Near s (q.point X) (q.point Y) := by
  unfold normal at a
  unfold along at b
  rw [←d] at a b
  exact close_axes (i:=q.axis X) (by unfold close; omega) b

lemma Fits.same (e : q.Fits Λ G E m R w) (h : 0 < s) (l : R ≤ s)
    (a : X ∈ E) (b : Y ∈ E) (v : q.label s X = q.label s Y) :
    ∀ x ∈ X, ∀ y ∈ Y, Near (200*s) x y := by
  intro x u y t
  simp only [label,Prod.mk.injEq] at v
  have r := same_point v.1 v.2.1 (same_slot h v.2.2)
  exact (((e.support X a x u).symm.trans r).trans (e.support Y b y t)).mono (by omega)

end Chart

end Gibbs.Blocks
