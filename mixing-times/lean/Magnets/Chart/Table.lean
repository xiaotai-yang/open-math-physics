import Magnets.Tile.Plan

/-! # A finite 8 by 8 nearest-neighbour tile

Each group below is written in reverse insertion order. The last
element of each group is its root. The site (0,0) is reserved.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

namespace Chiral
namespace Tile
namespace Chart

abbrev Offset := ℕ × ℕ

def touch (p q : Offset) : Prop :=
  (p.1+1=q.1 ∨ q.1+1=p.1) ∧ p.2=q.2 ∨ (p.2+1=q.2 ∨ q.2+1=p.2) ∧ p.1=q.1

instance (p q : Offset) : Decidable (touch p q) := by unfold touch;infer_instance

def point : Slot → Offset
  | (false,0) => (3,4)
  | (true,0) => (4,3)
  | (false,1) => (6,4)
  | (true,1) => (5,5)
  | (false,2) => (7,4)
  | (true,2) => (4,7)
  | (false,3) => (4,4)
  | (true,3) => (5,4)

def plot : Slot → Finset Offset
  | (false,0) => {(0,4),(1,4),(2,4),(3,5),(3,4)}
  | (true,0) => {(4,0),(4,1),(4,2),(2,3),(3,3),(5,3),(4,3)}
  | (false,1) => {(6,5),(6,3),(6,4)}
  | (true,1) => {(4,6),(4,5),(5,5)}
  | (false,2) => {(7,4)}
  | (true,2) => {(4,7)}
  | (false,3) => {(4,4)}
  | (true,3) => {(5,4)}

def valid (p : Offset) := p.1 < 8 ∧ p.2 < 8

instance (p : Offset) : Decidable (valid p) := by unfold valid;infer_instance

lemma small : ∀ s, ∀ p ∈ plot s, valid p ∧ p ≠ (0,0) := by decide +kernel
lemma root : ∀ s, point s ∈ plot s := by decide +kernel
lemma apart : ∀ s t, s ≠ t → Disjoint (plot s) (plot t) := by decide +kernel

end Chart
end Tile
end Chiral
end Magnets
