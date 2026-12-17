import Magnets.Chart.Table

/-! # Odd connected footprints -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

namespace Chiral
namespace Tile
namespace Chart

local instance (S : Finset Offset) (p : Offset) : Decidable (frontier touch S p) := by
  unfold frontier;infer_instance

lemma west_tract : Tract touch (point west) (plot west) := by
  exact Tract.pair (S:={(2,4),(3,5),(3,4)}) (a:=(1,4)) (b:=(0,4))
      (Tract.pair (S:={(3,4)}) (a:=(3,5)) (b:=(2,4))
      (Tract.single) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)

lemma south_tract : Tract touch (point south) (plot south) := by
  exact Tract.pair (S:={(4,2),(2,3),(3,3),(5,3),(4,3)}) (a:=(4,1)) (b:=(4,0))
      (Tract.pair (S:={(3,3),(5,3),(4,3)}) (a:=(2,3)) (b:=(4,2))
      (Tract.pair (S:={(4,3)}) (a:=(5,3)) (b:=(3,3))
      (Tract.single) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)

lemma east_tract : Tract touch (point east) (plot east) := by
  exact Tract.pair (S:={(6,4)}) (a:=(6,3)) (b:=(6,5))
      (Tract.single) (by decide) (by decide) (by decide) (by decide)

lemma north_tract : Tract touch (point north) (plot north) := by
  exact Tract.pair (S:={(5,5)}) (a:=(4,5)) (b:=(4,6))
      (Tract.single) (by decide) (by decide) (by decide) (by decide)

lemma right_tract : Tract touch (point right) (plot right) := by
  exact Tract.single

lemma upper_tract : Tract touch (point upper) (plot upper) := by
  exact Tract.single

lemma pivot_tract : Tract touch (point pivot) (plot pivot) := by
  exact Tract.single

lemma mate_tract : Tract touch (point mate) (plot mate) := by
  exact Tract.single

lemma shape (s : Slot) : Tract touch (point s) (plot s) := by
  rcases s with ⟨_|_,k⟩ <;> fin_cases k
  · exact west_tract
  · exact east_tract
  · exact right_tract
  · exact pivot_tract
  · exact south_tract
  · exact north_tract
  · exact upper_tract
  · exact mate_tract

def adjoining (x y : Slot) := ∃ a ∈ plot x, ∃ b ∈ plot y, touch a b

instance (x y : Slot) : Decidable (adjoining x y) := by unfold adjoining;infer_instance

lemma joints :
    adjoining west pivot ∧ adjoining south pivot ∧ adjoining east mate ∧ adjoining north mate ∧
    adjoining pivot mate ∧ adjoining west south ∧ adjoining east north ∧ adjoining west north ∧
    adjoining south east ∧ adjoining east right ∧ adjoining north upper := by decide +kernel

end Chart
end Tile
end Chiral
end Magnets
