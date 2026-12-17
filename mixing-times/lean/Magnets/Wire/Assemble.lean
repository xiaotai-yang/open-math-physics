import Magnets.Wire.Roots

/-! # All six internal and sixteen neighbouring contacts of a cell -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

namespace Chiral
namespace Tile
namespace Chart

open AxisOrder Tiny
variable {n k N : ℕ} {t a x y : Site 2} {s s' : Slot} {b b' : Bool}
  {Λ : Region 2}

variable [Nonempty Λ] {i j : Λ}

variable {F : Λ → Finset Λ}

variable {G : Λ → Λ → Prop} {J : Λ → Finset Λ} {c : Cells Λ (box 2 n)}

variable {v v' : Two} {l l' : ℕ}

namespace Recovers
variable (u : Recovers Λ a n J)
include u

lemma within : expand (sources Λ a n) J ⊆ roots (tiles n) (device Λ a) := by
  intro i k
  obtain ⟨j,v,w⟩ := mem_biUnion.mp k
  obtain ⟨x,h,t,rfl⟩ := source_label v
  rw [u x h t] at w
  exact wire_roots h w

lemma bundles (f : Fits Λ a n) : Bundles (cells f) (sources Λ a n) J := by
  refine ⟨f.mounted.placed.sub (u.within.trans roots_sub),?_,?_,?_⟩
  · intro i h
    obtain ⟨_,k,v,rfl⟩ := source_label h
    rw [u _ k];exact start_in ..
  · intro i h j k e
    obtain ⟨x,w,v,rfl⟩ := source_label h
    obtain ⟨y,t,v',rfl⟩ := source_label k
    rw [u x w,u y t]
    refine disjoint_left.mpr fun _ l g => ?_
    obtain ⟨rfl,rfl⟩ := f.untangled w t l g
    exact e rfl
  intro i h j k
  obtain ⟨x,w,v,rfl⟩ := source_label h
  rw [u x w] at k
  exact (f.address_of w k).trans (home_eq w (f.start_at w v)).symm

lemma layout (f : Fits Λ a n) (p : Links Λ a n G) :
    Layout (cells f) (sources Λ a n) (middle (sources Λ a n) J G) (start Λ a) := by
  refine ⟨(u.bundles f).old,fun _ h _ _ e => (f.start_inj h h e).2,
    fun _ h v => ⟨source_mem h v,f.start_at h v⟩,?_,?_⟩
  · intro x t i j d
    refine ⟨source_mem t _,source_mem t _,fun e => d (f.start_inj t t e).2,?_⟩
    rw [allows,u _ t,u _ t]
    exact p.inner t i j
  intro e t i j
  obtain ⟨h,k⟩ := (mem_axial.mp t).1
  refine ⟨source_mem h _,source_mem k _,fun q => axial_ne t (f.start_inj h k q).1,?_⟩
  rw [allows,u _ h,u _ k]
  exact p.bond t i j

end Recovers

theorem fills (f : Fits Λ a n) (p : Links Λ a n G) :
    Fills (cells f) (tiles n) (device Λ a) G := by
  obtain ⟨J,u⟩ := f.recovers
  refine ⟨_,_,_,u.layout f p,middle_edges,J,u.bundles f,?_,middle_reaches,u.within⟩
  intro i h
  obtain ⟨x,w,v,rfl⟩ := source_label h
  rw [u x w];exact p.tract f w _

end Chart
end Tile
end Chiral
end Magnets
