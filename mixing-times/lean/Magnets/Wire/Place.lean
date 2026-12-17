import Magnets.Wire.Cells
import Magnets.Chart.Mount

/-! # The translated footprints verify all physical placement conditions -/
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

namespace Fits
variable (f : Fits Λ a n)
include f

lemma belong (h : t ∈ tiles n) (k : i ∈ foot Λ a t s) :
    designated a n (owner n t s) i.val := by
  obtain ⟨p,j,rfl⟩ := mem_image.mp k
  exact ⟨_,h,s,rfl,p,j,f.val h (small _ _ j).1⟩

lemma block_at (h : t ∈ tiles n) (k : i ∈ foot Λ a t s) :
    i.val ∈ (cells f).part (owner n t s) :=
  block_mem.mpr (Or.inr (f.belong h k))

lemma address (h : t ∈ tiles n) (s : Slot) :
    home (cells f) (device Λ a t s) = owner n t s :=
  home_eq (owner_ok h s).1 (f.block_at h (root_mem _))

lemma mounted : Mounted (cells f) a := by
  refine ⟨fun t u s i h => (cells f).of_mem (owner_ok u s).1 (f.block_at u h),?_,?_⟩
  · intro t u s i h v
    obtain ⟨x,_,e⟩ := mem_image.mp v
    exact reserved (f.belong u h) x e.symm
  intro t u s i h
  rw [f.address u]
  exact home_eq (owner_ok u _).1 (f.block_at u h)

lemma weave : Weave (cells f) (tiles n) (device Λ a) 1 := by
  refine ⟨f.mounted.placed,fun _ t _ u _ _ => f.device_unique t u,?_,?_,?_⟩
  · intro t h b j v
    rw [f.address h,f.address h]
    simp [owner,v]
  · intro t h
    rw [centerOf,f.address h,f.address h];rfl
  intro t h s
  rw [centerOf,f.address h,f.address h]
  exact owner_near h _

lemma first (h : x ∈ box 2 n) (g : l < width b) :
    home (cells f) (device Λ a (lineAt x v b l) (b,0)) = x := by
  rw [f.address (line_in h v g)]
  exact owns h v g

end Fits
end Chart
end Tile
end Chiral
end Magnets
