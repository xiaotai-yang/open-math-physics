import Magnets.Chart.Pixels

/-! # Physical qubits at the offsets in a tile -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

namespace Chiral
namespace Tile
namespace Chart

open AxisOrder Tiny
variable {n k N : ℕ} {t u a x y : Site 2} {p q : Offset} {s s' : Slot} {b b' : Bool}
  {Λ : Region 2}

variable [Nonempty Λ] {i j : Λ}

def qubit (Λ : Region 2) [Nonempty Λ] (a t : Site 2) (p : Offset) :=
  pt Λ (pixel a t p)
def device (Λ : Region 2) [Nonempty Λ] (a t : Site 2) : Sites Λ :=
  fun s => qubit Λ a t (point s)
def foot (Λ : Region 2) [Nonempty Λ] (a t : Site 2) (s : Slot) :=
  (plot s).image (qubit Λ a t)
lemma root_mem (s : Slot) : device Λ a t s ∈ foot Λ a t s :=
  mem_image_of_mem _ (root _)

namespace Fits
variable (f : Fits Λ a n)
include f

lemma val (u : t ∈ tiles n) (v : valid p) :
    (qubit Λ a t p).val = pixel a t p := pt_val (f t u p v)

lemma unique (u₀ : t ∈ tiles n) (v₀ : u ∈ tiles n) (h : valid p) (g : valid q)
    (e : qubit Λ a t p = qubit Λ a u q) : t=u ∧ p=q :=
  inj h g ((f.val u₀ h).symm.trans ((congrArg Subtype.val e).trans (f.val v₀ g)))

lemma foot_unique (u₀ : t ∈ tiles n) (v₀ : u ∈ tiles n) (h : i ∈ foot Λ a t s)
    (g : i ∈ foot Λ a u s') : t=u ∧ s=s' := by
  obtain ⟨p,w,rfl⟩ := mem_image.mp h
  obtain ⟨q,b,e⟩ := mem_image.mp g
  obtain ⟨l,rfl⟩ := f.unique v₀ u₀ (small _ _ b).1 (small _ _ w).1 e
  exact ⟨l.symm,Classical.byContradiction fun k => disjoint_left.mp (apart s s' k) w b⟩

lemma device_unique (u₀ : t ∈ tiles n) (v₀ : u ∈ tiles n)
    (e : device Λ a t s = device Λ a u s') : t=u ∧ s=s' :=
  f.foot_unique (s:=s) u₀ v₀ (root_mem _) (e.symm ▸ root_mem _)

lemma adjacent (u : t ∈ tiles n) (h : valid p) (g : valid q) (b : touch p q) :
    Adjacent (qubit Λ a t p) (qubit Λ a t q) := by
  rw [Adjacent,f.val u h,f.val u g]
  exact axial_pixel _ _ b

lemma tract (u : t ∈ tiles n) (s : Slot) :
    Tract Adjacent (device Λ a t s) (foot Λ a t s) := by
  apply (shape s).map (f:=qubit Λ a t)
  · exact fun _ h _ k e => (f.unique u u (small _ _ h).1 (small _ _ k).1 e).2
  exact fun _ h _ k => f.adjacent u (small _ _ h).1 (small _ _ k).1

end Fits
end Chart
end Tile
end Chiral
end Magnets
