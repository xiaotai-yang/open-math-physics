import Magnets.Chart.Feet

/-! # The contact graph obtained by shrinking each footprint to its root -/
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

variable {F : Λ → Finset Λ}

def Marked (Λ : Region 2) [Nonempty Λ] (a : Site 2) (n : ℕ) (F : Λ → Finset Λ) :=
  ∀ t ∈ tiles n, ∀ s, F (device Λ a t s) = foot Λ a t s

def netgraph (Λ : Region 2) [Nonempty Λ] (a : Site 2) (n : ℕ) (F : Λ → Finset Λ) :=
  middle (all (tiles n) (device Λ a)) F Adjacent

lemma Fits.mark (f : Fits Λ a n) : ∃ F, Marked Λ a n F := by
  classical
  let s (i : Λ) := ∃ q : Site 2 × Slot, q.1 ∈ tiles n ∧ device Λ a q.1 q.2 = i
  refine ⟨fun i => if h : s i then foot Λ a h.choose.1 h.choose.2 else ∅,fun t u x => ?_⟩
  have k : s (device Λ a t x) := ⟨(t,x),u,rfl⟩
  have e := f.device_unique k.choose_spec.1 u k.choose_spec.2
  dsimp only
  rw [dif_pos k,e.1,e.2]

lemma member (h : i ∈ all (tiles n) (device Λ a)) :
    ∃ t ∈ tiles n, ∃ s, device Λ a t s = i := by
  obtain ⟨t,v,k⟩ := mem_biUnion.mp h
  obtain ⟨s,_,rfl⟩ := mem_image.mp k
  exact ⟨t,v,s,rfl⟩

lemma flip (h : netgraph Λ a n F i j) : netgraph Λ a n F j i := by
  obtain ⟨u,v,w,x,r,y,t,p⟩ := h
  exact ⟨v,u,w.symm,y,t,x,r,p.flip⟩

namespace Marked
variable (m : Marked Λ a n F) (f : Fits Λ a n)
include m f

lemma link (h : t ∈ tiles n) (k : u ∈ tiles n) (e : t ≠ u ∨ s ≠ s')
    (l : p ∈ plot s) (r : q ∈ plot s')
    (v : Adjacent (qubit Λ a t p) (qubit Λ a u q)) :
    netgraph Λ a n F (device Λ a t s) (device Λ a u s') := by
  refine ⟨used h s,used k s',fun d => ?_,?_⟩
  · have y := f.device_unique h k d
    exact e.elim (fun x => x y.1) (fun x => x y.2)
  rw [allows,m t h s,m u k s']
  exact ⟨_,mem_image_of_mem _ l,_,mem_image_of_mem _ r,v⟩

lemma contact (h : t ∈ tiles n) (v : adjoining s s') (e : s ≠ s') :
    netgraph Λ a n F (device Λ a t s) (device Λ a t s') := by
  obtain ⟨p,k,q,r,l⟩ := v
  exact m.link f h h (Or.inr e) k r (f.adjacent h (small _ _ k).1 (small _ _ r).1 l)

lemma diagram (h : t ∈ tiles n) : Diagram (device Λ a t) (netgraph Λ a n F) := by
  obtain ⟨wu,su,ev,nv,uv,ws,en,wn,se,er,nt⟩ := joints
  exact ⟨m.contact f h wu (by decide),m.contact f h su (by decide),m.contact f h ev (by decide),
    m.contact f h nv (by decide),m.contact f h uv (by decide),m.contact f h ws (by decide),
    m.contact f h en (by decide),m.contact f h wn (by decide),m.contact f h se (by decide),
    m.contact f h er (by decide),m.contact f h nt (by decide)⟩

end Marked
end Chart
end Tile
end Chiral
end Magnets
