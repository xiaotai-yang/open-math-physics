import Magnets.Wire.Connected

/-! # Identifying a logical spin using just the first site of its horizontal wire -/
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

def sources (Λ : Region 2) [Nonempty Λ] (a : Site 2) (n : ℕ) :=
  (box 2 n).biUnion fun x => univ.image (start Λ a x)

lemma source_mem (h : x ∈ box 2 n) (v : Two) :
    start Λ a x v ∈ sources Λ a n :=
  mem_biUnion.mpr ⟨_,h,mem_image_of_mem _ (mem_univ v)⟩

lemma source_label (h : i ∈ sources Λ a n) :
    ∃ x ∈ box 2 n, ∃ v, start Λ a x v = i := by
  obtain ⟨x,u,g⟩ := mem_biUnion.mp h
  obtain ⟨v,_,rfl⟩ := mem_image.mp g
  exact ⟨x,u,v,rfl⟩

def Recovers (Λ : Region 2) [Nonempty Λ] (a : Site 2) (n : ℕ) (J : Λ → Finset Λ) :=
  ∀ x ∈ box 2 n, ∀ v, J (start Λ a x v) = wiring Λ a x v

namespace Fits
variable (f : Fits Λ a n)
include f

lemma start_inj (h : x ∈ box 2 n) (k : y ∈ box 2 n) (e : start Λ a x v = start Λ a y v') :
    x=y ∧ v=v' :=
  f.untangled h k (start_in ..) (e.symm ▸ start_in ..)

lemma recovers : ∃ J, Recovers Λ a n J := by
  classical
  let g (i : Λ) := ∃ q : Site 2 × Two, q.1 ∈ box 2 n ∧ start Λ a q.1 q.2 = i
  refine ⟨fun i => if h : g i then wiring Λ a h.choose.1 h.choose.2 else ∅,fun t u x => ?_⟩
  have k : g (start Λ a t x) := ⟨(t,x),u,rfl⟩
  have e := f.start_inj k.choose_spec.1 u k.choose_spec.2
  dsimp only
  rw [dif_pos k,e.1,e.2]

lemma start_at (h : x ∈ box 2 n) (v : Two) :
    (start Λ a x v).val ∈ (cells f).part x := by
  have k : start Λ a x v ∈ roots (tiles n) (device Λ a) :=
    wire_roots h (start_in ..)
  have y := home_part (f.mounted.placed.inside _ (roots_sub k))
  unfold start post at *
  rwa [f.first h (by decide)] at y

lemma address_of (h : x ∈ box 2 n) (g : i ∈ wiring Λ a x v) : home (cells f) i = x := by
  obtain ⟨_,_,b,rfl⟩ := which g
  exact f.first h b

end Fits
end Chart
end Tile
end Chiral
end Magnets
