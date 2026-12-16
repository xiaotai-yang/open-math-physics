import Gibbs.Geometry.Interactions
import Gibbs.Analysis.Absorb

/-! # A block has small diameter and a clean margin -/
noncomputable section
open Finset Real
namespace Gibbs.Exchange

variable {d R r s m n : ℕ} {Λ I Q T U W S A : Region d} {J K c δ ε : ℝ}
variable {G : Region d} {B C E : Finset (Region d)} {X : Region d}

/-- D lists the obstructions. Depending on the pass, these are the
previous swaps or the pairs still untouched after the current change. -/
structure Clear (Λ G : Region d) (s : ℕ) (D B : Finset (Region d)) : Prop where
  size : ∀ X ∈ B, ∀ Y ∈ B, ∀ x ∈ X, ∀ y ∈ Y, Near (200*s) x y
  inside : ∀ X ∈ B, hood Λ X (15*s) ⊆ G
  avoids : ∀ X ∈ B, ∀ Y ∈ D, Disjoint Y (hood Λ X (15*s))

lemma Clear.restrict {D : Finset (Region d)} (h : Clear Λ G s D B) (k : C ⊆ D) (l : E ⊆ B) :
    Clear Λ G s C E :=
  ⟨fun _ x _ y => h.size _ (l x) _ (l y),fun _ x => h.inside _ (l x),
    fun _ x _ y => h.avoids _ (l x) _ (k y)⟩

lemma Clear.patch (h : Clear Λ G s B C) (u : C ⊆ supports Λ) (k : C.Nonempty) :
    ∃ P : Region d, P ⊆ Λ ∧ P.Nonempty ∧ Small P (200*s) ∧ hood Λ P (15*s) ⊆ G ∧
      (∀ X ∈ B, Disjoint X (hood Λ P (15*s))) ∧ ∀ X ∈ C, X ⊆ P := by
  let P := C.biUnion id
  have p : ∀ X ∈ C, X ⊆ P := fun X t _ z => mem_biUnion.mpr ⟨X,t,z⟩
  obtain ⟨X,a⟩ := k
  refine ⟨P,?_,(mem_supports.mp (u a)).1.mono (p X a),?_,?_,?_,p⟩
  · intro x t
    obtain ⟨Y,m,n⟩ := mem_biUnion.mp t
    exact (mem_supports.mp (u m)).2 n
  · intro x t y z
    obtain ⟨Y,m,n⟩ := mem_biUnion.mp t
    obtain ⟨Z,o,v⟩ := mem_biUnion.mp z
    exact h.size _ m _ o x n y v
  · intro x t
    obtain ⟨x₀,y,l,b⟩ := mem_hood.mp t
    obtain ⟨Y,m,n⟩ := mem_biUnion.mp l
    exact h.inside Y m (mem_hood.mpr ⟨x₀,y,n,b⟩)
  · intro Z z
    apply disjoint_left.mpr
    intro x r t
    obtain ⟨x₀,y,l,b⟩ := mem_hood.mp t
    obtain ⟨Y,m,n⟩ := mem_biUnion.mp l
    exact disjoint_left.mp (h.avoids Y m Z z) r (mem_hood.mpr ⟨x₀,y,n,b⟩)

def Prices (Λ G : Region d) (E : Finset (Region d)) (R : ℕ) (K c : ℝ)
    (f : Finset (Region d) → ℂ) : Prop :=
  ∀ B C : Finset (Region d), B ⊆ C → C ⊆ E → ∀ s ≥ R,
    (Clear Λ G s B (C\B) ∨ Clear Λ G s (E\C) (C\B)) →
    ‖f B - f C‖ ≤ K*exp (-c*s)

end Gibbs.Exchange
