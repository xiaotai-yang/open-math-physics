import Magnets.Wire.Posts

/-! # A horizontal wire meets a vertical wire in the same or an adjoining cell -/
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

namespace Links
variable (p : Links Λ a n G)
include p

lemma meet (h : x ∈ box 2 n) (v v' : Two)
    (r : y 0=x 0 ∨ y 0=x 0+1) (u : x 1=y 1 ∨ x 1=y 1+1) :
    ∃ l < width false, ∃ l' < width true, G (post Λ a x v false l) (post Λ a y v' true l') := by
  let j := (10*y 0 + bias v' (y 1) - 10*x 0).toNat
  let k := (10*x 1 + bias v (x 0) - 10*y 1).toNat
  have f := margin v' (y 1)
  have t := margin v (x 0)
  have g : j < width false := by simp [width,j]; omega
  have e : lineAt x v false j = lineAt y v' true k := by
    apply same <;> simp [lineAt,j,k] <;> omega
  refine ⟨j,g,k,by simp [width,k];omega,?_⟩
  rw [post,post,←e]
  exact p.on _ (line_in h v g)

lemma inner (h : x ∈ box 2 n) (v v' : Two) :
    ∃ z ∈ wiring Λ a x v, ∃ w ∈ wiring Λ a x v', G z w := by
  obtain ⟨_,i,_,j,k⟩ := p.meet (y:=x) h v v' (Or.inl rfl) (Or.inl rfl)
  exact ⟨_,goes i,_,goes j,k⟩

lemma horizontal (h : x ∈ box 2 n) (v v' : Two) :
    ∃ z ∈ wiring Λ a x v, ∃ w ∈ wiring Λ a (step x 0) v', G z w := by
  obtain ⟨_,i,_,j,k⟩ := p.meet (y:=step x 0) h v v' (Or.inr (by simp [step]))
    (Or.inl (by simp [step]))
  exact ⟨_,goes i,_,goes j,k⟩

lemma vertical (h : step x 1 ∈ box 2 n) (v v' : Two) :
    ∃ z ∈ wiring Λ a x v, ∃ w ∈ wiring Λ a (step x 1) v', G z w := by
  obtain ⟨_,i,_,j,k⟩ := p.meet (y:=x) h v' v (Or.inl (by simp [step]))
    (Or.inr (by simp [step]))
  exact ⟨_,goes j,_,goes i,p.reverse _ _ k⟩

lemma bond {e : Edge 2} (h : e ∈ axial (box 2 n)) (v v' : Two) :
    ∃ z ∈ wiring Λ a e.1 v, ∃ w ∈ wiring Λ a e.2 v', G z w := by
  obtain ⟨⟨r,t⟩,k,g⟩ := mem_axial.mp h
  rw [g] at t ⊢
  fin_cases k
  · exact p.horizontal r v v'
  exact p.vertical t v v'

end Links
end Chart
end Tile
end Chiral
end Magnets
