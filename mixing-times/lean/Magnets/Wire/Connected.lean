import Magnets.Wire.Contacts

/-! # Each collection of 39 sites is one rooted connected set -/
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

lemma next (h : x ∈ box 2 n) (v : Two) (u : l+1 < width b) :
    G (post Λ a x v b l) (post Λ a x v b (l+1)) := by
  have s := line_in h v (show l < width b by omega)
  have t := line_in h v u
  unfold post
  cases b
  · rw [←stepH] at t ⊢
    exact p.across _ s t
  rw [←stepV] at t ⊢
  exact p.up _ s t

lemma connected (h : x ∈ box 2 n) (v : Two) :
    Rooted G (start Λ a x v) (wiring Λ a x v) := by
  intro q w r
  have link (b : Bool) (k : ℕ) (t : k+1 < width b) :
      q (post Λ a x v b k) ↔ q (post Λ a x v b (k+1)) := by
    have j := p.next h v t
    have l : k < width b := by omega
    exact ⟨fun m => r _ (goes l) _ (goes t) m j,fun m =>
      r _ (goes t) _ (goes l) m (p.reverse _ _ j)⟩
  have walk (b : Bool) (k : ℕ) (t : k < width b) :
      q (post Λ a x v b 0) ↔ q (post Λ a x v b k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (link _ _ t)
  obtain ⟨j,u,k,l,m⟩ := p.meet (y:=x) h v v (Or.inl rfl) (Or.inl rfl)
  have g := r _ (goes u) _ (goes l) ((walk _ _ u).mp w) m
  intro i t
  obtain ⟨b,s,d,rfl⟩ := which t
  apply (walk _ _ d).mp
  cases b
  · exact w
  exact (walk _ _ l).mpr g

theorem tract (f : Fits Λ a n) (h : x ∈ box 2 n) (v : Two) :
    Tract G (start Λ a x v) (wiring Λ a x v) :=
  (p.connected h v).tract (by rw [f.length h];exact ⟨19,rfl⟩) (start_in ..)

end Links
end Chart
end Tile
end Chiral
end Magnets
