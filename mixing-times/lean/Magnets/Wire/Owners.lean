import Magnets.Wire.Guide

/-! # Every physical site belongs to at most one logical cell -/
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

variable {i j : Two} {l l' : ℕ}

def Leads (n : ℕ) (t : Site 2) (b : Bool) (x : Site 2) :=
  x ∈ box 2 n ∧ ∃ i l, l < width b ∧ lineAt x i b l = t

def track (n : ℕ) (t : Site 2) (b : Bool) : Site 2 := by
  classical
  exact if v : ∃ x, Leads n t b x then v.choose else guide n t

def owner (n : ℕ) (t : Site 2) (s : Slot) :=
  if s.2 = 3 then guide n t else track n t s.1

lemma owns (h : x ∈ box 2 n) (i : Two) (v : l < width b) :
    track n (lineAt x i b l) b = x := by
  have p : ∃ y, Leads n (lineAt x i b l) b y := ⟨x,h,i,l,v,rfl⟩
  rw [track,dif_pos p]
  obtain ⟨j,k,u,z⟩ := p.choose_spec.2
  exact (recover u v z).1

lemma track_ok (h : t ∈ tiles n) (b : Bool) :
    track n t b ∈ box 2 n ∧ CoversPoint (track n t b) t := by
  unfold track
  split
  · rename_i v
    obtain ⟨i,k,u,z⟩ := v.choose_spec.2
    refine ⟨v.choose_spec.1,?_⟩
    exact (congrArg (CoversPoint v.choose) z).mp (lies v.choose i u)
  exact guided h

lemma owner_ok (h : t ∈ tiles n) (s : Slot) :
    owner n t s ∈ box 2 n ∧ CoversPoint (owner n t s) t := by
  unfold owner
  split
  · exact guided h
  exact track_ok h _

lemma owner_near (h : t ∈ tiles n) (s : Slot) :
    Near 1 (owner n t pivot) (owner n t s) :=
  (owner_ok h _).2.near (owner_ok h _).2

def pin (a x : Site 2) := pixel a (base x) (0,0)

lemma small_owner (v : CoversPoint x t) (u : valid p) :
    Near 160 (pin a x) (pixel a t p) := by
  intro j
  have h := v j
  obtain ⟨l,r⟩ := u
  fin_cases j <;> simp [pin,pixel,base] at * <;> omega

end Chart
end Tile
end Chiral
end Magnets
