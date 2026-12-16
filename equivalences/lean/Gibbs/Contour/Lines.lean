import Gibbs.Contour.Enlarge

/-! # Separation of parallel supporting lines and of the cut -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}

def Line (z : ℤ) (u r : ℕ) (x : ℤ) :=
  ∃ i : ℤ, ∃ h : ℤ, x = z + i*(100*u:ℤ) + h ∧
    (h = (r:ℤ)-100*u ∨ h = 100*u-(r:ℤ))

lemma line_left (x : ℤ) (u r : ℕ) (z : ℤ) :
    Line z u r (z + x*(100*u:ℤ) - r) :=
  ⟨x-1,100*u-(r:ℤ),by ring,Or.inr rfl⟩

lemma line_right (x : ℤ) (u r : ℕ) (z : ℤ) :
    Line z u r (z + x*(100*u:ℤ) + r) :=
  ⟨x+1,(r:ℤ)-100*u,by ring,Or.inl rfl⟩

lemma pitch (v : 0 < u) (h : close (50*u) (x*(100*u:ℤ)) (y*(100*u:ℤ))) : x = y := by
  unfold close at h
  have p : 0 ≤ (100*u:ℤ) := by omega
  rcases lt_trichotomy x y with e|e|e
  · have t := mul_le_mul_of_nonneg_right (show x+1 ≤ y by omega) p
    rw [add_mul,one_mul] at t
    omega
  · exact e
  have t := mul_le_mul_of_nonneg_right (show y+1 ≤ x by omega) p
  rw [add_mul,one_mul] at t
  omega

lemma Line.apart (m : Line z u r x) (n : Line z u r y)
    (v : 0 < u) (l : 110*u ≤ r) (b : r ≤ 115*u) (e : close (17*u) x y) : x = y := by
  obtain ⟨i,t,rfl,h⟩ := m
  obtain ⟨j,k,rfl,f⟩ := n
  unfold close at e
  have g := pitch (x:=i) (y:=j) v (by unfold close; omega)
  subst j
  omega

lemma Line.off (m : Line z u r x) (v : 0 < u) (l : 110*u ≤ r) (b : r ≤ 115*u) :
    ¬close (9*u) x z := by
  obtain ⟨i,t,rfl,h⟩ := m
  intro e
  unfold close at e
  have g := pitch (x:=i) (y:=0) v (by unfold close; rw [zero_mul]; omega)
  subst i
  rw [zero_mul] at e
  omega

end Gibbs.Contour
