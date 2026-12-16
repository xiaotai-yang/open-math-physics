import Gibbs.Contour.Clean

/-! # A marked contour supplies a valid block decomposition -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}

lemma off_strip {i : Fin 2}
    (v : 0 < u) (l : 110*u ≤ r) (b : r ≤ 115*u)
    (t : R ≤ s) (e : s ≤ w) (d : 100*w ≤ u)
    (m : Located I X u z r R i q)
    (f : far (marks I u z r) (100*s) (q (other i))) (g : p ∈ hood Λ X (15*s)) :
    ¬close R (p a) z := by
  intro o
  obtain ⟨_,y,h,w₁⟩ := mem_hood.mp g
  have k : close (R+15*s) (q a) (p a) := ((m.1 _ h).trans w₁) a
  rcases axis_or a i with rfl|rfl
  · exact m.2.2.off v l b ((k.trans o).mono (by omega))
  exact f z (mem_insert_self ..) ((k.trans o).mono (by omega))

def Path (I : Region 2) (E : Finset (Region 2)) (u : ℕ) (z : ℤ) (r R : ℕ) (q : Chart) :=
  ∀ X ∈ E, Located I X u z r R (q.axis X) (q.point X)

lemma path (h : RangeOn Λ L R) (I : Region 2) (u : ℕ) (z : ℤ) (r : ℕ) :
    ∃ q, Path I (seam Λ L (outline Λ I u z r)) u z r R q := by
  have e : ∀ X, ∃ i p, X ∈ seam Λ L (outline Λ I u z r) → Located I X u z r R i p := by
    intro X
    by_cases t : X ∈ seam Λ L (outline Λ I u z r)
    · obtain ⟨i,p,k⟩ := locate h t
      exact ⟨i,p,fun _ => k⟩
    exact ⟨0,fun _ => 0,fun x => (t x).elim⟩
  choose i p b using e
  exact ⟨⟨i,p⟩,b⟩

end Gibbs.Contour
