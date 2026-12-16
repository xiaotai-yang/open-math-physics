import Gibbs.Contour.Apply

/-! # Every surviving interaction meeting the square is contained in it -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}
variable {t : ℕ} {H : Sample 2} {F : Family 2} {J K c : ℝ}
open Planar
variable {B : Site 2} {Y : Sample 2}

lemma same_two (h : X ⊆ cube B w) : (two B w a H).D X = H.D X := by
  change slice a (B a + w) (slice a (B a - 1) H.D) X = _
  rw [same (fun _ _ y e _ => (mem_cube.mp (h e) a).2)]
  exact same (fun x e _ _ k => by have := mem_cube.mp (h e) a; omega)

lemma survive {D : Interaction 2} (h : slice a z D X ≠ 0) : Stays a z X ∧ D X ≠ 0 := by
  obtain ⟨e,y⟩ := (slice_cases a z D X).resolve_left h
  exact ⟨e,y ▸ h⟩

lemma side (h : (two B w a H).D X ≠ 0) (i : p ∈ X) (f : p ∈ cube B w) :
    H.D X ≠ 0 ∧ ∀ q ∈ X, B a ≤ q a ∧ q a ≤ B a + w := by
  change slice a (B a + w) (slice a (B a - 1) H.D) X ≠ 0 at h
  obtain ⟨y,e⟩ := survive h
  obtain ⟨v,t⟩ := survive e
  refine ⟨t,?_⟩
  intro q b
  have g := mem_cube.mp f a
  have := v q b p i
  exact ⟨by omega,y p i q b g.2⟩

lemma contained (h : (four B w H).D X ≠ 0) (i : p ∈ X) (f : p ∈ cube B w) :
    X ⊆ cube B w := by
  obtain ⟨l,t⟩ := side (a:=1) (H:=two B w 0 H) h i f
  obtain ⟨_,e⟩ := side l i f
  intro y r
  apply mem_cube.mpr
  intro j
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · exact e _ r
  exact t _ r

end Gibbs.Contour
