import Gibbs.Contour.Square
import Gibbs.Restriction.Inheritance

/-! # The four-cut Hamiltonian contains the desired isolated square -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}
variable {t : ℕ} {H : Sample 2} {F : Family 2} {J K c : ℝ}
open Planar
variable {B : Site 2} {Y : Sample 2}

lemma remove (h : X ∈ crossing H.sites (cube B w)) : (four B w H).D X = 0 := by
  obtain ⟨l,g⟩ := mem_sdiff.mp h
  obtain ⟨n,j⟩ := mem_supports.mp l
  by_contra v
  apply g
  by_cases t : ∃ p ∈ X, p ∈ cube B w
  · obtain ⟨p,i,f⟩ := t
    exact mem_union_left _ (mem_supports.mpr ⟨n,contained v i f⟩)
  exact mem_union_right _ (mem_supports.mpr ⟨n,fun x e =>
    mem_sdiff.mpr ⟨j e,fun b => t ⟨x,e,b⟩⟩⟩)

lemma isolate (j : Y.sites ⊆ H.sites) (g : Y.D = H.D) (b : Y.sites = cube B w) :
    Restriction.Isolated (H:=four B w H) (T:=Y) j := by
  apply Restriction.separated
  · intro X h
    have t : X ⊆ cube B w := b ▸ (mem_supports.mp h).2
    exact (same_two (H:=two B w 0 H) (a:=1) t).trans
      ((same_two (H:=H) (a:=0) t).trans (congrFun g.symm X))
  intro X h
  rw [b] at h
  exact remove h

end Gibbs.Contour
