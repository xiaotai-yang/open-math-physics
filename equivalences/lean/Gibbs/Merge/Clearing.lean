import Gibbs.Merge.Diameter
import Gibbs.Bicolor.Partition

/-! # Clear a joint patch of defects and marked sites -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Bicolor Gibbs.Parity Gibbs.Marked
open scoped Classical symmDiff Matrix.Norms.L2Operator
namespace Gibbs.Merge
variable {d b k n r : ℕ} {Λ X Y A B : Region d} {L : Code Λ}
  {U V : Flags d} {p J : ℝ} {D W : Interaction d} {F : Region d → Op (Bits Λ)}
local infixl:64 " ⊻ " => combine

/-- Repair the equations in a patch while setting its observed spins to zero.
Outside the enlarged patch, every spin and syndrome is left unchanged. -/
def Clearing (L : Code Λ) (b : ℕ) :=
  ∀ (X : Region d), X ⊆ Λ → X.Nonempty → ∀ r : ℕ, 0 < r → Small X r →
    ∀ s, L.read s ∩ hood Λ X (b*r) ⊆ X →
      ∃ v, L.read v = L.read s \ X ∧ Match X v (zeros Λ) ∧
        Match (Λ \ hood Λ X (b*r)) v s

lemma Clearing.split (h : Clearing L b) (x : X ⊆ Λ) (o : X.Nonempty) (t : 0 < r)
    (j : Small X r) (y : Y ⊆ Λ) (a : Apart (b*r) X Y) (e : A ⊆ X) (f : B ⊆ Y) :
    CanSplit L A B X Y := by
  intro s w
  have l : Y ⊆ Λ \ hood Λ X (b*r) := by
    refine fun z i => mem_sdiff.mpr ⟨y i,?_⟩
    intro u
    obtain ⟨_,q,m,d⟩ := mem_hood.mp u
    exact a q m z i d
  have v : L.read s ∩ hood Λ X (b*r) ⊆ X := by
    rw [w]
    intro z i
    obtain ⟨m,n⟩ := mem_inter.mp i
    exact (mem_union.mp m).elim (fun g => e g)
      (fun g => ((mem_sdiff.mp (l (f g))).2 n).elim)
  have p : L.read s \ X = B := by
    rw [w]
    ext z
    have g (i : z ∈ B) : z ∉ X := fun q => a _ q _ (f i) (near_self _ _)
    simp only [mem_sdiff,mem_union]
    exact ⟨fun i => i.1.resolve_left (fun m => i.2 (e m)),fun i => ⟨Or.inr i,g i⟩⟩
  obtain ⟨u,h1,h2,h3⟩ := h X x o r t j s v
  exact ⟨u,h1.trans p,h2,h3.shrink l⟩

lemma apart_of (e : ∀ x ∈ U, ∀ y ∈ V, ¬Near r (loc x) (loc y)) :
    Apart r (cell U) (cell V) := by
  intro x i y j
  obtain ⟨z,l,rfl⟩ := mem_image.mp i
  obtain ⟨w,q,rfl⟩ := mem_image.mp j
  exact e _ l _ q


end Gibbs.Merge
