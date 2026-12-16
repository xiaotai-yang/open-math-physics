import Gibbs.Gluing.Distance

/-! # The two enlarged tests are still separated -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Polymer Gibbs.Bicolor
open scoped Classical symmDiff
namespace Gibbs.Gluing
variable {d k a c R L r j : ℕ} {Λ A B C D X Y F G : Region d}
  {P Q U V : Finset (Region d)} {x y : Site d} {Z : Code Λ} {s t u : Bits Λ}
local infixl:64 " ⊻ " => combine

lemma attach_far (m : Sizes k a R c L) (u : Side Λ k a R c P A Y)
    (x' : x ∈ anchor Λ P X a k) (y' : y ∈ Y) (n : Near a x y) : x ∈ X := by
  rcases anchored x' with h|⟨C,i,_,w⟩
  · exact h
  obtain ⟨_,v,t,z⟩ := mem_hood.mp w
  apply False.elim
  apply u.escape _ i _ t _ y'
  have f := Nat.le_mul_of_pos_right (2*c) (card_pos.mpr ⟨v,t⟩)
  have := m.room
  have := m.reach
  have := m.margin
  exact (z.trans n).mono (by omega)

lemma tests (m : Sizes k a R c L) (u : Side Λ k a R c P (anchor Λ P X a k)
    (anchor Λ Q Y a k)) (v : Side Λ k a R c Q (anchor Λ Q Y a k)
    (anchor Λ P X a k)) (h : Apart R X Y) :
    Apart a (anchor Λ P X a k) (anchor Λ Q Y a k) :=
  fun _ i _ j n => h _ (attach_far m u i j n) _ (attach_far m v j i n.symm)
    (n.mono (by have := m.margin; omega))

lemma start (m : Sizes k a R c L) (x : X ⊆ Λ) (y : Y ⊆ Λ)
    (h : Apart R X Y) (g : Ground Z a ∨ X = ∅ ∧ Y = ∅)
    (f : A ⊆ Λ) (b : B ⊆ Λ) (p : Separated id R L A B)
    (u : Avoids id R L B X) (v : Avoids id R L A Y) :
    Cut Z k a R c L (parts (grid id R) A) (parts (grid id R) B)
      (anchor Λ (parts (grid id R) A) X a k)
      (anchor Λ (parts (grid id R) B) Y a k) := by
  have l := side m f x p v
  have r := side m b y p.symm u
  refine ⟨m,l,r,p,?_⟩
  rcases g with z|⟨rfl,rfl⟩
  · exact z _ l.inside _ r.inside (tests m l r h)
  · rw [anchored_empty,anchored_empty]
    exact peel_empty Z


end Gibbs.Gluing
