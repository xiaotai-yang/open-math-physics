import Gibbs.Gluing.Anchors

/-! # A cluster stays far from the other test after attachments -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Polymer Gibbs.Bicolor
open scoped Classical symmDiff
namespace Gibbs.Gluing
variable {d k a c R L r j : ℕ} {Λ A B C D X Y F G : Region d}
  {P Q U V : Finset (Region d)} {x y : Site d} {Z : Code Λ} {s t u : Bits Λ}
local infixl:64 " ⊻ " => combine

lemma length (m : Sizes k a R c L) (h : C.Nonempty) (g : D.card ≤ C.card) :
    2*c*C.card + (k + R*D.card + a) ≤ L*C.card := by
  have := m.margin
  have := m.reach
  have := m.room
  have u := Nat.mul_le_mul_right C.card m.far
  have f := Nat.mul_le_mul_right C.card m.room
  have w := Nat.mul_le_mul_left R g
  have v := Nat.le_mul_of_pos_right R (card_pos.mpr h)
  rw [mul_assoc] at u
  rw [mul_assoc]
  omega

lemma escape (m : Sizes k a R c L) (p : Separated id R L A B) (b : Avoids id R L A Y)
    (i : C ∈ parts (grid id R) A) :
    Apart (2*c*C.card) C (anchor Λ (parts (grid id R) B) Y a k) := by
  intro x u y j n
  have z := avoid_cluster b i x u
  have v : C.Nonempty := ⟨x,u⟩
  have e := length m v (D := C) le_rfl
  rcases anchored j with f|⟨D,h,l,q⟩
  · exact z _ f (n.mono (by omega))
  obtain ⟨_,t,w,o⟩ := mem_hood.mp q
  rcases le_total C.card D.card with a'|a'
  · refine p _ i _ h (Or.inr ⟨_,u,_,w,?_⟩)
    rw [min_eq_left a']
    exact (n.trans o.symm).mono (by omega)
  obtain ⟨r,g,s,d,b'⟩ := contact l
  have k' : Near (R*D.card) t r := Polymer.width (mem_parts.mp h).2.2 w g
  exact z _ d ((n.trans ((o.symm.trans k').trans b')).mono (length m v a'))

lemma side (m : Sizes k a R c L) (f : A ⊆ Λ) (x : X ⊆ Λ)
    (p : Separated id R L A B) (b : Avoids id R L A Y) :
    Side Λ k a R c (parts (grid id R) A) (anchor Λ (parts (grid id R) A) X a k)
      (anchor Λ (parts (grid id R) B) Y a k) :=
  ⟨anchor_sub x,parts_sub f,packed _ _,fun _ i => buffer m (packed _ _) i,
    fun _ i => escape m p b i⟩


end Gibbs.Gluing
