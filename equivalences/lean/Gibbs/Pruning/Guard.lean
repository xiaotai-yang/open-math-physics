import Gibbs.Tiles.Border

/-! # A clipped unary test is released when it accepts a valid incoming one -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
open Gibbs.Tiles
namespace Gibbs.Pruning
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K A : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}
variable {s u : Source} {D : Finset Pt} {R : Dir → Prop} {v : Tape}

def entry (w : Style) (s : Source) : Edge :=
  tap (tip w s) (opposite (fromSide s))

lemma entry_order (w : Style) (s : Source) : (entry w s).2.1 = pos w s := by
  simp [entry,tap,tip,opposite]

lemma entry_injective (w : Style) : Function.Injective (entry w) := by
  intro i j e
  apply same_pos (w := w)
  rw [← entry_order,← entry_order,e]

lemma entry_inside (w : Style) (s : Source) : ¬Outer N (entry w s) := by
  have := plenty
  simp only [entry,Outer,tap,tip,opposite,first]
  unfold level N up
  cases (fromSide s).2 <;> simp <;> omega

lemma entry_live (g : Gate) (w : Style) (l : guard s) : Connected w g (entry w s) :=
  Or.inl ⟨_,pin_used _ l,tip_ray l⟩

def Accept (n : ℕ) (w : Style) (Q : Clip) (s : Source) (v : Tape) :=
  ∃ f, Good n (style (tip w s)) (clamp (opposite (fromSide s)))
    (viewAt (length n) (tip w s) Q) f ∧ On (length n)
      (border (length n) f (opposite (fromSide s))) v

def Allows (n : ℕ) (w : Style) (Q : Clip) (s : Source) :=
  ∃ v, Word n (tag (entry w s)) v 1 ∧ Accept n w Q s v

def Released (n : ℕ) (w : Style) (Q : Clip) (p : Dir) :=
  ∀ s, guard s → fromSide s = p → Allows n w Q s

def Active (n : ℕ) (w : Style) (Q : Clip) := ¬∃ p, Released n w Q p

lemma accept_zero (n : ℕ) (w : Style) (Q : Clip) (s : Source) : Accept n w Q s 0 :=
  ⟨0,fun _ _ _ => Gate.blank _,fun _ _ _ => rfl⟩

lemma Allows.deleted (w : Style) (s : Source)
    (d : ∀ z, Rect 0 (length n) z → ¬Q (tile (length n) (tip w s) z)) : Allows n w Q s := by
  let v := regular n (tag (entry w s)) 1
  exact ⟨v,regular_word _ _ _,inject (length n) (fun _ => v) 0,
    fun _ i h => (d _ i h).elim,inject_exact _ _ _ _⟩

end Gibbs.Pruning
