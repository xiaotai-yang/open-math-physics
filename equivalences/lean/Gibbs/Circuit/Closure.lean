import Gibbs.Circuit.Loop

/-! # The three passive sides identify the two ends of the active side -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks
open scoped Classical
namespace Gibbs.Circuit
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {e : Edge}
  {j t : Test} {s u : Source} {w : Style} {a : Assignment} {f : Canvas}
variable {o : Test → 𝔹}

lemma Sound.corner (v : Sound w g f t) (h : y = 25*B ∨ y = 75*B)
    (b : Bool) (l : 25*B < y+up b) (r : y+up b ≤ 75*B) :
    f (true,col t,y+up b) = f (true,col t+4,y+up b) := by
  have a : f (tap (col t,y) (true,b)) = f (tap (col t,y) east) := by
    apply v.equal (by simp [east])
    · change Rail t (true,col t,y+up b)
      exact loop_v.mpr ⟨Or.inl rfl,l,r⟩
    · rw [right,loop_h]
      exact ⟨h,by dsimp;omega,by dsimp;omega⟩
    · unfold Main;dsimp only;omega
  have c : f (tap (col t+4,y) (true,b)) = f (tap (col t+4,y) west) := by
    apply v.equal (by simp [west])
    · change Rail t (true,col t+4,y+up b)
      exact loop_v.mpr ⟨Or.inr rfl,l,r⟩
    · rw [left,loop_h]
      exact ⟨h,by dsimp;omega,le_rfl⟩
    · unfold Main;dsimp only;omega
  rw [right] at a
  rw [left] at c
  exact a.trans ((v.bar h).trans c.symm)

lemma Sound.ends (v : Sound w g f t) :
    f (true,col t,25*B+1) = f (true,col t,75*B) := by
  have := plenty
  have h := v.corner (y := 25*B) (Or.inl rfl) true (by simp [up]) (by simp [up];omega)
  have q := v.corner (y := 75*B) (Or.inr rfl) false (by simp [up];omega) (by simp [up])
  simp only [up,if_true,Bool.false_eq_true,if_false,add_zero] at h q
  exact h.trans (v.back.trans q.symm)


end Gibbs.Circuit
