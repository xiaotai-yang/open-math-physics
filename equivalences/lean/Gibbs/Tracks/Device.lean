import Gibbs.Tracks.Flow

/-! # All local checks of the substituted gate -/
noncomputable section
open Finset Gibbs.Relay
open scoped Classical
namespace Gibbs.Tracks
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {a b : Bool} {e : Edge}
variable {j t : Test} {s u : Source} {w v : Style}

def impose (w : Style) (g : Gate) (c : Pt) (f : Rule) :=
  (∃ s, Pin w c s ∧ f = fun m => m (opposite (fromSide s))) ∨
  (∃ s, used g s ∧ ∃ p q, p ≠ q ∧ Feed w s (tap c p) ∧ Feed w s (tap c q) ∧
    f = fun m => m p + m q) ∨
  (∃ t p q, p ≠ q ∧ Rail t (tap c p) ∧ Rail t (tap c q) ∧
    f = fun m => m p + m q + changeAt w g t c (m west))

def device (w : Style) (g : Gate) (c : Pt) : Gate where
  live p := Connected w g (tap c p)
  asks := impose w g c
  linear := by
    rintro _ (⟨s,i,rfl⟩|⟨s,u,p,q,n,h,k,rfl⟩|⟨t,p,q,n,h,k,rfl⟩) m v
    · rfl
    · exact add_add_add_comm _ _ _ _
    · simp only [Pi.add_apply,change_add]
      rw [add_add_add_comm (m p),add_add_add_comm (m p+m q)]
  known := by
    rintro _ (⟨s,⟨h,rfl⟩,rfl⟩|⟨s,u,p,q,n,h,k,rfl⟩|⟨t,p,q,n,h,k,rfl⟩) m v a
    · exact a _ (Or.inl ⟨s,pin_used _ h,tip_ray h⟩)
    · dsimp only
      rw [a p (Or.inl ⟨s,u,h⟩),a q (Or.inl ⟨s,u,k⟩)]
    · dsimp only
      rw [a p (Or.inr ⟨t,h⟩),a q (Or.inr ⟨t,k⟩),change_known _ _ _ _ m v a]

lemma live_iff : (device w g c).live p ↔ Connected w g (tap c p) := Iff.rfl

lemma feed_live (l : used g s) (h : Feed w s (tap c p)) : (device w g c).live p :=
  Or.inl ⟨s,l,h⟩

lemma rail_live (g : Gate) (w : Style) (h : Rail t (tap c p)) : (device w g c).live p :=
  Or.inr ⟨t,h⟩

lemma side_live : Connected w g (rim N p y) ↔ g.live p ∧ ∃ i, y = site w p i := by
  constructor
  · rintro (⟨s,v,l⟩|⟨t,i⟩)
    · obtain ⟨n,i,_,e⟩ := side_source v l
      exact ⟨n,i,e⟩
    · exact (no_side t _ _ i).elim
  rintro ⟨v,i,rfl⟩
  exact Or.inl ⟨.inl (p,i),v,data_wire w p i⟩


end Gibbs.Tracks
