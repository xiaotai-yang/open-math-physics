import Gibbs.Tracks.Device

/-! # All tips on one side carry precisely the same unary gate -/
noncomputable section
open Finset Gibbs.Relay
open scoped Classical
namespace Gibbs.Tracks
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {a b : Bool} {e : Edge}
variable {j t : Test} {s u : Source} {w v : Style}

def clamp (p : Dir) : Gate where
  live q := q = p
  asks f := f = fun m => m p
  linear := by rintro _ rfl _ _;rfl
  known := by rintro _ rfl m n h;exact h p rfl

lemma clamp_ok {m : Ports} : (clamp p).ok m ↔ m p = 0 :=
  ⟨fun h => h _ rfl,by rintro h _ rfl; exact h⟩

lemma gate_eq {h : Gate} (l : ∀ p, g.live p ↔ h.live p) (e : ∀ f, g.asks f ↔ h.asks f) :
    g = h := by
  have a : g.live = h.live := funext fun p => propext (l p)
  have b : g.asks = h.asks := funext fun f => propext (e f)
  cases g; cases h
  simp only at a b
  subst_vars
  rfl

lemma at_tip (j : guard s) (w : Style) (g : Gate) :
    device w g (tip w s) = clamp (opposite (fromSide s)) := by
  have z := tip_out w s
  apply gate_eq
  · intro p
    refine ⟨?_,fun v => ?_⟩
    · rintro (⟨u,_,i⟩|⟨t,h⟩)
      · exact (tip_only j i).2
      · exact (z.no_loop t p h).elim
    · change p = opposite (fromSide s) at v
      subst p
      exact feed_live (pin_used g j) (tip_ray j)
  intro f
  constructor
  · rintro (⟨u,o,rfl⟩|⟨u,_,p,q,n,h,k,_⟩|⟨t,p,q,_,h,_⟩)
    · have a := Pin.unique (show Pin w (tip w s) s from ⟨j,rfl⟩) o
      subst u
      rfl
    · exact (n ((tip_only j h).2.trans (tip_only j k).2.symm)).elim
    · exact (z.no_loop t p h).elim
  intro u
  exact Or.inl ⟨s,⟨j,rfl⟩,u⟩

lemma tip_style (w : Style) (s : Source) : style (tip w s) = fun _ => false := by
  have hs := even_pos w s
  funext a
  unfold style
  have h : atAxis (tip w s) a % 2 = 0 := by
    rcases Bool.eq_or_eq_not a (fromSide s).1 with rfl|rfl
    · rw [tip,first]
      unfold level
      split <;> omega
    · exact (congrArg (· % 2) (second _ _ _)).trans hs
  simp [h]


end Gibbs.Tracks
