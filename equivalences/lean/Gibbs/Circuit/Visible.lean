import Gibbs.Circuit.Reading

/-! # The cells used when reading an active parent -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks
open scoped Classical
namespace Gibbs.Circuit
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {e : Edge}
  {j t : Test} {s u : Source} {w : Style} {a : Assignment} {f : Canvas}
variable {D : Finset Pt} {R : Dir → Prop}

def insideTip (c : Pt) (p : Dir) :=
  if p.2 then atAxis c p.1 < 90*B else 10*B < atAxis c p.1

def Intact (R : Dir → Prop) (c : Pt) :=
  Rect 0 N c ∧ ∀ p, R p ∨ insideTip c p

structure Seen (w : Style) (g : Gate) (R : Dir → Prop) (D : Finset Pt) (f : Canvas) : Prop where
  ok : ∀ c, Intact R c → c ∉ D → (device w g c).ok (ports f c)
  pins : ∀ s, guard s → s ∉ mark w D → f (tap (tip w s) (opposite (fromSide s))) = 0

lemma core (q : Box (25*B) (75*B) c) (R : Dir → Prop) : Intact R c := by
  have := plenty
  unfold Box at q
  refine ⟨by unfold Rect N;omega,fun p => Or.inr ?_⟩
  unfold insideTip atAxis
  split_ifs <;> omega

lemma all_seen (u : ∀ c, Rect 0 N c → c ∉ D → (device w g c).ok (ports f c)) :
    Seen w g (fun _ => True) D f := by
  refine ⟨fun c i => u c i.1,?_⟩
  intro s i l
  have y := u _ (tip_inside w s) (fun j => l (marked j (tip_ray i)))
  rw [at_tip i,clamp_ok] at y
  exact y

lemma Seen.loop (h : Seen w g R D f) (e : t ∉ disturbed D) : Sound w g f t := by
  intro x y i j u l
  have := plenty
  have := columns t
  exact h.ok _ (core (by unfold Box;dsimp;omega) _) (fun a =>
    e (mem_biUnion.mpr ⟨_,a,mem_filter.mpr ⟨(listed Test).property _,i,j⟩⟩))

def middle (w : Style) (f : Canvas) : Assignment :=
  fun s => f (false,pos w s,50*B)

lemma strip (z : 40*B ≤ y ∧ y ≤ 42*B)
    (o : l ≤ x) (e : x < r) (b : Bool)
    (l' : 0 ≤ l) (r' : r ≤ N)
    (m : R (b,false) ∨ 10*B < l) (n : R (b,true) ∨ r ≤ 90*B) :
    Intact R (point b x y) := by
  have := plenty
  refine ⟨onAxis.mpr (by unfold N at *;omega),?_⟩
  intro p
  rcases side_cases p with rfl|rfl|rfl|rfl <;>
    cases b <;> simp [insideTip,atAxis,point,west,east,south,north] at m n ⊢ <;>
    grind


end Gibbs.Circuit
