import Gibbs.Placement.Window

/-! # The perimeter inherited from an enclosing rectangle -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
open Gibbs.Tiles
open Gibbs.Pruning
open Gibbs.Seams
namespace Gibbs.Placement
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}
variable {s u : Source} {D : Finset Pt} {R : Dir → Prop} {v : Tape}
variable {P : Pane}
variable {E : Finset Pt} {U : Pane} {b₀ : Canvas} {g₀ : Gate} {w₀ : Style}
variable {A : Plan}
variable {H : Clip}
variable {l h r₀ t₀ : ℤ} {i₁ i₂ : Index}
variable {J : Pane}

lemma ortho (a : Bool) (x r : ℤ) : atAxis (point a x r) (!a) = r := second ..

lemma retains_end (J : Pane) (e : Edge) (b : Bool) : J.retains (endAt e b) ↔
    J.within e.1 (e.2.2-up b) ∧ J.within (!e.1) e.2.1 := by
  unfold Pane.retains endAt
  constructor
  · intro h
    exact ⟨by simpa only [first] using h e.1, by simpa only [ortho] using h (!e.1)⟩
  rintro ⟨l,r⟩ a
  rcases Bool.eq_or_eq_not a e.1 with rfl|rfl
  · rwa [first]
  · change J.within _ (cross _ _)
    rwa [second]

lemma leaves (i : J.retains (endAt e b)) (o : ¬J.retains (endAt e (!b))) :
    e.2.2 = J.lo e.1 ∨ e.2.2 = J.hi e.1 := by
  cases b <;> simp [retains_end,Pane.within,up] at i o <;> omega

lemma Window.edge (w : Window P n z J)
    (i : J.retains (endAt e b)) (o : ¬J.retains (endAt e (!b))) :
    straight (length (n+1)) P e ∧ aligned n P e := by
  have h : lineOK P n z e.1 e.2.2 := by
    rcases leaves i o with u|u
    · rw [u];exact (w.low _).2.2
    · rw [u];exact (w.high _).2.2
  have t := w.around i (!e.1)
  rw [endAt,ortho,← cross] at t
  exact ⟨h.1,h.2 _ (by omega) (by omega)⟩

lemma Window.remote (w : Window P n z J) (h : ¬NearBy z 8 c) : Seams.remote J.retains c := by
  refine ⟨fun i => h ((w.around i).more (by decide)),fun p i =>
    h ((w.around i).add (step_close c p).symm)⟩

end Gibbs.Placement
