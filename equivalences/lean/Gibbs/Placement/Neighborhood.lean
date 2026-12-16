import Gibbs.Placement.Exit

/-! # Conditioning only on a bounded neighborhood of the proposed repair -/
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

structure Local (A : Plan) (n : ℕ) (z : Pt) : Prop where
  width : Wide A.box (length (n+1))
  valid : ∀ c, NearBy z 8 c → A.Valid n c
  small : ∀ c, (A.damage c).Nonempty → NearBy z 2 c

lemma Local.domain (a : Local A n z) (w : Window A.box n z J) : Domain A n J.retains := by
  refine ⟨fun c i => a.valid c ((w.around i).more (by decide)),fun e b i o => ⟨?_,w.edge i o⟩⟩
  by_contra u
  have h := a.small _ (nonempty_iff_ne_empty.mpr u)
  exact o (w.contains (by rw [Seams.across];exact h.add (step_close _ _)))

lemma unmarked (h : Pruning.Sound n w g Q ∅ f) : Good (n+1) w g Q f := by
  intro y i j
  rw [next] at i
  have t := h _ (over (len_pos n) i) (notMem_empty _) _
    (spot_in (len_pos n) y) (show Q (tile _ _ _) by rw [tile_div]; exact j)
  rw [restrict_at,tile_div] at t
  exact t

structure Restored (A : Plan) (n : ℕ) (z : Pt) (u : Canvas) : Prop where
  solves : ∀ c, NearBy z 8 c →
    Good (n+1) (style c) (A.gate c) (A.crop n c).retains (restrict (length (n+1)) u c)
  hides : ∀ c, Blanked n (A.damage c) (restrict (length (n+1)) u c)
  distant : ∀ c, ¬NearBy z 8 c → ∀ y, Rect 0 (length (n+1)) y →
    ports u (tile (length (n+1)) c y) = ports A.old (tile (length (n+1)) c y)

theorem Local.repair (a : Local A n z) : ∃ u, Restored A n z u := by
  obtain ⟨J,w⟩ := enclose a.width z
  obtain ⟨v,l⟩ := (a.domain w).join
  refine ⟨v,fun c i => ?_,fun c d j => ?_,fun c i y r =>
    l.old _ (w.remote i).1 _ r (Or.inl (w.remote i))⟩
  · by_cases k : J.retains c
    · exact l.solve c k
    have h := (a.valid c i).2
    have e : A.damage c = ∅ := by
      by_contra t
      exact k (w.contains ((a.small _ (nonempty_iff_ne_empty.mpr t)).more (by decide)))
    rw [e] at h
    intro y r b
    rw [restrict_at,l.old c k y r (.inr b),← restrict_at]
    exact unmarked h _ r b
  exact l.blank c (w.contains ((a.small _ ⟨d,j⟩).more (by decide))) d j

end Gibbs.Placement
