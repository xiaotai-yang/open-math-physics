import Gibbs.Seams.Splice

/-! # The repair produced by joining all the parents along compatible tapes -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
open Gibbs.Tiles
open Gibbs.Pruning
namespace Gibbs.Seams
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

structure Joined (A : Plan) (n : ℕ) (H : Clip) (u : Canvas) : Prop where
  solve : ∀ c, H c → Good (n+1) (style c) (A.gate c) (A.crop n c).retains
    (restrict (length (n+1)) u c)
  blank : ∀ c, H c → Blanked n (A.damage c) (restrict (length (n+1)) u c)
  old : ∀ c, ¬H c → ∀ z, Rect 0 (length (n+1)) z → required A n H c z →
    ports u (tile (length (n+1)) c z) = ports A.old (tile (length (n+1)) c z)

theorem Domain.join (h : Domain A n H) : ∃ u, Joined A n H u := by
  choose K l using h.one
  choose F u using synthesize h l
  let v := sew (length (n+1)) K F
  have a (c : Pt) (z : Pt) (i : Rect 0 (length (n+1)) z) :
      ports (restrict (length (n+1)) v c) z = ports (F c) z := by
    rw [restrict_at]
    exact sewn_ports (u c).match_edge i
  refine ⟨v,fun c r z i j => ?_,fun c r x m z i => ?_,fun c r z i j => ?_⟩
  · rw [a _ _ i]
    exact ((u c).solved r).1 _ i j
  · have k := (h.valid _ r).1.2.1 x m
    rw [a _ _ (by rw [next];exact sub _ i k)]
    exact ((u c).solved r).2 _ m _ i
  rw [← restrict_at,← restrict_at,a _ _ i]
  exact (u c).keep r _ i j

end Gibbs.Seams
