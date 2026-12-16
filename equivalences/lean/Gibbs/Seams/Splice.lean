import Gibbs.Seams.Region

/-! # Fill an interior parent or keep an exterior parent -/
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

structure Piece (A : Plan) (n : ℕ) (H : Clip) (K : Edge → Tape) (c : Pt) (u : Canvas) : Prop where
  match_edge : Fits (length (n+1)) K c u
  solved : H c → Good (n+1) (style c) (A.gate c) (A.crop n c).retains u ∧
    Blanked n (A.damage c) u
  keep : ¬H c → ∀ z, Rect 0 (length (n+1)) z → required A n H c z →
    ports u z = ports (A.prior n c) z

theorem synthesize (h : Domain A n H) (l : ∀ e, Link A n H e (K e)) (c : Pt) :
    ∃ u, Piece A n H K c u := by
  by_cases k : H c
  · have j (p : Dir) : A.request n c p (atCell K c p) := by
      have u := (l (tap c p)).inner p.2 (by rw [back_end];exact k)
      rw [back_end,back_side] at u
      exact u
    have b := h.valid _ k
    obtain ⟨u,y,r,s⟩ := b.2.repair b.1 j
    exact ⟨u,r,fun _ => ⟨y,s⟩,fun t => (t k).elim⟩
  refine ⟨inject (length (n+1)) (atCell K c) (A.prior n c),inject_exact _ _ _,
    fun t => (k t).elim,fun _ z i v => ?_⟩
  funext p
  by_cases d : Outer (length (n+1)) (tap z p)
  · have r := (l (tap c p)).outer p.2 (by rw [back_end];exact k) (cross z p.1)
      (by rw [back_end,back_side,← rim_of_outer i d];exact v)
    rw [ports,ports,is_rim i d,inject_rim (len_pos _),atCell,r,← restrict_rim]
    rfl
  exact if_neg d

end Gibbs.Seams
