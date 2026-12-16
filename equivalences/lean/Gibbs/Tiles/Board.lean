import Gibbs.Tiles.Division
import Gibbs.Tracks.Local

/-! # A nested array and its exact subdivision identities -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
namespace Gibbs.Tiles
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}

def board : ℕ → Style → Gate → Pt → Gate
  | 0,_,g,_ => g
  | n+1,w,g,z =>
    let c := block (length n) z
    board n (style c) (device w g c) (spot (length n) z)

@[simp] lemma at_zero (w : Style) (g : Gate) (z : Pt) : board 0 w g z = g := rfl

lemma child (w : Style) (g : Gate) (c : Pt) (o : Rect 0 (length n) z) :
    board (n+1) w g (tile (length n) c z) = board n (style c) (device w g c) z := by
  rw [board]
  rw [home _ o,local_at _ o]

lemma nest (g : Gate) (w : Style) (m : 0 < i) (c : Pt) (h : Rect 0 (length j) z) :
    board (j+i) w g (tile (length j) c z) =
      board j (style c) (board i w g c) z := by
  induction i generalizing c w g with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero =>
      have u : Rect 0 (length 0) (0,0) := by rw [len_zero];unfold Rect;dsimp;omega
      have e : board 1 w g c = device w g c := by
        simpa using child w g c u
      rw [child _ _ _ h,e]
    | succ n =>
      let d := block (length (n+1)) c
      let r := spot (length (n+1)) c
      have v := spot_in (len_pos (n+1)) c
      have u := sub r h v
      rw [← plus] at u
      have a : tile (length j) c z =
          tile (length (j+(n+1))) d (tile (length j) r z) := by
        rw [plus,← tile_nest]
        unfold d r
        rw [tile_div]
      have e : board (n+1+1) w g c = board (n+1) (style d) (device w g d) r := rfl
      have y : style c = style r := by
        have g' : c = tile (length (n+1)) d r := (tile_div _ _).symm
        have g'' : tile (length (n+1)) d r = tile N (tile (length n) d (0,0)) r := by
          rw [tile_nest,tile_origin,next,mul_comm N]
        exact (congrArg style (g'.trans g'')).trans (style_tile _ _)
      rw [a,Nat.add_succ,child _ _ _ u,ih _ _ (Nat.succ_pos _) _,e,y]


end Gibbs.Tiles
