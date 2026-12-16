import Gibbs.Dilation.Assemble

/-! # Consequences on raw cells after reconstruction -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
open Gibbs.Tiles
open Gibbs.Pruning
open Gibbs.Seams
open Gibbs.Placement
namespace Gibbs.Dilation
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

variable {u : Canvas}

lemma concealed (a : Restored (around P f z r n i w g) n y u)
    (b : 2*r < length n) (v : NearBy z r c) : ports u c = 0 := by
  let d := block (length n) c
  let q := block N d
  let x := spot N d
  let t := spot (length n) c
  have k : x ∈ markedAt (block (length n) (corner z r)) q := by
    rw [mem_iff]
    refine ⟨?_,spot_in large _⟩
    unfold q x d
    rw [tile_div]
    exact box_cover b v (len_pos _)
  have y := a.hides q x k t (spot_in (len_pos _) _)
  rw [restrict_at,next,← tile_nest] at y
  unfold q x t d at y
  rw [tile_div,tile_div] at y
  exact y

lemma solved (a : Restored (around P f z r n i w g) n y u) (m : 0 < i)
    (v : P.retains c) (e : NearBy y 8 (block (length (n+1)) c)) :
    Passes (board (n+1+i) w g) u c := by
  have j := spot_in (len_pos (n+1)) c
  have l := a.solves _ e _ j (by
    simp only [around,Plan.crop,Pane.local_clip,viewAt,tile_div];exact v)
  rw [restrict_at,tile_div] at l
  have k := nest g w m (block (length (n+1)) c) j
  rw [tile_div] at k
  rw [Passes,k]
  exact l

lemma unchanged (a : Restored (around P f z r n i w g) n y u)
    (e : ¬NearBy y 8 (block (length (n+1)) c)) : ports u c = ports f c := by
  have h := a.distant _ e _ (spot_in (len_pos _) c)
  rw [tile_div] at h
  exact h

lemma marked_near (h : 2*r < length n) (j : NearBy z r c) :
    NearBy (block N (block (length n) (corner z r))) 8 (block (length (n+1)) c) := by
  have a := box_cover h j (len_pos _)
  have v : NearBy (block (length n) (corner z r)) N (block (length n) c) := by
    have := wide
    unfold Close at a
    intro t
    cases t <;> simp only [atAxis,Bool.false_eq_true,↓reduceIte] <;> omega
  have i := block_near large v
  rw [nested_block (len_pos _) c,← next] at i
  exact i.more (by decide)

end Gibbs.Dilation
