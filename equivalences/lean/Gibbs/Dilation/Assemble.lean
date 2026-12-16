import Gibbs.Dilation.Mark

/-! # Read the nearby microscopic checks as a local repair problem -/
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

def around (P : Pane) (f : Canvas) (z : Pt) (r : ℤ) (n i : ℕ) (w : Style) (g : Gate) : Plan where
  box := P
  gate := board i w g
  damage := markedAt (block (length n) (corner z r))
  old := f

def Passes (G : Pt → Gate) (f : Canvas) (z : Pt) := (G z).ok (ports f z)

def Annulus (G : Pt → Gate) (P : Pane) (f : Canvas) (z : Pt) (r R : ℤ) :=
  ∀ y, P.retains y → NearBy z R y → ¬ NearBy z r y → Passes G f y

lemma pinpoint (r : ℤ) (z : Pt) (u : 0 ≤ r) : NearBy z r (corner z r) := by
  intro a;cases a <;> simp [corner,atAxis] <;> omega

lemma nearby (u : 0 ≤ r) (o : r ≤ length (n+1))
    (k : NearBy (block N (block (length n) (corner z r))) 8 c)
    (j : Rect 0 (length (n+1)) d) :
    NearBy z (10*length (n+1)) (tile (length (n+1)) c d) := by
  rw [nested_block (len_pos _),← next] at k
  exact ((pinpoint _ _ u).add (from_block (len_pos _) k j)).more (by omega)

lemma flattened (i : Rect 0 (length n) y) :
    block (length n) (tile (length (n+1)) c (tile (length n) d y)) = tile N c d := by
  rw [next,← tile_nest,home _ i]

lemma local_data (m : 0 < i) (u : 0 ≤ r) (b : 2*r < length n)
    (l : Wide P (length (n+1)))
    (h : Annulus (board (n+1+i) w g) P f z r (10*length (n+1))) :
    Local (around P f z r n i w g) n (block N (block (length n) (corner z r))) := by
  refine ⟨l,fun c k => ⟨small ..,?_⟩,fun _ => centered⟩
  intro d j t y o a
  have e : Rect 0 (length (n+1)) (tile (length n) d y) := by rw [next];exact sub _ o j
  have v : r ≤ length (n+1) := by
    have := mul_le_mul_of_nonneg_left wide.le (len_pos n).le
    rw [next];omega
  simp only [viewAt,Plan.crop,around,Pane.local_clip] at a
  have p := h _ a (nearby u v k e) (fun s => t (mem_iff.mpr
    ⟨by simpa only [flattened o] using box_cover b s (len_pos _),j⟩))
  rw [Passes,nest _ _ m _ e,child _ _ _ o] at p
  rw [restrict_at,Plan.prior,restrict_at]
  exact p

end Gibbs.Dilation
