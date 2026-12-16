import Gibbs.Tiles.Transmission

/-! # Specify the complete raw words on a tile boundary -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
namespace Gibbs.Tiles
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K A : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}

def Preset (n : ℕ) (w : Style) (g : Gate) (T : Dir → Tape) (m : Ports) :=
  g.ok m ∧ ∀ p, g.live p → Word n (color w p) (T p) (m p)

def Exact (n : ℕ) (T : Dir → Tape) (f : Canvas) :=
  ∀ p, On (length n) (border (length n) f p) (T p)

def prescribed (n : ℕ) (w : Style) (T : Dir → Tape) : Supply :=
  fun p => shares n (color w p) (T p)

lemma Preset.supply (h : Preset (n+1) w g T m) : words g (prescribed n w T) m := by
  refine ⟨h.1,fun p i => ?_⟩
  have t := h.2 p i
  rw [Word] at t
  exact t.1

lemma Preset.segment (h : Preset (n+1) w g T m) (u : g.live p) (i : Index) :
    Word n (tag (pieceEdge w p i)) (piece n (T p) (site w p i)) (prescribed n w T p i) := by
  have t := h.2 p u
  rw [Word] at t
  rw [pieceEdge,tag_rim w]
  exact t.2 _

def start (T : Dir → Tape) : Canvas := fun e =>
  T (e.1,decide (e.2.2 = 1)) e.2.1

lemma seeded (T : Dir → Tape) : Exact 0 T (start T) := by
  rintro ⟨a,b⟩ i _ _
  cases b <;> simp [border,start,rim]

lemma bottom (w : Style) (g : Gate) (f : Canvas) (Q : Clip) (k : g.ok (ports f (0,0))) :
    Good 0 w g Q f := by
  intro z i _
  simp only [len_zero,Rect] at i
  have e : z = (0,0) := Prod.ext (by dsimp;omega) (by dsimp;omega)
  exact e.symm ▸ k

lemma Preset.start (h : Preset 0 w g T m) :
    Good 0 w g All (Tiles.start T) := by
  apply bottom
  refine h.1.change fun p i => ?_
  have u := h.2 p i
  rw [Word] at u
  have k := seeded T p 0 le_rfl (len_pos _)
  rw [border,len_zero] at k
  have e : tap (0,0) p = rim 1 p 0 := by
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [tap,rim,cross,atAxis,up]
  rw [ports,e,k,u]


end Gibbs.Tiles
