import Gibbs.Dilation.Bounds

/-! # The patch meets only two consecutive child indices on each axis -/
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

def corner (z : Pt) (r : ℤ) : Pt := (z.1-r,z.2-r)
def base (m c : Pt) : Pt := (m.1 - N*c.1,m.2 - N*c.2)
def markedAt (m c : Pt) : Finset Pt :=
  let u := base m c
  ((Icc u.1 (u.1+1)) ×ˢ (Icc u.2 (u.2+1))).filter (Rect 0 N)

lemma mem_iff : d ∈ markedAt z c ↔ Close z (tile N c d) ∧ Rect 0 N d := by
  simp only [markedAt,base,mem_filter,mem_product,mem_Icc,Close,tile,Rect]
  omega

lemma small (z c : Pt) : Pruning.Small (markedAt z c) := by
  refine ⟨?_,fun _ i => (mem_iff.mp i).2,base z c,fun d i => ?_⟩
  · unfold markedAt
    apply le_trans (card_filter_le _ _)
    rw [card_product,Int.card_Icc,Int.card_Icc]
    simp only [show ∀ x : ℤ, x+1+1-x = 2 from fun _ => by omega]
    decide
  · simp only [markedAt,mem_filter,mem_product,mem_Icc] at i
    exact ⟨i.1.1.1,i.1.1.2,i.1.2⟩

lemma centered (h : (markedAt z c).Nonempty) : NearBy (block N z) 2 c := by
  obtain ⟨d,i⟩ := h
  obtain ⟨l,j⟩ := mem_iff.mp i
  have k : NearBy z N (tile N c d) := by
    have := wide
    unfold Close at l
    intro a
    cases a <;> simp only [atAxis,Bool.false_eq_true,↓reduceIte] <;> omega
  have o := block_near large k
  rw [home _ j] at o
  exact o.more (by decide)

lemma box_cover (j : 2*r < L) (i : NearBy z r c) (h : 0 < L) :
    Close (block L (corner z r)) (block L c) := by
  have a : z.1-r ≤ c.1 ∧ c.1 ≤ z.1+r := i false
  have b : z.2-r ≤ c.2 ∧ c.2 ≤ z.2+r := i true
  simp only [Close,corner,block]
  exact ⟨(next_block h a.1 (by omega)).1,(next_block h a.1 (by omega)).2,
    next_block h b.1 (by omega)⟩

end Gibbs.Dilation
