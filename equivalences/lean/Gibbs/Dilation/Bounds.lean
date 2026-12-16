import Gibbs.Placement.Neighborhood

/-! # Metric estimates in a chart of integer cells -/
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

lemma on_block (L : ℤ) (c : Pt) (a : Bool) : atAxis (block L c) a = atAxis c a / L :=
  by cases a <;> rfl

lemma lower (h : 0 < L) (x : ℤ) : L*(x/L) ≤ x := by
  rw [mul_comm]; exact Int.ediv_mul_le _ h.ne'
lemma upper (h : 0 < L) (x : ℤ) : x < L*(x/L)+L := by
  simpa only [mul_add,mul_one,mul_comm L] using (Int.ediv_le_iff_le_mul h).mp
    (le_rfl : x/L ≤ x/L)

lemma next_block (h : 0 < L) (j : x ≤ t) (k : t ≤ x+L) :
    x/L ≤ t/L ∧ t/L ≤ x/L+1 := by
  rw [Int.le_ediv_iff_mul_le h,Int.ediv_le_iff_le_mul h,add_mul,one_mul,mul_comm (x/L)]
  have := lower h x
  have := upper h x
  omega

lemma block_near (h : 0 < L) (i : NearBy c L d) : NearBy (block L c) 1 (block L d) := by
  intro a
  rw [on_block,on_block]
  have y := i a
  rcases le_total (atAxis c a) (atAxis d a) with l|l
  · have := next_block h l (by omega);omega
  · have := next_block h l (by omega);omega

lemma from_block (h : 0 < L) (j : NearBy (block L z) r c) (l : Rect 0 L d) :
    NearBy z (L*(r+1)) (tile L c d) := by
  intro a
  have u := j a
  rw [on_block] at u
  have y := mul_le_mul_of_nonneg_left u.1 h.le
  have x := mul_le_mul_of_nonneg_left u.2 h.le
  rw [mul_sub] at y
  rw [mul_add] at x
  have := l.axis a
  have := lower h (atAxis z a)
  have := upper h (atAxis z a)
  rw [view_axis,mul_add,mul_one]
  omega

lemma nested_block (h : 0 < L) (c : Pt) (M : ℤ) :
    block M (block L c) = block (L*M) c :=
  Prod.ext (Int.ediv_ediv_of_nonneg h.le) (Int.ediv_ediv_of_nonneg h.le)

end Gibbs.Dilation
