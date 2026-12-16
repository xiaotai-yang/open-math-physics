import Gibbs.Tiles.Division
import Gibbs.Tracks.Sides

/-! # The recursive positions of a shared word -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit Gibbs.Tiles
open scoped Classical
namespace Gibbs.Words
local notation "𝔹" => ZMod 2
variable {p q : Dir} {a b : Bool} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {e : Edge} {i j n k : ℕ}

abbrev Tape := ℤ → 𝔹
def digit (p : Dir) (u : Index) : ℤ := slots.lane (.inl (p,u))
def nextTag (p : Dir) : Dir := (p.1,false)
def tag (e : Edge) : Dir := (e.1,decide (e.2.2 % 2 = 1))

lemma bound (p : Dir) (u : Index) : 0 ≤ digit p u ∧ digit p u < N := by
  have := slots.center (.inl (p,u))
  have := slots.ample
  unfold digit N B
  omega

lemma digit_inj (p : Dir) : Function.Injective (digit p) :=
  fun _ _ h => (Prod.mk.inj (Sum.inl.inj (slots.indexed h))).2

lemma at_site (w : Style) (p : Dir) (i : Index) : digit (color w p) i = site w p i := rfl

lemma tag_tap (c : Pt) (p : Dir) : tag (tap c p) = color (style c) p := by
  rcases p with ⟨a,b⟩
  cases b <;> simp [tag,tap,color,style,up]
  apply Bool.eq_iff_iff.mpr
  simp;omega

lemma tag_rim (w : Style) (p : Dir) (y : ℤ) : tag (rim N p y) = nextTag (color w p) := by
  rcases p with ⟨a,b⟩
  cases b <;> simp [tag,rim,nextTag,color,mod_two]

def piece (n : ℕ) (v : Tape) (i : ℤ) : Tape := fun x => v (length n * i + x)
def batch (n : ℕ) (p : Dir) (v : Tape) (i : Index) := piece n v (digit p i)

lemma around (l : 0 ≤ x) (r : x < length n) (i : Index) (p : Dir) :
    0 ≤ length n * digit p i + x ∧ length n * digit p i + x < length (n+1) := by
  rw [next]
  simpa using (offset_iff l r 0 (digit p i) N).mpr (bound p i)


end Gibbs.Words
