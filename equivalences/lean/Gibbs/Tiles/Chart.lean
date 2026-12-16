import Gibbs.Circuit.Template

/-! # An integer chart for a square block -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
namespace Gibbs.Tiles
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}

def length (n : ℕ) : ℤ := N^n

lemma wide : 1 < N := by unfold N;have := plenty;omega
lemma large : 0 < N := lt_trans zero_lt_one wide
lemma len_pos (n : ℕ) : 0 < length n := pow_pos large _
@[simp] lemma len_zero : length 0 = 1 := pow_zero _
lemma next (n : ℕ) : length (n+1) = length n * N := pow_succ _ _
lemma plus (i j : ℕ) : length (i+j) = length i * length j := pow_add _ _ _
lemma mod_two : N % 2 = 0 := by unfold N;omega

def tile (L : ℤ) (c z : Pt) : Pt := (L*c.1+z.1,L*c.2+z.2)
def block (L : ℤ) (z : Pt) : Pt := (z.1/L,z.2/L)
def spot (L : ℤ) (z : Pt) : Pt := (z.1%L,z.2%L)
def vector (a : Bool) (v : ℤ) : Pt := point a v 0

lemma view_axis (L : ℤ) (c z : Pt) (a : Bool) :
    atAxis (tile L c z) a = L * atAxis c a + atAxis z a := by cases a <;> rfl

lemma view_cross (L : ℤ) (c z : Pt) (a : Bool) :
    cross (tile L c z) a = L * cross c a + cross z a := view_axis _ _ _ _

@[simp] lemma tile_origin (L : ℤ) (z : Pt) : tile L (0,0) z = z := by simp [tile]
@[simp] lemma tile_one (c : Pt) : tile 1 c (0,0) = c := by simp [tile]

lemma tile_nest (L M : ℤ) (c d z : Pt) :
    tile L (tile M c d) z = tile (L*M) c (tile L d z) := by
  simp [tile,mul_add,mul_assoc,add_assoc]

@[simp] lemma tile_div (L : ℤ) (z : Pt) : tile L (block L z) (spot L z) = z := by
  exact Prod.ext (Int.mul_ediv_add_emod _ _) (Int.mul_ediv_add_emod _ _)

lemma spot_in (h : 0 < L) (z : Pt) : Rect 0 L (spot L z) :=
  ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h,
    Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩


end Gibbs.Tiles
