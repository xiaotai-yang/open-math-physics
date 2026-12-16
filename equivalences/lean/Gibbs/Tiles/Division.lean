import Gibbs.Tiles.Chart

/-! # Unique addresses and hierarchical subdivision -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
namespace Gibbs.Tiles
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}

lemma divide (x t : ℤ) (a : 0 ≤ t) (b : t < L) : (L*x+t)/L = x :=
  (Int.ediv_eq_iff_of_pos (lt_of_le_of_lt a b)).mpr (by rw [mul_comm x];omega)
lemma reduce (x t : ℤ) (a : 0 ≤ t) (b : t < L) : (L*x+t)%L = t := by
  rw [add_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt a b]

lemma home (c : Pt) (h : Rect 0 L z) : block L (tile L c z) = c :=
  Prod.ext (divide _ _ h.1 h.2.1) (divide _ _ h.2.2.1 h.2.2.2)
lemma local_at (c : Pt) (h : Rect 0 L z) : spot L (tile L c z) = z :=
  Prod.ext (reduce _ _ h.1 h.2.1) (reduce _ _ h.2.2.1 h.2.2.2)

lemma offset_iff (a : 0 ≤ t) (e : t < L) (x y z : ℤ) :
    L*x ≤ L*y+t ∧ L*y+t < L*z ↔ x ≤ y ∧ y < z := by
  have o : 0 < L := lt_of_le_of_lt a e
  have l := Int.le_ediv_iff_mul_le (a := x) (b := L*y+t) o
  have r := Int.ediv_lt_iff_lt_mul (a := L*y+t) (b := z) o
  rw [divide _ _ a e,mul_comm x] at l
  rw [divide _ _ a e,mul_comm z] at r
  rw [l,r]

lemma in_tile (h : Rect 0 L z) : Rect 0 (L*M) (tile L c z) ↔ Rect 0 M c := by
  have e := offset_iff h.1 h.2.1 0 c.1 M
  have a := offset_iff h.2.2.1 h.2.2.2 0 c.2 M
  rw [mul_zero] at e a
  simp only [Rect,tile]
  tauto

lemma over (l : 0 < L) (h : Rect 0 (L*M) z) : Rect 0 M (block L z) :=
  (in_tile (spot_in l z)).mp (by rwa [tile_div])

lemma sub (c : Pt) (v : Rect 0 L z) (h : Rect 0 M c) : Rect 0 (L*M) (tile L c z) :=
  (in_tile v).mpr h

lemma style_tile (c d : Pt) : style (tile N c d) = style d := by
  funext a
  simp only [style,view_axis]
  rw [Int.add_emod,Int.mul_emod N,mod_two,zero_mul,Int.zero_emod,zero_add,Int.emod_emod]


end Gibbs.Tiles
