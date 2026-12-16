import Gibbs.Physical.Square

/-! # An arbitrary open square retains a rectangle of complete cells -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Placement
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
namespace Gibbs.Physical
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ} {P : Pruning.Pane}
  {X Y Λ : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}

def crop (m : Site 2) (i : ℕ) : Pruning.Pane where
  lo a := (m (axis a) + scale - 1) / scale
  hi a := (m (axis a) + i) / scale

lemma ceil (x t : ℤ) : (x+scale-1)/scale ≤ t ↔ x ≤ scale*t := by
  rw [Int.ediv_le_iff_le_mul positive,mul_comm t]
  omega

lemma floor (x t : ℤ) : t < x/scale ↔ scale*t+scale ≤ x := by
  rw [← Int.add_one_le_iff,Int.le_ediv_iff_mul_le positive,mul_comm,mul_add,mul_one]

lemma survives : (crop m i).retains c ↔ foot c ⊆ cube m i := by
  simp only [foot_sub,Pruning.Pane.retains,Pruning.Pane.within,crop,ceil,floor]

lemma width_lower (m : Site 2) (i : ℕ) (a : Bool) :
    (i:ℤ) ≤ scale*((crop m i).hi a - (crop m i).lo a) + 2*scale := by
  have h := Dilation.lower positive (m (axis a) + scale - 1)
  have k := Dilation.upper positive (m (axis a) + i)
  rw [mul_sub]
  dsimp only [crop]
  omega

lemma width_upper (u : cube m i ⊆ padded k) : (i:ℤ) ≤ scale * length k + 2 := by
  have v := mem_cube.mp (u (show m ∈ cube m i from mem_cube.mpr fun _ => ⟨le_rfl,by omega⟩)) 0
  have q : (fun j => m j + i) ∈ cube m i := mem_cube.mpr fun _ => ⟨by omega,le_rfl⟩
  have j := mem_cube.mp (u q) 0
  simp only [Nat.cast_add,Nat.cast_ofNat,width_eq] at j
  omega

lemma wide_crop (h : scale*(L+4) < (i:ℤ)) : ∀ a, L ≤ (crop m i).hi a - (crop m i).lo a := by
  intro a
  apply le_of_mul_le_mul_left _ positive
  rw [mul_add,mul_comm scale 4] at h
  have := width_lower m i a
  have := at_least
  omega

lemma deep (h : scale*(L+4) < (i:ℤ)) (u : cube m i ⊆ padded k) : L < length k := by
  apply lt_of_mul_lt_mul_left _ positive.le
  have := width_upper u
  have := at_least
  rw [mul_add,mul_comm scale 4] at h
  omega

end Gibbs.Physical
