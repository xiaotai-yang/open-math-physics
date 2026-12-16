import Gibbs.Direct.Union

/-! # A polynomial weight for site displacements -/
noncomputable section
open Real Finset
namespace Gibbs.Weight
open Direct
variable {d n m r p q k s : ℕ} {x y z : Site d} {Λ I : Region d}
  {a b c C δ ε : ℝ}


def sep (x y : Site d) := radius (singleton_nonempty x) y
def width (x y : Site d) := ((sep x y + 3:ℕ):ℝ)
def w (p : ℕ) (x y : Site d) : ℝ := (width x y ^ p)⁻¹

lemma near (x y : Site d) : Near (sep x y) x y := by
  obtain ⟨u,i,h⟩ := radius_spec (singleton_nonempty x) y
  rw [mem_singleton.mp i] at h
  exact h

lemma short (q : Near r x y) : sep x y ≤ r := radius_le _ (mem_singleton_self _) q

lemma same (x : Site d) : sep x x = 0 := Nat.eq_zero_of_le_zero (short (near_self x 0))
lemma symm (x y : Site d) : sep x y = sep y x :=
  le_antisymm (short (near y x).symm) (short (near x y).symm)

lemma triangle (x y z : Site d) : sep x z ≤ sep x y + sep y z :=
  short ((near x y).trans (near y z))

lemma three (x y : Site d) : 3 ≤ width x y := by
  unfold width
  exact_mod_cast Nat.le_add_left 3 (sep x y)

lemma pos (x y : Site d) : 0 < width x y := lt_of_lt_of_le (by norm_num) (three _ _)

lemma mult (x y z : Site d) : width x z ≤ width x y * width y z := by
  have l : (sep x z:ℝ) ≤ sep x y + (sep y z:ℝ) := by exact_mod_cast triangle x y z
  unfold width
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) (sep x y),Nat.cast_nonneg (α:=ℝ) (sep y z),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (sep x y)) (Nat.cast_nonneg (α:=ℝ) (sep y z))]

end Gibbs.Weight
