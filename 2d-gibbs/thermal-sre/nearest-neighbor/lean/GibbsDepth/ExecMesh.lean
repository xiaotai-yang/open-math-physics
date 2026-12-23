import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The executor: the mesh of cells

Arithmetic of the cells of a cycle of length `L` with cells of side `D`, where the last cell takes the rest of the
cycle (`Mesh.cellOf`). A wall lies between two neighboring points of different cells. Two walls are at least `D` apart
(`Mesh.walls_far`), so a window of length less than `D` meets at most two cells and crosses at most one wall.
-/

namespace GibbsDepth
namespace Exec
namespace Mesh

/-- The number of cells of a cycle of length `L` with cells of side `D`. -/
def nC (L D : ℕ) : ℕ := max 1 (L / D)

/-- The cell of the point `y` of the cycle (taken modulo `L`). The last cell takes the rest of the cycle. -/
def cellOf (L D y : ℕ) : ℕ := min ((y % L) / D) (nC L D - 1)

/-- A wall between the points `t` and `t + 1`. -/
def Wall (L D t : ℕ) : Prop := cellOf L D (t + 1) ≠ cellOf L D t

variable {L D : ℕ}

theorem one_le_nC : 1 ≤ nC L D := le_max_left _ _

theorem cellOf_lt (y : ℕ) : cellOf L D y < nC L D := by
  have := one_le_nC (L := L) (D := D)
  unfold cellOf; omega

theorem cellOf_mod (y : ℕ) : cellOf L D (y % L) = cellOf L D y := by
  unfold cellOf; rw [Nat.mod_mod]

theorem cellOf_congr {y y' : ℕ} (h : y % L = y' % L) : cellOf L D y = cellOf L D y' := by
  unfold cellOf; rw [h]

theorem cellOf_eq_of_cast {y y' : ℕ} (h : (y : ZMod L) = (y' : ZMod L)) : cellOf L D y = cellOf L D y' :=
  cellOf_congr ((ZMod.natCast_eq_natCast_iff' y y' L).mp h)

/-- If there is only one cell, all points lie in it. -/
theorem cellOf_of_nC (h : nC L D = 1) (y : ℕ) : cellOf L D y = 0 := by
  unfold cellOf; rw [h]; simp

/-- With two cells or more, the cells fill the cycle. -/
theorem of_two_le (h : 2 ≤ nC L D) : 0 < D ∧ nC L D * D ≤ L ∧ 2 * D ≤ L := by
  unfold nC at h ⊢
  have h2 : 2 ≤ L / D := by omega
  have hD : 0 < D := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h2
  rw [max_eq_right (by omega)]
  refine ⟨hD, Nat.div_mul_le_self L D, ?_⟩
  have := Nat.div_mul_le_self L D
  have : 2 * D ≤ L / D * D := Nat.mul_le_mul_right D h2
  omega

theorem two_le_of_wall {t : ℕ} (h : Wall L D t) : 2 ≤ nC L D := by
  by_contra hK
  have h1 : nC L D = 1 := le_antisymm (by omega) one_le_nC
  exact h (by rw [cellOf_of_nC h1, cellOf_of_nC h1])

/-- **The two kinds of walls**: the seam of the cycle after the last cell, and the multiples of `D`. -/
theorem wall_cases {t : ℕ} (h : Wall L D t) :
    ((t + 1) % L = 0 ∧ cellOf L D t = nC L D - 1 ∧ cellOf L D (t + 1) = 0) ∨
      ∃ k, 1 ≤ k ∧ k + 1 ≤ nC L D ∧ (t + 1) % L = k * D ∧ cellOf L D (t + 1) = k ∧ cellOf L D t + 1 = k := by
  have hK := two_le_of_wall h
  obtain ⟨hD, hKD, h2D⟩ := of_two_le hK
  have hL : 2 ≤ L := by omega
  have hr := Nat.mod_lt t (by omega : 0 < L)
  have hm1 : (t + 1) % L = (t % L + 1) % L := by
    rw [Nat.add_mod, Nat.one_mod_eq_one.mpr (by omega)]
  rcases Nat.lt_or_ge (t % L + 1) L with h1 | h1
  · right
    have hm : (t + 1) % L = t % L + 1 := by rw [hm1, Nat.mod_eq_of_lt h1]
    have hc1 : cellOf L D (t + 1) = min ((t % L + 1) / D) (nC L D - 1) := by unfold cellOf; rw [hm]
    have hc0 : cellOf L D t = min ((t % L) / D) (nC L D - 1) := rfl
    have hsucc : (t % L + 1) / D = t % L / D + if D ∣ t % L + 1 then 1 else 0 := Nat.succ_div
    have hne : (t % L + 1) / D ≠ t % L / D := fun he => h (by rw [hc1, hc0, he])
    have hdvd : D ∣ t % L + 1 := by
      by_contra hd
      rw [if_neg hd, add_zero] at hsucc
      exact hne hsucc
    rw [if_pos hdvd] at hsucc
    have hlt : t % L / D < nC L D - 1 := by
      by_contra hc
      exact h (by rw [hc1, hc0, min_eq_right (by omega), min_eq_right (by omega)])
    refine ⟨(t % L + 1) / D, by omega, by omega, ?_, ?_, ?_⟩
    · rw [hm, Nat.div_mul_cancel hdvd]
    · rw [hc1, min_eq_left (by omega)]
    · rw [hc0, min_eq_left (by omega)]; omega
  · left
    have he : t % L + 1 = L := by omega
    have hm : (t + 1) % L = 0 := by rw [hm1, he, Nat.mod_self]
    refine ⟨hm, ?_, ?_⟩
    · unfold cellOf
      refine min_eq_right ?_
      rw [Nat.le_div_iff_mul_le hD, Nat.sub_one_mul]
      omega
    · unfold cellOf; rw [hm]; simp

/-- **Two walls are at least `D` apart.** -/
theorem walls_far {t t' : ℕ} (h : Wall L D t) (h' : Wall L D t') (htt : t < t') : t + D ≤ t' := by
  by_contra hc
  push Not at hc
  have hK := two_le_of_wall h
  obtain ⟨hD, hKD, h2D⟩ := of_two_le hK
  have hL : 0 < L := by omega
  obtain ⟨δ, rfl⟩ : ∃ δ, t' = t + δ := ⟨t' - t, by omega⟩
  -- the point after the first wall is a multiple `k D` with `k ≤ nC - 1`
  have hpos : ∃ k, k + 1 ≤ nC L D ∧ (t + 1) % L = k * D := by
    rcases wall_cases h with ⟨h0, -⟩ | ⟨k, -, hk, hk', -⟩
    · exact ⟨0, by omega, by rw [h0, zero_mul]⟩
    · exact ⟨k, hk, hk'⟩
  obtain ⟨k, hk, hkm⟩ := hpos
  have hkD : k * D + D ≤ L := by
    have := Nat.mul_le_mul_right D hk
    rw [add_mul, one_mul] at this
    omega
  have hm : (t + δ + 1) % L = k * D + δ := by
    rw [show t + δ + 1 = (t + 1) + δ by omega, Nat.add_mod, hkm, Nat.mod_eq_of_lt (show δ < L by omega),
      Nat.mod_eq_of_lt (by omega)]
  rcases wall_cases h' with ⟨h0, -⟩ | ⟨k', -, -, hk', -⟩
  · rw [hm] at h0; omega
  · rw [hm] at hk'
    have hlt : k < k' := by
      by_contra hc'
      push Not at hc'
      have := Nat.mul_le_mul_right D hc'
      omega
    have := Nat.mul_le_mul_right D (show k + 1 ≤ k' by omega)
    rw [add_mul, one_mul] at this
    omega

/-- A change of the cell between `y` and `y + d` needs a wall. -/
theorem exists_wall {y : ℕ} : ∀ {d : ℕ}, cellOf L D (y + d) ≠ cellOf L D y → ∃ t, y ≤ t ∧ t < y + d ∧ Wall L D t
  | 0, h => absurd rfl h
  | d + 1, h => by
    by_cases hd : cellOf L D (y + d) = cellOf L D y
    · refine ⟨y + d, by omega, by omega, ?_⟩
      show cellOf L D (y + d + 1) ≠ cellOf L D (y + d)
      rw [hd, show y + d + 1 = y + (d + 1) by omega]
      exact h
    · obtain ⟨t, h1, h2, h3⟩ := exists_wall hd
      exact ⟨t, h1, by omega, h3⟩

/-- **Windows shorter than a cell.** Every point of the window lies in the cell of one of its ends, and in the cell
of both ends if these agree. -/
theorem window {y w : ℕ} (hw : w < D) {d : ℕ} (hd : d ≤ w) :
    (cellOf L D (y + d) = cellOf L D y ∨ cellOf L D (y + d) = cellOf L D (y + w)) ∧
      (cellOf L D (y + w) = cellOf L D y → cellOf L D (y + d) = cellOf L D y) := by
  have key : cellOf L D (y + d) ≠ cellOf L D y → cellOf L D (y + d) ≠ cellOf L D (y + w) → False := by
    intro h1 h2
    obtain ⟨t₁, ht₁₀, ht₁, hw₁⟩ := exists_wall h1
    obtain ⟨t₂, ht₂, ht₂', hw₂⟩ := exists_wall (y := y + d) (d := w - d)
      (by rw [show y + d + (w - d) = y + w by omega]; exact Ne.symm h2)
    have := walls_far hw₁ hw₂ (by omega)
    omega
  refine ⟨?_, fun he => ?_⟩
  · by_contra hc
    push Not at hc
    exact key hc.1 hc.2
  · by_contra hc
    exact key hc (by rwa [he])

/-- **Neighboring points.** Points less than `D` apart lie in the same cell or in consecutive cells, where the last
cell is followed by the first one. -/
theorem near {y δ : ℕ} (hδ : δ < D) :
    cellOf L D (y + δ) = cellOf L D y ∨ cellOf L D (y + δ) = cellOf L D y + 1 ∨
      (cellOf L D y = nC L D - 1 ∧ cellOf L D (y + δ) = 0) := by
  by_cases h0 : cellOf L D (y + δ) = cellOf L D y
  · exact .inl h0
  obtain ⟨t, ht, ht', hwt⟩ := exists_wall h0
  -- no other wall in the interval
  have hb : cellOf L D t = cellOf L D y := by
    by_contra hc
    obtain ⟨t₁, ht₁₀, ht₁, hw₁⟩ := exists_wall (y := y) (d := t - y) (by rwa [Nat.add_sub_cancel' ht])
    have := walls_far hw₁ hwt (by omega)
    omega
  have ha : cellOf L D (y + δ) = cellOf L D (t + 1) := by
    by_contra hc
    obtain ⟨t₂, ht₂, ht₂', hw₂⟩ := exists_wall (y := t + 1) (d := y + δ - (t + 1))
      (by rwa [Nat.add_sub_cancel' (by omega)])
    have := walls_far hwt hw₂ (by omega)
    omega
  rcases wall_cases hwt with ⟨-, h1, h2⟩ | ⟨k, -, -, -, h1, h2⟩
  · exact .inr (.inr ⟨by rw [← hb, h1], by rw [ha, h2]⟩)
  · exact .inr (.inl (by rw [ha, h1, ← h2, hb]))

end Mesh
end Exec
end GibbsDepth
