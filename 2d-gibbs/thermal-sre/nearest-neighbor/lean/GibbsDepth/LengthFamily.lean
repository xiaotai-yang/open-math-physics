import GibbsDepth.CorridorOrder
import GibbsDepth.CorridorLinked
import GibbsDepth.DiskLinked

/-!
# Families of lengths for the disks of the mesh

The two passes of the assembly use only a few inequalities between the lengths of the mesh. `LengthFamily`
collects them for a choice of all lengths of a disk as functions of `y = 1 + β J` and of the cell size `s`. The
number `e` is the exponent in the bound `log r ≤ C y² (log s)^e` for the radius `r` of a disk. With
`log s ~ y` this gives `log r = O(y^(2 + e))`.

* `LengthFamily.scales`: the conditions `MeshData.DiskScale` for the first pass and `SeamScales.OrderScales`
  for the second pass.
* `LengthFamily.exists_meshData`: a mesh with these disks and with a pitch between `1000 r` and `10^8 r`.
* `oneRing`: the lengths of `MeshScales.lean` for one ring, with `e = 2`.
-/

noncomputable section
open Finset

namespace GibbsDepth
open MeshData SeamScales

/-- **A family of lengths for the disks.** For `y ≥ 1` and cells with `log s ≥ C₀ y` it gives the lengths of a
disk of radius `radius y s`. The constant `Cs` bounds the lengths of the seams. -/
structure LengthFamily (ρ₀ e : ℕ) where
  /-- The threshold for `log s / y`. -/
  C₀ : ℝ
  one_le_C₀ : 1 ≤ C₀
  /-- The constant in the lengths of the seams. -/
  Cs : ℕ
  /-- The radius of a disk. -/
  radius : ℝ → ℕ → ℕ
  /-- All lengths of a disk. -/
  lengths : ∀ {L : ℕ} (y : ℝ) (G : Scales L ρ₀), 1 ≤ y → C₀ * y ≤ Real.log G.s → G.M = 10000 →
    100 * radius y G.s ≤ L → DiskLengths G
  lengths_r : ∀ {L : ℕ} (y : ℝ) (G : Scales L ρ₀) (hy : 1 ≤ y) (hs : C₀ * y ≤ Real.log G.s)
    (hM : G.M = 10000) (hL : 100 * radius y G.s ≤ L), (lengths y G hy hs hM hL).r = radius y G.s
  le_radius : ∀ (y : ℝ) (s : ℕ), 1 ≤ y → C₀ * y ≤ Real.log s → 10 ^ 12 * s ≤ radius y s
  /-- The size of the radius. -/
  log_radius : ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : ℝ) (s : ℕ), 1 ≤ y → C₀ * y ≤ Real.log s →
    Real.log (radius y s) ≤ C * (y ^ 2 * Real.log s ^ e)
  scales : ∀ {L : ℕ} [NeZero L] {b : ℝ} (G : Scales L ρ₀) (hy : 1 ≤ 1 + b)
    (hs : C₀ * (1 + b) ≤ Real.log G.s) (hM : G.M = 10000) (hL : 100 * radius (1 + b) G.s ≤ L)
    (A : MeshData G), A.toDiskLengths = lengths (1 + b) G hy hs hM hL →
      A.m ≤ 10 ^ 8 * radius (1 + b) G.s → A.DiskScale ∧ ∃ t : SeamScales A, t.OrderScales 1 b Cs

namespace LengthFamily

/-- **The mesh with the given disks.** Its pitch lies between `1000 r` and `10^8 r`. -/
theorem exists_meshData {ρ₀ e : ℕ} (F : LengthFamily ρ₀ e) {L : ℕ} (y : ℝ) (G : Scales L ρ₀) (hy : 1 ≤ y)
    (hs : F.C₀ * y ≤ Real.log G.s) (hM : G.M = 10000) (hL : 10 ^ 8 * F.radius y G.s ≤ L) : ∃ A : MeshData G,
      A.toDiskLengths = F.lengths y G hy hs hM (le_trans (Nat.mul_le_mul_right _ (by norm_num)) hL) ∧
      1000 * F.radius y G.s ≤ A.m ∧ A.m ≤ 10 ^ 8 * F.radius y G.s := by
  have h0 := F.le_radius y G.s hy hs
  obtain ⟨j, h1, h2, h3⟩ := LengthConsts.exists_level G hM (r := F.radius y G.s) (by omega) hL
  have h4 : 100 * F.radius y G.s ≤ L := le_trans (Nat.mul_le_mul_right _ (by norm_num)) hL
  exact ⟨{ toDiskLengths := F.lengths y G hy hs hM h4
           im := j
           im_lt := h1
           scale_m := by rw [F.lengths_r]; exact h2 }, rfl, h2, h3⟩

end LengthFamily

/-- **The lengths for one ring**, from `MeshScales.lean`. -/
theorem exists_oneRing (ρ₀ : ℕ) (K : LengthConsts) : ∃ F : LengthFamily ρ₀ 2,
    ∀ {L : ℕ} (y : ℝ) (G : Scales L ρ₀) (hy : 1 ≤ y) (hs : F.C₀ * y ≤ Real.log G.s) (hM : G.M = 10000)
      (hL : 100 * F.radius y G.s ≤ L), ∃ (hG : K.Good y G.s ρ₀) (hL' : 100 * K.ringRadius y G.s ≤ L),
        F.lengths y G hy hs hM hL = K.diskLengths y G hG hM hL' := by
  obtain ⟨C₁, hC₁, h₁⟩ := K.exists_good ρ₀
  obtain ⟨C₂, hC₂, h₂⟩ := K.exists_log_ringRadius_le
  obtain ⟨C₃, hC₃, h₃⟩ := K.exists_diskScale
  obtain ⟨C₄, hC₄, h₄⟩ := exists_orderScales K 1
  have use : ∀ {C y z : ℝ}, 1 ≤ y → C ≤ C₁ + C₃ + C₄ + 1000 → (C₁ + C₃ + C₄ + 1000) * y ≤ z → C * y ≤ z :=
    fun hy h hz => (mul_le_mul_of_nonneg_right h (by linarith)).trans hz
  have good : ∀ (y : ℝ) (s : ℕ), 1 ≤ y → (C₁ + C₃ + C₄ + 1000) * y ≤ Real.log s → K.Good y s ρ₀ :=
    fun y s hy hs => h₁ hy (use hy (by linarith) hs)
  refine ⟨{
    C₀ := C₁ + C₃ + C₄ + 1000
    one_le_C₀ := by linarith
    Cs := 10000 * (1 * 8)
    radius := K.ringRadius
    lengths := fun y G hy hs hM hL => K.diskLengths y G (good y G.s hy hs) hM hL
    lengths_r := fun _ _ _ _ _ _ => rfl
    le_radius := fun y s hy hs => ?_
    log_radius := ⟨C₂, hC₂, fun y s hy hs => (h₂ (good y s hy hs)).2⟩
    scales := fun {L _ b} G hy hs hM hL A hA hm => ?_ },
    fun y G hy hs hM hL => ⟨good y G.s hy hs, hL, rfl⟩⟩
  · have r0 := (h₂ (good y s hy hs)).1
    have e : K.ringRadius y s = 10 ^ 12 * s * K.endWidth y s := by
      simp only [LengthConsts.ringRadius, LengthConsts.margin]; ring
    rw [e] at r0 ⊢
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left r0)
  · have hG := good (1 + b) G.s hy hs
    have hs₀ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
    have hs₁ : 2000000 ≤ G.s := by
      have h5 : (1000 : ℝ) * (1 + b) ≤ Real.log G.s := use hy (by linarith) hs
      have h6 : Real.exp 1000 ≤ G.s := by rw [← Real.le_log_iff_exp_le hs₀]; linarith
      have h7 : (2000000 : ℝ) ≤ Real.exp 1000 := by
        have h8 := Real.pow_div_factorial_le_exp (1000 : ℝ) (by norm_num) 3
        norm_num [Nat.factorial] at h8 ⊢
        linarith
      exact_mod_cast h7.trans h6
    obtain ⟨t, -, -, -, ht⟩ := SeamScales.exists_tight_of_lengths K hG hM hL hA (c₁ := 1) (c₂ := 8) le_rfl
      (by norm_num) le_rfl hs₁ (by omega)
    exact ⟨h₃ hG hM hL (use hy (by linarith) hs) A hA, t, h₄ hG hM hL (use hy (by linarith) hs) hA hm ht⟩

end GibbsDepth
