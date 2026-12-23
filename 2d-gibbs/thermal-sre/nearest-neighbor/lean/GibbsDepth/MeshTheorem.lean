import GibbsDepth.SecondPass
import GibbsDepth.InitialFromPasses
import GibbsDepth.RingPressure

/-!
# The initial ensemble from a comparison of pressures at the disks

This file combines the first pass (`FirstPass.lean`) and the second pass (`SecondPass.lean`) to `MeshPasses`.
The only input is the comparison of pressures at the disks, `DiskComparison`, for some family of lengths.

* `meshPasses_of_comparison`: the two passes of cuts on the mesh, for any family of lengths with the
  comparison of pressures. The exponent of the family is `e`, and the final exponent is `2 + e`.

For one ring, `RingPressure.lean` proves the comparison of pressures for a family with `e = 2`. So the
following results have no open hypotheses:
* `meshPasses`: the two passes with one ring.
* `initialEnsemble_four`: Theorem 2 with the exponent `4` instead of `3`, for `q ≥ 2`.
* `block_diameter_four`: Corollary 1 with the exponent `4` instead of `3`: the Gibbs state is a mixture of
  states prepared by three layers of block gates of diameter `C min {L, exp (C (1 + β J)⁴) + R}`.

The exponent `4` comes from the openings of the ring, which are found by direct trials. The paper uses two
rings and gets the exponent `3`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Assembly MeshData MeshTransport

/-- **The comparison of pressures at the disks**, for a family `F` of lengths, with the small loss that the
first pass needs. The fields of the replacements have norm at most `r^p`. This is the only statement about
rings that is used for the initial ensemble. -/
def DiskComparison {r₀ e : ℕ} (F : LengthFamily r₀ e) (q p : ℕ) : Prop :=
  ∃ C : ℝ, ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀) (A : MeshData G)
    (hy : 1 ≤ 1 + b) (hs : F.C₀ * (1 + b) ≤ Real.log G.s) (hM : G.M = 10000)
    (hL : 100 * F.radius (1 + b) G.s ≤ L), C * (1 + b) ≤ Real.log G.s →
      A.toDiskLengths = F.lengths (1 + b) G hy hs hM hL →
        RingComparison A H p (1 / 10 ^ 8 / (8 * 10 ^ 4))

/-- **The two passes on the mesh exist**, for every family of lengths with the comparison of pressures at the
disks, for spins of dimension `q ≥ 2`. -/
theorem meshPasses_of_comparison {q r₀ e p : ℕ} [NeZero q] (hq : 2 ≤ q) {F : LengthFamily r₀ e}
    (hF : DiskComparison F q p) : MeshPasses q r₀ e := by
  obtain ⟨C₃, h₃⟩ := hF
  obtain ⟨C₁, hC₁, h₁⟩ := exists_firstPass r₀ q hq F.Cs p (δ := 1 / 10 ^ 8) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_secondPass r₀ q hq F.Cs (2 * 3 + 3) p
  refine ⟨F, 3, p + 6, 1, edgeColors, C₁ + C₂ + |C₃|, ?_⟩
  intro L _ b H G A hy hs hM hL hs' hA hm ρ hρ
  have h₀ := abs_nonneg C₃
  have use : ∀ {C : ℝ}, C ≤ C₁ + C₂ + |C₃| → C * (1 + b) ≤ Real.log G.s := fun h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs'
  obtain ⟨hD, t, ht⟩ := F.scales G hy hs hM hL A hA hm
  obtain ⟨D, cfg, hP⟩ := h₁ H t hM (use (by linarith)) hD ht
    (h₃ H G A hy hs hM hL (use (by linarith [le_abs_self C₃])) hA) ρ hρ
  exact ⟨D, hP.amp, fun exc ξ => h₂ H t hM (use (by linarith)) hD ht D cfg hP hρ exc ξ⟩

/-! ### One ring -/

/-- **The comparison of pressures for one ring**, for a family of lengths with `e = 2`. -/
theorem exists_diskComparison_oneRing (q r₀ : ℕ) [NeZero q] :
    ∃ (F : LengthFamily r₀ 2) (p : ℕ), DiskComparison F q p := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 9 ≤ a := ⟨9, le_rfl⟩
  obtain ⟨Ch, Cw, h1, h2, h⟩ := exists_mesh_comparison r₀ q ha
  have h3 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  obtain ⟨K, hK, e1, e2, e3⟩ : ∃ K : LengthConsts, K.a = a ∧ Ch ≤ K.Ch ∧ Cw ≤ K.Cw ∧
      12 * ((r₀ : ℝ) + 1) ≤ K.Cv :=
    ⟨⟨a, Ch, Cw, 12 * ((r₀ : ℝ) + 1), h1, h2, by linarith⟩, rfl, le_rfl, le_rfl, le_rfl⟩
  obtain ⟨C, hC, h⟩ := h K hK e1 e2 e3
  obtain ⟨F, hF⟩ := exists_oneRing r₀ K
  refine ⟨F, 12 * (a + 9), C + 100, ?_⟩
  intro L _ b H G A hy hs hM hL hs' hA v
  obtain ⟨hG, hL', e4⟩ := hF (1 + b) G hy hs hM hL
  have h4 := h H hG hM hL' (A.center v) (A.isEdge_start v.1) (A.isEdge_start v.2)
    ((mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs')
  rw [← e4, ← hA] at h4
  have h5 : PressureComparison ((A.dsk v).disk \ (A.dsk v).deep) ((A.dsk v).diskHam H)
      (fun ξ : (A.dsk v).Repl q ((A.r : ℝ) ^ (12 * (a + 9))) => (A.dsk v).openedHam H ξ.1.1 ξ.1.2)
      ((A.r : ℝ) ^ a) (2 / (G.s : ℝ) ^ a) := h4
  clear h4
  have hs₀ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
  have hr : (1 : ℝ) ≤ A.r := by
    have := A.toDiskLengths.scales
    have := A.band_lengths
    exact_mod_cast (by omega : 1 ≤ A.r)
  have hs₁ : (1000 : ℝ) ≤ G.s := by exact_mod_cast (by have := G.hs; omega : 1000 ≤ G.s)
  have h6 : 2 / (G.s : ℝ) ^ a ≤ 1 / 10 ^ 8 / (8 * 10 ^ 4) := by
    calc 2 / (G.s : ℝ) ^ a ≤ 2 / (G.s : ℝ) ^ 9 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by linarith) ha)
      _ ≤ 2 / 1000 ^ 9 := by gcongr
      _ ≤ _ := by norm_num
  have h7 := h5.mono (Z' := (A.dsk v).disk \ (A.dsk v).deep) Subset.rfl
    (pow_le_pow_right₀ hr (by omega : 2 ≤ a)) h6
  exact h7

/-- **The two passes on the mesh with one ring**, for spins of dimension `q ≥ 2` and any range `r₀`. -/
theorem meshPasses (q r₀ : ℕ) [NeZero q] (hq : 2 ≤ q) : MeshPasses q r₀ 2 := by
  obtain ⟨F, p, h⟩ := exists_diskComparison_oneRing q r₀
  exact meshPasses_of_comparison hq h

/-- **Theorem 2 with the exponent `4`**, for spins of dimension `q ≥ 2`. -/
theorem initialEnsemble_four (q r₀ : ℕ) [NeZero q] (hq : 2 ≤ q) : InitialEnsemble q r₀ 4 := by
  have h : InitialEnsemble q r₀ (2 + 2) := initialEnsemble_of_passes (meshPasses q r₀ hq)
  rwa [show 2 + 2 = 4 from rfl] at h

/-- **Corollary 1 with the exponent `4`**, without open hypotheses. -/
theorem block_diameter_four (q r₀ : ℕ) [NeZero q] : BlockDiameterTheorem q r₀ 4 := by
  have h : BlockDiameterTheorem q r₀ (2 + 2) := blockDiameter_of_passes fun hq => meshPasses q r₀ hq
  rwa [show 2 + 2 = 4 from rfl] at h

end GibbsDepth
