import GibbsDepth.MeshTheorem
import LocalExpectations.UniformSecondPass

/-!
# The two passes at a fixed temperature

This file proves `UniformPassesAt q R b` for spins of dimension `q ≥ 2`, every range `R` and every `b ≥ 0`. At
a fixed temperature the oriented amplitude of every interaction has the two passes of cuts, with bounds that
do not depend on the size of the torus. The parts are `exists_uniformFirstPass` and
`exists_uniformSecondPass`. The remaining steps are the following.
* `exists_ringComparison`: the comparison of pressures for one ring, with a loss small enough for the accuracy
  `10⁻³⁰` of the first pass.
* `exists_uniformMesh`: the cell size `s` and the number `m`. The pitch of the mesh is the side of a tile,
  which varies with the size of the torus by a bounded factor. The number `m` is an upper bound for the pitch,
  and the square of the pitch is at least `m`. So the second pass has the accuracy `m^(-a)` if its accuracy in
  terms of the pitch is the power `2 a`.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
namespace UniformPassesAux
open MeshData MeshTransport SeamScales UniformFirstPass UniformSecondPass

/-- **The comparison of pressures for one ring**, with the loss that the first pass needs for the accuracy
`10⁻³⁰`. -/
theorem exists_ringComparison (q r₀ : ℕ) [NeZero q] : ∃ (F : LengthFamily r₀ 2) (p : ℕ) (C : ℝ),
    ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀) (A : MeshData G)
      (hy : 1 ≤ 1 + b) (hs : F.C₀ * (1 + b) ≤ Real.log G.s) (hM : G.M = 10000)
      (hL : 100 * F.radius (1 + b) G.s ≤ L), C * (1 + b) ≤ Real.log G.s →
        A.toDiskLengths = F.lengths (1 + b) G hy hs hM hL →
          RingComparison A H p (1 / 10 ^ 30 / (8 * 10 ^ 4)) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 13 ≤ a := ⟨13, le_rfl⟩
  obtain ⟨Ch, Cw, h1, h2, h⟩ := exists_mesh_comparison r₀ q (a := a) (by omega)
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
  have h6 : 2 / (G.s : ℝ) ^ a ≤ 1 / 10 ^ 30 / (8 * 10 ^ 4) := by
    calc 2 / (G.s : ℝ) ^ a ≤ 2 / (G.s : ℝ) ^ 13 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by linarith) ha)
      _ ≤ 2 / 1000 ^ 13 := by gcongr
      _ ≤ _ := by norm_num
  exact h5.mono (Z' := (A.dsk v).disk \ (A.dsk v).deep) Subset.rfl
    (pow_le_pow_right₀ hr (by omega : 2 ≤ a)) h6

/-- **The cell size and the mesh at a fixed temperature.** The numbers `s` and `m` are fixed. For every large
torus there is a mesh with a pitch of at most `m`, whose square is at least `m`. -/
theorem exists_uniformMesh {r₀ e : ℕ} (F : LengthFamily r₀ e) (a : ℕ) (C₀ : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ s m L₀ : ℕ, 2 ≤ m ∧ (a : ℝ) * Real.log m ≤ (s : ℝ) ^ (1 / 8 : ℝ) ∧ C₀ * (1 + b) ≤ Real.log s ∧
      ∀ L : ℕ, L₀ ≤ L → ∃ (G : Scales L r₀) (A : MeshData G) (hy : 1 ≤ 1 + b)
        (hs : F.C₀ * (1 + b) ≤ Real.log G.s) (hM : G.M = 10000) (hL : 100 * F.radius (1 + b) G.s ≤ L),
          G.s = s ∧ A.toDiskLengths = F.lengths (1 + b) G hy hs hM hL ∧
            A.m ≤ 10 ^ 8 * F.radius (1 + b) G.s ∧ A.m ≤ m ∧ m ≤ A.m ^ 2 := by
  obtain ⟨C, s, key⟩ := InitialFromPasses.exists_sizes F a (|C₀| + 1000 * (r₀ + 1)) one_pos
  have hy : 1 ≤ 1 + b := by linarith
  obtain ⟨g, h1, h2, -, h3⟩ := key (1 + b) hy
  have h0 := le_abs_self C₀
  have h0' := abs_nonneg C₀
  have hr0 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  set σ := s (1 + b) with hσ
  set r := F.radius (1 + b) σ with hr
  have hlog : 1000 * ((r₀ : ℝ) + 1) ≤ Real.log σ := by nlinarith
  have hσ0 : (0 : ℝ) < σ := by
    by_contra h
    have h5 := Real.log_nonpos (Nat.cast_nonneg σ) (by linarith)
    linarith
  have hσ1 : 1000 * (r₀ + 1) ≤ σ := by
    have h5 := Real.log_le_sub_one_of_pos hσ0
    exact_mod_cast (by push_cast; linarith : ((1000 * (r₀ + 1) : ℕ) : ℝ) ≤ σ)
  refine ⟨σ, 10 ^ 8 * r, 10 ^ 8 * r, by omega, ?_, ?_, fun L hL => ?_⟩
  · rw [min_self, one_mul] at h3
    have e8 : Real.exp (Real.log σ / 8) = (σ : ℝ) ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hσ0]; congr 1; ring
    rw [← e8]; linarith
  · nlinarith
  · obtain ⟨G, hM, hGs⟩ : ∃ G : Scales L r₀, G.M = 10000 ∧ G.s = σ :=
      ⟨Scales.ofSize le_rfl hσ1 (by omega), rfl, rfl⟩
    have hs : F.C₀ * (1 + b) ≤ Real.log G.s := by rw [hGs]; exact g
    have hL' : 10 ^ 8 * F.radius (1 + b) G.s ≤ L := by rw [hGs]; exact hL
    obtain ⟨A, hA, hA1, hA2⟩ := F.exists_meshData (1 + b) G hy hs hM hL'
    refine ⟨G, A, hy, hs, hM, _, hGs, hA, hA2, by rw [hGs] at hA2; exact hA2, ?_⟩
    rw [hGs] at hA1
    nlinarith

/-- Bounds with a larger number. -/
theorem _root_.LocalExpectations.PassBounds.mono {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Type*}
    [Fintype I] {δ Λ : ℝ} {c : ℕ} {P : CutPass V q I δ Λ c} {B B' : ℝ} (h : PassBounds P B) (hB : 1 ≤ B)
    (hBB : B ≤ B') : PassBounds P B' :=
  ⟨h.isUnit_K, fun i => (h.norm_K i).trans hBB, fun i => (h.norm_inv_K i).trans hBB,
    fun i => (h.norm_S i).trans hBB, fun i => (OrderOnSpins.smul_mono_left PosSemidef.one
      (inv_anti₀ (by linarith) hBB)).trans (h.S_ge i)⟩

section Diameter
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G}

/-- The disk and the zone of its cut have a small diameter. -/
theorem diamLE_disk (v : Vtx A.n) : DiamLE (A.bandW v ∪ (A.dsk v).disk) (10 * A.m) := by
  have h₀ := A.sizes
  have h₁ := A.toDiskLengths.scales
  have h₂ : A.bandW v ∪ (A.dsk v).disk ⊆ A.vtxBall v (2 * A.r) := union_subset
    ((A.bandW_subset_vtxBall v).trans (vtxBall_mono (by omega)))
    fun x hx => mem_vtxBall.mpr (rho_le_of_mem hx)
  exact fun x hx y hy => (A.vtxBall_diamLE v _ x (h₂ hx) y (h₂ hy)).trans (by omega)

/-- The corridor and the bands of an edge have a small diameter. -/
theorem diamLE_corr (e : Edg A.n) : DiamLE (A.band e ∪ A.corr e) (10 * A.m) := fun x hx y hy => by
  have h₀ := A.sizes
  have h₁ := supDist_of_mem_around (side2_mem_around e)
  have h₂ : supDist (A.sq x) (A.sq y) ≤ 1 := by
    rcases sq_of_mem_corr ((union_comm _ _).le hx) with h | h <;>
      rcases sq_of_mem_corr ((union_comm _ _).le hy) with h' | h' <;> rw [h, h']
    · rw [supDist_self]; exact Nat.zero_le _
    · exact h₁
    · rw [SeparatedSigns.supDist_comm]; exact h₁
    · rw [supDist_self]; exact Nat.zero_le _
  calc Site.dist x y ≤ (supDist (A.sq x) (A.sq y) + 1) * (2 * (A.m + 1)) := A.dist_le_of_sq x y
    _ ≤ (1 + 1) * (2 * (A.m + 1)) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 10 * A.m := by omega

end Diameter
end UniformPassesAux

open MeshData MeshTransport UniformPassesAux UniformFirstPass UniformSecondPass in
/-- **The two passes exist at every fixed temperature, uniformly in the volume.** This holds for spins of
dimension `q ≥ 2`, every range `R` and every bound `b ≥ 0` of the interaction. -/
theorem uniformPassesAt (q R : ℕ) [NeZero q] (hq : 2 ≤ q) {b : ℝ} (hb : 0 ≤ b) : UniformPassesAt q R b := by
  obtain ⟨F, p, C₃, h₃⟩ := exists_ringComparison q R
  obtain ⟨C₁, hC₁, h₁⟩ := exists_uniformFirstPass R q hq F.Cs p (δ := 1 / 10 ^ 30) (by norm_num) (by norm_num)
  refine ⟨3, p + 6, 1, edgeColors, fun a => ?_⟩
  obtain ⟨C₂, hC₂, h₂⟩ := exists_uniformSecondPass R q hq F.Cs (2 * a) p
  have ha₀ : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hC₃ := abs_nonneg C₃
  obtain ⟨s, m, L₀, hm, hms, hs, mesh⟩ := exists_uniformMesh F a (C₁ + C₂ + |C₃| + a) hb
  obtain ⟨N₁, B₁, hB₁, h₁⟩ := h₁ m b hb
  obtain ⟨N₂, B₂, hB₂, h₂⟩ := h₂ m b hb
  have use : ∀ {C : ℝ}, C ≤ C₁ + C₂ + |C₃| + a → C * (1 + b) ≤ Real.log s := fun h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  refine ⟨s, m, L₀, N₁, N₂, max B₁ B₂, hm, hms, use (by linarith), le_max_of_le_left hB₁, ?_⟩
  intro L _ H hL ρ hρ
  obtain ⟨G, A, hy, hsG, hM, hL', hGs, hA, hAm', hAm, hmA⟩ := mesh L hL
  rw [← hGs] at use
  obtain ⟨hD, t, ht⟩ := F.scales G hy hsG hM hL' A hA hAm'
  have hAm₀ : (A.m : ℝ) ≤ m := by exact_mod_cast hAm
  have hAm₁ : (0 : ℝ) < A.m := by
    have := A.sizes
    exact_mod_cast (by omega : 0 < A.m)
  have hmA' : (m : ℝ) ≤ (A.m : ℝ) ^ 2 := by exact_mod_cast hmA
  have hm₀ : (0 : ℝ) < m := by linarith
  have hρ' : 10 * A.m ≤ ρ := (Nat.mul_le_mul_left _ hAm).trans hρ
  obtain ⟨D, cfg, hP, hb₁, hne, hcard, hterm⟩ := h₁ H t hAm hM (use (by linarith)) hD ht
    (h₃ H G A hy hsG hM hL' (use (by linarith [le_abs_self C₃])) hA) (Λ := (m : ℝ) ^ 3)
    (pow_le_pow_left₀ hAm₁.le hAm₀ 3) ρ hρ'
  obtain ⟨C, P₁, P₂, hb₂, hreg, hP₁, hP₂, hS, hloc⟩ := h₂ H t hAm hM (use (by linarith)) hD ht D cfg hP hne
    hρ' (δ := 1 / (m : ℝ) ^ a) (Λ := (m : ℝ) ^ (p + 6))
    (by rw [pow_mul]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hm₀.le hmA' a))
    (pow_le_pow_left₀ hAm₁.le hAm₀ _)
  have hB₁' : (max B₁ B₂)⁻¹ ≤ B₁⁻¹ := inv_anti₀ (by linarith) (le_max_left _ _)
  have hB₂' : (max B₁ B₂)⁻¹ ≤ B₂⁻¹ := inv_anti₀ (by linarith) (le_max_right _ _)
  have hone : (1 : Op (Site L) q).PosSemidef := PosSemidef.one
  rw [← hGs]
  refine ⟨G, A.n, inferInstance, A.sq,
    { D := D
      C := C
      bounds₁ := hb₁.mono hB₁ (le_max_left _ _)
      bounds₂ := fun exc ξ => (hb₂ exc ξ).mono hB₂ (le_max_right _ _)
      nonempty_Ξ := hne
      card_Ξ := hcard
      term_ge := fun v ξ => (OrderOnSpins.smul_mono_left hone hB₁').trans (hterm v ξ)
      P₁ := P₁
      P₂ := P₂
      P₁_ge := fun exc ξ e j => (OrderOnSpins.smul_mono_left hone hB₂').trans (hP₁ exc ξ e j).1
      P₂_ge := fun exc ξ e j => (OrderOnSpins.smul_mono_left hone hB₂').trans (hP₂ exc ξ e j).1
      supp_P₁ := fun exc ξ e j => by
        rw [(hreg exc ξ e).1, (hreg exc ξ e).2]; exact (hP₁ exc ξ e j).2
      supp_P₂ := fun exc ξ e j => by
        rw [(hreg exc ξ e).1, (hreg exc ξ e).2]; exact (hP₂ exc ξ e j).2
      S_eq₂ := hS
      local_region := fun exc ξ exc' ξ' e h h' =>
        ⟨(hreg exc ξ ⟨e, h⟩).1.trans (hreg exc' ξ' ⟨e, h'⟩).1.symm,
          (hreg exc ξ ⟨e, h⟩).2.trans (hreg exc' ξ' ⟨e, h'⟩).2.symm⟩
      local_data := hloc
      diam_region₁ := fun v => by
        rw [hP.zone, hP.inside]
        exact fun x hx y hy => (diamLE_disk v x hx y hy).trans hρ'
      diam_region₂ := fun exc ξ e => by
        rw [(hreg exc ξ e).1, (hreg exc ξ e).2]
        exact fun x hx y hy => (diamLE_corr e.1 x hx y hy).trans hρ' },
    hM, rfl, by have := A.sizes; omega, hP.amp, fun x y => ?_⟩
  refine (A.dist_le_of_sq x y).trans (Nat.mul_le_mul_left _ ?_)
  have := A.sizes
  omega

end LocalExpectations
