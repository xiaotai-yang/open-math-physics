import GibbsDepth.MeshTheorem
import LocalExpectations.PassFamily
import LocalExpectations.UniformSecondPass

/-!
# The two passes at a fixed temperature

This file proves `LocalPassesAt q R b` and `UniformPassesAt q R b` for spins of dimension `q ≥ 2`, every range
`R` and every `b ≥ 0`. At a fixed temperature the oriented amplitude of every interaction has the two passes
of cuts, with bounds that do not depend on the size of the torus. There is one mesh for all interactions on a
torus, and the matrices of the passes are local functions of the interaction and of the replacements. The
parts are `exists_uniformFirstPass_sized` and `exists_uniformSecondPass_sized`. The remaining steps are the
following.
* `exists_ringComparison`: the comparison of pressures for one ring, with a loss small enough for the accuracy
  `10⁻³⁰` of the first pass.
* `exists_uniformMesh_sized`: the cell size `s` and the number `m`. The pitch of the mesh is the side of a
  tile, which varies with the size of the torus by a bounded factor. The number `m` is an upper bound for the
  pitch, and the square of the pitch is at least `m`. So the second pass has the accuracy `m^(-a)` if its
  accuracy in terms of the pitch is the power `2 a`.
* `diamLE_disk`, `diamLE_corr`, `diamLE_edgeSet`: the diameters of the regions.
* `exists_passes_sized`: the passes with explicit bounds for all numbers. The temperature is a variable here.
  PassesSized.lean states this result as `LocalPassesSized`.

**Main results**
* `localPassesAt`: the family of the passes of all interactions, with local data.
* `uniformPassesAt`: the passes of one interaction, with uniform bounds.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
namespace UniformPassesAux
open MeshData MeshTransport SeamScales UniformFirstPass UniformSecondPass UniformLocality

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

/-- **The cell size and the mesh as functions of the temperature.** The logarithm of the number `m` is at most
a multiple of `(1 + b)^(2 + e)`. For every torus of side at least `m` there is a mesh with a pitch of at most
`m`, whose square is at least `m`. -/
theorem exists_uniformMesh_sized {r₀ e : ℕ} (F : LengthFamily r₀ e) (a : ℕ) (C₀ : ℝ) :
    ∃ C : ℝ, ∀ {b : ℝ}, 0 ≤ b → ∃ s m : ℕ, (Real.log m ≤ C * (1 + b) ^ (2 + e) ∧ s ≤ m) ∧ 2 ≤ m ∧
      (a : ℝ) * Real.log m ≤ (s : ℝ) ^ (1 / 8 : ℝ) ∧ C₀ * (1 + b) ≤ Real.log s ∧
      ∀ L : ℕ, m ≤ L → ∃ (G : Scales L r₀) (A : MeshData G) (hy : 1 ≤ 1 + b)
        (hs : F.C₀ * (1 + b) ≤ Real.log G.s) (hM : G.M = 10000) (hL : 100 * F.radius (1 + b) G.s ≤ L),
          G.s = s ∧ A.toDiskLengths = F.lengths (1 + b) G hy hs hM hL ∧
            A.m ≤ 10 ^ 8 * F.radius (1 + b) G.s ∧ A.m ≤ m ∧ m ≤ A.m ^ 2 := by
  obtain ⟨C, s, key⟩ := InitialFromPasses.exists_sizes F a (|C₀| + 1000 * (r₀ + 1)) one_pos
  refine ⟨C, fun {b} hb => ?_⟩
  have hy : 1 ≤ 1 + b := by linarith
  obtain ⟨g, h1, h2, h4, h3⟩ := key (1 + b) hy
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
  refine ⟨σ, 10 ^ 8 * r, ⟨h4, by omega⟩, by omega, ?_, ?_, fun L hL => ?_⟩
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

/-- **The cell size and the mesh at a fixed temperature.** The numbers `s` and `m` are fixed. For every large
torus there is a mesh with a pitch of at most `m`, whose square is at least `m`. -/
theorem exists_uniformMesh {r₀ e : ℕ} (F : LengthFamily r₀ e) (a : ℕ) (C₀ : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ s m L₀ : ℕ, 2 ≤ m ∧ (a : ℝ) * Real.log m ≤ (s : ℝ) ^ (1 / 8 : ℝ) ∧ C₀ * (1 + b) ≤ Real.log s ∧
      ∀ L : ℕ, L₀ ≤ L → ∃ (G : Scales L r₀) (A : MeshData G) (hy : 1 ≤ 1 + b)
        (hs : F.C₀ * (1 + b) ≤ Real.log G.s) (hM : G.M = 10000) (hL : 100 * F.radius (1 + b) G.s ≤ L),
          G.s = s ∧ A.toDiskLengths = F.lengths (1 + b) G hy hs hM hL ∧
            A.m ≤ 10 ^ 8 * F.radius (1 + b) G.s ∧ A.m ≤ m ∧ m ≤ A.m ^ 2 := by
  obtain ⟨C, h⟩ := exists_uniformMesh_sized F a C₀
  obtain ⟨s, m, -, h⟩ := h hb
  exact ⟨s, m, m, h⟩

/-- **The size of the bounds of the passes** in terms of the pitch. -/
theorem exp_unit_le {C b x : ℝ} {s m : ℕ} (hs : 4 * C * (1 + b) ≤ Real.log s) (hsm : s ≤ m) (hm : 1 ≤ m)
    (hx : x ≤ Real.exp (C * ((1 + b) * ((m : ℝ) + 1) ^ 2))) (hC : 0 ≤ C * (1 + b)) :
    x ≤ Real.exp ((m : ℝ) ^ 4) := by
  refine hx.trans (Real.exp_le_exp.mpr ?_)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 4 * (C * (1 + b)) ≤ m := by
    have h₂ : Real.log s ≤ s := Real.log_le_self (Nat.cast_nonneg s)
    have h₃ : (s : ℝ) ≤ m := by exact_mod_cast hsm
    linarith
  have h₂ : ((m : ℝ) + 1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
  calc C * ((1 + b) * ((m : ℝ) + 1) ^ 2) = C * (1 + b) * ((m : ℝ) + 1) ^ 2 := by ring
    _ ≤ C * (1 + b) * (4 * (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h₂ hC
    _ = 4 * (C * (1 + b)) * (m : ℝ) ^ 2 := by ring
    _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = (m : ℝ) ^ 3 := by ring
    _ ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ hm1 (by norm_num)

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
  exact fun x hx y hy => (A.vtxBall_diamLE v _ x (disk_subset_ball v hx) y (disk_subset_ball v hy)).trans
    (by omega)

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

/-- The squares around the two ends of an edge are close to each other. -/
theorem supDist_le_two {n : ℕ} [NeZero n] (e : Edg n) {Q Q' : Vtx n} (h : Q ∈ around e.1 ∪ around (tip e))
    (h' : Q' ∈ around e.1 ∪ around (tip e)) : supDist Q Q' ≤ 2 := by
  have key : ∀ {Q : Vtx n}, Q ∈ around e.1 ∪ around (tip e) → ∃ i j : ℤ, (0 ≤ i ∧ i ≤ 2) ∧ (0 ≤ j ∧ j ≤ 2) ∧
      Q = tip e - ((i : ZMod n), (j : ZMod n)) := by
    intro Q hQ
    obtain ⟨v, b⟩ := e
    have h2 : (2 : ZMod n) = 1 + 1 := by norm_num
    replace hQ := mem_union.mp hQ
    simp only [around, mem_insert, mem_singleton, tip] at hQ ⊢
    cases b <;> rcases hQ with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl
    · exact ⟨1, 0, by norm_num, by norm_num, by ext <;> simp⟩
    · exact ⟨2, 0, by norm_num, by norm_num, by ext <;> simp [h2]⟩
    · exact ⟨1, 1, by norm_num, by norm_num, by ext <;> simp⟩
    · exact ⟨2, 1, by norm_num, by norm_num, by ext <;> simp [h2]⟩
    · exact ⟨0, 0, by norm_num, by norm_num, by ext <;> simp⟩
    · exact ⟨1, 0, by norm_num, by norm_num, by ext <;> simp⟩
    · exact ⟨0, 1, by norm_num, by norm_num, by ext <;> simp⟩
    · exact ⟨1, 1, by norm_num, by norm_num, by ext <;> simp⟩
    · exact ⟨0, 1, by norm_num, by norm_num, by ext <;> simp⟩
    · exact ⟨1, 1, by norm_num, by norm_num, by ext <;> simp⟩
    · exact ⟨0, 2, by norm_num, by norm_num, by ext <;> simp [h2]⟩
    · exact ⟨1, 2, by norm_num, by norm_num, by ext <;> simp [h2]⟩
    · exact ⟨0, 0, by norm_num, by norm_num, by ext <;> simp⟩
    · exact ⟨1, 0, by norm_num, by norm_num, by ext <;> simp⟩
    · exact ⟨0, 1, by norm_num, by norm_num, by ext <;> simp⟩
    · exact ⟨1, 1, by norm_num, by norm_num, by ext <;> simp⟩
  obtain ⟨i, j, hi, hj, rfl⟩ := key h
  obtain ⟨i', j', hi', hj', rfl⟩ := key h'
  have h₁ : ∀ {i i' : ℤ}, (0 ≤ i ∧ i ≤ 2) → (0 ≤ i' ∧ i' ≤ 2) → ∀ c : ZMod n,
      cyc (c - (i : ZMod n) - (c - (i' : ZMod n))) ≤ 2 := fun {i i'} hi hi' c => by
    have h₂ : c - (i : ZMod n) - (c - (i' : ZMod n)) = ((i' - i : ℤ) : ZMod n) := by push_cast; ring
    rw [h₂]
    exact (GateCalculus.cyc_intCast_le _).trans (by omega)
  exact max_le (h₁ hi hi' _) (h₁ hj hj' _)

/-- The neighborhood of an edge has a small diameter. -/
theorem diamLE_edgeSet (e : Edg A.n) : DiamLE (edgeSet A e) (10 * A.m) := fun x hx y hy => by
  have h₀ := A.sizes
  have h₁ := A.toDiskLengths.scales
  have key : ∀ x ∈ edgeSet A e, A.sq x ∈ around e.1 ∪ around (tip e) := fun x hx => by
    rcases mem_union.mp hx with hx | hx
    · refine mem_union_left _ ?_
      rcases sq_of_mem_corr ((union_comm _ _).le hx) with h | h <;> rw [h]
      exacts [side1_mem_around e, side2_mem_around e]
    · rcases mem_union.mp hx with hx | hx
      · exact mem_union_left _ (sq_mem_around_of_rho_le (mem_vtxBall.mp hx))
      · exact mem_union_right _ (sq_mem_around_of_rho_le (mem_vtxBall.mp hx))
  have h₂ := supDist_le_two e (key x hx) (key y hy)
  calc Site.dist x y ≤ (supDist (A.sq x) (A.sq y) + 1) * (2 * (A.m + 1)) := A.dist_le_of_sq x y
    _ ≤ (2 + 1) * (2 * (A.m + 1)) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 10 * A.m := by omega

end Diameter

section Family
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] [NeZero q] {A : MeshData G} {b : ℝ} {t : SeamScales A}
  {N₁ N₂ p : ℕ} {δ₁ Λ₁ δ₂ Λ₂ : ℝ}

/-- The replacements with the numbers `x`. -/
def choice (F₁ : ∀ H : Interaction L q ρ₀ b, DiskOps t H N₁ δ₁ Λ₁ ((A.r : ℝ) ^ p)) (H : Interaction L q ρ₀ b)
    (x : Vtx A.n → Fin N₁) : Choices A q ((A.r : ℝ) ^ p) :=
  ⟨fun v => (F₁ H).c v (x v), fun v i => (F₁ H).norm_le v (x v) i⟩

end Family

/-- **The two passes exist, uniformly in the volume, with local data and with explicit sizes.** The powers
`h₁`, `h₂` and the numbers of colors do not depend on the temperature. The logarithm of `m` is at most a
multiple of `(1 + b)⁴`. The number of replacements, the number of terms and the bound `B` are at most
`exp (m⁴)`, and every torus of side at least `m` has the passes. -/
theorem exists_passes_sized (q R : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∃ h₁ h₂ c₁ c₂ : ℕ, ∀ a : ℕ, ∃ C : ℝ, ∀ b : ℝ, 0 ≤ b → ∃ (s m N₁ N₂ : ℕ) (B : ℝ), 2 ≤ m ∧
      Real.log m ≤ C * (1 + b) ^ 4 ∧ (N₁ : ℝ) ≤ Real.exp ((m : ℝ) ^ 4) ∧ (N₂ : ℝ) ≤ Real.exp ((m : ℝ) ^ 4) ∧
      B ≤ Real.exp ((m : ℝ) ^ 4) ∧
      (a : ℝ) * Real.log m ≤ (s : ℝ) ^ (1 / 8 : ℝ) ∧ a * (1 + b) ≤ Real.log s ∧ 1 ≤ B ∧
      ∀ (L : ℕ) [NeZero L], m ≤ L → ∀ ρ : ℕ, 10 * m ≤ ρ →
        ∃ (G : Scales L R) (n : ℕ) (_ : NeZero n) (sq : Site L → Vtx n)
          (F : PassFamily q R b sq (1 / 10 ^ 30) ((m : ℝ) ^ h₁) (1 / (m : ℝ) ^ a) ((m : ℝ) ^ h₂)
            (Real.exp (-(s : ℝ) ^ (1 / 8 : ℝ))) c₁ c₂ ρ B N₁ N₂),
          G.M = 10000 ∧ G.s = s ∧ 1600 * 10000 ^ 2 * s ≤ m ∧ 2 ≤ n ∧ (∀ H, (F.P H).D.A = G.tiltAmp H) ∧
            ∀ x y, Site.dist x y ≤ (supDist (sq x) (sq y) + 1) * (4 * m) := by
  obtain ⟨F, p, C₃, h₃⟩ := exists_ringComparison q R
  obtain ⟨C₁, C₁', hC₁, hC₁', h₁⟩ :=
    exists_uniformFirstPass_sized R q hq F.Cs p (δ := 1 / 10 ^ 30) (by norm_num) (by norm_num)
  refine ⟨3, p + 6, 1, edgeColors, fun a => ?_⟩
  obtain ⟨C₂, C₂', hC₂, hC₂', h₂⟩ := exists_uniformSecondPass_sized R q hq F.Cs (2 * a) p
  have ha₀ : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hC₃ := abs_nonneg C₃
  obtain ⟨C, mesh⟩ := exists_uniformMesh_sized F a (C₁ + C₂ + |C₃| + a + 4 * C₁' + 4 * C₂')
  refine ⟨C, fun b hb => ?_⟩
  obtain ⟨s, m, ⟨hmC, hsm⟩, hm, hms, hs, mesh⟩ := mesh hb
  obtain ⟨N₁, B₁, ⟨hN₁', hB₁'⟩, hN₁, hB₁, h₁⟩ := h₁ m b hb
  obtain ⟨N₂, B₂, ⟨hN₂', hB₂'⟩, hB₂, h₂⟩ := h₂ m b hb
  have use : ∀ {C : ℝ}, C ≤ C₁ + C₂ + |C₃| + a + 4 * C₁' + 4 * C₂' → C * (1 + b) ≤ Real.log s := fun h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  have hm1 : 1 ≤ m := by omega
  have size₁ : ∀ {x : ℝ}, x ≤ Real.exp (C₁' * ((1 + b) * ((m : ℝ) + 1) ^ 2)) → x ≤ Real.exp ((m : ℝ) ^ 4) :=
    fun hx => exp_unit_le (use (by linarith)) hsm hm1 hx (mul_nonneg hC₁' (by linarith))
  have size₂ : ∀ {x : ℝ}, x ≤ Real.exp (C₂' * ((1 + b) * ((m : ℝ) + 1) ^ 2)) → x ≤ Real.exp ((m : ℝ) ^ 4) :=
    fun hx => exp_unit_le (use (by linarith)) hsm hm1 hx (mul_nonneg hC₂' (by linarith))
  refine ⟨s, m, N₁, N₂, max B₁ B₂, hm, hmC, size₁ hN₁', size₂ hN₂', max_le (size₁ hB₁') (size₂ hB₂'), hms,
    use (by linarith), le_max_of_le_left hB₁, ?_⟩
  clear size₁ size₂ hN₁' hN₂' hB₁' hB₂' hmC
  intro L _ hL ρ hρ
  obtain ⟨G, A, hy, hsG, hM, hL', hGs, hA, hAm', hAm, hmA⟩ := mesh L hL
  rw [← hGs] at use
  obtain ⟨hD, t, ht⟩ := F.scales G hy hsG hM hL' A hA hAm'
  have hD₀ := hD.reach_le
  have hAm₀ : (A.m : ℝ) ≤ m := by exact_mod_cast hAm
  have hsize := A.sizes
  have hAm₁ : (0 : ℝ) < A.m := by exact_mod_cast (by omega : 0 < A.m)
  have hmA' : (m : ℝ) ≤ (A.m : ℝ) ^ 2 := by exact_mod_cast hmA
  have hm₀ : (0 : ℝ) < m := by linarith
  have hρ' : 10 * A.m ≤ ρ := (Nat.mul_le_mul_left _ hAm).trans hρ
  -- the two families
  obtain ⟨F₁, fresh₁, bounds₁, term₁, loc₁⟩ := h₁ t hAm hM (use (by linarith)) hD ht
    (fun H => h₃ H G A hy hsG hM hL' (use (by linarith [le_abs_self C₃])) hA) (Λ := (m : ℝ) ^ 3)
    (pow_le_pow_left₀ hAm₁.le hAm₀ 3)
  obtain ⟨F₂, P₁, P₂, fresh₂, bounds₂, hP₁, hP₂, hS, loc₂⟩ := h₂ t hAm hM (use (by linarith)) hD ht
    (δ := 1 / (m : ℝ) ^ a) (Λ := (m : ℝ) ^ (p + 6))
    (by rw [pow_mul]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hm₀.le hmA' a))
    (pow_le_pow_left₀ hAm₁.le hAm₀ _)
  have hB₁' : (max B₁ B₂)⁻¹ ≤ B₁⁻¹ := inv_anti₀ (by linarith) (le_max_left _ _)
  have hB₂' : (max B₁ B₂)⁻¹ ≤ B₂⁻¹ := inv_anti₀ (by linarith) (le_max_right _ _)
  have hone : (1 : Op (Site L) q).PosSemidef := PosSemidef.one
  have hB₂₀ : 0 ≤ B₂⁻¹ := inv_nonneg.mpr (by linarith)
  let Pf : Interaction L q R b → UniformPasses q A.sq (1 / 10 ^ 30) ((m : ℝ) ^ 3) (1 / (m : ℝ) ^ a)
      ((m : ℝ) ^ (p + 6)) (Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ))) 1 edgeColors ρ (max B₁ B₂) N₁ N₂ := fun H =>
    { D := (F₁ H).diskPass hD₀ hρ' (fresh₁ H)
      C := fun exc ξ => corridorPass ((F₁ H).isFirstPass hD₀ hρ' (fresh₁ H)) hρ' exc ξ
        (F₂ H exc (choice F₁ H ξ))
        (fun e => (F₂ H exc (choice F₁ H ξ)).separable hB₂₀ (hP₁ H (choice F₁ H ξ) e.1)
          (hP₂ H (choice F₁ H ξ) e.1) (hS H exc (choice F₁ H ξ) e)) (fresh₂ H exc (choice F₁ H ξ))
      bounds₁ := (bounds₁ H).mono hB₁ (le_max_left _ _)
      bounds₂ := fun exc ξ => (bounds₂ H exc (choice F₁ H ξ)).mono hB₂ (le_max_right _ _)
      nonempty_Ξ := fun _ => ⟨(⟨0, hN₁⟩ : Fin N₁)⟩
      card_Ξ := fun _ => (Fintype.card_fin N₁).le
      term_ge := fun v ξ => (OrderOnSpins.smul_mono_left hone hB₁').trans (term₁ H v ξ)
      P₁ := fun _ ξ e => P₁ H (choice F₁ H ξ) e.1
      P₂ := fun _ ξ e => P₂ H (choice F₁ H ξ) e.1
      P₁_ge := fun _ ξ e j => (OrderOnSpins.smul_mono_left hone hB₂').trans (hP₁ H (choice F₁ H ξ) e.1 j).1
      P₂_ge := fun _ ξ e j => (OrderOnSpins.smul_mono_left hone hB₂').trans (hP₂ H (choice F₁ H ξ) e.1 j).1
      supp_P₁ := fun _ ξ e j => (hP₁ H (choice F₁ H ξ) e.1 j).2
      supp_P₂ := fun _ ξ e j => (hP₂ H (choice F₁ H ξ) e.1 j).2
      S_eq₂ := fun exc ξ e => hS H exc (choice F₁ H ξ) e
      local_region := fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩
      local_data := fun exc ξ exc' ξ' e h h' h₁ h₂ => by
        have h₄ : (choice F₁ H ξ).1 e.1 = (choice F₁ H ξ').1 e.1 := congrArg ((F₁ H).c e.1) h₁
        have h₅ : (choice F₁ H ξ).1 (tip e) = (choice F₁ H ξ').1 (tip e) := congrArg ((F₁ H).c (tip e)) h₂
        obtain ⟨-, h₆, h₇, h₈⟩ := loc₂ H H exc exc' _ _ e h h' (fun _ _ => rfl) h₄ h₅
        exact ⟨congrArg Gate.op h₆, h₇, h₈⟩
      diam_region₁ := fun v x hx y hy => (diamLE_disk v x hx y hy).trans hρ'
      diam_region₂ := fun _ _ e x hx y hy => (diamLE_corr e.1 x hx y hy).trans hρ' }
  -- the matrices of the first pass
  have hloc₁ : ∀ (H H' : Interaction L q R b) v, (∀ Z ⊆ A.vtxBall v (2 * A.r), H.term Z = H'.term Z) →
      A.du H v = A.du H' v ∧ A.dg H v = A.dg H' v ∧ ((F₁ H).T v).op = ((F₁ H').T v).op ∧
        ((F₁ H).K v).op = ((F₁ H').K v).op ∧
        (∑ j, ((F₁ H).w v j : ℂ) • diskWeight t H v ((F₁ H).c v j)) =
          ∑ j, ((F₁ H').w v j : ℂ) • diskWeight t H' v ((F₁ H').c v j) ∧ A.dRin H v = A.dRin H' v ∧
        ∀ j, (F₁ H).w v j = (F₁ H').w v j ∧ t.M H v ((F₁ H).c v j) = t.M H' v ((F₁ H').c v j) := by
    intro H H' v h
    have hH : ∀ Z ⊆ A.bandW v ∪ (A.dsk v).disk, H.term Z = H'.term Z := fun Z hZ =>
      h Z (hZ.trans (disk_subset_ball v))
    obtain ⟨hT, hK, hw, hc⟩ := loc₁ H H' v h
    obtain ⟨hu, hg⟩ := du_dg_terms hH hD₀
    refine ⟨hu, hg, congrArg _ hT, congrArg _ hK, sum_congr rfl fun j _ => ?_, dRin_terms hH,
      fun j => ⟨?_, ?_⟩⟩
    · rw [hw, hc, diskWeight_terms hD₀ hH]
    · rw [hw]
    · rw [hc, M_terms hH]
  -- the matrices of the second pass
  have hloc₂ : ∀ (H H' : Interaction L q R b) exc exc' (x x' : Vtx A.n → Fin N₁) (e : Edg A.n)
      (h : e.1 ∉ exc ∧ tip e ∉ exc) (h' : e.1 ∉ exc' ∧ tip e ∉ exc'),
      (∀ Z ⊆ edgeSet A e, H.term Z = H'.term Z) → x e.1 = x' e.1 → x (tip e) = x' (tip e) →
        t.cu H exc (choice F₁ H x).1 e = t.cu H' exc' (choice F₁ H' x').1 e ∧
        t.cg H exc (choice F₁ H x).1 e = t.cg H' exc' (choice F₁ H' x').1 e ∧
        ((F₂ H exc (choice F₁ H x)).T ⟨e, h⟩).op = ((F₂ H' exc' (choice F₁ H' x')).T ⟨e, h'⟩).op ∧
        ((F₂ H exc (choice F₁ H x)).K ⟨e, h⟩).op = ((F₂ H' exc' (choice F₁ H' x')).K ⟨e, h'⟩).op ∧
        (F₂ H exc (choice F₁ H x)).S ⟨e, h⟩ = (F₂ H' exc' (choice F₁ H' x')).S ⟨e, h'⟩ ∧
        t.cRin H exc (choice F₁ H x).1 e = t.cRin H' exc' (choice F₁ H' x').1 e ∧
        P₁ H (choice F₁ H x) e = P₁ H' (choice F₁ H' x') e ∧
        P₂ H (choice F₁ H x) e = P₂ H' (choice F₁ H' x') e := by
    intro H H' exc exc' x x' e h h' hH hx hx'
    have hc₁ := (loc₁ H H' e.1 fun Z hZ => hH Z (hZ.trans
      (subset_union_left.trans subset_union_right))).2.2.2
    have hc₂ := (loc₁ H H' (tip e) fun Z hZ => hH Z (hZ.trans
      (subset_union_right.trans subset_union_right))).2.2.2
    have he₁ : (choice F₁ H x).1 e.1 = (choice F₁ H' x').1 e.1 := by
      change (F₁ H).c e.1 (x e.1) = (F₁ H').c e.1 (x' e.1)
      rw [hc₁, hx]
    have he₂ : (choice F₁ H x).1 (tip e) = (choice F₁ H' x').1 (tip e) := by
      change (F₁ H).c (tip e) (x (tip e)) = (F₁ H').c (tip e) (x' (tip e))
      rw [hc₂, hx']
    have hag : Agree {e.1, tip e} exc' exc (choice F₁ H' x').1 (choice F₁ H x).1 := by
      refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩ <;>
        rcases mem_insert.mp hv with rfl | hv
      exacts [h'.1, by rw [mem_singleton.mp hv]; exact h'.2, h.1, by rw [mem_singleton.mp hv]; exact h.2,
        he₁, by rw [mem_singleton.mp hv]; exact he₂]
    have hH' : ∀ Z ⊆ A.band e ∪ A.corr e, H.term Z = H'.term Z := fun Z hZ =>
      hH Z (hZ.trans subset_union_left)
    obtain ⟨hT, hK, hp₁, hp₂⟩ := loc₂ H H' exc exc' _ _ e h h' hH he₁ he₂
    obtain ⟨hu, hg⟩ := cu_cg_eq hag hH' t
    refine ⟨hu, hg, congrArg _ hT, congrArg _ hK, ?_, cRin_eq hag hH' t, hp₁, hp₂⟩
    rw [hS, hS]
    exact sum_congr rfl fun j _ => by rw [hp₁, hp₂]
  -- the geometry
  have hgeo₂ : ∀ H exc (ξ : ∀ v, (Pf H).D.Ξ v), ((Pf H).C exc ξ).N = (fun e => A.corr e.1) ∧
      ((Pf H).C exc ξ).zone = (fun e => A.band e.1) ∧ ((Pf H).C exc ξ).cone = (fun e => A.corrCone exc e.1) ∧
        ((Pf H).C exc ξ).color = fun e => edgeColor e.1 := fun H exc ξ =>
    corridorPass_geometry ((F₁ H).isFirstPass hD₀ hρ' (fresh₁ H)) hρ' exc ξ (F₂ H exc (choice F₁ H ξ)) _
      (fresh₂ H exc (choice F₁ H ξ))
  have hgeom₂ : ∀ H H' exc (ξ : ∀ v, (Pf H).D.Ξ v) (ξ' : ∀ v, (Pf H').D.Ξ v),
      ((Pf H).C exc ξ).N = ((Pf H').C exc ξ').N ∧ ((Pf H).C exc ξ).zone = ((Pf H').C exc ξ').zone ∧
        ((Pf H).C exc ξ).cone = ((Pf H').C exc ξ').cone ∧
          ((Pf H).C exc ξ).color = ((Pf H').C exc ξ').color := fun H H' exc ξ ξ' => by
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hgeo₂ H exc ξ
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hgeo₂ H' exc ξ'
    exact ⟨a₁.trans b₁.symm, a₂.trans b₂.symm, a₃.trans b₃.symm, a₄.trans b₄.symm⟩
  have hgeom₁ : ∀ H H', (Pf H).D.N = (Pf H').D.N ∧ (Pf H).D.zone = (Pf H').D.zone ∧
      (Pf H).D.cone = (Pf H').D.cone ∧ (Pf H).D.color = (Pf H').D.color ∧ (Pf H).D.used = (Pf H').D.used ∧
        (Pf H).D.x₀ = (Pf H').D.x₀ := fun H H' => by
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := (F₁ H).diskPass_geometry hD₀ hρ' (fresh₁ H)
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := (F₁ H').diskPass_geometry hD₀ hρ' (fresh₁ H')
    exact ⟨a₁.trans b₁.symm, a₂.trans b₂.symm, a₃.trans b₃.symm, a₄.trans b₄.symm, a₅.trans b₅.symm,
      a₆.trans b₆.symm⟩
  rw [← hGs]
  refine ⟨G, A.n, inferInstance, A.sq,
    { P := Pf
      ι := fun _ _ => Equiv.refl (Fin N₁)
      near₁ := fun v => A.vtxBall v (2 * A.r)
      near₂ := edgeSet A
      diam_near₁ := fun v x hx y hy => (A.vtxBall_diamLE v _ x hx y hy).trans (by omega)
      diam_near₂ := fun e x hx y hy => (diamLE_edgeSet e x hx y hy).trans hρ'
      subset_near₁ := fun _ v => disk_subset_ball v
      subset_near₂ := fun _ _ _ _ => subset_union_left
      near₁_subset := fun _ =>
        ⟨subset_union_left.trans subset_union_right, subset_union_right.trans subset_union_right⟩
      geom₁ := hgeom₁
      geom₂ := hgeom₂
      color₂ := edgeColor
      color_eq := fun H exc ξ e => congrFun (hgeo₂ H exc ξ).2.2.2 e
      local₁ := hloc₁
      local₂ := hloc₂ },
    hM, rfl, ?_, by omega, fun _ => rfl, fun x y => ?_⟩
  · -- the supports of the tilted gates are narrower than the mesh
    have h₁ : 1600 * G.M ^ 2 * G.s ≤ A.D := zw_le_of_margin hD₀
    have h₂ := A.toDiskLengths.scales
    rw [hM] at h₁
    omega
  exact (A.dist_le_of_sq x y).trans (Nat.mul_le_mul_left _ (by omega))

end UniformPassesAux

/-- **The two passes exist at every fixed temperature, uniformly in the volume and with local data.** This
holds for spins of dimension `q ≥ 2`, every range `R` and every bound `b ≥ 0` of the interaction. For every
large torus there is one mesh for all interactions. The matrices at a junction or at an edge depend only on
the terms near this place, and at an edge also on the replacements at its two ends. -/
theorem localPassesAt (q R : ℕ) [NeZero q] (hq : 2 ≤ q) {b : ℝ} (hb : 0 ≤ b) : LocalPassesAt q R b := by
  obtain ⟨h₁, h₂, c₁, c₂, h⟩ := UniformPassesAux.exists_passes_sized q R hq
  refine ⟨h₁, h₂, c₁, c₂, fun a => ?_⟩
  obtain ⟨C, h⟩ := h a
  obtain ⟨s, m, N₁, N₂, B, hm, -, -, -, -, h⟩ := h b hb
  exact ⟨s, m, m, N₁, N₂, B, hm, h⟩

/-- **The two passes exist at every fixed temperature, uniformly in the volume.** This holds for spins of
dimension `q ≥ 2`, every range `R` and every bound `b ≥ 0` of the interaction. -/
theorem uniformPassesAt (q R : ℕ) [NeZero q] (hq : 2 ≤ q) {b : ℝ} (hb : 0 ≤ b) : UniformPassesAt q R b :=
  (localPassesAt q R hq hb).uniformPassesAt

end LocalExpectations
