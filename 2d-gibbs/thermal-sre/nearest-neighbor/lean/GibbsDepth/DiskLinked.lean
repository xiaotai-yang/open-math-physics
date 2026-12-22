import GibbsDepth.BandGeometry
import GibbsDepth.LinkedAmplitude
import GibbsDepth.MeshAmplitude
import GibbsDepth.MeshScales

/-!
# The first pass: Proposition 10 for the cuts at all disks

The oriented amplitude `G.tiltAmp H` is cut at the boundaries of all disks of a mesh `A : MeshData G`. The
exact identity is `MeshData.disk_cut` in `MeshAmplitude.lean`. This file writes the cuts as a `CutFamily` with
the index type `Vtx A.n`. It proves Proposition 10 for all of them, and the condition for the insertion of
their insides. The amplitude has no seams, and there are no large terms, so Lemma 17 is used in its ordinary
form.

**The regions.** At the junction `v` the inside is the disk `(A.dsk v).disk`, and the deleted terms are
`A.dcut v`. The bands `A.bandP₀ v`, `A.bandP v` and `A.bandW v` around the boundary have half widths `D / 16`,
`D / 8` and `D / 4`. The gates act near the three closed curves at distances `r + D` and `r + D ± D / 8` from
the junction, and the terms in `X` cross the curves at distances `r + D ± D / 16`.
* `MeshData.cutAt`: the terms across one closed curve. `MeshData.dcut_eq`: the cut `A.dcut v` has this form.
* `MeshData.diskRegions`: the data `CutRegions` of one disk. `MeshData.diskCuts`: the family `CutFamily` of
  all disks. Its ratios and factors are `A.du H`, `A.dg H`, `A.dRO H` and `A.dRin H`, see `diskCuts_u` to
  `diskCuts_Rin`. `MeshData.diskCut` is the resulting `LinkedCut` for one disk.

**The lengths.** `MeshData.DiskScale` contains the four inequalities between the lengths. By
`LengthConsts.exists_diskScale` they hold for the lengths in `MeshScales.lean`.

**The estimates**, for `log s ≥ C (1 + b)`. The time is `s`.
* `DiskLinked.exists_lists`: the gates of all three ratios form tame lists, and the ratios have log cost
  `O((1 + b) r)`.
* `DiskLinked.exists_errors`: the errors of the three regular forms, `O(r² e^{-c s log s})` after the
  similarities by these lists.
* `DiskLinked.exists_bounds`: the hypothesis `AmpCut.Bounds` for every disk.
* `DiskLinked.exists_quiet`: the hypothesis `CutRegions.Quiet` for every disk. The terms in `X` are at
  distance more than `D / 64` from all gates, by `DiskLinked.miss_crossing`.

**The results.**
* `MeshData.exists_disk_linked`: Proposition 10 for all disks at once, with the error `e^{-s / 2}`.
* `MeshData.exists_disk_fresh`: the condition `CutPass.Fresh` for the disk `v`, with the temporary sites
  `(A.dsk v).used` and at most one mixed site, with the error `e^{-s / 4}`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth
open OrientedBase Schedule LineLists Assembly

/-! ### The cuts at the boundaries of all disks -/

namespace MeshData
open DiskData

section Defs
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] (A : MeshData G)

open Classical in
/-- The terms that cross the closed curve at distance `n` from the junction `v`. For `n = r + D` this is the
cut `A.dcut v` at the disk. -/
def cutAt (v : Vtx A.n) (n : ℕ) : Finset (Finset (Site L)) := {Z | DiamLE Z ρ₀ ∧ Straddles (A.box v n) Z}

theorem dcut_eq (v : Vtx A.n) : A.dcut v = A.cutAt v (A.r + A.D) := rfl

variable {A} {v : Vtx A.n} {n : ℕ} {Z : Finset (Site L)}

theorem mem_cutAt : Z ∈ A.cutAt v n ↔ DiamLE Z ρ₀ ∧ A.CrossesBox v n Z := by
  classical exact mem_filter_univ Z

theorem lev_pos_of_mem_cutAt (hn : 2 * n ≤ 3 * A.r) : ∀ Z ∈ A.cutAt v n, 0 < G.lev Z := fun _ hZ =>
  lev_pos_of_cross_box hn (mem_cutAt.mp hZ).2

/-- Only restored terms are deleted. -/
theorem disjoint_cutAt_root (hn : 2 * n ≤ 3 * A.r) : Disjoint (A.cutAt v n) G.schedule.root :=
  disjoint_left.mpr fun Z hZ h => by
    have h₁ := lev_pos_of_mem_cutAt hn Z hZ
    rw [G.mem_internal.mp h] at h₁
    exact lt_irrefl _ h₁

/-- An atom of diameter at most `ρ₀` that is not deleted does not cross the curve. -/
theorem not_crossesBox (hZ : DiamLE Z ρ₀) (h : Z ∉ A.cutAt v n) : ¬ A.CrossesBox v n Z := fun hc =>
  h (mem_cutAt.mpr ⟨hZ, hc⟩)

/-- The gates that are reached from a cut act within distance `769 M² s` of the deleted terms. -/
theorem zone_cutAt (hn : 2 * n ≤ 3 * A.r) :
    (G.stepRule (q := q) rapid_A).zone (A.cutAt v n) ⊆
        nbhd ((A.cutAt v n).biUnion id) (769 * G.M ^ 2 * G.s) ∧
      (G.tiltRule (q := q)).zone (A.cutAt v n) ⊆ nbhd ((A.cutAt v n).biUnion id) (769 * G.M ^ 2 * G.s) :=
  G.zone_subset (lev_pos_of_mem_cutAt hn) rapid_A

variable (A)

/-- **The regions of the cut at a disk.** The inside is the disk. The bands `P₀`, `P` and the region `W` have
half widths `D / 16`, `D / 8` and `D / 4`. The operators can be the terms of any interaction. -/
def diskRegions (hD : 32 * (769 * G.M ^ 2 * G.s) ≤ A.D) {b : ℝ} (H : Interaction L q ρ₀ b) (v : Vtx A.n) :
    CutRegions (G.stepRule (q := q) rapid_A) G.tiltRule (G.ops H) (A.dcut v) :=
  have hn : ∀ {n}, n ≤ A.r + 2 * A.D → 2 * n ≤ 3 * A.r := fun h => two_mul_le_of_le h
  have hZ : ∀ {Z}, G.ops H Z ≠ 0 → DiamLE Z ρ₀ := fun h => H.range _ h
  have c := nbhd_subset_bandP₀ (A := A) (v := v) (C := A.dcut v) (fun Z hZ => mem_cutAt.mp hZ) hD
  have o := nbhd_subset_outside (A := A) (v := v) (C := A.cutAt v (A.r + A.D + A.D / 8))
    (fun Z hZ => mem_cutAt.mp hZ) hD
  have i := nbhd_subset_inside (A := A) (v := v) (C := A.cutAt v (A.r + A.D - A.D / 8))
    (fun Z hZ => mem_cutAt.mp hZ) hD
  have oi : Disjoint (A.bandW v \ (A.bandP₀ v ∪ (A.dsk v).disk))
      ((A.bandW v ∩ (A.dsk v).disk) \ A.bandP₀ v) :=
    disjoint_left.mpr fun p hp hp' => (mem_sdiff.mp hp).2 (mem_union_right _
      (mem_inter.mp (mem_sdiff.mp hp').1).2)
  have hne : ∀ Z ∈ G.schedule.order, (G.schedule.S Z).Nonempty := fun Z h =>
    G.nonempty_of_lev_pos (G.mem_order.mp h).1
  { N := (A.dsk v).disk
    P₀ := A.bandP₀ v
    P := A.bandP v
    W := A.bandW v
    Cout := A.cutAt v (A.r + A.D + A.D / 8)
    Cinn := A.cutAt v (A.r + A.D - A.D / 8)
    X := A.cutAt v (A.r + A.D - A.D / 16) ∪ A.cutAt v (A.r + A.D + A.D / 16)
    narrow_subset := A.bandP₀_subset_bandP v
    band_subset := A.bandP_subset_bandW v
    root := disjoint_cutAt_root (hn (by omega))
    root_out := disjoint_cutAt_root (hn (by omega))
    root_inn := disjoint_cutAt_root (hn (by omega))
    side := fun _ _ h h₀ => subset_or_disjoint_box (not_crossesBox (hZ h₀) h)
    band := fun _ _ _ h₁ h₂ h₀ => subset_or_disjoint_ann (not_crossesBox (hZ h₀) h₂)
      (not_crossesBox (hZ h₀) h₁)
    narrow := fun _ _ _ _ _ h h₀ _ => subset_or_disjoint_ann
      (not_crossesBox (hZ h₀) fun h' => h (mem_union_left _ h'))
      (not_crossesBox (hZ h₀) fun h' => h (mem_union_right _ h'))
    zone_left := (zone_cutAt (hn (by omega))).1.trans
      (c.trans ((A.bandP₀_subset_bandP v).trans (A.bandP_subset_bandW v)))
    zone_right := (zone_cutAt (hn (by omega))).2.trans c
    zone_left_out := (zone_cutAt (hn (by omega))).1.trans
      (o.trans (sdiff_subset_sdiff Subset.rfl subset_union_right))
    zone_right_out := (zone_cutAt (hn (by omega))).2.trans o
    zone_left_inn := (zone_cutAt (hn (by omega))).1.trans i
    zone_right_inn := (zone_cutAt (hn (by omega))).2.trans i
    reach_left := LinkedAmplitude.reach_ne hne oi ((zone_cutAt (hn (by omega))).1.trans o)
      ((zone_cutAt (hn (by omega))).1.trans i)
    reach_right := LinkedAmplitude.reach_ne hne oi ((zone_cutAt (hn (by omega))).2.trans o)
      ((zone_cutAt (hn (by omega))).2.trans i) }

/-- **The cuts at the boundaries of all disks**, for the oriented base amplitude `G.tiltAmp H`. The regular
forms of Eq. (249) are those of the base amplitude for the terms that are kept. -/
def diskCuts (hD : 32 * (769 * G.M ^ 2 * G.s) ≤ A.D) {b : ℝ} (H : Interaction L q ρ₀ b) :
    CutFamily (G.stepRule (q := q) rapid_A) G.tiltRule (G.ops H) A.dcut where
  cut v := AmpCut.ofPatchwork (P := G.work H) (A.diskRegions hD H v)
  nonempty _ h := G.nonempty_of_lev_pos (G.mem_order.mp h).1
  disjoint _ _ h := disjoint_bandW h

end Defs

section Basic
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G}
  (hD : 32 * (769 * G.M ^ 2 * G.s) ≤ A.D) {b : ℝ} (H : Interaction L q ρ₀ b) (v : Vtx A.n)

theorem diskCuts_N : ((A.diskCuts hD H).cut v).N = (A.dsk v).disk := rfl
theorem diskCuts_P₀ : ((A.diskCuts hD H).cut v).P₀ = A.bandP₀ v := rfl
theorem diskCuts_P : ((A.diskCuts hD H).cut v).P = A.bandP v := rfl
theorem diskCuts_W : ((A.diskCuts hD H).cut v).W = A.bandW v := rfl

/-- The ratios of the family are those of the exact identity `MeshData.disk_cut`. -/
theorem diskCuts_u : (A.diskCuts hD H).u = A.du H := rfl
theorem diskCuts_g : (A.diskCuts hD H).g = A.dg H := rfl

/-- The outside factor of the family is that of `MeshData.disk_cut`. -/
theorem diskCuts_RO : (A.diskCuts hD H).RO = A.dRO H := by
  rw [dRO, G.tiltAmp_only]
  refine congrArg (GateRule.amp _ _) (MeshAmplitude.keep_congr_of_ne fun Z hZ =>
    ⟨fun h => h.2, fun h => ⟨fun h' => ?_, h⟩⟩)
  obtain ⟨v, -, h'⟩ := mem_biUnion.mp h'
  exact (mem_dcut.mp h').2.1 (h v)

/-- The inside factors of the family are those of `MeshData.disk_cut`. -/
theorem diskCuts_Rin : (A.diskCuts hD H).Rin = A.dRin H := funext fun v => by
  rw [dRin, G.tiltAmp_only]
  refine congrArg (GateRule.amp _ _) (MeshAmplitude.keep_congr_of_ne fun Z hZ => ⟨fun h => ?_, fun h => ?_⟩)
  · obtain ⟨h₁, h₂⟩ := h
    obtain ⟨x, hx, -⟩ := not_disjoint_iff.mp h₂
    exact ⟨⟨x, hx⟩, by_contra fun h₃ => h₁ (mem_dcut.mpr ⟨H.range Z hZ, h₂, h₃⟩)⟩
  · obtain ⟨⟨x, hx⟩, h₂⟩ := h
    exact ⟨fun h' => (mem_dcut.mp h').2.2 h₂, not_disjoint_iff.mpr ⟨x, hx, h₂ hx⟩⟩

/-- **The data of Proposition 10 for the disk `v`**, for the amplitude after all cuts. -/
abbrev diskCut [NeZero q] : LinkedCut (Site L) q :=
  (A.diskCuts hD H).linkedCut (MeshAmplitude.stepRule_isUnitary G q) v

theorem diskCut_G [NeZero q] : (A.diskCut hD H v).G.op = A.dg H v := CutFamily.linkedCut_G _ _ v

theorem diskCut_R [NeZero q] : (A.diskCut hD H v).R = A.dRO H * cprod univ (A.dRin H) := by
  rw [CutFamily.linkedCut_R, diskCuts_RO, diskCuts_Rin]

end Basic

end MeshData

/-! ### The gates of the three ratios -/

namespace DiskLinked
open MeshData

section Lists
variable {L r₀ q : ℕ} [NeZero L] {b : ℝ} {G : Scales L r₀}

/-- The interaction without the terms in `C`. -/
abbrev del (H : Interaction L q r₀ b) (C : Finset (Finset (Site L))) : Interaction L q r₀ b :=
  H.only fun Z => Z ∉ C

theorem del_term {H : Interaction L q r₀ b} {C : Finset (Finset (Site L))} :
    ∀ Z, Z ∉ C → (del H C).term Z = H.term Z := fun _ h =>
  Interaction.only_term_of_pos (H := H) (A := fun Z => Z ∉ C) h

/-- The two forms of the list of the gates of a ratio. -/
theorem ratioList_eq (H : Interaction L q r₀ b) (C : Finset (Finset (Site L))) :
    (G.tiltRule (q := q)).ratioList ((G.ops H).cut C) (G.ops H) C = G.ratioList (del H C) H C := by
  rw [← G.ops_cut]
  simp only [GateRule.ratioList, Scales.ratioList, List.map_reverse, List.map_map]
  rfl

end Lists

section Gates
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G}
  {hD : 32 * (769 * G.M ^ 2 * G.s) ≤ A.D} {b : ℝ} {H : Interaction L q ρ₀ b} {v : Vtx A.n}

theorem gates_eq : ((A.diskCuts hD H).cut v).gates = G.ratioList (del H (A.dcut v)) H (A.dcut v) :=
  ratioList_eq H _

theorem gatesOut_eq : ((A.diskCuts hD H).cut v).gatesOut =
    G.ratioList (del (del H (A.dcut v)) (A.cutAt v (A.r + A.D + A.D / 8))) (del H (A.dcut v))
      (A.cutAt v (A.r + A.D + A.D / 8)) := by
  rw [← ratioList_eq, G.ops_cut]; rfl

theorem gatesInn_eq : ((A.diskCuts hD H).cut v).gatesInn =
    G.ratioList (del (del H (A.dcut v)) (A.cutAt v (A.r + A.D - A.D / 8))) (del H (A.dcut v))
      (A.cutAt v (A.r + A.D - A.D / 8)) := by
  rw [← ratioList_eq, G.ops_cut]; rfl

end Gates

/-- **One ratio.** The gates of the right ratio for the terms that cross one closed curve form a tame list,
and the cost of the ratio is at most a multiple of `(1 + b) r`. The constants depend only on the range and on
`M`. -/
theorem exists_ratio (r₀ M : ℕ) : ∃ (C₀ κ : ℝ), 1 ≤ C₀ ∧ 1 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) {G : Scales L r₀} (A : MeshData G), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ (v : Vtx A.n) {n : ℕ}, n ≤ A.r + 2 * A.D →
        (∀ T : ℕ, TameList (nbhd ((A.cutAt v n).biUnion id) (769 * M ^ 2 * G.s)) (noEnds L) T G.s
          (G.ratioList (del H (A.cutAt v n)) H (A.cutAt v n)) (1536 * M ^ 2 * G.s) (κ * (1 + b))) ∧
        (Gate.ofList (G.ratioList (del H (A.cutAt v n)) H (A.cutAt v n))).CostLE (κ * (1 + b) * A.r) := by
  obtain ⟨C₁, κ₁, hC₁, hκ₁, h₁⟩ := exists_tameList_ratio r₀ M (curveCells (769 * M ^ 2))
  obtain ⟨C₂, κ₂, hC₂, hκ₂, h₂⟩ := exists_norm_ratio_le r₀ M
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (2 * (769 * M ^ 2) + 9) * curveCells (769 * M ^ 2) := ⟨_, rfl⟩
  refine ⟨max C₁ C₂, 1 + κ₁ + 2 * N * κ₂, hC₁.trans (le_max_left _ _), by
    have : 0 ≤ 2 * (N : ℝ) * κ₂ := by positivity
    linarith, ?_⟩
  intro L q _ b H G A hM hs v n hn
  have hb := WeightedEvolution.strength_nonneg H
  have hκb : 0 ≤ 1 + b := by linarith
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s := (mul_le_mul_of_nonneg_right (le_max_left _ _) hκb).trans hs
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s := (mul_le_mul_of_nonneg_right (le_max_right _ _) hκb).trans hs
  have hn' : 2 * n ≤ 3 * A.r := two_mul_le_of_le hn
  have hC : ∀ Z ∈ A.cutAt v n, DiamLE Z r₀ ∧ A.CrossesBox v n Z := fun Z hZ => mem_cutAt.mp hZ
  have hlev := lev_pos_of_mem_cutAt (A := A) (v := v) hn'
  have hN₂ : 0 ≤ 2 * (N : ℝ) * κ₂ := by positivity
  refine ⟨fun T => (h₁ (del H (A.cutAt v n)) H G hM hs₁ hlev (fewCells_box hn' hC _) T).mono_const
    (mul_le_mul_of_nonneg_right (by linarith) hκb), ?_⟩
  -- the cost of the ratio in both directions
  have key : ∀ H₁ H₂ : Interaction L q r₀ b, (∀ Z, Z ∉ A.cutAt v n → H₁.term Z = H₂.term Z) →
      ‖G.tiltRule.ratio (G.ops H₁) (G.ops H₂)‖ ≤ Real.exp ((1 + κ₁ + 2 * N * κ₂) * (1 + b) * A.r) :=
    fun H₁ H₂ h => by
      refine (h₂ H₁ H₂ G hM hs₂ hlev h).trans (Real.exp_le_exp.mpr ?_)
      have h₄ := card_cells_box_le hn' hC (769 * M ^ 2)
      rw [← hN] at h₄
      have h₅ : G.s * (1 + A.r / G.s) ≤ 2 * A.r := by
        have h₆ := Nat.div_mul_le_self A.r G.s
        have h₇ := A.mul_s_le_r (κ := 1) (by norm_num)
        rw [mul_add, mul_comm G.s (A.r / G.s)]
        omega
      have h₆ : ((G.s * #((nbhd ((A.cutAt v n).biUnion id) (769 * M ^ 2 * G.s)).image (G.idx 0)) : ℕ) : ℝ) ≤
          ((N * (2 * A.r) : ℕ) : ℝ) := by
        refine Nat.cast_le.mpr ((Nat.mul_le_mul_left _ h₄).trans ?_)
        calc G.s * (N * (1 + A.r / G.s)) = N * (G.s * (1 + A.r / G.s)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h₅
      push_cast at h₆
      have h₇ : 0 ≤ (1 + κ₁) * ((1 + b) * A.r) := by positivity
      calc _ = κ₂ * (1 + b) *
            (G.s * #((nbhd ((A.cutAt v n).biUnion id) (769 * M ^ 2 * G.s)).image (G.idx 0))) := by ring
        _ ≤ κ₂ * (1 + b) * (N * (2 * A.r)) := mul_le_mul_of_nonneg_left h₆ (mul_nonneg hκ₂ hκb)
        _ ≤ _ := by linarith
  constructor
  · rw [Gate.ofList_op, G.gprod_ratioList del_term]
    exact key _ _ del_term
  · rw [Gate.ofList_inv, G.ginv_ratioList del_term]
    exact key _ _ fun Z hZ => (del_term Z hZ).symm

/-- **The lists of gates for one disk.** The lists for the similarities in Proposition 10 are tame, and they
satisfy the hypothesis of `oriented_errors`. The two ratios cost at most a multiple of `(1 + b) r`. The
constants depend only on the range and on `M`. -/
theorem exists_lists (r₀ M : ℕ) : ∃ (C₀ κ : ℝ), 1 ≤ C₀ ∧ 1 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) {G : Scales L r₀} (A : MeshData G)
      (hD : 32 * (769 * G.M ^ 2 * G.s) ≤ A.D), G.M = M → C₀ * (1 + b) ≤ Real.log G.s → ∀ v : Vtx A.n,
        (∃ γ, TameList γ (noEnds L) (4608 * M ^ 2 * G.s) G.s ((A.diskCuts hD H).cut v).allGates
          (4608 * M ^ 2 * G.s) (κ * (1 + b))) ∧
        (∀ N ∈ [[], ((A.diskCuts hD H).cut v).gates, ((A.diskCuts hD H).cut v).edgeGates,
          ((A.diskCuts hD H).cut v).allGates], AlongLines N univ (κ * (1 + b)) G.s) ∧
        (Gate.ofList ((A.diskCuts hD H).cut v).gates).CostLE (κ * (1 + b) * A.r) ∧
        (Gate.ofList ((A.diskCuts hD H).cut v).edgeGates).CostLE (κ * (1 + b) * A.r) := by
  obtain ⟨C₀, κ, hC₀, hκ, h₁⟩ := exists_ratio r₀ M
  refine ⟨C₀, (1 + 2 * (4608 * M ^ 2 : ℕ)) * (3 * κ), hC₀, ?_, ?_⟩
  · have : (0 : ℝ) ≤ 2 * (4608 * M ^ 2 : ℕ) := by positivity
    nlinarith
  intro L q _ b H G A hD hM hs v
  have hb := WeightedEvolution.strength_nonneg H
  have hκb : 0 ≤ κ * (1 + b) := by positivity
  have hM₂ : (0 : ℝ) ≤ 2 * (4608 * M ^ 2 : ℕ) := by positivity
  set D := (A.diskCuts hD H).cut v with hDdef
  -- the three ratios
  obtain ⟨t₀, c₀⟩ := h₁ H A hM hs v (n := A.r + A.D) (by omega)
  obtain ⟨tO, co⟩ := h₁ (del H (A.dcut v)) A hM hs v (n := A.r + A.D + A.D / 8) (by omega)
  obtain ⟨ti, ci⟩ := h₁ (del H (A.dcut v)) A hM hs v (n := A.r + A.D - A.D / 8) (by omega)
  rw [← A.dcut_eq, ← gates_eq (hD := hD)] at t₀ c₀
  rw [← gatesOut_eq (hD := hD)] at tO co
  rw [← gatesInn_eq (hD := hD)] at ti ci
  -- a common neighborhood and a common margin
  set T := 4608 * M ^ 2 * G.s with hT
  set γ : Finset (Site L) := nbhd ((A.cutAt v (A.r + A.D)).biUnion id) (769 * M ^ 2 * G.s) ∪
    (nbhd ((A.cutAt v (A.r + A.D + A.D / 8)).biUnion id) (769 * M ^ 2 * G.s) ∪
      nbhd ((A.cutAt v (A.r + A.D - A.D / 8)).biUnion id) (769 * M ^ 2 * G.s)) with hγ
  have t₀' := (t₀ T).mono (γ' := γ) subset_union_left le_rfl le_rfl le_rfl le_rfl
  have tO' := (tO T).mono (γ' := γ) (subset_union_left.trans subset_union_right) le_rfl le_rfl le_rfl le_rfl
  have ti' := (ti T).mono (γ' := γ) (subset_union_right.trans subset_union_right) le_rfl le_rfl le_rfl le_rfl
  have te : TameList γ (noEnds L) T G.s D.edgeGates _ _ := tO'.append ti' (EndsApart.of_isEmpty _ _)
  have ta : TameList γ (noEnds L) T G.s D.allGates _ _ := te.append t₀' (EndsApart.of_isEmpty _ _)
  have hR : 1536 * M ^ 2 * G.s + 1536 * M ^ 2 * G.s + 1536 * M ^ 2 * G.s = T := by rw [hT]; ring
  -- the uniform form
  have up : ∀ {N : List (Gate (Site L) q)} {R : ℕ} {K : ℝ}, TameList γ (noEnds L) T G.s N R K → R ≤ T →
      K ≤ 3 * κ * (1 + b) → TameList γ (noEnds L) T G.s N T (3 * κ * (1 + b)) := fun h h₂ h₃ =>
    h.mono Subset.rfl le_rfl le_rfl h₂ h₃
  have line : ∀ {N : List (Gate (Site L) q)}, TameList γ (noEnds L) T G.s N T (3 * κ * (1 + b)) →
      AlongLines N univ ((1 + 2 * (4608 * M ^ 2 : ℕ)) * (3 * κ) * (1 + b)) G.s := fun {N} h => by
    have h₂ := h.alongLines le_rfl (n := 0) (a := 4608 * M ^ 2) le_rfl (X := univ)
      (EndsLE.of_isEmpty _ _ _ _ _)
    refine h₂.mono_const (Nat.cast_nonneg _) (le_of_eq ?_)
    push_cast; ring
  have u₀ := up t₀' (by omega) (by linarith)
  have ue := up te (by omega) (by linarith)
  have ua := up ta hR.le (by linarith)
  have un : TameList γ (noEnds L) T G.s ([] : List (Gate (Site L) q)) T (3 * κ * (1 + b)) :=
    Tame.nil _ _ _ _ _ _ _ (by linarith)
  have hle : 3 * κ * (1 + b) ≤ (1 + 2 * (4608 * M ^ 2 : ℕ)) * (3 * κ) * (1 + b) := by
    have : 0 ≤ 2 * ((4608 * M ^ 2 : ℕ) : ℝ) * (3 * κ * (1 + b)) := by positivity
    linarith
  have hr : (0 : ℝ) ≤ A.r := Nat.cast_nonneg _
  refine ⟨⟨γ, ua.mono_const hle⟩, fun N hN => ?_, c₀.mono ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
    rcases hN with rfl | rfl | rfl | rfl
    exacts [line un, line u₀, line ue, line ua]
  · exact mul_le_mul_of_nonneg_right (by linarith) hr
  · have h₂ : (Gate.ofList D.edgeGates).CostLE (κ * (1 + b) * A.r + κ * (1 + b) * A.r) := by
      constructor
      · rw [Gate.ofList_op]
        change ‖gprod (D.gatesOut ++ D.gatesInn)‖ ≤ _
        rw [gprod_append, Real.exp_add]
        exact (norm_mul_le _ _).trans (mul_le_mul co.1 ci.1 (norm_nonneg _) (Real.exp_pos _).le)
      · rw [Gate.ofList_inv]
        change ‖ginv (D.gatesOut ++ D.gatesInn)‖ ≤ _
        rw [ginv_append, add_comm, Real.exp_add]
        exact (norm_mul_le _ _).trans (mul_le_mul ci.2 co.2 (norm_nonneg _) (Real.exp_pos _).le)
    refine h₂.mono ?_
    have h₃ := mul_le_mul_of_nonneg_right hle hr
    have h₄ : 0 ≤ κ * (1 + b) * A.r := by positivity
    linarith

/-! ### The errors of the regular forms -/

/-- **The errors for one disk.** After the similarities by all four lists the errors of the three regular
forms are at most `2 · 100 r² e^{-c s log s}`. -/
theorem exists_errors (r₀ M : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : ∃ (C₀ : ℝ) (c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) {G : Scales L r₀} (A : MeshData G)
      (hD : 32 * (769 * G.M ^ 2 * G.s) ≤ A.D), G.M = M → C₀ * (1 + b) ≤ Real.log G.s →
        100 * (A.r : ℝ) ^ 2 * Real.exp (-(c * (G.s * Real.log G.s))) ≤ 1 → ∀ v : Vtx A.n,
          ∀ {N : List (Gate (Site L) q)}, AlongLines N univ (κ * (1 + b)) G.s →
            ((A.diskCuts hD H).cut v).formOut.CloseAfter N
              (200 * (A.r : ℝ) ^ 2 * Real.exp (-(c * (G.s * Real.log G.s)))) ∧
            ((A.diskCuts hD H).cut v).formInn.CloseAfter N
              (200 * (A.r : ℝ) ^ 2 * Real.exp (-(c * (G.s * Real.log G.s)))) ∧
            ((A.diskCuts hD H).cut v).form.CloseAfter N
              (200 * (A.r : ℝ) ^ 2 * Real.exp (-(c * (G.s * Real.log G.s)))) := by
  obtain ⟨C₀, c, hC₀, hc, h₁⟩ := exists_closeAfter r₀ M hκ
  refine ⟨C₀, c, hC₀, hc, ?_⟩
  intro L q _ b H G A hD hM hs hr v N hN
  set D := (A.diskCuts hD H).cut v with hDdef
  -- one form
  have key : ∀ (Q : Finset (Site L) → Prop) [DecidablePred Q] (X : Finset (Site L)) (hX : #X ≤ 100 * A.r ^ 2)
      (h : ∀ c ∈ (G.work H).atoms, (G.ops H).keep Q c ≠ 0 → (G.work H).S c ⊆ X),
      (RegularForm.ofPatchwork (G.work H) G.tiltRule ((G.ops H).keep Q) h).CloseAfter N
        (200 * (A.r : ℝ) ^ 2 * Real.exp (-(c * (G.s * Real.log G.s)))) := by
    intro Q _ X hX h Y hY
    refine (h₁ H G hM hs Q h (hN.anti (subset_univ X)) Y hY).trans ?_
    have h₂ : ((#(X.image (G.idx 0)) : ℕ) : ℝ) ≤ 100 * (A.r : ℝ) ^ 2 := by
      exact_mod_cast card_image_le.trans hX
    have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (-(c * (G.s * Real.log G.s)))).le
    rw [neg_mul]
    refine (exp_sub_one_le_of_card (h₃.trans hr)).trans ?_
    linarith
  have hbox : #(A.box v (A.r + A.D + A.D / 4)) ≤ 100 * A.r ^ 2 := by
    have h₂ := A.band_lengths
    refine (card_le_card fun p hp => (mem_filter_univ p).mpr ⟨Nat.zero_le _, rho_le_of_mem_box hp⟩).trans
      ((A.card_rho_le v 0 (A.r + A.D + A.D / 4 + G.side 0 + 1)).trans ?_)
    calc _ ≤ 4 * ((2 * A.r) * (4 * A.r)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (by omega))
      _ = 32 * A.r ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
  have hP : A.bandP v ⊆ A.box v (A.r + A.D + A.D / 4) := ann_subset_box.trans (box_subset_box (by omega))
  exact ⟨key _ _ ((card_le_card (sdiff_subset.trans hP)).trans hbox) D.bandOut_supp,
    key _ _ ((card_le_card (inter_subset_left.trans hP)).trans hbox) D.bandInn_supp,
    key _ _ (A.dsk v).card_disk_le D.inner_supp⟩

end DiskLinked

/-! ### The conditions on the lengths -/

/-- **The conditions on the lengths for the first pass.** The width `D` of the bands is much larger than the
reach of the gates, the radius `r` of the disks is much larger than `D`, and `e^{-s}` is small compared with
all powers of `r`. The lengths of `MeshScales.lean` have these properties, see
`LengthConsts.exists_diskScale`. -/
structure MeshData.DiskScale {L ρ₀ : ℕ} {G : Scales L ρ₀} (A : MeshData G) : Prop where
  reach_le : 32 * (769 * G.M ^ 2 * G.s) ≤ A.D
  margin_ge : G.s ^ 6 ≤ A.D
  radius_ge : G.s * A.D ≤ A.r
  log_radius_le : 100 * Real.log A.r ≤ G.s

namespace DiskLinked
open MeshData

/-! ### Scalar estimates -/

/-- The scalar conditions in terms of `E = e^{s / 100}`. The size `s`, the length `r` and every constant `C`
below the threshold are at most `E`. -/
theorem scalars {C y s r : ℝ} (hs₀ : 0 < s) (hy : 1 ≤ y) (hC : 1000 ≤ C) (hs : C * y ≤ Real.log s)
    (hr : 0 < r) (hlr : 100 * Real.log r ≤ s) :
    C ≤ Real.log s ∧ C ≤ s ∧ y ≤ s ∧ Real.log s ≤ s / 100 ∧ s ≤ Real.exp (s / 100) ∧
      r ≤ Real.exp (s / 100) := by
  have h₁ : C ≤ Real.log s := (le_mul_of_one_le_right (by linarith) hy).trans hs
  have h₂ : y ≤ Real.log s := (le_mul_of_one_le_left (by linarith) (by linarith)).trans hs
  have h₃ : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs₀).trans (by linarith)
  have h₄ : Real.log s ≤ s / 100 := by
    have h₅ := Real.quadratic_le_exp_of_nonneg (x := Real.log s) (by linarith)
    rw [Real.exp_log hs₀] at h₅
    nlinarith
  refine ⟨h₁, h₁.trans h₃, h₂.trans h₃, h₄, ?_, ?_⟩
  · exact (Real.log_le_iff_le_exp hs₀).mp h₄
  · exact (Real.log_le_iff_le_exp hr).mp (by linarith)

/-- A bound `C (1 + b) ≤ x` holds for all smaller constants. -/
theorem threshold {C C' b x : ℝ} (hb : 0 ≤ b) (hs : C * (1 + b) ≤ x) (h : C' ≤ C) : C' * (1 + b) ≤ x :=
  (mul_le_mul_of_nonneg_right h (by linarith)).trans hs

/-- **The error of the regular forms** is smaller than `e^{-s}`, although it contains the area of the disk. -/
theorem error_small {c s r : ℝ} (hs : 1000 ≤ s) (hr : 0 < r) (hlr : 100 * Real.log r ≤ s)
    (hc : 2 ≤ c * Real.log s) : 600 * r ^ 2 * Real.exp (-(c * (s * Real.log s))) ≤ Real.exp (-s) := by
  have h₁ : 600 * r ^ 2 = Real.exp (Real.log 600 + 2 * Real.log r) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), two_mul, Real.exp_add, Real.exp_log hr]; ring
  have h₂ : Real.log 600 ≤ 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h₃ := Real.quadratic_le_exp_of_nonneg (x := 5) (by norm_num)
    have h₄ : Real.exp 10 = Real.exp 5 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h₅ := Real.sum_le_exp_of_nonneg (x := 5) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h₅
    norm_num at h₅
    rw [h₄]; nlinarith
  rw [h₁, ← Real.exp_add, Real.exp_le_exp]
  have h₃ : 2 * s ≤ c * (s * Real.log s) := by nlinarith
  linarith

/-- **The error of the linked operations.** All factors are powers of `E = e^{s / 100}`. -/
theorem linked_small {K κ y s r D ε : ℝ} (hs : 1000 ≤ s) (hK : K ≤ s) (hκ₁ : 1 ≤ κ) (hκ : κ ≤ s)
    (hy₁ : 1 ≤ y) (hy : y ≤ s) (hD₁ : 1 ≤ D) (hD : D ≤ r) (hE : s ≤ Real.exp (s / 100))
    (hr : r ≤ Real.exp (s / 100)) (hε₀ : 0 ≤ ε) (hε : ε ≤ Real.exp (-s)) :
    K * ((1 + κ * y * r) ^ 2 * (1 + s) ^ 2) *
      ((1 + Real.log (1 + 12 * y * (r * D))) * ε + (1 + 12 * y * (r * D)) * Real.exp (-s)) ≤
      Real.exp (-(s / 2)) := by
  set E := Real.exp (s / 100) with hEdef
  have hE₁ : 1000 ≤ E := hs.trans hE
  have hE₀ : 0 < E := Real.exp_pos _
  have hr₁ : 1 ≤ r := hD₁.trans hD
  have hκE := hκ.trans hE
  have hyE := hy.trans hE
  have hDE := hD.trans hr
  have h₁ : 1 + κ * y * r ≤ E ^ 4 := by
    have a : κ * y * r ≤ E * E * E := by gcongr
    have b : E * E * E ≤ E ^ 4 / 1000 := by
      have : E ^ 4 = E * (E * E * E) := by ring
      rw [this, le_div_iff₀ (by norm_num)]
      have h : 0 < E * E * E := by positivity
      nlinarith
    have c : 1 ≤ E ^ 4 / 1000 := by
      rw [le_div_iff₀ (by norm_num)]
      calc (1 : ℝ) * 1000 ≤ E := by linarith
        _ ≤ E ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have h₂ : 1 + s ≤ E ^ 2 := by nlinarith
  have h₃ : 1 + 12 * y * (r * D) ≤ E ^ 4 := by
    have a : y * (r * D) ≤ E * (E * E) := by gcongr
    have b : E ^ 4 = E * (E * (E * E)) := by ring
    have h : 0 < E * (E * E) := by positivity
    have h' : 1 ≤ E * (E * E) := one_le_mul_of_one_le_of_one_le (by linarith) (by nlinarith)
    rw [b]; nlinarith
  have hΛ₀ : 0 ≤ 12 * y * (r * D) := by positivity
  have h₄ : Real.log (1 + 12 * y * (r * D)) ≤ 12 * y * (r * D) := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 12 * y * (r * D)); linarith
  have h₅ : (1 + Real.log (1 + 12 * y * (r * D))) * ε + (1 + 12 * y * (r * D)) * Real.exp (-s) ≤
      E ^ 5 * Real.exp (-s) := by
    have a : (1 + Real.log (1 + 12 * y * (r * D))) * ε ≤ E ^ 4 * Real.exp (-s) :=
      mul_le_mul (by linarith) hε hε₀ (by positivity)
    have b : (1 + 12 * y * (r * D)) * Real.exp (-s) ≤ E ^ 4 * Real.exp (-s) :=
      mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
    have c : 2 * E ^ 4 ≤ E ^ 5 := by
      have : E ^ 5 = E * E ^ 4 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have d := mul_le_mul_of_nonneg_right c (Real.exp_pos (-s)).le
    linarith
  have hlog : 0 ≤ Real.log (1 + 12 * y * (r * D)) := Real.log_nonneg (by linarith)
  calc _ ≤ E * ((E ^ 4) ^ 2 * (E ^ 2) ^ 2) * (E ^ 5 * Real.exp (-s)) := by
        refine mul_le_mul (mul_le_mul (hK.trans hE) ?_ (by positivity) hE₀.le) h₅ (by positivity)
          (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 2) (pow_le_pow_left₀ (by linarith) h₂ 2)
          (by positivity) (by positivity)
    _ = E ^ 18 * Real.exp (-s) := by ring
    _ = Real.exp (18 * (s / 100) + -s) := by
        rw [Real.exp_add, hEdef, ← Real.exp_nat_mul]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- **The tail**: the double exponential `e^{-e^s / 8}` beats the costs of the ratios and the error. -/
theorem tail_small {c κ y s r : ℝ} (hs : 1000 ≤ s) (hc : c ≤ s) (hκ : κ ≤ s)
    (hy₀ : 0 ≤ y) (hy : y ≤ s) (hls : Real.log s ≤ s) (hE : s ≤ Real.exp (s / 100)) (hr₁ : 1 ≤ r)
    (hr : r ≤ Real.exp (s / 100)) :
    Real.exp (8 * (κ * y * r)) * Real.exp (-(1 / 8) * Real.exp s) ≤
      600 * r ^ 2 * Real.exp (-(c * (s * Real.log s))) := by
  set E := Real.exp (s / 100) with hEdef
  have hE₁ : 1000 ≤ E := hs.trans hE
  have hE₀ : 0 < E := Real.exp_pos _
  have h₁ : Real.exp s = E ^ 100 := by rw [hEdef, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h₂ : κ * y * r ≤ E * E * E := by
    have := hκ.trans hE; have := hy.trans hE; gcongr
  have hlog : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have h₃ : c * (s * Real.log s) ≤ E * (E * E) := by
    have := hc.trans hE; have := hls.trans hE; gcongr
  have h₄ : E ^ 5 ≤ E ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₅ : 72 * (E * E * E) ≤ E ^ 5 := by
    have e : E ^ 5 = E * E * (E * E * E) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h₆ : 8 * (κ * y * r) + -(1 / 8) * Real.exp s ≤ -(c * (s * Real.log s)) := by
    rw [h₁]
    have e : E * (E * E) = E * E * E := by ring
    rw [e] at h₃
    linarith
  rw [← Real.exp_add]
  refine (Real.exp_le_exp.mpr h₆).trans (le_mul_of_one_le_left (Real.exp_pos _).le ?_)
  nlinarith

section Band
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G}
  {hD : 32 * (769 * G.M ^ 2 * G.s) ≤ A.D} {b : ℝ} {H : Interaction L q ρ₀ b} {v : Vtx A.n}

theorem card_bandP_le : #(A.bandP v) ≤ 12 * (A.r * A.D) :=
  (card_le_card (A.bandP_subset_bandW v)).trans (A.card_bandW_le v)

/-- **The norm of the band.** The terms that meet the wide band have total norm at most `12 b r D`. -/
theorem norm_band_le : ∑ Z ∈ ((A.diskCuts hD H).cut v).bandAtoms, ‖G.ops H Z‖ ≤ 12 * b * (A.r * A.D) := by
  have hb := WeightedEvolution.strength_nonneg H
  have h₁ : ∑ Z ∈ ((A.diskCuts hD H).cut v).bandAtoms, ‖G.ops H Z‖ ≤ #(A.bandP v) * b :=
    (sum_le_sum_of_subset_of_nonneg (fun Z hZ => mem_filter.mpr ⟨mem_univ Z, by
      have h := (CutRegions.mem_bandAtoms _).mp hZ
      exact not_disjoint_iff_nonempty_inter.mp h.2.2⟩) fun _ _ _ => norm_nonneg _).trans
      (EvoAux.sum_touching_le (J := univ) (w := fun Z => ‖H.term Z‖) (S := id) (X := A.bandP v) (b := b)
        (fun _ _ => norm_nonneg _) fun x _ => H.strength x)
  have h₂ : ((#(A.bandP v) : ℕ) : ℝ) ≤ ((12 * (A.r * A.D) : ℕ) : ℝ) := Nat.cast_le.mpr card_bandP_le
  push_cast at h₂
  calc _ ≤ _ := h₁
    _ ≤ (12 * (A.r * A.D)) * b := mul_le_mul_of_nonneg_right h₂ hb
    _ = _ := by ring

end Band

/-- The error of the regular forms. -/
def formErr (c s r : ℝ) : ℝ := 600 * r ^ 2 * Real.exp (-(c * (s * Real.log s)))

/-- **The estimates `AmpCut.Bounds` for the disks.** The time is `s`, the error is `600 r² e^{-c s log s}`,
the ratios cost at most `κ (1 + b) r`, and the norm of the band is at most `12 (1 + b) r D`. The constants
depend only on the range and on `M`. -/
theorem exists_bounds (r₀ M : ℕ) : ∃ (C₀ κ c : ℝ), 1000 ≤ C₀ ∧ 1 ≤ κ ∧ κ ≤ C₀ ∧ 0 < c ∧ 2 / c ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) {G : Scales L r₀} (A : MeshData G)
      (hA : A.DiskScale), G.M = M → C₀ * (1 + b) ≤ Real.log G.s → ∀ v : Vtx A.n,
          ((A.diskCuts hA.reach_le H).cut v).Bounds (formErr c G.s A.r) (κ * (1 + b) * A.r)
            (12 * (1 + b) * (A.r * A.D)) G.s ∧
          ∃ γ, TameList γ (noEnds L) (4608 * M ^ 2 * G.s) G.s ((A.diskCuts hA.reach_le H).cut v).allGates
            (4608 * M ^ 2 * G.s) (κ * (1 + b)) := by
  obtain ⟨C₁, κ, hC₁, hκ, h₁⟩ := exists_lists r₀ M
  obtain ⟨C₂, c, hC₂, hc, h₂⟩ := exists_errors r₀ M (zero_le_one.trans hκ)
  have h2c : 0 < 2 / c := by positivity
  refine ⟨1000 + C₁ + C₂ + κ + c + 2 / c, κ, c, by linarith, hκ, by linarith, hc, by linarith, ?_⟩
  intro L q _ b H G A hA hM hs v
  have hb := WeightedEvolution.strength_nonneg H
  have hy : 1 ≤ 1 + b := by linarith
  have hs₀ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
  have hlen := A.band_lengths
  have hr₁ : (1 : ℝ) ≤ A.r := by exact_mod_cast (by omega : 1 ≤ A.r)
  have hD₁ : (1 : ℝ) ≤ A.D := by exact_mod_cast (by omega : 1 ≤ A.D)
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := scalars hs₀ hy (by linarith) hs (by linarith) hA.log_radius_le
  obtain ⟨t, line, c₀, ce⟩ := h₁ H A hA.reach_le hM (threshold hb hs (by linarith)) v
  have hc₂ : 2 ≤ c * Real.log G.s := by
    have h : 2 / c ≤ Real.log G.s := by linarith
    rwa [div_le_iff₀' hc] at h
  have hsm := error_small (by linarith) (by linarith) hA.log_radius_le hc₂
  have hexp : Real.exp (-(G.s : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have herr : 100 * (A.r : ℝ) ^ 2 * Real.exp (-(c * (G.s * Real.log G.s))) ≤ 1 := by
    have : 0 ≤ (A.r : ℝ) ^ 2 * Real.exp (-(c * (G.s * Real.log G.s))) := by positivity
    linarith
  have htail := tail_small (c := c) (κ := κ) (y := 1 + b) (by linarith) (by linarith) (by linarith)
    (by linarith) e₃ (by linarith) e₅ hr₁ e₆
  refine ⟨AmpCut.bounds_of_close (by linarith) htail (norm_band_le.trans ?_) c₀ ce ?_ fun N hN => ?_, t⟩
  · have : (0 : ℝ) ≤ A.r * A.D := by positivity
    nlinarith
  · refine (hsm.trans hexp).trans ?_
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hκ hy) hr₁
  · have h := h₂ H A hA.reach_le hM (threshold hb hs (by linarith)) herr v (line N hN)
    have e : formErr c G.s A.r / 3 = 200 * (A.r : ℝ) ^ 2 * Real.exp (-(c * (G.s * Real.log G.s))) := by
      rw [formErr]; ring
    rw [e]; exact h

/-- The lengths in the estimates for the terms at the edges of the narrow band. -/
theorem quiet_lengths {M s D r : ℕ} (h₁ : 4608 * M ^ 2 * 128 ≤ s) (hs : 1000 ≤ s) (hD : s ^ 6 ≤ D)
    (hr : s * D ≤ r) :
    128 * (4608 * M ^ 2 * s) ≤ D / 64 ∧ 4 * s ^ 4 ≤ D / 64 ∧ s ≤ D / 64 ∧ 1000 * D ≤ r := by
  have e₁ : 64 * (128 * (4608 * M ^ 2 * s)) ≤ D := by
    calc 64 * (128 * (4608 * M ^ 2 * s)) = 4608 * M ^ 2 * 128 * (64 * s) := by ring
      _ ≤ s * (s ^ 4 * s) := Nat.mul_le_mul h₁ (Nat.mul_le_mul_right _ (by
          calc 64 ≤ 1000 ^ 4 := by norm_num
            _ ≤ s ^ 4 := Nat.pow_le_pow_left hs 4))
      _ = s ^ 6 := by ring
      _ ≤ D := hD
  have e₂ : 64 * (4 * s ^ 4) ≤ D := by
    calc 64 * (4 * s ^ 4) = 256 * s ^ 4 := by ring
      _ ≤ s ^ 2 * s ^ 4 := Nat.mul_le_mul_right _ (by
          calc 256 ≤ 1000 ^ 2 := by norm_num
            _ ≤ s ^ 2 := Nat.pow_le_pow_left hs 2)
      _ = s ^ 6 := by ring
      _ ≤ D := hD
  have e₃ : 64 * s ≤ 64 * (4 * s ^ 4) := Nat.mul_le_mul_left _ (by
    calc s = 1 * s ^ 1 := by ring
      _ ≤ 4 * s ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) (by norm_num)))
  refine ⟨?_, ?_, ?_, (Nat.mul_le_mul_right _ hs).trans hr⟩
  · rw [Nat.le_div_iff_mul_le (by norm_num)]; linarith
  · rw [Nat.le_div_iff_mul_le (by norm_num)]; linarith
  · rw [Nat.le_div_iff_mul_le (by norm_num)]; linarith

section Edge
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G}
  {hD : 32 * (769 * G.M ^ 2 * G.s) ≤ A.D} {b : ℝ} {H : Interaction L q ρ₀ b} {v : Vtx A.n}

/-- The terms across the edges of the narrow band. -/
theorem of_mem_crossing {Z : Finset (Site L)} (hZ : Z ∈ ((A.diskCuts hD H).cut v).crossing) :
    ∃ n, (n = A.r + A.D - A.D / 16 ∨ n = A.r + A.D + A.D / 16) ∧ DiamLE Z ρ₀ ∧ A.CrossesBox v n Z := by
  have hX : Z ∈ A.cutAt v (A.r + A.D - A.D / 16) ∪ A.cutAt v (A.r + A.D + A.D / 16) := (mem_filter.mp hZ).2
  rcases mem_union.mp hX with h | h
  · exact ⟨_, .inl rfl, mem_cutAt.mp h⟩
  · exact ⟨_, .inr rfl, mem_cutAt.mp h⟩

/-- **The terms across the edges of the narrow band are far from all gates.** -/
theorem miss_crossing {l : ℕ} (hl : 32 * (l + 769 * G.M ^ 2 * G.s) < A.D) {Z : Finset (Site L)}
    (hZ : Z ∈ ((A.diskCuts hD H).cut v).crossing) :
    ∀ g ∈ ((A.diskCuts hD H).cut v).allGates, Disjoint g.supp (thicken Z l) := by
  obtain ⟨n, hn, h₂, h₃⟩ := of_mem_crossing hZ
  have far : ∀ {n'}, (n' = A.r + A.D - A.D / 8 ∨ n' = A.r + A.D ∨ n' = A.r + A.D + A.D / 8) →
      Disjoint ((G.tiltRule (q := q)).zone (A.cutAt v n')) (thicken Z l) := fun {n'} h => by
    have h₄ : n' ≤ A.r + 2 * A.D := by rcases h with rfl | rfl | rfl <;> omega
    refine (disjoint_thicken_edge hn h₂ h₃ (C := A.cutAt v n') (fun Z' hZ' => ⟨(mem_cutAt.mp hZ').1, ?_⟩)
      hl).symm.mono_left (zone_cutAt (two_mul_le_of_le h₄)).2
    have h₅ := (mem_cutAt.mp hZ').2
    rcases h with rfl | rfl | rfl
    exacts [.inl h₅, .inr (.inl h₅), .inr (.inr h₅)]
  exact CutRegions.miss_of_zones _ (far (.inr (.inl rfl))) (far (.inr (.inr rfl))) (far (.inl rfl))

/-- The Hamiltonian of the open band consists of ordinary terms. -/
abbrev openCore (hD : 32 * (769 * G.M ^ 2 * G.s) ≤ A.D) (H : Interaction L q ρ₀ b) (v : Vtx A.n) :=
  CoreHam.ofAtoms H (G.ops H) ((A.diskCuts hD H).cut v).openAtoms fun _ => True

/-- **The locality estimates for the terms across the edges of the narrow band**, for one disk. -/
theorem quiet_of_tame [NeZero q] {γ : Finset (Site L)} {R l₀ : ℕ} {K : ℝ}
    (t : TameList γ (noEnds L) R G.s ((A.diskCuts hD H).cut v).allGates R K)
    (hs : LineScale (lineConst ρ₀) b (2 * G.s) (77 * K) l₀ #(A.bandP v)) (hsl : G.s ≤ l₀) (hR : R ≤ l₀)
    (h5 : 5 ≤ l₀) (hρ : ρ₀ ≤ l₀) (hl : 32 * (l₀ + 769 * G.M ^ 2 * G.s) < A.D) :
    ((A.diskCuts hD H).cut v).Quiet
      (fun Z => ‖G.ops H Z‖ * Real.exp (-(quietRate ρ₀ * l₀ * Real.log l₀))) G.s := by
  have hscale := A.toDiskLengths.scales
  have hopen := ((A.diskCuts hD H).cut v).openHam_ofAtoms (H := H) (ord := fun _ => True) (fun _ _ _ _ => rfl)
    fun _ _ _ _ _ _ _ _ h => h
  have hs' : LineScale (lineConst ρ₀) b (2 * G.s) ((2 * (3 + 1) * ((1 : ℕ) + 1) + 55 * (1 : ℕ) + 6) * K) l₀
      #(A.bandP v) := by
    have e : (2 * (3 + 1) * (((1 : ℕ) : ℝ) + 1) + 55 * ((1 : ℕ) : ℝ) + 6) * K = 77 * K := by push_cast; ring
    rw [e]; exact hs
  have data : ∀ Z ∈ ((A.diskCuts hD H).cut v).crossing, G.ops H Z ≠ 0 → (openCore hD H v).QuietData
      (A.bandP v) ((A.diskCuts hD H).cut v).allGates G.s Z l₀ := fun Z hZ _ => by
    have h₁ : DiamLE Z l₀ := by
      obtain ⟨-, -, h₂, -⟩ := of_mem_crossing hZ
      exact h₂.mono hρ
    exact CoreHam.QuietData.ofTame (a := 1) t le_rfl (CoreHam.cores_ofAtoms_eq_empty fun _ _ => trivial) h₁
      hs' (by omega) (by omega) h5 (by omega) (miss_crossing hl hZ)
  exact CutRegions.quiet_of_lines _ hopen.1 hopen.2.1 hopen.2.2 (l₀ := fun _ => l₀) data

/-- The sum of the errors of the locality estimates. -/
theorem sum_crossing_le {c q₀ l₀ : ℝ} (hb₁ : b * A.D ≤ A.r)
    (h : c * (G.s * Real.log G.s) ≤ q₀ * l₀ * Real.log l₀) :
    ∑ Z ∈ ((A.diskCuts hD H).cut v).crossing, ‖G.ops H Z‖ * Real.exp (-(q₀ * l₀ * Real.log l₀)) ≤
      formErr c G.s A.r := by
  rw [← sum_mul]
  have h₁ : ∑ Z ∈ ((A.diskCuts hD H).cut v).crossing, ‖G.ops H Z‖ ≤ 600 * (A.r : ℝ) ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Z _ _ => norm_nonneg (G.ops H Z)).trans
      ((norm_band_le (A := A) (hD := hD) (H := H) (v := v)).trans ?_)
    calc 12 * b * (A.r * A.D) = 12 * A.r * (b * A.D) := by ring
      _ ≤ 12 * A.r * A.r := mul_le_mul_of_nonneg_left hb₁ (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg (A.r : ℝ)]
  exact mul_le_mul h₁ (Real.exp_le_exp.mpr (neg_le_neg h)) (Real.exp_pos _).le (by positivity)

end Edge

/-- **The estimates `CutRegions.Quiet` for the disks.** The Hamiltonian of the open band consists of ordinary
terms. A term at an edge of the narrow band is far from the three curves on which the gates act, so its
evolution up to the time `s` does not reach them. The first cut has the length `D / 64`, and the sum of the
errors is smaller than the error of the regular forms. -/
theorem exists_quiet (r₀ M : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (c : ℝ) : ∃ C₀ : ℝ, 1000 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} (H : Interaction L q r₀ b) {G : Scales L r₀} (A : MeshData G)
      (hA : A.DiskScale), G.M = M → C₀ * (1 + b) ≤ Real.log G.s → ∀ v : Vtx A.n,
        (∃ γ, TameList γ (noEnds L) (4608 * M ^ 2 * G.s) G.s ((A.diskCuts hA.reach_le H).cut v).allGates
          (4608 * M ^ 2 * G.s) (κ * (1 + b))) →
          ((A.diskCuts hA.reach_le H).cut v).Quiet (fun Z => ‖G.ops H Z‖ *
            Real.exp (-(quietRate r₀ * (A.D / 64 : ℕ) * Real.log (A.D / 64 : ℕ)))) G.s ∧
          ∑ Z ∈ ((A.diskCuts hA.reach_le H).cut v).crossing, ‖G.ops H Z‖ *
            Real.exp (-(quietRate r₀ * (A.D / 64 : ℕ) * Real.log (A.D / 64 : ℕ))) ≤ formErr c G.s A.r := by
  have hℓ := lineConst_pos r₀
  have hq₀ := quietRate_pos r₀
  have hM₀ : (0 : ℝ) ≤ 4608 * M ^ 2 * 128 := by positivity
  have hc₀ : 0 ≤ |c| / quietRate r₀ := by positivity
  have hℓκ : 0 ≤ lineConst r₀ * (1 + 77 * κ) := by positivity
  refine ⟨1000 + 4608 * M ^ 2 * 128 + lineConst r₀ * (1 + 77 * κ) + |c| / quietRate r₀, by linarith, ?_⟩
  intro L q _ _ b H G A hA hM hs v ⟨γ, t⟩
  have hb := WeightedEvolution.strength_nonneg H
  have hy : 1 ≤ 1 + b := by linarith
  have hs₀ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
  have hlen := A.band_lengths
  have hr₁ : (1 : ℝ) ≤ A.r := by exact_mod_cast (by omega : 1 ≤ A.r)
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := scalars hs₀ hy (by linarith) hs (by linarith) hA.log_radius_le
  have hs₁ : 1000 ≤ G.s := by exact_mod_cast (by linarith : (1000 : ℝ) ≤ G.s)
  have hs₂ : 4608 * M ^ 2 * 128 ≤ G.s := by exact_mod_cast (by linarith : (4608 * (M : ℝ) ^ 2 * 128) ≤ G.s)
  obtain ⟨l₁, l₂, l₃, l₄⟩ := quiet_lengths hs₂ hs₁ hA.margin_ge hA.radius_ge
  have hl64 : 64 * (A.D / 64) ≤ A.D := Nat.mul_div_le _ _
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ = A.D / 64 := ⟨_, rfl⟩
  rw [← hl₀] at l₁ l₂ l₃ hl64 ⊢
  have hls : (G.s : ℝ) ≤ l₀ := by exact_mod_cast l₃
  have hlog : Real.log G.s ≤ Real.log l₀ := Real.log_le_log hs₀ hls
  -- the parameters of the locality theorem
  have scale : LineScale (lineConst r₀) b (2 * G.s) (77 * (κ * (1 + b))) l₀ #(A.bandP v) := by
    have h₀ : lineConst r₀ * (1 + 77 * κ) * (1 + b) ≤ Real.log G.s :=
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs
    refine ⟨by linarith, by positivity, ?_, ?_, ?_⟩
    · have h₁ : lineConst r₀ * (1 + b) ≤ G.s := by
        have : 0 ≤ lineConst r₀ * (77 * κ) * (1 + b) := by positivity
        linarith
      have h₂ : ((4 * G.s ^ 4 : ℕ) : ℝ) ≤ l₀ := Nat.cast_le.mpr l₂
      push_cast at h₂
      calc (lineConst r₀ * (1 + b) * (2 * G.s)) ^ 2 ≤ (G.s * (2 * G.s)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h₁ (by linarith)) 2
        _ = 4 * (G.s : ℝ) ^ 4 := by ring
        _ ≤ _ := h₂
    · refine le_trans ?_ (h₀.trans hlog)
      have h₂ : 0 ≤ lineConst r₀ * b := by positivity
      linarith
    · have h₁ : ((#(A.bandP v) : ℕ) : ℝ) ≤ ((12 * (A.r * A.D) : ℕ) : ℝ) := Nat.cast_le.mpr card_bandP_le
      have h₂ : ((1000 * A.D : ℕ) : ℝ) ≤ A.r := Nat.cast_le.mpr l₄
      push_cast at h₁ h₂
      have h₃ : (1000 : ℝ) ≤ A.r := by
        have : (1 : ℝ) ≤ A.D := by exact_mod_cast (by omega : 1 ≤ A.D)
        linarith
      have h₄ : ((#(A.bandP v) : ℕ) : ℝ) + 2 ≤ (A.r : ℝ) ^ 2 := by nlinarith
      calc Real.log (#(A.bandP v) + 2) ≤ Real.log ((A.r : ℝ) ^ 2) := Real.log_le_log (by positivity) h₄
        _ = 2 * Real.log A.r := by rw [Real.log_pow]; norm_num
        _ ≤ l₀ := by have := hA.log_radius_le; linarith
  have hsm : 32 * (l₀ + 769 * G.M ^ 2 * G.s) < A.D := by
    have h₁ : 769 * G.M ^ 2 * G.s ≤ 4608 * M ^ 2 * G.s := by
      rw [hM]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    omega
  refine ⟨quiet_of_tame t scale l₃ (by omega) (by omega) (by omega) hsm, sum_crossing_le ?_ ?_⟩
  · have h₃ : ((G.s * A.D : ℕ) : ℝ) ≤ A.r := Nat.cast_le.mpr hA.radius_ge
    push_cast at h₃
    exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans h₃
  · have hls₀ : 0 ≤ Real.log G.s := by linarith
    have h₃ : |c| ≤ quietRate r₀ * G.s := by
      have : |c| / quietRate r₀ ≤ G.s := by linarith
      rwa [div_le_iff₀' hq₀] at this
    have h₄ : (G.s : ℝ) * G.s ≤ l₀ := by
      have h₅ : G.s * G.s ≤ 4 * G.s ^ 4 := by
        calc G.s * G.s = 1 * G.s ^ 2 := by ring
          _ ≤ 4 * G.s ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) (by norm_num))
      exact_mod_cast h₅.trans l₂
    calc c * (G.s * Real.log G.s) ≤ |c| * (G.s * Real.log G.s) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      _ ≤ quietRate r₀ * G.s * (G.s * Real.log G.s) := mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ = quietRate r₀ * (G.s * G.s) * Real.log G.s := by ring
      _ ≤ quietRate r₀ * l₀ * Real.log l₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h₄ hq₀.le) hlog hls₀ (by positivity)

/-- The error in the conclusion of Proposition 10 can be increased. -/
theorem linked_mono {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {C : LinkedCut V q}
    {T D κ : Gate V q} {η η' Λ : ℝ} (h : C.Linked T D κ η Λ) (hη : η ≤ η') : C.Linked T D κ η' Λ :=
  { h with
    order_ge := (LinkedCut.smul_weight_mono C.posDef_Q.posSemidef (by linarith)).trans h.order_ge
    order_le := h.order_le.trans (LinkedCut.smul_weight_mono C.posDef_Q.posSemidef (by linarith))
    gram := h.gram.trans hη
    gram_copy := h.gram_copy.trans hη }

end DiskLinked

namespace MeshData
open DiskLinked

/-- **Proposition 10 for the cuts at all disks**, the first pass for the oriented base amplitude
`G.tiltAmp H`. For `log s ≥ C₀ (1 + b)` and the lengths in `DiskScale` there are gates `T v`, `D v` and `κ' v`
on the neighborhood `A.bandW v` of the boundary of the disk with Eqs. (291), (235) and (236), for the
amplitude after all cuts. The error is `e^{-s / 2}`, the ratios have log cost at most `κ (1 + b) r`, and the
physical operation `T v` has log cost at most `κ (1 + b) r D`. The constants depend only on the range and on
the ratio `M` of the lengths. -/
theorem exists_disk_linked (r₀ M : ℕ) : ∃ (C₀ κ : ℝ), 1 ≤ C₀ ∧ 1 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} (H : Interaction L q r₀ b) {G : Scales L r₀} (A : MeshData G)
      (hA : A.DiskScale), G.M = M → C₀ * (1 + b) ≤ Real.log G.s → ∃ T D κ' : Vtx A.n → Gate (Site L) q,
          (∀ v, (A.diskCut hA.reach_le H v).Linked (T v) (D v) (κ' v) (Real.exp (-(G.s / 2)))
            (κ * (1 + b) * A.r)) ∧
          ∀ v, (T v).CostLE (κ * (1 + b) * (A.r * A.D)) := by
  obtain ⟨C₁, κ, c, hC₁, hκ, hκC, hc, hcC, h₁⟩ := exists_bounds r₀ M
  obtain ⟨C₂, hC₂, h₂⟩ := exists_quiet r₀ M (zero_le_one.trans hκ) c
  have hK : 0 ≤ linkedConst := by
    have := polarConst_pos; unfold linkedConst; positivity
  refine ⟨C₁ + C₂ + linkedConst, 13 + 6 * κ, by linarith, by linarith, ?_⟩
  intro L q _ _ b H G A hA hM hs
  have hb := WeightedEvolution.strength_nonneg H
  have hy : 1 ≤ 1 + b := by linarith
  have hs₀ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
  have hlen := A.band_lengths
  have hr₁ : (1 : ℝ) ≤ A.r := by exact_mod_cast (by omega : 1 ≤ A.r)
  have hD₁ : (1 : ℝ) ≤ A.D := by exact_mod_cast (by omega : 1 ≤ A.D)
  have hDr : (A.D : ℝ) ≤ A.r := by exact_mod_cast (by omega : A.D ≤ A.r)
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := scalars hs₀ hy (by linarith) hs (by linarith) hA.log_radius_le
  have b₁ := h₁ H A hA hM (threshold hb hs (by linarith))
  have q₁ := fun v => h₂ H A hA hM (threshold hb hs (by linarith)) v (b₁ v).2
  have hc₂ : 2 ≤ c * Real.log G.s := by
    have h : 2 / c ≤ Real.log G.s := by linarith
    rwa [div_le_iff₀' hc] at h
  have herr : linkedErr (formErr c G.s A.r) (κ * (1 + b) * A.r) (12 * (1 + b) * (A.r * A.D)) G.s ≤
      Real.exp (-(G.s / 2)) :=
    linked_small (by linarith) (by linarith) hκ (by linarith) hy e₃ hD₁ hDr e₅ e₆
      (by unfold formErr; positivity) (error_small (by linarith) (by linarith) hA.log_radius_le hc₂)
  obtain ⟨T, D, κ', h₃, h₄⟩ := CutFamily.exists_linked (F := A.diskCuts hA.reach_le H)
    (MeshAmplitude.stepRule_isUnitary G q) (fun v => (b₁ v).1) (fun v => (q₁ v).1) (fun v => (q₁ v).2)
    (herr.trans (Real.exp_le_one_iff.mpr (by linarith)))
  have hle : κ * (1 + b) * A.r ≤ (13 + 6 * κ) * (1 + b) * A.r := by gcongr; linarith
  refine ⟨T, D, κ', fun v => ?_, fun v => (h₄ v).mono ?_⟩
  · have h := linked_mono (h₃ v) herr
    exact { h with
      norm_T := h.norm_T.trans (Real.exp_le_exp.mpr (by linarith))
      norm_T_inv := h.norm_T_inv.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
      norm_κ := h.norm_κ.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by norm_num))
      norm_κ_inv := h.norm_κ_inv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by norm_num)) }
  · have h₅ : (1 : ℝ) ≤ (1 + b) * (A.r * A.D) :=
      one_le_mul_of_one_le_of_one_le hy (one_le_mul_of_one_le_of_one_le hr₁ hD₁)
    have h₆ : κ * (1 + b) * A.r ≤ κ * (1 + b) * (A.r * A.D) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hD₁) (by positivity)
    linarith

end MeshData

namespace DiskLinked
open MeshData

/-- **The entropy beats the costs.** Here `u = r D`, and `2 w` with `w = r² e^{-8 (1 + b)}` is the lower bound
for the entropy of the disk. The number of temporary and mixed sites is `n`, and `n'` is the number of sites
of the band in the disk. -/
theorem insertion_small {q n n' : ℕ} (hq : 1 ≤ q) {s u w Λ κ : ℝ} (hs : 1000 ≤ s) (hu : s ≤ u)
    (hn : (n : ℝ) ≤ 101 * u) (hn' : (n' : ℝ) ≤ 12 * u) (hΛ : 4 * Λ ≤ 4 * κ * u)
    (hw : (5 + 4 * κ + 164 * Real.log q) * u ≤ w) :
    Real.exp (-(s / 2)) + 32 * Real.exp (4 * Λ) * (((q : ℝ) ^ n) ^ (3 / 2 : ℝ) * (q : ℝ) ^ n') *
      Real.exp (-(2 * w) / 2) ≤ Real.exp (-(s / 4)) := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have e₁ : ((q : ℝ) ^ n) ^ (3 / 2 : ℝ) = Real.exp (3 / 2 * (n * Real.log q)) := by
    rw [Real.rpow_def_of_pos (pow_pos hq₀ n), Real.log_pow, mul_comm]
  have e₂ : (q : ℝ) ^ n' = Real.exp (n' * Real.log q) := by
    rw [mul_comm, ← Real.rpow_natCast, Real.rpow_def_of_pos hq₀]
  have e₃ : (32 : ℝ) ≤ Real.exp 4 := by
    have h := Real.sum_le_exp_of_nonneg (x := 4) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have h₁ : 32 * Real.exp (4 * Λ) * (((q : ℝ) ^ n) ^ (3 / 2 : ℝ) * (q : ℝ) ^ n') * Real.exp (-(2 * w) / 2) ≤
      Real.exp (-s) := by
    calc _ ≤ Real.exp 4 * Real.exp (4 * Λ) * (((q : ℝ) ^ n) ^ (3 / 2 : ℝ) * (q : ℝ) ^ n') *
          Real.exp (-(2 * w) / 2) := by gcongr
      _ = Real.exp (4 + 4 * Λ + (3 / 2 * (n * Real.log q) + n' * Real.log q) + -(2 * w) / 2) := by
          rw [e₁, e₂]; simp only [← Real.exp_add]
      _ ≤ Real.exp (-s) := by
          refine Real.exp_le_exp.mpr ?_
          have h₂ : 3 / 2 * (n * Real.log q) + n' * Real.log q ≤ 164 * Real.log q * u := by nlinarith
          linarith
  have h₂ : 2 * Real.exp (-(s / 2)) ≤ Real.exp (-(s / 4)) := by
    have e : Real.exp (-(s / 4)) = Real.exp (s / 4) * Real.exp (-(s / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by have := Real.add_one_le_exp (s / 4); linarith) (Real.exp_pos _).le
  have h₃ : Real.exp (-s) ≤ Real.exp (-(s / 2)) := Real.exp_le_exp.mpr (by linarith)
  linarith

end DiskLinked

namespace MeshData
open DiskLinked

/-- **The insertion of the inside of a disk**, the condition `CutPass.Fresh` for the first pass. The temporary
sites are the sites `(A.dsk v).used` of the opened disk, and at most one of the other sites of the disk holds
a mixed spin, for instance the center, see `DiskData.center_notMem_used`. By Lemma 15 for the unused sites,
the density of the disk has norm at most `e^{-2 r² e^{-8 (1 + b)}}`. This beats all costs because of
`s D ≤ r`. The four equations for `P` hold by definition for `P = (A.diskCuts hA.reach_le H).pass …`. The
constant depends on the range, on the ratio `M`, on the constant `κ` in the costs, and on the dimension
`q ≥ 2` of a spin. -/
theorem exists_disk_fresh (r₀ M q : ℕ) (hq : 2 ≤ q) {κ : ℝ} (hκ : 1 ≤ κ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L : ℕ} [NeZero L] [NeZero q] {b : ℝ} (H : Interaction L q r₀ b) {G : Scales L r₀} (A : MeshData G)
      (hA : A.DiskScale), G.M = M → C₀ * (1 + b) ≤ Real.log G.s → ∀ {v : Vtx A.n} {T D κ' : Gate (Site L) q},
          (A.diskCut hA.reach_le H v).Linked T D κ' (Real.exp (-(G.s / 2))) (κ * (1 + b) * A.r) →
          ∀ {δ Λ' : ℝ} {c : ℕ} {P : CutPass (Site L) q (Vtx A.n) δ Λ' c}, P.N v = (A.dsk v).disk →
            P.zone v = A.bandW v → P.T v = T.op → P.Rin v = (A.diskCuts hA.reach_le H).Rin v →
            ∀ {X : Finset (Site L)}, X ⊆ (A.dsk v).disk \ (A.dsk v).used → #X ≤ 1 →
              P.Fresh v (A.dsk v).used X (Real.exp (-(G.s / 4))) := by
  obtain ⟨C₁, κ₁, c₁, hC₁, hκ₁, -, hc₁, hcC, h₁⟩ := exists_bounds r₀ M
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  refine ⟨C₁ + 8 + (5 + 4 * κ + 164 * Real.log q), by linarith, ?_⟩
  intro L _ _ b H G A hA hM hs v T D κ' hT δ Λ' c P hN hW hPT hR X hX hX₁
  have hb := WeightedEvolution.strength_nonneg H
  have hy : 1 ≤ 1 + b := by linarith
  have hs₀ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
  have hlen := A.band_lengths
  have hr₁ : (1 : ℝ) ≤ A.r := by exact_mod_cast (by omega : 1 ≤ A.r)
  have hD₁ : (1 : ℝ) ≤ A.D := by exact_mod_cast (by omega : 1 ≤ A.D)
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := scalars hs₀ hy (by linarith) hs (by linarith) hA.log_radius_le
  -- the density of the inside
  have hform : ‖((A.diskCuts hA.reach_le H).cut v).form.E - 1‖ ≤ 1 / 4 := by
    refine (h₁ H A hA hM (threshold hb hs (by linarith)) v).1.err_form.trans ?_
    have hc₂ : 2 ≤ c₁ * Real.log G.s := by
      have h : 2 / c₁ ≤ Real.log G.s := by linarith
      rwa [div_le_iff₀' hc₁] at h
    refine (error_small (by linarith) (by linarith) hA.log_radius_le hc₂).trans ?_
    have h₂ := Real.add_one_le_exp (G.s : ℝ)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (A.r : ℝ) ^ 2 * Real.exp (-8 * (1 + b)) := ⟨_, rfl⟩
  have hwu : (5 + 4 * κ + 164 * Real.log q) * (A.r * A.D) ≤ w := by
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 5 + 4 * κ + 164 * Real.log q := ⟨_, rfl⟩
    have hB₀ : 0 ≤ B := by rw [hB]; linarith
    rw [← hB] at hs ⊢
    have h₂ : B * Real.exp (8 * (1 + b)) ≤ G.s := by
      have h₃ : B ≤ Real.exp (B * (1 + b)) := by
        have h₄ := Real.add_one_le_exp (B * (1 + b))
        have h₅ : B ≤ B * (1 + b) := le_mul_of_one_le_right hB₀ hy
        linarith
      calc _ ≤ Real.exp (B * (1 + b)) * Real.exp (8 * (1 + b)) :=
            mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
        _ ≤ Real.exp (Real.log G.s) := by
            rw [← Real.exp_add, Real.exp_le_exp]
            have : 0 ≤ C₁ * (1 + b) := by positivity
            linarith
        _ = G.s := Real.exp_log hs₀
    have h₃ : ((G.s * A.D : ℕ) : ℝ) ≤ A.r := Nat.cast_le.mpr hA.radius_ge
    push_cast at h₃
    have h₄ : B * Real.exp (8 * (1 + b)) * A.D ≤ A.r := (mul_le_mul_of_nonneg_right h₂ (by linarith)).trans h₃
    have h₅ : Real.exp (8 * (1 + b)) * Real.exp (-8 * (1 + b)) = 1 := by
      rw [← Real.exp_add]; simp
    calc _ = B * (A.r * A.D) * (Real.exp (8 * (1 + b)) * Real.exp (-8 * (1 + b))) := by rw [h₅, mul_one]
      _ = B * Real.exp (8 * (1 + b)) * A.D * (A.r * Real.exp (-8 * (1 + b))) := by ring
      _ ≤ A.r * (A.r * Real.exp (-8 * (1 + b))) := mul_le_mul_of_nonneg_right h₄ (by positivity)
      _ = w := by rw [hw]; ring
  have hsD : (G.s : ℝ) ≤ A.D := by
    have h₂ : G.s ≤ G.s ^ 6 := Nat.le_self_pow (by norm_num) _
    exact_mod_cast h₂.trans hA.margin_ge
  have hu : (G.s : ℝ) ≤ A.r * A.D := hsD.trans (le_mul_of_one_le_left (by linarith) hr₁)
  have hu₁ : (1 : ℝ) ≤ A.r * A.D := one_le_mul_of_one_le_of_one_le hr₁ hD₁
  have hm : ‖(((A.diskCuts hA.reach_le H).cut v).linkedCut (MeshAmplitude.stepRule_isUnitary G q)).m‖ ≤
      Real.exp (-(2 * w)) := by
    refine (AmpCut.norm_m_le _ _ hq (Y := (A.dsk v).disk \ (A.dsk v).used) sdiff_subset (b := b)
      (fun x _ => ?_) hb hform).trans ?_
    · refine (sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun Z _ _ => norm_nonneg _).trans (H.strength x)
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hZ).2⟩
    · have h₂ : ((A.r ^ 2 : ℕ) : ℝ) ≤ #((A.dsk v).disk \ (A.dsk v).used) :=
        Nat.cast_le.mpr (A.dsk v).le_card_unused
      push_cast at h₂
      have h₃ : 3 * w ≤ 3 * #((A.dsk v).disk \ (A.dsk v).used) * Real.exp (-8 * (1 + b)) := by
        rw [hw]
        have := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (-8 * (1 + b))).le
        linarith
      have h₄ : (3 : ℝ) ≤ Real.exp w := by
        have h₅ := Real.add_one_le_exp w
        have h₆ : 5 * (A.r * A.D : ℝ) ≤ w := le_trans (by nlinarith) hwu
        linarith
      calc _ ≤ Real.exp w * Real.exp (-(3 * w)) :=
            mul_le_mul h₄ (Real.exp_le_exp.mpr (neg_le_neg h₃)) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hused : (A.dsk v).used ⊆ (A.dsk v).disk := filter_subset _ _
  -- the numbers of sites
  have hn : (((#(A.dsk v).used + #X : ℕ)) : ℝ) ≤ 101 * (A.r * A.D) := by
    have h₂ : ((#(A.dsk v).used : ℕ) : ℝ) ≤ ((100 * A.r * A.D : ℕ) : ℝ) :=
      Nat.cast_le.mpr (A.dsk v).card_used_le
    have h₃ : ((#X : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hX₁
    push_cast at h₂ ⊢
    linarith
  have hn' : ((#(A.bandW v ∩ (A.dsk v).disk) : ℕ) : ℝ) ≤ 12 * (A.r * A.D) := by
    have h₂ : ((#(A.bandW v ∩ (A.dsk v).disk) : ℕ) : ℝ) ≤ ((12 * (A.r * A.D) : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card inter_subset_left).trans (A.card_bandW_le v))
    push_cast at h₂
    exact h₂
  have hΛ : 4 * (κ * (1 + b) * A.r) ≤ 4 * κ * (A.r * A.D) := by
    have h₂ : (1 + b) * A.r ≤ A.r * A.D := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (e₃.trans hsD) (by linarith)
    nlinarith
  refine CutFamily.fresh (F := A.diskCuts hA.reach_le H) hT hN hW hPT hR hused hX (H := 2 * w) hm
    (insertion_small (by omega) (by linarith) hu hn hn' hΛ hwu) ?_
  have h₂ := Real.add_one_le_exp (G.s / 4 : ℝ)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

end MeshData

namespace LengthConsts
variable {K : LengthConsts} {y : ℝ} {s r₀ : ℕ}

/-- The margin contains the factor `10^16 s^7`. -/
theorem le_margin (h : K.Good y s r₀) : 10 ^ 16 * s * s ^ 6 ≤ K.margin y s := by
  have h₁ : 1 * (1 * s) ≤ K.cand y s * (K.Ch * s) :=
    Nat.mul_le_mul h.one_le_cand (Nat.mul_le_mul_right _ K.one_le_Ch)
  calc 10 ^ 16 * s * s ^ 6 = 10 ^ 6 * (10 ^ 5 * (10 ^ 5 * (1 * (1 * s))) * s ^ 6) := by ring
    _ ≤ 10 ^ 6 * (10 ^ 5 * (10 ^ 5 * (K.cand y s * (K.Ch * s))) * s ^ 6) := by gcongr
    _ = K.margin y s := by unfold margin endWidth markGap spacing; ring

/-- **The lengths of the mesh satisfy the conditions of the first pass**: the hypothesis `DiskScale` of
`MeshData.exists_disk_linked` holds for `log s ≥ C y`. The constant depends only on the constants `K`. -/
theorem exists_diskScale (K : LengthConsts) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {L r₀ : ℕ} {y : ℝ} {G : Scales L r₀}
    (h : K.Good y G.s r₀) (hM : G.M = 10000) (hL : 100 * K.ringRadius y G.s ≤ L), C * y ≤ Real.log G.s →
      ∀ A : MeshData G, A.toDiskLengths = K.diskLengths y G h hM hL →
        A.DiskScale := by
  obtain ⟨C, hC, h₁⟩ := exists_log_ringRadius_le K
  refine ⟨1 + 12000 * C, by linarith, ?_⟩
  intro L r₀ y G h hM hL hs A hA
  have hy := h.one_le_y
  have hs₀ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
  have hD : A.D = K.margin y G.s := congrArg DiskLengths.D hA
  have hr : A.r = K.ringRadius y G.s := congrArg DiskLengths.r hA
  have h₂ := le_margin h
  have hs₁ : 1 ≤ G.s ^ 6 := Nat.one_le_pow _ _ G.s_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hD, hM]
    refine le_trans ?_ h₂
    calc 32 * (769 * 10000 ^ 2 * G.s) = 32 * (769 * 10000 ^ 2) * G.s * 1 := by ring
      _ ≤ 10 ^ 16 * G.s * G.s ^ 6 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hs₁
  · rw [hD]
    refine le_trans ?_ h₂
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) G.s_pos)
  · rw [hD, hr, ringRadius, mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by norm_num)
  · rw [hr]
    obtain ⟨-, h₃⟩ := h₁ h
    set x := Real.log G.s with hx
    have hx₁ : 1 + 12000 * C ≤ x := (le_mul_of_one_le_right (by linarith) hy).trans hs
    have hyx : y ≤ x := (le_mul_of_one_le_left (by linarith) (by linarith)).trans hs
    have hx₀ : 0 ≤ x := by linarith
    have h₄ : y ^ 2 * x ^ 2 ≤ x ^ 4 := by
      calc y ^ 2 * x ^ 2 ≤ x ^ 2 * x ^ 2 := by gcongr
        _ = x ^ 4 := by ring
    have h₅ : x ^ 5 / 120 ≤ G.s := by
      have h₆ := Real.pow_div_factorial_le_exp x hx₀ 5
      rw [hx, Real.exp_log hs₀, ← hx] at h₆
      norm_num [Nat.factorial] at h₆
      exact h₆
    have h₇ : 12000 * C * x ^ 4 ≤ x ^ 5 := by
      calc 12000 * C * x ^ 4 ≤ x * x ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x ^ 5 := by ring
    calc 100 * Real.log (K.ringRadius y G.s) ≤ 100 * (C * (y ^ 2 * x ^ 2)) := by linarith
      _ ≤ 100 * (C * x ^ 4) := by gcongr
      _ ≤ x ^ 5 / 120 := by linarith
      _ ≤ _ := h₅

end LengthConsts

end GibbsDepth
