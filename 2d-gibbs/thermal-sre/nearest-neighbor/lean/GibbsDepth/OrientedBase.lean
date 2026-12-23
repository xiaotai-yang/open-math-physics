import GibbsDepth.OrientedBaseAux
import GibbsDepth.ThermalList
import GibbsDepth.WeightedEvolution

/-!
# Lemma 13: the oriented base amplitude and its regularity

The base amplitude of Proposition 5 is `V† S`, where `V = G.Vamp H 0` is the product of the right steps at
comparison level `0` and `S = G.cellRoot H` the root of the cells. Its density is the density of `V† S U`
for the product `U = G.Uamp H 0` of the unitary steps. Section 11.1 moves the unitary to the physical side:
`V† S U = F L` with the **oriented amplitude** `L = U† S V~`, `Scales.tiltAmp`. The gates of `V~` are close
to those of `V`, and `F` is a product of weak gates of radius `O(s)`.

**Main results.** All constants depend only on the range `r₀` and on the ratio `M` of the lengths.
* `oriented_base`: **Lemma 13**, Eq. (214). `oriented_layers`: the bounded layers of `V~`.
  `oriented_base_late` moves only the steps of the terms of late stages.
* `oriented_regular`: Eq. (249), `L = Z e^{-K/2} E`, where `Z` and `E` are ordered products of weak local
  gates with lengths, sorted into layers, see `GradedLayers`.
* `oriented_errors`: `N⁻¹ (E - 1) N` is small for every product `N` of gates along lines, see `AlongLines`.
  The same for `Z`, the inverses and the adjoints. `oriented_cut_errors` is the case where `N` is the ratio
  of the right gates for a cut.

**The right gates as a gate rule.** `Scales.schedule` and `Scales.ops` describe the restoration in the
language of `RegularAmplitude.lean`, and `Scales.work` is the patchwork. The right gates are
`Scales.tiltRule = (P.rule rapid_F).mul Scales.correction`. Hence they are local, they are the identity
where a term vanishes, and they split if the terms split, see `Scales.tiltRule_congr`,
`Scales.tiltRule_of_zero`, `Scales.tiltRule_split` and `Scales.tiltRule_delete`.

**Deleting terms.** `Interaction.only` keeps a part of the terms. This is the operation `Ops.keep` or
`Ops.cut`, see `Scales.ops_only` and `Scales.ops_cut`, so all results apply to the remaining interaction.
* `Scales.tiltAmp_cut`: `U_∂ L(H) = L(H') G_∂`, where `U_∂` and `G_∂` act within distance `O(s)` of the
  deleted terms. `Scales.tiltAmp_split`: `L(H')` is the product of the oriented amplitudes of the pieces.
* `exists_cell_cost`, `exists_norm_ratio_le`, `exists_alongLines_ratio`: the costs of the right gates and of
  `G_∂`. `Scales.alongLines_steps`: the same for the plain steps along lines.
* `Schedule.Patches.rightRule_eq_of_sameIn` compares the right gates in two schedules.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

open OrientedBase Restoration Schedule

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L]

/-! ### The schedule of the restoration -/

/-- **The schedule of the restoration** of `Restoration.lean`. The atoms are the supports of the terms. The
terms inside the cells are the root atoms, and the crossing terms are the anchors, in the order of
`Scales.order`. -/
def schedule : Schedule (Site L) (Finset (Site L)) where
  S Z := Z
  root := G.internal
  order := G.order
  nodup := G.nodup_order
  notMem_root Z hZ h := by
    have h₁ := (G.mem_order.mp hZ).1
    rw [G.mem_internal.mp h] at h₁
    exact lt_irrefl _ h₁

/-- The terms of an interaction as operators for the schedule. -/
def ops {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) : G.schedule.Ops q :=
  ⟨H.term, H.hermitian, H.support⟩

/-- The present terms are the atoms before an anchor. -/
theorem schedule_before (Z : Finset (Site L)) : G.schedule.before Z = G.present Z := rfl

/-! ### Cones at comparison level `0` -/

/-- **Cones of the regions.** Through any part of the steps at level `0` cones have radius at most `388 l₀`,
in both directions of the list. -/
theorem cone_region_subset {q : ℕ} {l : List (Finset (Site L))} (hl : l.Sublist G.order)
    {g : Finset (Site L) → Gate (Site L) q} (hg : ∀ Z ∈ l, (g Z).supp ⊆ G.region 0 Z)
    (W : Finset (Site L)) : cone (l.map g) W ⊆ thicken W (388 * G.side 0) ∧
      cone (l.map g).reverse W ⊆ thicken W (388 * G.side 0) := by
  let E (b : ℕ × (ℕ × ℕ)) : Finset (Site L) := thicken (tile L (G.num 0) b.2) (G.len 0 / 100)
  have hls := G.len_le_side (Nat.zero_le G.p)
  have hE : ∀ b, E b ⊆ G.zone 0 b.2 := fun b => thicken_mono Subset.rfl (by omega)
  have hD : ∀ b, DiamLE (E b) (2 * G.side 0 + 2 * (G.len 0 / 100)) := fun b =>
    (tile_diamLE (G.num_pos 0) b.2).thicken _
  have hlev : ∀ Z ∈ l, 1 ≤ G.lev Z := fun Z hZ => (G.mem_order.mp (hl.subset hZ)).1
  have hW : ∀ Z ∈ l, (g Z).supp ⊆ E (G.block 0 Z) := fun Z hZ => by
    refine (hg Z hZ).trans ?_
    rw [G.region_of_lt (hlev Z hZ)]
    exact thicken_mono (singleton_subset_iff.mpr (mem_tile_self _ _)) le_rfl
  have hf := G.height_lt (i := 0) (lo := 1) (Nat.zero_le _) (Nat.zero_le _) le_rfl
  have hp : l.Pairwise fun Y Z => ¬ Disjoint (E (G.block 0 Y)) (E (G.block 0 Z)) →
      G.block 0 Y = G.block 0 Z ∨ G.height 0 1 (G.block 0 Y) < G.height 0 1 (G.block 0 Z) :=
    (G.pairwise_height (Nat.zero_le _) (Nat.zero_le _) le_rfl hl hlev).imp fun h hd =>
      h fun hd' => hd (disjoint_of_subset_left (hE _) (disjoint_of_subset_right (hE _) hd'))
  have hR : (0 + 4 - 1) * 64 * (2 * G.side 0 + 2 * (G.len 0 / 100)) ≤ 388 * G.side 0 := by omega
  refine ⟨(cone_subset (β := G.block 0) hf hD hW hp W).trans (thicken_mono Subset.rfl hR), ?_⟩
  rw [← List.map_reverse]
  refine (cone_subset (β := G.block 0) (f := fun b => (0 + 4 - 1) * 64 - 1 - G.height 0 1 b)
    (fun b => by have := hf b; dsimp only; omega) hD (fun Z hZ => hW Z (List.mem_reverse.mp hZ)) ?_ W).trans
    (thicken_mono Subset.rfl hR)
  rw [List.pairwise_reverse]
  refine hp.imp fun {Y Z} h₁ hd => ?_
  rcases h₁ fun h => hd h.symm with h₂ | h₂
  · exact Or.inl h₂.symm
  · have h₃ := hf (G.block 0 Z)
    right
    dsimp only
    omega

/-- The same for the sets that are reached along the regions. -/
theorem reached_region_subset {l : List (Finset (Site L))} (hl : l.Sublist G.order)
    (W : Finset (Site L)) :
    W ∪ suppUnion (G.region 0) (reached (G.region 0) (fun _ => False) l W) ⊆
        thicken W (388 * G.side 0) ∧
      W ∪ suppUnion (G.region 0) (reached (G.region 0) (fun _ => False) l.reverse W) ⊆
        thicken W (388 * G.side 0) := by
  have h := G.cone_region_subset (q := 0) hl (g := fun Z => Gate.idle (G.region 0 Z))
    (fun _ _ => Subset.rfl) W
  rw [← List.map_reverse, cone_map, cone_map] at h
  exact h

/-! ### The patches -/

/-- The cells within distance `389 l₀` of the anchor of `Z`. -/
def core (Z : Finset (Site L)) : Finset (Site L) :=
  {x | G.idx 0 x ∈ (thicken {anchor Z} (389 * G.side 0)).image (G.idx 0)}

/-- The ball of radius `780 l₀` about the anchor of `Z`. -/
def patch (Z : Finset (Site L)) : Finset (Site L) := thicken {anchor Z} (780 * G.side 0)

theorem subset_core (Z : Finset (Site L)) : thicken {anchor Z} (389 * G.side 0) ⊆ G.core Z := fun x hx => by
  rw [core, mem_filter_univ]
  exact mem_image_of_mem _ hx

/-- Two sites of one cell are at distance at most `2 l₀`. -/
theorem dist_le_of_idx_eq {x y : Site L} (h : G.idx 0 x = G.idx 0 y) : Site.dist x y ≤ 2 * G.side 0 :=
  tile_diamLE (G.num_pos 0) (G.idx 0 y) x (mem_tile.mpr h) y (mem_tile_self _ y)

theorem mem_core {Z : Finset (Site L)} {x : Site L} :
    x ∈ G.core Z ↔ ∃ y, Site.dist y (anchor Z) ≤ 389 * G.side 0 ∧ G.idx 0 y = G.idx 0 x := by
  rw [core, mem_filter_univ, mem_image]
  simp only [mem_ball]

theorem core_subset (Z : Finset (Site L)) : G.core Z ⊆ thicken {anchor Z} (391 * G.side 0) := by
  intro x hx
  obtain ⟨y, hy, h₁⟩ := G.mem_core.mp hx
  have h₂ := G.dist_le_of_idx_eq h₁.symm
  have h₃ := Site.dist_triangle x y (anchor Z)
  rw [mem_ball]
  omega

theorem patch_diamLE (Z : Finset (Site L)) : DiamLE (G.patch Z) (1560 * G.side 0) := by
  intro x hx y hy
  rw [patch, mem_ball] at hx hy
  have h₁ := Site.dist_triangle x (anchor Z) y
  have h₂ := Site.dist_comm (anchor Z) y
  omega

theorem anchor_mem_patch (Z : Finset (Site L)) : anchor Z ∈ G.patch Z := by
  rw [patch, mem_ball, Site.dist_self]; exact Nat.zero_le _

theorem region_subset_patch {Z : Finset (Site L)} (hZ : Z ∈ G.order) : G.region 0 Z ⊆ G.patch Z := by
  have h := G.len_le_side (Nat.zero_le G.p)
  rw [G.region_of_lt (G.mem_order.mp hZ).1]
  exact thicken_mono Subset.rfl (by omega)

/-- **The patches of the restoration at comparison level `0`.** -/
def patches : G.schedule.Patches (G.region 0) where
  core := G.core
  patch := G.patch
  subset _ hZ := G.subset_region 0 (G.mem_order.mp hZ).2
  region_subset _ hZ := G.region_subset_patch hZ

theorem fits {Z : Finset (Site L)} (hZ : Z ∈ G.order) : G.patches.Fits Z where
  root Y hY := by
    have hY : G.Inside 0 Y := G.lev_le_iff.mp (G.mem_internal.mp hY).le
    by_cases h : ∃ x ∈ Y, x ∈ G.core Z
    · obtain ⟨x, hx, hxZ⟩ := h
      obtain ⟨z, hz, h₁⟩ := G.mem_core.mp hxZ
      exact Or.inl fun y hy => G.mem_core.mpr ⟨z, hz, h₁.trans (hY x hx y hy)⟩
    · push Not at h
      exact Or.inr (disjoint_left.mpr h)
  back := by
    have h := G.len_le_side (Nat.zero_le G.p)
    refine (G.reached_region_subset (List.Sublist.refl _) _).2.trans (Subset.trans ?_ (G.subset_core Z))
    rw [G.region_of_lt (G.mem_order.mp hZ).1]
    exact (thicken_thicken_subset _ _ _).trans (thicken_mono Subset.rfl (by omega))
  forth := by
    refine (G.reached_region_subset (List.Sublist.refl _) _).1.trans ?_
    refine (thicken_mono (G.core_subset Z) le_rfl).trans ?_
    exact (thicken_thicken_subset _ _ _).trans (thicken_mono Subset.rfl (by omega))

/-! ### The rules -/

variable {q : ℕ} {ν : ℝ → ℂ}

/-- The steps of the comparison at level `0` as a gate rule. The kernel `nuA` gives the unitary steps and
`nuF` the right steps. -/
def stepRule (hν : RapidKernel ν) : GateRule G.schedule q := G.patches.stepRule hν

/-- The deviations `U⁻¹ link V` in the proof of Lemma 13 as a gate rule, for either kernel. -/
def devRule (hν : RapidKernel ν) : GateRule G.schedule q := G.patches.devRule hν

/-- **The corrections of the right gates in Lemma 13** as a gate rule for the schedule of the restoration. -/
def correction : GateRule G.schedule q := G.patches.correction

/-- **The right gates `V~` of Lemma 13** as a gate rule for the schedule of the restoration. Each of them is
the product of the right step and of its correction. -/
def tiltRule : GateRule G.schedule q := (G.stepRule rapid_F).mul G.correction

section Relations
variable {b : ℝ} (H : Interaction L q r₀ b)

/-- **The restoration at comparison level `0` as a patchwork.** The atoms are the terms of `H`, and the
regions are the balls of radius `s / 100` about the anchors. -/
def work : Patchwork (Site L) q (Finset (Site L)) := G.patches.work (G.ops H)

theorem work_rule (hν : RapidKernel ν) : (G.work H).rule hν = G.stepRule hν := rfl

theorem tiltRule_eq : G.tiltRule = ((G.work H).rule rapid_F).mul G.correction := rfl

theorem work_Uamp : (G.work H).Uamp = G.Uamp H 0 := rfl

theorem work_Vamp : (G.work H).Vamp = G.Vamp H 0 := rfl

theorem work_Vinv : (G.work H).Vinv = G.Vinv H 0 := rfl

theorem work_S₀ : (G.work H).S₀ = G.cellRoot H := rfl

theorem work_K : (G.work H).K = H.energy := by
  rw [← G.cellHam_add_sum H, Patchwork.K_eq_add]
  rfl

theorem work_Uex : (G.work H).Uex = G.Uamp H G.p := by
  rw [Patchwork.Uex, Patchwork.exSteps_eq, Uamp_top]; rfl

theorem work_Vex : (G.work H).Vex = G.Vamp H G.p := by
  rw [Patchwork.Vex, Patchwork.exSteps_eq, Vamp_top]; rfl

theorem work_VexInv : (G.work H).VexInv = G.Vinv H G.p := by
  have h₁ := (G.work H).VexInv_mul_Vex
  rw [work_Vex] at h₁
  calc (G.work H).VexInv = (G.work H).VexInv * (G.Vamp H G.p * G.Vinv H G.p) := by
        rw [Vamp_mul_Vinv, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]

theorem stepRule_op (hν : RapidKernel ν) (Z : Finset (Site L)) :
    ((G.stepRule hν).gate (G.ops H) Z).op = (G.stepGate H hν 0 Z).op := rfl

theorem stepRule_inv (hν : RapidKernel ν) (Z : Finset (Site L)) :
    ((G.stepRule hν).gate (G.ops H) Z).inv = (G.stepGate H hν 0 Z).inv := rfl

theorem gprod_stepRule (hν : RapidKernel ν) (l : List (Finset (Site L))) :
    gprod (l.map ((G.stepRule hν).gate (G.ops H))) = gprod (l.map (G.stepGate H hν 0)) :=
  gprod_map_congr fun _ _ => rfl

theorem stepRule_prod_A : (G.stepRule rapid_A).prod (G.ops H) = G.Uamp H 0 := by
  rw [Uamp_eq]; exact G.gprod_stepRule H rapid_A _

theorem stepRule_prod_F : (G.stepRule rapid_F).prod (G.ops H) = G.Vamp H 0 := by
  rw [Vamp_eq]; exact G.gprod_stepRule H rapid_F _

/-- The amplitude `V† S(0) U` of the proof of Lemma 13. -/
theorem partAmp_order : G.patches.partAmp (G.ops H) G.order =
    (G.Vamp H 0)ᴴ * G.cellRoot H * G.Uamp H 0 := by
  rw [← stepRule_prod_A, ← stepRule_prod_F]; rfl

end Relations

end Scales

/-! ### The deviations are small -/

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b)

/-! ### The interaction on a patch -/

/-- The strength of the crossing terms on a patch, in units of `b s`. -/
def patchConst (r₀ M : ℕ) : ℝ := 9 * 1561 ^ 2 * (4 * r₀ * M)

theorem patchConst_nonneg (r₀ M : ℕ) : 0 ≤ patchConst r₀ M := by unfold patchConst; positivity

/-- **The strength of the crossing terms on a patch** is `O(b s)`, since they sit at the boundaries of the
cells. -/
theorem sum_patch_le (Z : Finset (Site L)) :
    ∑ Y ∈ G.crossing with anchor Y ∈ G.patch Z, ‖H.term Y‖ ≤ patchConst r₀ G.M * (b * G.s) := by
  have h₁ := G.sum_crossing_anchor_le H (j := 0) (G.patch_diamLE Z)
  have h₂ : 1560 * G.side 0 / G.side 0 = 1560 := Nat.mul_div_cancel _ (G.side_pos 0)
  rw [h₂] at h₁
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_) fun _ _ _ => norm_nonneg _) (h₁.trans ?_)
  · obtain ⟨h₃, h₄⟩ := mem_filter.mp hY
    exact mem_filter.mpr ⟨h₃, (G.mem_crossing.mp h₃).1, h₄⟩
  · have h₃ : ((9 * (1 + 1560) ^ 2 * (4 * r₀ * (G.side 0 + 1)) : ℕ) : ℝ) ≤
        ((9 * 1561 ^ 2 * (4 * r₀ * (G.M * G.s)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ G.side_zero_succ_le))
    refine (mul_le_mul_of_nonneg_right h₃ (strength_nonneg H)).trans_eq ?_
    rw [patchConst]; push_cast; ring

/-- The interaction on the patch of `Z` before `Z` is restored. -/
def nearInt (Z : Finset (Site L)) : Interaction L q r₀ b :=
  H.rescale (fun Y => if Y ∈ G.present Z ∧ Y ⊆ G.patch Z then 1 else 0) fun Y => by
    dsimp only; split_ifs <;> simp

theorem ops_nearInt (Z : Finset (Site L)) :
    G.ops (G.nearInt H Z) = G.patches.near (G.ops H) Z := by
  ext1 Y
  by_cases h : Y ∈ G.present Z ∧ Y ⊆ G.patch Z
  · have h₁ : (G.nearInt H Z).term Y = H.term Y := by
      rw [nearInt, Interaction.rescale_term, if_pos h, Complex.ofReal_one, one_smul]
    exact h₁.trans (G.patches.near_of_mem (k := G.ops H) h.1 h.2).symm
  · have h₁ : (G.nearInt H Z).term Y = 0 := by
      rw [nearInt, Interaction.rescale_term, if_neg h, Complex.ofReal_zero, zero_smul]
    refine h₁.trans (by_contra fun h₂ => h ?_)
    obtain ⟨h₃, h₄, -⟩ := G.patches.near_ne_zero (k := G.ops H) (Ne.symm h₂)
    exact ⟨h₃, h₄⟩

/-- The slope of the patch. -/
theorem sum_nearInt_le (Z : Finset (Site L)) :
    ∑ Y ∈ G.crossing, ‖(G.nearInt H Z).term Y‖ ≤ patchConst r₀ G.M * (b * G.s) := by
  classical
  refine le_trans ?_ (G.sum_patch_le H Z)
  rw [sum_filter]
  refine sum_le_sum fun Y hY => ?_
  by_cases h : Y ∈ G.present Z ∧ Y ⊆ G.patch Z
  · have h₁ : anchor Y ∈ G.patch Z :=
      h.2 (anchor_mem (G.nonempty_of_lev_pos (G.mem_crossing.mp hY).1))
    rw [nearInt, Interaction.rescale_term, if_pos h, if_pos h₁, Complex.ofReal_one, one_smul]
  · rw [nearInt, Interaction.rescale_term, if_neg h, Complex.ofReal_zero, zero_smul, norm_zero]
    split_ifs
    exacts [norm_nonneg _, le_rfl]

/-- The Hamiltonian on the patch of `Z` before `Z` is restored. -/
theorem near_K (Z : Finset (Site L)) : (G.patches.near (G.ops H) Z).K =
    ∑ Y ∈ G.present Z with Y ⊆ G.patch Z, H.term Y := by
  classical
  rw [Ops.K, sum_filter, ← sum_subset (s₁ := G.present Z)
    (fun Y hY => mem_atoms_of_mem_before (σ := G.schedule) (a := Z) hY) fun Y _ hY => ?_]
  · refine sum_congr rfl fun Y hY => ?_
    split_ifs with h
    · exact G.patches.near_of_mem (k := G.ops H) hY h
    · exact by_contra fun h₁ => h (G.patches.near_ne_zero (k := G.ops H) h₁).2.1
  · exact G.patches.near_of_notMem (k := G.ops H) hY

end Scales

/-! ### Locality of the generators -/

/-- **Exact and restricted generators.** The generator for the terms that are present in any set `A` around
the region of the step differs from the generator of the restricted step by at most `‖P_Z‖ e^{-c s log s}`.
-/
theorem OrientedBase.exists_gen_sub_le (r₀ : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀),
      C₀ * (1 + b) ≤ Real.log G.s → ∀ Z ∈ G.order, ∀ A : Finset (Site L), G.region 0 Z ⊆ A →
        ∀ {ν : ℝ → ℂ}, RapidKernel ν → ∀ w ∈ Set.Icc (0 : ℝ) 1,
          ‖stepGen ν (∑ Y ∈ G.present Z with Y ⊆ A, H.term Y) (H.term Z) w -
              stepGen ν (G.ham H 0 Z) (H.term Z) w‖ ≤
            ‖H.term Z‖ * Real.exp (-(tailRate r₀ / 8) * (G.s * Real.log G.s)) := by
  obtain ⟨C₀, hC₀, h⟩ := stepGen_local r₀
  refine ⟨C₀, hC₀, fun {L q} _ {b} H G hs Z hZ A hA {ν} hν w hw => ?_⟩
  obtain ⟨hlev, hd⟩ := G.mem_order.mp hZ
  have hne := G.nonempty_of_lev_pos hlev
  refine h H H (F := {Y ∈ G.present Z | Y ⊆ A}) (F' := {Y ∈ G.present Z | Y ⊆ G.region 0 Z}) G.s
    (Scales.anchor_mem hne) (G.notMem_filter_present hZ _) (G.notMem_filter_present hZ _) rfl hs
    (fun Y hY => ?_) hν w hw
  by_cases h₀ : H.term Y = 0
  · rw [h₀, ite_self, ite_self]
  · have h₁ : Y ⊆ G.region 0 Z := fun x hx => by
      obtain ⟨y, hy, h₂⟩ := hY
      have h₃ := H.range Y h₀ x hx y hy
      have h₄ := Site.dist_triangle x y (Scales.anchor Z)
      have h₅ := G.hs
      rw [G.region_of_lt hlev, Scales.mem_ball, G.len_zero]
      omega
    simp only [mem_filter, h₁, h₁.trans hA, and_true]

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b)

/-- **The estimate (216) on a patch.** If the crossing terms have total strength at most `Λ`, and the exact
and the restricted generators differ by at most `‖P_Z‖ δ`, the exact and the restricted products agree up to
a relative error. -/
theorem relative_error_le {ν : ℝ → ℂ} (hν : RapidKernel ν) {Λ δ : ℝ} (hδ : 0 ≤ δ)
    (hΛ : ∑ Y ∈ G.crossing, ‖H.term Y‖ ≤ Λ)
    (h : ∀ Z ∈ G.order, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      ‖stepGen ν (∑ Y ∈ G.present Z, H.term Y) (H.term Z) w - stepGen ν (G.ham H 0 Z) (H.term Z) w‖ ≤
        ‖H.term Z‖ * δ) :
    (‖(G.patches.stepRule hν).prod (G.ops H)‖ ≤ Real.exp (flowConst * Λ) ∧
      ‖(G.patches.stepRule hν).prodInv (G.ops H)‖ ≤ Real.exp (flowConst * Λ)) ∧
    ‖(G.patches.stepRule hν).prodInv (G.ops H) * (G.schedule.exactRule hν).prod (G.ops H) - 1‖ ≤
      Real.exp (Real.exp (2 * (flowConst * Λ)) * (Λ * δ)) - 1 ∧
    ‖(G.schedule.exactRule hν).prodInv (G.ops H) * (G.patches.stepRule hν).prod (G.ops H) - 1‖ ≤
      Real.exp (Real.exp (2 * (flowConst * Λ)) * (Λ * δ)) - 1 := by
  set P := G.patches.work (G.ops H) with hP
  have hanch : P.anchors = G.crossing := G.order_toFinset
  have hsum : flowConst * ∑ c ∈ P.anchors, ‖P.k c‖ ≤ flowConst * Λ := by
    rw [hanch]; exact mul_le_mul_of_nonneg_left hΛ flowConst_nonneg
  have h₁ := P.relative_error_gen hν (MatNorm.op _) (Matrix.mul_one 1)
    (ε := fun Z => Real.exp (2 * (flowConst * Λ)) * (‖H.term Z‖ * δ)) fun Z hZ w hw => by
      obtain ⟨t₁, t₂⟩ := P.norm_tail_le hν hZ hw
      rw [MatNorm.op_apply, Patchwork.pull, Matrix.one_mul, Matrix.mul_one, two_mul, Real.exp_add]
      have t₃ : ‖P.genEx ν Z w - P.gen ν Z w‖ ≤ ‖H.term Z‖ * δ := h Z hZ w hw
      have t₁ := t₁.trans (Real.exp_le_exp.mpr hsum)
      have t₂ := t₂.trans (Real.exp_le_exp.mpr hsum)
      have hE := Real.exp_pos (flowConst * Λ)
      calc _ ≤ Real.exp (flowConst * Λ) * (‖H.term Z‖ * δ) * Real.exp (flowConst * Λ) :=
            (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
              (mul_le_mul t₂ t₃ (norm_nonneg _) hE.le)) t₁ (norm_nonneg _)
                (mul_nonneg hE.le (mul_nonneg (norm_nonneg _) hδ)))
        _ = _ := by ring
  have hε : ∑ Z ∈ P.anchors, Real.exp (2 * (flowConst * Λ)) * (‖H.term Z‖ * δ) ≤
      Real.exp (2 * (flowConst * Λ)) * (Λ * δ) := by
    rw [hanch, ← mul_sum, ← sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΛ hδ) (Real.exp_pos _).le
  have hε' := sub_le_sub_right (Real.exp_le_exp.mpr hε) 1
  simp only [MatNorm.op_apply, Matrix.one_mul, Matrix.mul_one] at h₁
  rw [G.patches.exactRule_prod, G.patches.exactRule_prodInv]
  refine ⟨?_, h₁.2.trans hε', h₁.1.trans hε'⟩
  have h₂ := GateRule.norm_prod_le (R := G.patches.stepRule hν) (k := G.ops H)
    (c := fun Z => flowConst * ‖H.term Z‖) fun Z _ => flowRule_costLE _ _ _ hν _ Z
  rw [← mul_sum] at h₂
  exact ⟨h₂.1.trans (Real.exp_le_exp.mpr hsum), h₂.2.trans (Real.exp_le_exp.mpr hsum)⟩

theorem sum_present_univ (Z : Finset (Site L)) :
    ∑ Y ∈ G.present Z with Y ⊆ (univ : Finset (Site L)), H.term Y = ∑ Y ∈ G.present Z, H.term Y := by
  rw [filter_true_of_mem fun Y _ => subset_univ Y]

/-- **The deviations are close to the identity.** The generators of the exact and of the restricted steps
differ by at most `‖P_Z‖ δ` for every interaction of strength `b`. -/
theorem norm_dev_sub_one_le {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ (H : Interaction L q r₀ b), ∀ Z ∈ G.order, ∀ A : Finset (Site L), G.region 0 Z ⊆ A →
      ∀ {ν : ℝ → ℂ}, RapidKernel ν → ∀ w ∈ Set.Icc (0 : ℝ) 1,
        ‖stepGen ν (∑ Y ∈ G.present Z with Y ⊆ A, H.term Y) (H.term Z) w -
          stepGen ν (G.ham H 0 Z) (H.term Z) w‖ ≤ ‖H.term Z‖ * δ)
    {ν : ℝ → ℂ} (hν : RapidKernel ν) {Z : Finset (Site L)} (hZ : Z ∈ G.order) :
    ‖G.patches.dev hν (G.ops H) Z - 1‖ ≤
      Real.exp (4 * (flowConst * (patchConst r₀ G.M * (b * G.s))) + 2 * (flowConst * b)) *
        ((Real.exp (2 * (Real.exp (2 * (flowConst * (patchConst r₀ G.M * (b * G.s)))) *
          (patchConst r₀ G.M * (b * G.s) * δ))) - 1) +
        (Real.exp (2 * (Real.exp (4 * (flowConst * b)) * (b * δ))) - 1)) := by
  set Λ := patchConst r₀ G.M * (b * G.s) with hΛ
  set U := (G.stepRule rapid_A).gate (G.ops H) Z with hU
  set W := (G.stepRule rapid_F).gate (G.ops H) Z with hW
  set H' := G.nearInt H Z with hH'
  have hne := G.nonempty_of_lev_pos (G.mem_order.mp hZ).1
  have hb : ‖H.term Z‖ ≤ b := norm_term_le H hne
  obtain ⟨⟨a₁, a₂⟩, a₃, a₄⟩ := G.relative_error_le H' hν hδ (G.sum_nearInt_le H Z) fun Y hY w hw => by
    have h₁ := h H' Y hY univ (subset_univ _) hν w hw
    rwa [G.sum_present_univ] at h₁
  rw [hH', G.ops_nearInt] at a₁ a₂ a₃ a₄
  -- the leading part
  have hT₀ : SupportedOn (G.region 0 Z) (U.op * W.inv) :=
    (U.supp_op.mono ((G.stepRule rapid_A).gate_supp _ Z hZ)).mul
      (W.supp_inv.mono ((G.stepRule rapid_F).gate_supp _ Z hZ))
  have h₂ := G.patches.norm_link_sub_le hν (k := G.ops H) (G.fits hZ) hT₀ a₁ a₂ a₃ a₄
  have hK := G.patches.near_K_isHermitian (G.ops H) Z
  have h₃ : ‖G.patches.twist (G.ops H) Z‖ ≤ Real.exp (flowConst * b) := norm_twist_le hK (H.hermitian Z) hb
  have h₄ : ‖G.patches.twist (G.ops H) Z - U.op * W.inv‖ ≤ Real.exp (flowConst * b) *
      (Real.exp (2 * (Real.exp (4 * (flowConst * b)) * (b * δ))) - 1) := by
    refine norm_twist_sub_le (G.ham_isHermitian H 0 Z) hK (H.hermitian Z) hb hδ fun {ν} hν w hw => ?_
    rw [G.near_K]
    exact h H Z hZ (G.patch Z) (G.region_subset_patch hZ) hν w hw
  have hUu : U.IsUnitary := G.stepGate_isUnitary H 0 Z
  have hWc : ‖W.op‖ ≤ Real.exp (flowConst * b) := (G.stepGate_costLE H rapid_F 0 Z).1.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb flowConst_nonneg))
  have e : G.patches.dev hν (G.ops H) Z - 1 =
      U.inv * (G.patches.link hν (G.ops H) Z - U.op * W.inv) * W.op := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Schedule.Patches.dev]
    refine congrArg (U.inv * G.patches.link hν (G.ops H) Z * W.op - ·) ?_
    calc (1 : Op (Site L) q) = (U.inv * U.op) * (W.inv * W.op) := by
          rw [U.inv_op, W.inv_op, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]
  have h₅ := (norm_nonneg _).trans a₃
  have h₆ := (norm_nonneg _).trans h₂
  have hε0 : 0 ≤ Real.exp (2 * (flowConst * Λ)) * (Λ * δ) := by
    have h₇ : 0 ≤ Λ := (sum_nonneg fun _ _ => norm_nonneg _).trans (G.sum_patch_le H Z)
    positivity
  have h₇ : 0 ≤ Real.exp (2 * (Real.exp (2 * (flowConst * Λ)) * (Λ * δ))) - 1 := by
    have := Real.one_le_exp (show 0 ≤ 2 * (Real.exp (2 * (flowConst * Λ)) * (Λ * δ)) by positivity)
    linarith
  rw [e]
  calc _ ≤ 1 * (Real.exp (4 * (flowConst * Λ)) * (Real.exp (flowConst * b) *
          (Real.exp (2 * (Real.exp (2 * (flowConst * Λ)) * (Λ * δ))) - 1) + Real.exp (flowConst * b) *
            (Real.exp (2 * (Real.exp (4 * (flowConst * b)) * (b * δ))) - 1))) *
              Real.exp (flowConst * b) := by
        refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hUu.norm_inv_le
          (h₂.trans ?_) (norm_nonneg _) zero_le_one)) hWc (norm_nonneg _) ?_)
        · exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h₃ h₇) h₄)
            (Real.exp_pos _).le
        · rw [one_mul]
          have h₈ := (norm_nonneg _).trans h₄
          exact mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg (Real.exp_pos _).le h₇) h₈)
    _ = _ := by
        rw [show 4 * (flowConst * Λ) + 2 * (flowConst * b) =
          4 * (flowConst * Λ) + (flowConst * b + flowConst * b) by ring, Real.exp_add, Real.exp_add]
        ring

end Scales

/-- The rate of the errors in Lemma 13 for interactions of range `r₀`. -/
def tiltRate (r₀ : ℕ) : ℝ := tailRate r₀ / 16

theorem tiltRate_pos (r₀ : ℕ) : 0 < tiltRate r₀ := div_pos (tailRate_pos r₀) (by norm_num)

/-- **The deviations in the proof of Lemma 13 are small.** They are invertible, so the fallback in
`Schedule.Patches.devRule` is not used, and their size is at most `e^{-c s log s}`. -/
theorem OrientedBase.exists_size_le (r₀ M : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ Z ∈ G.order, ∀ {ν : ℝ → ℂ} (hν : RapidKernel ν),
        IsUnit (G.patches.dev hν (G.ops H) Z) ∧ ((G.devRule hν).gate (G.ops H) Z).size ≤
          Real.exp (-tiltRate r₀ * (G.s * Real.log G.s)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_gen_sub_le r₀
  obtain ⟨C₂, hC₂, h₂⟩ := exists_threshold flowConst (Scales.patchConst r₀ M)
    (ρ := tailRate r₀ / 8) flowConst_nonneg (Scales.patchConst_nonneg r₀ M)
    (div_pos (tailRate_pos r₀) (by norm_num))
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun {L q} _ {b} H G hM hs Z hZ {ν} hν => ?_⟩
  have hb := strength_nonneg H
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hs
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hs
  obtain ⟨h₃, h₄⟩ := h₂ hb (by exact_mod_cast G.s_pos : (0 : ℝ) < G.s) hs₂
  have key := G.norm_dev_sub_one_le H (δ := Real.exp (-(tailRate r₀ / 8) * (G.s * Real.log G.s)))
    (Real.exp_pos _).le (fun H Z hZ A hA {ν} hν w hw => h₁ H G hs₁ Z hZ A hA hν w hw) hν hZ
  rw [hM] at key
  rw [show -(tailRate r₀ / 8 / 2) = -tiltRate r₀ by rw [tiltRate]; ring] at h₃
  have h₅ : Real.exp (-tiltRate r₀ * (G.s * Real.log G.s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := tiltRate_pos r₀; nlinarith)
  obtain ⟨h₆, h₇⟩ := size_unitGate_le (G.patches.supportedOn_dev hν (G.ops H) Z) key (by linarith)
  exact ⟨h₆, h₇.trans h₃⟩

/-! ### Layers of weak gates with lengths -/

section Torus
variable {L r₀ : ℕ} [NeZero L] {q : ℕ}

/-- **Layers of weak local gates with lengths.** The list `ls` consists of layers `m = (j, gates)` of the
levels `j < G.p`. The gates of a layer of level `j` have the length `ℓ = G.len j`.

* `count_level`: there are at most `k` layers of each level.
* `disjoint`, `diam`, `size_le`: the gates of a layer have disjoint supports, their diameter is at most `C ℓ`,
  and their size `‖D - 1‖ + ‖D⁻¹ - 1‖` is at most `e^{-c ℓ log ℓ}`.
* `count`: at most `C (1 + d / ℓ)²` gates of a layer meet a set of diameter `d`.
* `inside`: the matrices of the gates act in the set `X`. Their declared supports can be larger, and they all
  meet `X`, see `meets`.
* `number`: a layer has at most as many gates as there are cells that meet `X`. -/
structure GradedLayers (G : Scales L r₀) (k C : ℕ) (c : ℝ) (X : Finset (Site L))
    (ls : List (ℕ × List (Gate (Site L) q))) : Prop where
  level_lt : ∀ m ∈ ls, m.1 < G.p
  count_level : ∀ j, (ls.map Prod.fst).count j ≤ k
  disjoint : ∀ m ∈ ls, DisjointLayer m.2
  diam : ∀ m ∈ ls, ∀ g ∈ m.2, DiamLE g.supp (C * G.len m.1)
  size_le : ∀ m ∈ ls, ∀ g ∈ m.2, g.size ≤ Real.exp (-c * (G.len m.1 * Real.log (G.len m.1)))
  count : ∀ m ∈ ls, ∀ (A : Finset (Site L)) (d : ℕ), DiamLE A d →
    (m.2.filter fun g => decide (¬ Disjoint g.supp A)).length ≤ C * (1 + d / G.len m.1) ^ 2
  inside : ∀ m ∈ ls, ∀ g ∈ m.2, SupportedOn X g.op
  meets : ∀ m ∈ ls, ∀ g ∈ m.2, ¬ Disjoint g.supp X
  number : ∀ m ∈ ls, m.2.length ≤ #(X.image (G.idx 0))

namespace GradedLayers

variable {G : Scales L r₀} {k k' C C' : ℕ} {c : ℝ} {X : Finset (Site L)}
  {ls ls' : List (ℕ × List (Gate (Site L) q))}

theorem nil : GradedLayers G k C c X ([] : List (ℕ × List (Gate (Site L) q))) :=
  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem mono (h : GradedLayers G k C c X ls) (hk : k ≤ k') (hC : C ≤ C') {c' : ℝ} (hc : c' ≤ c) :
    GradedLayers G k' C' c' X ls where
  level_lt := h.level_lt
  count_level j := (h.count_level j).trans hk
  disjoint := h.disjoint
  diam m hm g hg := (h.diam m hm g hg).mono (Nat.mul_le_mul_right _ hC)
  size_le m hm g hg := (h.size_le m hm g hg).trans (Real.exp_le_exp.mpr (by
    have h1 : (1 : ℝ) ≤ G.len m.1 := by exact_mod_cast G.len_pos m.1
    have h2 : 0 ≤ (G.len m.1 : ℝ) * Real.log (G.len m.1) :=
      mul_nonneg (by linarith) (Real.log_nonneg h1)
    nlinarith))
  count m hm A d hA := (h.count m hm A d hA).trans (Nat.mul_le_mul_right _ hC)
  inside := h.inside
  meets := h.meets
  number := h.number

theorem append (h : GradedLayers G k C c X ls) (h' : GradedLayers G k' C c X ls') :
    GradedLayers G (k + k') C c X (ls ++ ls') where
  level_lt m hm := (List.mem_append.mp hm).elim (h.level_lt m) (h'.level_lt m)
  count_level j := by
    rw [List.map_append, List.count_append]
    exact Nat.add_le_add (h.count_level j) (h'.count_level j)
  disjoint m hm := (List.mem_append.mp hm).elim (h.disjoint m) (h'.disjoint m)
  diam m hm := (List.mem_append.mp hm).elim (h.diam m) (h'.diam m)
  size_le m hm := (List.mem_append.mp hm).elim (h.size_le m) (h'.size_le m)
  count m hm := (List.mem_append.mp hm).elim (h.count m) (h'.count m)
  inside m hm := (List.mem_append.mp hm).elim (h.inside m) (h'.inside m)
  meets m hm := (List.mem_append.mp hm).elim (h.meets m) (h'.meets m)
  number m hm := (List.mem_append.mp hm).elim (h.number m) (h'.number m)

/-- The inverse and the adjoint gates in the opposite order have the same properties. -/
theorem reverseMap (h : GradedLayers G k C c X ls) {f : Gate (Site L) q → Gate (Site L) q}
    (hf : ∀ g, (f g).supp = g.supp) (hf' : ∀ g, (f g).size = g.size)
    (hX : ∀ g, SupportedOn X g.op → SupportedOn X (f g).op) :
    GradedLayers G k C c X (reverseMap f ls) := by
  have key : ∀ m ∈ OrientedBase.reverseMap f ls, ∃ m' ∈ ls, m = (m'.1, (m'.2.map f).reverse) := fun m hm => by
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
    exact ⟨m', hm', rfl⟩
  have hg : ∀ {m' : ℕ × List (Gate (Site L) q)} {g}, g ∈ (m'.2.map f).reverse → ∃ g' ∈ m'.2, g = f g' :=
    fun hg => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
      exact ⟨g', hg', rfl⟩
  refine ⟨fun m hm => ?_, fun j => ?_, fun m hm => ?_, fun m hm g hgm => ?_, fun m hm g hgm => ?_,
    fun m hm A d hA => ?_, fun m hm g hgm => ?_, fun m hm g hgm => ?_, fun m hm => ?_⟩
  · obtain ⟨m', hm', rfl⟩ := key m hm; exact h.level_lt m' hm'
  · rw [OrientedBase.reverseMap, List.map_reverse, List.count_reverse, List.map_map]
    exact h.count_level j
  · obtain ⟨m', hm', rfl⟩ := key m hm
    exact ((h.disjoint m' hm').map f fun g _ => (hf g).subset).reverse
  · obtain ⟨m', hm', rfl⟩ := key m hm
    obtain ⟨g', hg', rfl⟩ := hg hgm
    rw [hf]; exact h.diam m' hm' g' hg'
  · obtain ⟨m', hm', rfl⟩ := key m hm
    obtain ⟨g', hg', rfl⟩ := hg hgm
    rw [hf']; exact h.size_le m' hm' g' hg'
  · obtain ⟨m', hm', rfl⟩ := key m hm
    refine le_trans (le_of_eq ?_) (h.count m' hm' A d hA)
    rw [List.filter_reverse, List.length_reverse, List.filter_map, List.length_map]
    simp only [Function.comp_def, hf]
  · obtain ⟨m', hm', rfl⟩ := key m hm
    obtain ⟨g', hg', rfl⟩ := hg hgm
    exact hX g' (h.inside m' hm' g' hg')
  · obtain ⟨m', hm', rfl⟩ := key m hm
    obtain ⟨g', hg', rfl⟩ := hg hgm
    rw [hf]; exact h.meets m' hm' g' hg'
  · obtain ⟨m', hm', rfl⟩ := key m hm
    rw [List.length_reverse, List.length_map]; exact h.number m' hm'

theorem symm (h : GradedLayers G k C c X ls) :
    GradedLayers G k C c X (OrientedBase.reverseMap Gate.symm ls) :=
  h.reverseMap (fun _ => rfl) Gate.size_symm fun g hg => hg.of_mul_eq_one g.op_inv

theorem adj (h : GradedLayers G k C c X ls) :
    GradedLayers G k C c X (OrientedBase.reverseMap Gate.adj ls) :=
  h.reverseMap (fun _ => rfl) Gate.size_adj fun _ hg => hg.conjTranspose

/-- Layers of all levels below `n`, sorted by their level. -/
theorem flatMap {D : ℕ → List (ℕ × List (Gate (Site L) q))} (h : ∀ j < G.p, GradedLayers G k C c X (D j))
    (hD : ∀ j, ∀ m ∈ D j, m.1 = j) {n : ℕ} (hn : n ≤ G.p) :
    GradedLayers G k C c X ((List.range n).flatMap D) := by
  have key : ∀ m ∈ (List.range n).flatMap D, ∃ j < G.p, m ∈ D j := fun m hm => by
    obtain ⟨j, hj, hm⟩ := List.mem_flatMap.mp hm
    exact ⟨j, (List.mem_range.mp hj).trans_le hn, hm⟩
  refine ⟨fun m hm => ?_, fun i => ?_, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_,
    fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨j, hj, hm⟩ := key m hm; exact (h j hj).level_lt m hm
  · have h0 : ∀ j, j ≠ i → ((D j).map Prod.fst).count i = 0 := fun j hj => by
      rw [List.count_eq_zero]
      intro hi
      obtain ⟨m, hm, e⟩ := List.mem_map.mp hi
      exact hj ((hD j m hm).symm.trans e)
    have h1 : ∀ n, ((List.range n).flatMap D).map Prod.fst =
        (List.range n).flatMap fun j => (D j).map Prod.fst := fun n => List.map_flatMap
    rw [h1]
    have h2 : ∀ n ≤ G.p, ((List.range n).flatMap fun j => (D j).map Prod.fst).count i ≤
        if i < n then k else 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have ih := ih (by omega)
        rw [List.range_succ, List.flatMap_append, List.count_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        by_cases hni : n = i
        · subst hni
          rw [if_neg (lt_irrefl n)] at ih
          rw [if_pos (Nat.lt_succ_self n)]
          have := (h n (by omega)).count_level n
          omega
        · rw [h0 n hni, add_zero]
          refine ih.trans (le_of_eq ?_)
          by_cases hi : i < n
          · rw [if_pos hi, if_pos (by omega)]
          · rw [if_neg hi, if_neg (by omega)]
    refine (h2 n hn).trans ?_
    split_ifs
    exacts [le_rfl, Nat.zero_le _]
  · obtain ⟨j, hj, hm⟩ := key m hm; exact (h j hj).disjoint m hm
  · obtain ⟨j, hj, hm⟩ := key m hm; exact (h j hj).diam m hm
  · obtain ⟨j, hj, hm⟩ := key m hm; exact (h j hj).size_le m hm
  · obtain ⟨j, hj, hm⟩ := key m hm; exact (h j hj).count m hm
  · obtain ⟨j, hj, hm⟩ := key m hm; exact (h j hj).inside m hm
  · obtain ⟨j, hj, hm⟩ := key m hm; exact (h j hj).meets m hm
  · obtain ⟨j, hj, hm⟩ := key m hm; exact (h j hj).number m hm

end GradedLayers

/-! ### Grouping by the tiles of a level -/

namespace Scales

variable (G : Scales L r₀) {j : ℕ} {l : List (Finset (Site L))} {g : Finset (Site L) → Gate (Site L) q}

/-- **Grouping by the tiles of level `j + 1`.** The gates `g Z` at the positions of a list of terms of stages
after `j` lie in the zones of the tiles of level `j + 1`. They are multiplied into blocks, by the stage and by
the tile, and the blocks are sorted into `256` layers. The corrections `Scales.corrLayers` are an example. -/
def zoneLayers (j : ℕ) (l : List (Finset (Site L))) (g : Finset (Site L) → Gate (Site L) q)
    (hg : ∀ Z ∈ l, (g Z).supp ⊆ G.zone (j + 1) (G.block (j + 1) Z).2) : List (List (Gate (Site L) q)) :=
  blockLayers l g (G.block (j + 1)) (fun b => G.zone (j + 1) b.2) hg (G.height (j + 1) (j + 1)) 256

variable (hg : ∀ Z ∈ l, (g Z).supp ⊆ G.zone (j + 1) (G.block (j + 1) Z).2)

theorem pairwise_late (hj : j + 1 ≤ G.p) (hl : l.Sublist (G.late j)) :
    l.Pairwise fun Y Z => ¬ Disjoint (G.zone (j + 1) (G.block (j + 1) Y).2)
        (G.zone (j + 1) (G.block (j + 1) Z).2) → G.block (j + 1) Y = G.block (j + 1) Z ∨
      G.height (j + 1) (j + 1) (G.block (j + 1) Y) < G.height (j + 1) (j + 1) (G.block (j + 1) Z) :=
  G.pairwise_height hj le_rfl (Nat.le_succ _) (hl.trans (G.late_sublist j)) fun Z hZ =>
    G.late_le Z (hl.subset hZ)

theorem gprod_zoneLayers (hj : j + 1 ≤ G.p) (hl : l.Sublist (G.late j)) :
    gprod (G.zoneLayers j l g hg).flatten = gprod (l.map g) :=
  gprod_blockLayers (β := G.block (j + 1)) (W := fun b => G.zone (j + 1) b.2) hg (G.height_lt_256 hj)
    (G.pairwise_late hj hl)

theorem layered_zoneLayers (hj : j + 1 ≤ G.p) (hl : l.Sublist (G.late j)) :
    Layered 256 (3 * G.side (j + 1)) (G.zoneLayers j l g hg) :=
  layered_blockLayers (β := G.block (j + 1)) (W := fun b => G.zone (j + 1) b.2) hg
    (fun b => G.zone_diamLE (j + 1) b.2) (G.pairwise_late hj hl)

/-- The number of supports of diameter `r₀` with anchors in one tile. -/
theorem length_tile_le (hl : l.Sublist G.order) (i : ℕ) (k : ℕ × ℕ) :
    (l.filter fun Z => decide (G.idx i (anchor Z) = k)).length ≤
      (G.side i + 1) ^ 2 * 2 ^ (2 * r₀ + 1) ^ 2 := by
  classical
  have h₁ : (l.filter fun Z => decide (G.idx i (anchor Z) = k)).Nodup :=
    (G.nodup_order.sublist hl).filter _
  rw [← List.toFinset_card_of_nodup h₁]
  have h₂ : (l.filter fun Z => decide (G.idx i (anchor Z) = k)).toFinset ⊆
      (tile L (G.num i) k).biUnion fun x => (thicken {x} r₀).powerset := fun Z hZ => by
    obtain ⟨h₃, h₄⟩ := List.mem_filter.mp (List.mem_toFinset.mp hZ)
    obtain ⟨h₅, h₆⟩ := G.mem_order.mp (hl.subset h₃)
    refine mem_biUnion.mpr ⟨anchor Z, mem_tile.mpr (of_decide_eq_true h₄),
      mem_powerset.mpr fun x hx => ?_⟩
    rw [mem_ball]
    exact h₆ x hx _ (anchor_mem ⟨x, hx⟩)
  refine (card_le_card h₂).trans ((card_biUnion_le_card_mul _ _ _ fun x _ => ?_).trans
    (Nat.mul_le_mul_right _ (card_tile_le (G.num_pos i) k)))
  rw [card_powerset]
  refine Nat.pow_le_pow_right (by norm_num) ((card_thicken_le {x} r₀).trans ?_)
  rw [card_singleton, one_mul]

theorem length_block_le (hl : l.Sublist G.order) (i : ℕ) (b : ℕ × (ℕ × ℕ)) :
    (l.filter fun Z => decide (G.block i Z = b)).length ≤ (G.side i + 1) ^ 2 * 2 ^ (2 * r₀ + 1) ^ 2 := by
  refine le_trans (List.Sublist.length_le ?_) (G.length_tile_le hl i b.2)
  refine List.monotone_filter_right _ fun Z hZ => ?_
  exact decide_eq_true (congrArg Prod.snd (of_decide_eq_true hZ))

/-- **The size of the blocks.** -/
theorem size_zoneLayers_le (hl : l.Sublist G.order) {η : ℝ} (hη : 0 ≤ η) (h : ∀ Z ∈ l, (g Z).size ≤ η)
    (hsmall : ((G.side (j + 1) + 1) ^ 2 * 2 ^ (2 * r₀ + 1) ^ 2 : ℕ) * η ≤ 1) :
    ∀ g' ∈ (G.zoneLayers j l g hg).flatten,
      g'.size ≤ 2 * (((G.side (j + 1) + 1) ^ 2 * 2 ^ (2 * r₀ + 1) ^ 2 : ℕ) * η) := by
  intro g' hg'
  obtain ⟨b, -, -, rfl⟩ := mem_blockLayers hg'
  have h₁ : (((l.filter fun Z => decide (G.block (j + 1) Z = b)).map g).map Gate.size).sum ≤
      ((G.side (j + 1) + 1) ^ 2 * 2 ^ (2 * r₀ + 1) ^ 2 : ℕ) * η := by
    refine (List.sum_le_card_nsmul _ η fun x hx => ?_).trans ?_
    · obtain ⟨g'', hg'', rfl⟩ := List.mem_map.mp hx
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hg''
      exact h Z (List.mem_filter.mp hZ).1
    · rw [List.length_map, List.length_map, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.length_block_le hl (j + 1) b)) hη
  exact (Gate.size_group_le_two_mul _ (h₁.trans hsmall)).trans (by linarith)

/-- A coarser partition has at most as many tiles in a set. -/
theorem card_idx_le (X : Finset (Site L)) (i : ℕ) : #(X.image (G.idx i)) ≤ #(X.image (G.idx 0)) := by
  classical
  refine Finset.card_le_card_of_forall_subsingleton
    (fun b c => ∃ x ∈ X, G.idx i x = b ∧ G.idx 0 x = c) (fun b hb => ?_) fun c _ => ?_
  · obtain ⟨x, hx, e⟩ := mem_image.mp hb
    exact ⟨_, mem_image_of_mem _ hx, x, hx, e, rfl⟩
  · rintro b ⟨-, x, -, e₁, e₂⟩ b' ⟨-, x', -, e₁', e₂'⟩
    rw [← e₁, ← e₁']
    exact G.idx_eq_of_le (Nat.zero_le i) (e₂.trans e₂'.symm)

/-- **The blocks as weak layers.** The matrices of the gates act in `X`, and all gates that differ from the
identity belong to terms with anchors in `X`. -/
theorem gradedLayers_zoneLayers (hj : j + 1 ≤ G.p) (hl : l.Sublist (G.late j)) {c : ℝ}
    (hsize : ∀ g' ∈ (G.zoneLayers j l g hg).flatten,
      g'.size ≤ Real.exp (-c * (G.len j * Real.log (G.len j)))) {X : Finset (Site L)}
    (hin : ∀ Z ∈ l, SupportedOn X (g Z).op) (hX : ∀ Z ∈ l, (g Z).op ≠ 1 → anchor Z ∈ X) :
    GradedLayers G 256 (3 * G.M ^ 2 + 36) c X (atLevel j (G.zoneLayers j l g hg)) := by
  classical
  have hlay := G.layered_zoneLayers hg hj hl
  -- a description of the layers
  have key : ∀ m ∈ atLevel j (G.zoneLayers j l g hg), ∃ m' ∈ G.zoneLayers j l g hg, m = (j, proper m') :=
    fun m hm => by
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
      exact ⟨m', hm', rfl⟩
  have blk : ∀ m' ∈ G.zoneLayers j l g hg, ∃ bs : List (ℕ × (ℕ × ℕ)),
      m' = bs.map (blockGate l g (G.block (j + 1)) (fun b => G.zone (j + 1) b.2) hg) ∧
      (bs.Pairwise fun b b' => Disjoint (G.zone (j + 1) b.2) (G.zone (j + 1) b'.2)) ∧
      ∀ b ∈ bs, ∃ Z ∈ l, G.block (j + 1) Z = b := fun m' hm' => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hm'
    have h₁ := (hlay.2 _ hm').1
    rw [DisjointLayer, List.pairwise_map] at h₁
    exact ⟨_, rfl, h₁, fun b hb => (mem_blocksAt.mp hb).1⟩
  -- a block that differs from the identity contains such a gate
  have act : ∀ b, (blockGate l g (G.block (j + 1)) (fun b => G.zone (j + 1) b.2) hg b).op ≠ 1 →
      ∃ Z ∈ l, G.block (j + 1) Z = b ∧ anchor Z ∈ X := fun b hb => by
    by_contra hcon
    push Not at hcon
    refine hb (List.prod_eq_one fun M hM => ?_)
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hM
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hg'
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hZ
    exact by_contra fun h₃ => hcon Z h₁ (of_decide_eq_true h₂) (hX Z h₁ h₃)
  have hlen : G.len j ≤ G.side (j + 1) := (G.len_mono (Nat.le_succ j)).trans (G.len_le_side hj)
  refine ⟨fun m hm => ?_, fun i => ?_, fun m hm => ?_, fun m hm g' hg' => ?_, fun m hm g' hg' => ?_,
    fun m hm A d hA => ?_, fun m hm g' hg' => ?_, fun m hm g' hg' => ?_, fun m hm => ?_⟩
  · obtain ⟨m', -, rfl⟩ := key m hm; exact hj
  · refine List.count_le_length.trans ?_
    rw [List.length_map, atLevel, List.length_map]
    exact hlay.1
  · obtain ⟨m', hm', rfl⟩ := key m hm
    exact (hlay.2 m' hm').1.sublist (proper_sublist m')
  · obtain ⟨m', hm', rfl⟩ := key m hm
    refine ((hlay.2 m' hm').2 g' ((proper_sublist m').subset hg')).mono ?_
    have h₁ := G.side_succ_le hj
    calc 3 * G.side (j + 1) ≤ 3 * (G.M ^ 2 * G.len j) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * G.M ^ 2 * G.len j := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · obtain ⟨m', hm', rfl⟩ := key m hm
    exact hsize g' (List.mem_flatten.mpr ⟨m', hm', (proper_sublist m').subset hg'⟩)
  · obtain ⟨m', hm', rfl⟩ := key m hm
    obtain ⟨bs, rfl, h₁, h₂⟩ := blk m' hm'
    refine (((proper_sublist _).filter _).length_le).trans ?_
    rw [List.filter_map, List.length_map]
    refine (G.length_blocks_le hA (fun b hb => ?_) (h₁.sublist List.filter_sublist)).trans
      (Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_left (Nat.add_le_add_left
        (Nat.div_le_div_left hlen (G.len_pos j)) 1) 2))
    obtain ⟨h₃, h₄⟩ := List.mem_filter.mp hb
    obtain ⟨Z, -, rfl⟩ := h₂ b h₃
    exact ⟨tileIdx_mem (G.num_pos _) _, by simpa using h₄⟩
  · obtain ⟨m', hm', rfl⟩ := key m hm
    obtain ⟨bs, rfl, -, -⟩ := blk m' hm'
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ((proper_sublist _).subset hg')
    refine SupportedOn.list_prod fun M hM => ?_
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hM
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hg'
    exact hin Z (List.mem_filter.mp hZ).1
  · obtain ⟨m', hm', rfl⟩ := key m hm
    obtain ⟨bs, rfl, h₁, h₂⟩ := blk m' hm'
    obtain ⟨h₃, h₄⟩ := List.mem_filter.mp hg'
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp h₃
    obtain ⟨Z, -, rfl, h₅⟩ := act b (of_decide_eq_true h₄)
    exact not_disjoint_iff.mpr ⟨anchor Z, G.mem_zone_self _ _, h₅⟩
  · obtain ⟨m', hm', rfl⟩ := key m hm
    obtain ⟨bs, rfl, h₁, h₂⟩ := blk m' hm'
    rw [proper, List.filter_map, List.length_map]
    set bs' := bs.filter ((fun g : Gate (Site L) q => decide (g.op ≠ 1)) ∘
      blockGate l g (G.block (j + 1)) (fun b => G.zone (j + 1) b.2) hg) with hbs'
    have h₃ : ∀ b ∈ bs', ∃ Z ∈ l, G.block (j + 1) Z = b ∧ anchor Z ∈ X := fun b hb =>
      act b (of_decide_eq_true (List.mem_filter.mp hb).2)
    have h₄ : (bs'.map Prod.snd).Nodup := by
      refine List.pairwise_map.mpr ((h₁.sublist List.filter_sublist).imp_of_mem fun {b b'} hb hb' h₅ e => ?_)
      obtain ⟨Z, -, rfl, -⟩ := h₃ b' hb'
      rw [e] at h₅
      exact disjoint_left.mp h₅ (G.mem_zone_self (j + 1) (anchor Z)) (G.mem_zone_self (j + 1) (anchor Z))
    rw [← List.length_map (f := Prod.snd), ← List.toFinset_card_of_nodup h₄]
    refine (card_le_card fun t ht => ?_).trans (G.card_idx_le X (j + 1))
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨Z, -, rfl, h₅⟩ := h₃ b hb
    exact mem_image_of_mem _ h₅

end Scales

end Torus

/-! ### The corrections, grouped by the tiles of level `1` -/

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ}

theorem late_zero : G.late 0 = G.order :=
  List.filter_eq_self.mpr fun _ hZ => decide_eq_true (G.mem_order.mp hZ).1

theorem late_sublist_late {i j : ℕ} (h : i ≤ j) : (G.late j).Sublist (G.late i) := by
  refine List.monotone_filter_right _ fun Z hZ => ?_
  rw [decide_eq_true_eq] at hZ ⊢
  omega

/-- The order of restoration is the list of the terms of stages up to `i`, followed by the later ones. -/
theorem order_eq_append (i : ℕ) :
    G.order = (G.order.filter fun Z => decide (G.lev Z ≤ i)) ++ G.late i :=
  (filter_append_filter i (G.sorted_order.imp fun h => G.lev_le_of_code_le h)).symm

theorem one_le_p {Z : Finset (Site L)} (hZ : Z ∈ G.order) : 0 + 1 ≤ G.p :=
  (Nat.succ_le_of_lt (G.mem_order.mp hZ).1).trans (G.lev_le_top Z)

/-- A patch, enlarged by the radius of the cones, lies in the zone of its tile of level `1`. -/
theorem thicken_patch_subset {Z : Finset (Site L)} (hZ : Z ∈ G.order) :
    thicken (G.patch Z) (388 * G.side 0) ⊆ G.zone (0 + 1) (G.block (0 + 1) Z).2 := by
  have h₁ := G.mul_side_le (G.one_le_p hZ)
  have h₂ := Nat.mul_le_mul_right (G.side 0) G.hM
  refine (thicken_thicken_subset _ _ _).trans ?_
  exact thicken_mono (singleton_subset_iff.mpr (mem_tile_self _ _)) (by omega)

/-- A gate on the patch of `Z`, conjugated by the steps after `Z`, lies in the zone of the tile of level
`1`. -/
theorem conj_supp_subset {l : List (Finset (Site L))} (hl : l.Sublist G.order)
    {g : Finset (Site L) → Gate (Site L) q} (hg : ∀ Y ∈ G.order, (g Y).supp ⊆ G.region 0 Y)
    {Z : Finset (Site L)} (hZ : Z ∈ G.order) {D : Gate (Site L) q} (hD : D.supp ⊆ G.patch Z) :
    (Gate.conj ((after l Z).map g) D).supp ⊆ G.zone (0 + 1) (G.block (0 + 1) Z).2 := by
  have hl' := (after_sublist l Z).trans hl
  exact ((G.cone_region_subset hl' (fun Y hY => hg Y (hl'.subset hY)) _).1.trans
    (thicken_mono hD le_rfl)).trans (G.thicken_patch_subset hZ)

section Corrections
variable {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ} (hν : RapidKernel ν)

theorem devRule_supp {Z : Finset (Site L)} (hZ : Z ∈ G.order) :
    ((G.devRule hν).gate (G.ops H) Z).supp ⊆ G.patch Z := (G.devRule hν).gate_supp (G.ops H) Z hZ

/-- The physical corrections `U⁻¹ P†`, conjugated by the unitary steps after them, for the terms of stages
after `i`. -/
def leftCorr (i : ℕ) (Z : Finset (Site L)) : Gate (Site L) q := G.patches.leftCorr (G.ops H) (G.late i) Z

/-- The corrections `V⁻¹ V~` of the right gates, conjugated by the right steps after them. -/
def rightCorr (Z : Finset (Site L)) : Gate (Site L) q := G.patches.rightCorr (G.ops H) (G.late 0) Z

theorem leftCorr_supp (i : ℕ) : ∀ Z ∈ G.late i,
    (G.leftCorr H i Z).supp ⊆ G.zone (0 + 1) (G.block (0 + 1) Z).2 := fun _ hZ =>
  G.conj_supp_subset (G.late_sublist i) (fun Y hY => (G.stepRule rapid_A).gate_supp (G.ops H) Y hY)
    ((G.late_sublist i).subset hZ) (G.devRule_supp H rapid_F ((G.late_sublist i).subset hZ))

theorem rightCorr_supp : ∀ Z ∈ G.late 0,
    (G.rightCorr H Z).supp ⊆ G.zone (0 + 1) (G.block (0 + 1) Z).2 := fun _ hZ =>
  G.conj_supp_subset (G.late_sublist 0) (fun Y hY => (G.stepRule rapid_F).gate_supp (G.ops H) Y hY)
    ((G.late_sublist 0).subset hZ) (G.devRule_supp H rapid_A ((G.late_sublist 0).subset hZ))

/-- **The layers of `F` in Lemma 13.** The physical corrections of the terms of stages after `i` are grouped
by the tiles of level `1`. For `i = 0` these are all corrections. -/
def physLayers (i : ℕ) : List (List (Gate (Site L) q)) :=
  adjLayers (G.zoneLayers 0 (G.late i) (G.leftCorr H i) (G.leftCorr_supp H i))

/-- The layers of the corrections of the right gates. -/
def rightLayers : List (List (Gate (Site L) q)) :=
  G.zoneLayers 0 (G.late 0) (G.rightCorr H) (G.rightCorr_supp H)

/-- If there is only one cell, nothing is restored. -/
theorem order_eq_nil (hp : ¬ 0 + 1 ≤ G.p) : G.order = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hZ => hp (G.one_le_p hZ)

theorem late_eq_nil (hp : ¬ 0 + 1 ≤ G.p) (i : ℕ) : G.late i = [] := by
  rw [late, G.order_eq_nil hp]; rfl

/-- Without positions all layers are empty. -/
theorem zoneLayers_nil {j : ℕ} {l : List (Finset (Site L))} {g : Finset (Site L) → Gate (Site L) q}
    (hl : l = []) (hg : ∀ Z ∈ l, (g Z).supp ⊆ G.zone (j + 1) (G.block (j + 1) Z).2) :
    (G.zoneLayers j l g hg).flatten = [] := by
  subst hl
  refine List.eq_nil_iff_forall_not_mem.mpr fun g' hg' => ?_
  obtain ⟨b, ⟨Z, hZ, -⟩, -⟩ := mem_blockLayers hg'
  exact absurd hZ (List.not_mem_nil)

theorem gprod_physLayers (i : ℕ) : gprod (G.physLayers H i).flatten =
    (gprod ((G.late i).map (G.leftCorr H i)))ᴴ := by
  rw [physLayers, gprod_adjLayers]
  congr 1
  by_cases hp : 0 + 1 ≤ G.p
  · exact G.gprod_zoneLayers _ hp (G.late_sublist_late (Nat.zero_le i))
  · rw [G.zoneLayers_nil (G.late_eq_nil hp i), G.late_eq_nil hp i]; rfl

theorem gprod_rightLayers : gprod (G.rightLayers H).flatten =
    gprod ((G.late 0).map (G.rightCorr H)) := by
  by_cases hp : 0 + 1 ≤ G.p
  · exact G.gprod_zoneLayers _ hp (List.Sublist.refl _)
  · rw [rightLayers, G.zoneLayers_nil (G.late_eq_nil hp 0), G.late_eq_nil hp 0]; rfl

omit [NeZero L] in
theorem side_one_le (hp : 0 + 1 ≤ G.p) : 3 * G.side (0 + 1) ≤ 3 * G.M ^ 2 * G.s := by
  have h := G.side_succ_le hp
  rw [G.len_zero] at h
  calc 3 * G.side (0 + 1) ≤ 3 * (G.M ^ 2 * G.s) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem layered_physLayers (i : ℕ) : Layered 256 (3 * G.M ^ 2 * G.s) (G.physLayers H i) := by
  refine layered_adjLayers ?_
  by_cases hp : 0 + 1 ≤ G.p
  · exact (G.layered_zoneLayers _ hp (G.late_sublist_late (Nat.zero_le i))).mono le_rfl
      (G.side_one_le hp)
  · refine ⟨by simp [zoneLayers, blockLayers], fun m hm => ?_⟩
    have h₁ := G.zoneLayers_nil (G.late_eq_nil hp i) (G.leftCorr_supp H i)
    have h₂ : m = [] := by
      rw [List.flatten_eq_nil_iff] at h₁
      exact h₁ m hm
    subst h₂
    exact ⟨disjointLayer_nil, by simp⟩

/-! ### The sizes of the corrections -/

/-- The strength of the crossing terms on an enlarged patch, in units of `b s`. -/
def widePatchConst (r₀ M : ℕ) : ℝ := 9 * 2337 ^ 2 * (4 * r₀ * M)

theorem sum_wide_patch_le (Z : Finset (Site L)) :
    ∑ Y ∈ G.crossing with anchor Y ∈ thicken (G.patch Z) (388 * G.side 0), ‖H.term Y‖ ≤
      widePatchConst r₀ G.M * (b * G.s) := by
  have hW : DiamLE (thicken (G.patch Z) (388 * G.side 0)) (2336 * G.side 0) :=
    ((G.patch_diamLE Z).thicken _).mono (by omega)
  have h₁ := G.sum_crossing_anchor_le H (j := 0) hW
  have h₂ : 2336 * G.side 0 / G.side 0 = 2336 := Nat.mul_div_cancel _ (G.side_pos 0)
  rw [h₂] at h₁
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_) fun _ _ _ => norm_nonneg _) (h₁.trans ?_)
  · obtain ⟨h₃, h₄⟩ := mem_filter.mp hY
    exact mem_filter.mpr ⟨h₃, (G.mem_crossing.mp h₃).1, h₄⟩
  · have h₃ : ((9 * (1 + 2336) ^ 2 * (4 * r₀ * (G.side 0 + 1)) : ℕ) : ℝ) ≤
        ((9 * 2337 ^ 2 * (4 * r₀ * (G.M * G.s)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ G.side_zero_succ_le))
    refine (mul_le_mul_of_nonneg_right h₃ (strength_nonneg H)).trans_eq ?_
    rw [widePatchConst]; push_cast; ring

/-- Conjugation by the unitary steps does not change the size. -/
theorem size_leftCorr (i : ℕ) (Z : Finset (Site L)) :
    (G.leftCorr H i Z).size = ((G.devRule rapid_F).gate (G.ops H) Z).size :=
  Gate.size_conj_of_isUnitary (fun g hg => by
    obtain ⟨Y, -, rfl⟩ := List.mem_map.mp hg
    exact G.stepGate_isUnitary H 0 Y) _

/-- Conjugation by the right steps costs a factor `e^{O(b s)}`. -/
theorem size_rightCorr_le {Z : Finset (Site L)} (hZ : Z ∈ G.order) :
    (G.rightCorr H Z).size ≤ ((G.devRule rapid_A).gate (G.ops H) Z).size *
      Real.exp (2 * (flowConst * widePatchConst r₀ G.M * (b * G.s))) := by
  set D := G.correction.gate (G.ops H) Z with hD
  have hDs : D.supp ⊆ G.patch Z := G.devRule_supp H rapid_A hZ
  have hl' : (after (G.late 0) Z).Sublist G.order := (after_sublist _ _).trans (G.late_sublist 0)
  have h₁ := Gate.size_conj_map_le (S := G.region 0) (G := (G.stepRule rapid_F).gate (G.ops H))
    (p := after (G.late 0) Z) (g := D) (c := fun Y => flowConst * ‖H.term Y‖)
    (fun Y hY => (G.stepRule rapid_F).gate_supp _ Y (hl'.subset hY))
    fun Y _ => G.stepGate_costLE H rapid_F 0 Y
  refine h₁.trans (mul_le_mul (le_of_eq (Gate.size_symm _)) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)) (Real.exp_pos _).le (Gate.size_nonneg _))
  rw [List.sum_map_mul_left, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (G.sum_wide_patch_le H Z)) flowConst_nonneg
  set m := reached (G.region 0) (fun _ => False) (after (G.late 0) Z) D.supp with hm
  have hm' : m.Sublist G.order := (reached_sublist _ _ _ _).trans hl'
  refine sum_map_le H (hm'.nodup G.nodup_order) fun Y hY => mem_filter.mpr
    ⟨G.mem_crossing.mpr (G.mem_order.mp (hm'.subset hY)), ?_⟩
  have h₂ : G.region 0 Y ⊆ thicken D.supp (388 * G.side 0) :=
    ((subset_suppUnion hY).trans subset_union_right).trans (G.reached_region_subset hl' D.supp).1
  refine (h₂.trans (thicken_mono hDs le_rfl)) ?_
  rw [G.region_of_lt (G.mem_order.mp (hm'.subset hY)).1, mem_ball, Site.dist_self]
  exact Nat.zero_le _

end Corrections

end Scales

/-- **The size of the grouped corrections in Lemma 13.** -/
theorem OrientedBase.exists_layers_size_le (r₀ M : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s →
        (∀ i, ∀ g ∈ (G.physLayers H i).flatten,
          g.size ≤ Real.exp (-(tiltRate r₀ / 2) * (G.s * Real.log G.s))) ∧
        ∀ g ∈ (G.rightLayers H).flatten,
          g.size ≤ Real.exp (-(tiltRate r₀ / 2) * (G.s * Real.log G.s)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_size_le r₀ M
  have hκ := flowConst_nonneg
  have hW : 0 ≤ Scales.widePatchConst r₀ M := by unfold Scales.widePatchConst; positivity
  obtain ⟨C₂, hC₂, h₂⟩ := exists_threshold_block ((M : ℝ) ^ 4 * 2 ^ (2 * r₀ + 1) ^ 2)
    (flowConst * Scales.widePatchConst r₀ M) (by positivity) (by positivity) (tiltRate_pos r₀)
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun {L q} _ {b} H G hM hs => ?_⟩
  have hb := strength_nonneg H
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hs
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hs
  have hs0 : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
  obtain ⟨h₃, h₄⟩ := h₂ hb hs0 hs₂
  set x := (G.s : ℝ) * Real.log G.s with hx
  set η := Real.exp (-tiltRate r₀ * x) *
    Real.exp (2 * (flowConst * Scales.widePatchConst r₀ M * (b * G.s))) with hη
  have hη0 : 0 ≤ η := by positivity
  have hdev : Real.exp (-tiltRate r₀ * x) ≤ η :=
    le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (by positivity))
  have hle1 : Real.exp (-(tiltRate r₀ / 2) * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := tiltRate_pos r₀; nlinarith)
  -- one estimate for both families of gates
  have key : ∀ {l : List (Finset (Site L))} {g : Finset (Site L) → Gate (Site L) q}
      (hg : ∀ Z ∈ l, (g Z).supp ⊆ G.zone (0 + 1) (G.block (0 + 1) Z).2), l.Sublist G.order →
      (∀ Z ∈ l, (g Z).size ≤ η) → ∀ g' ∈ (G.zoneLayers 0 l g hg).flatten,
        g'.size ≤ Real.exp (-(tiltRate r₀ / 2) * x) := by
    intro l g hg hl hsize g' hg'
    have hp : 0 + 1 ≤ G.p := by
      by_contra hp
      have h₅ : l = [] := List.sublist_nil.mp (G.order_eq_nil hp ▸ hl)
      rw [G.zoneLayers_nil h₅ hg] at hg'
      exact List.not_mem_nil hg'
    have hN : (((G.side (0 + 1) + 1) ^ 2 * 2 ^ (2 * r₀ + 1) ^ 2 : ℕ) : ℝ) ≤
        (M : ℝ) ^ 4 * 2 ^ (2 * r₀ + 1) ^ 2 * (G.s : ℝ) ^ 2 := by
      have h₅ := G.side_succ_le hp
      rw [G.len_zero, hM] at h₅
      calc (((G.side (0 + 1) + 1) ^ 2 * 2 ^ (2 * r₀ + 1) ^ 2 : ℕ) : ℝ)
          ≤ (((M ^ 2 * G.s) ^ 2 * 2 ^ (2 * r₀ + 1) ^ 2 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₅ 2))
        _ = _ := by push_cast; ring
    have h₆ : 2 * ((((G.side (0 + 1) + 1) ^ 2 * 2 ^ (2 * r₀ + 1) ^ 2 : ℕ) : ℝ) * η) ≤
        Real.exp (-(tiltRate r₀ / 2) * x) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN hη0) zero_le_two).trans h₃
    exact (G.size_zoneLayers_le hg hl hη0 hsize (by linarith) g' hg').trans h₆
  constructor
  · intro i g hg
    obtain ⟨g', hg', rfl⟩ := mem_adjLayers.mp hg
    rw [Gate.size_adj]
    refine key _ (G.late_sublist i) (fun Z hZ => ?_) g' hg'
    rw [G.size_leftCorr]
    exact ((h₁ H G hM hs₁ Z ((G.late_sublist i).subset hZ) rapid_F).2).trans hdev
  · intro g hg
    refine key _ (G.late_sublist 0) (fun Z hZ => ?_) g hg
    have hZ' := (G.late_sublist 0).subset hZ
    have h₅ := G.size_rightCorr_le H hZ'
    rw [hM] at h₅
    exact h₅.trans (mul_le_mul_of_nonneg_right (h₁ H G hM hs₁ Z hZ' rapid_A).2 (Real.exp_pos _).le)

/-! ### Gates along lines -/

/-- **Gates along lines, seen from `X`.** For every set `W` in `X` of diameter `d` the gates of the list `N`
in the cone of `W` have total cost at most `K (d + s)`. This holds for boundedly many gates of cost `O(K s)`
for each cell along boundedly many lines, see `AlongLines.of_cells`. -/
def AlongLines {L q : ℕ} [NeZero L] (N : List (Gate (Site L) q)) (X : Finset (Site L)) (K s : ℝ) : Prop :=
  ∀ W ⊆ X, ∀ d : ℕ, DiamLE W d → ((hit N W).map logCost).sum ≤ K * (d + s)

theorem AlongLines.anti {L q : ℕ} [NeZero L] {N : List (Gate (Site L) q)} {X X' : Finset (Site L)} {K s : ℝ}
    (h : AlongLines N X K s) (hX : X' ⊆ X) : AlongLines N X' K s := fun W hW d hd => h W (hW.trans hX) d hd

namespace OrientedBase

/-- The lengths grow geometrically, so the first one dominates a sum of factorial tails. -/
theorem sum_tail_le {L r₀ : ℕ} (G : Scales L r₀) {a : ℝ} (ha : 0 ≤ a)
    (h : 1 ≤ a * (G.s * Real.log G.s)) (n : ℕ) :
    ∑ j ∈ range n, Real.exp (-a * (G.len j * Real.log (G.len j))) ≤
      2 * Real.exp (-a * (G.s * Real.log G.s)) := by
  set y := (G.s : ℝ) * Real.log G.s with hy
  have hs1 : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
  have hlog : 0 ≤ Real.log G.s := Real.log_nonneg hs1
  have he : Real.exp (-a * y) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    calc Real.exp (-a * y) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 1 / 2 := by norm_num
  have key : ∀ j, Real.exp (-a * (G.len j * Real.log (G.len j))) ≤ Real.exp (-a * y) * (1 / 2) ^ j := by
    intro j
    have h1 : ((j : ℝ) + 1) * G.s ≤ G.len j := by
      have h2 : j + 1 ≤ G.M ^ j := (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans
        (Nat.pow_le_pow_left (le_trans (by norm_num) G.hM) j)
      exact_mod_cast Nat.mul_le_mul_right G.s h2
    have h2 : Real.log G.s ≤ Real.log (G.len j) :=
      Real.log_le_log (by linarith) (by exact_mod_cast G.s_le_len j)
    have h3 : ((j : ℝ) + 1) * y ≤ G.len j * Real.log (G.len j) := by
      rw [hy, ← mul_assoc]
      exact mul_le_mul h1 h2 hlog (Nat.cast_nonneg _)
    calc Real.exp (-a * (G.len j * Real.log (G.len j))) ≤ Real.exp (-a * y + j * (-a * y)) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-a * y) * Real.exp (-a * y) ^ j := by rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le he j) (Real.exp_pos _).le
  calc _ ≤ ∑ j ∈ range n, Real.exp (-a * y) * (1 / 2) ^ j := sum_le_sum fun j _ => key j
    _ = Real.exp (-a * y) * ∑ j ∈ range n, (1 / 2 : ℝ) ^ j := (mul_sum _ _ _).symm
    _ ≤ Real.exp (-a * y) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (Real.exp_pos _).le
    _ = _ := mul_comm _ _

end OrientedBase

/-- **Weak gates with lengths after a similarity.** Let `A` be an ordered product of weak layers in `X`, and
let `N` be a list of gates along lines, with costs `κ (1 + b)` for each unit of length. Then `N⁻¹ (A - 1) N`
is small. The number of cells that are involved is the number of cells that meet `X`. By `GradedLayers.symm`
and `GradedLayers.adj` the same holds for the inverse and for the adjoint of `A`. -/
theorem GradedLayers.exists_conj_le (r₀ k C : ℕ) {c κ : ℝ} (hc : 0 < c) (hκ : 0 ≤ κ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (G : Scales L r₀), 0 ≤ b → C₀ * (1 + b) ≤ Real.log G.s →
      ∀ {X : Finset (Site L)} {ls : List (ℕ × List (Gate (Site L) q))}, GradedLayers G k C c X ls →
        ∀ {N : List (Gate (Site L) q)}, AlongLines N X (κ * (1 + b)) G.s →
          ‖ginv N * (gprod (gatesOf ls) - 1) * gprod N‖ ≤
            Real.exp (#(X.image (G.idx 0)) * Real.exp (-(c / 4) * (G.s * Real.log G.s))) - 1 := by
  refine ⟨1 + 4 / c * (2 * k + 2 + κ * (C + 1)), ?_, ?_⟩
  · have : 0 ≤ 4 / c * (2 * k + 2 + κ * (C + 1)) := by positivity
    linarith
  intro L q _ b G hb hlog X ls hls N hN
  set C₀ := 1 + 4 / c * (2 * k + 2 + κ * (C + 1)) with hC₀
  have hC1 : 1 ≤ C₀ := by
    have : 0 ≤ 4 / c * (2 * k + 2 + κ * (C + 1)) := by positivity
    linarith
  have hε : 0 ≤ c / 4 := by positivity
  have hK : 2 * k + 2 + κ * (C + 1) ≤ c / 4 * C₀ := by
    have e : c / 4 * (4 / c * (2 * k + 2 + κ * (C + 1))) = 2 * k + 2 + κ * (C + 1) := by field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left (by rw [hC₀]; linarith) hε
  have hs0 : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
  have hκC : 0 ≤ κ * (C + 1) := by positivity
  have t1 := (le_mul_log hC1 hb hs0 hlog hε (K := 2 * k + 2) (by linarith)).1
  set y := (G.s : ℝ) * Real.log G.s with hy
  -- the cost of the similarity at the length of a gate
  have hcost : ∀ j, 2 * (κ * (1 + b) * ((C * G.len j : ℕ) + G.s)) ≤
      c / 2 * (G.len j * Real.log (G.len j)) := fun j => by
    have h1 : (G.s : ℝ) ≤ G.len j := by exact_mod_cast G.s_le_len j
    have h2 : (0 : ℝ) < G.len j := hs0.trans_le h1
    have h3 : C₀ * (1 + b) ≤ Real.log (G.len j) := hlog.trans (Real.log_le_log hs0 h1)
    have h4 : κ * (C + 1) * (1 + b) ≤ c / 4 * Real.log (G.len j) := by
      calc κ * (C + 1) * (1 + b) ≤ c / 4 * C₀ * (1 + b) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = c / 4 * (C₀ * (1 + b)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hε
    have h5 : κ * (1 + b) * ((C * G.len j : ℕ) + G.s) ≤ κ * (C + 1) * (1 + b) * G.len j := by
      push_cast
      calc κ * (1 + b) * (C * G.len j + G.s) ≤ κ * (1 + b) * (C * G.len j + G.len j) := by gcongr
        _ = _ := by ring
    have h6 := mul_le_mul_of_nonneg_right h4 h2.le
    linarith
  set f : ℕ → ℝ := fun j => Real.exp (-(c / 2) * (G.len j * Real.log (G.len j))) with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => (Real.exp_pos _).le
  -- one gate
  have hgate : ∀ m ∈ ls, ∀ g ∈ m.2, ‖ginv N * (g.op - 1) * gprod N‖ ≤ f m.1 := fun m hm g hg => by
    have h1 := norm_conj_le (l := N) (((hls.inside m hm g hg).inter g.supp_op).sub (SupportedOn.one _))
      (c := logCost) fun g' _ => costLE_logCost g'
    have h2 := hN (X ∩ g.supp) inter_subset_left _ ((hls.diam m hm g hg).subset inter_subset_right)
    have h3 : ‖g.op - 1‖ ≤ Real.exp (-c * (G.len m.1 * Real.log (G.len m.1))) :=
      g.norm_op_sub_one_le.trans (hls.size_le m hm g hg)
    refine h1.trans ((mul_le_mul h3 (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left h2 zero_le_two).trans
      (hcost m.1))) (Real.exp_pos _).le (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [hf, ← Real.exp_add]
    congr 1; ring
  have h1 := RegularAmplitude.conj_gprod_sub_one_le (MatNorm.op _) (gprod_mul_ginv N)
    (g := fun g : Gate (Site L) q => g) (l := gatesOf ls)
    (δ := fun g => ‖ginv N * (g.op - 1) * gprod N‖) fun g _ => le_rfl
  rw [List.map_id'] at h1
  refine (show _ ≤ _ from h1).trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
  set n := #(X.image (G.idx 0)) with hn
  have h2 : ((gatesOf ls).map fun g => ‖ginv N * (g.op - 1) * gprod N‖).sum ≤
      n * ((ls.map Prod.fst).map f).sum := by
    rw [gatesOf, List.map_flatten, List.sum_flatten, List.map_map, List.map_map, List.map_map,
      ← List.sum_map_mul_left]
    refine List.sum_le_sum fun m hm => ?_
    simp only [Function.comp]
    refine (List.sum_le_card_nsmul _ (f m.1) fun x hx => ?_).trans ?_
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact hgate m hm g hg
    · rw [List.length_map, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hls.number m hm)) (hf0 _)
  have h3 := sum_level_le (f := f) (ls := ls.map Prod.fst) (p := G.p) (k := k) (fun i hi => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hi
    exact hls.level_lt m hm) hls.count_level hf0
  have h4 : ∑ j ∈ range G.p, f j ≤ 2 * Real.exp (-(c / 2) * y) :=
    sum_tail_le G (by positivity) (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith) _
  have h5 : 2 * (k : ℝ) ≤ Real.exp (c / 4 * y) := by
    have := Real.add_one_le_exp (c / 4 * y); linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc _ ≤ n * ((ls.map Prod.fst).map f).sum := h2
    _ ≤ n * (k * (2 * Real.exp (-(c / 2) * y))) := by gcongr; exact h3.trans (by gcongr)
    _ = n * (2 * k * Real.exp (-(c / 2) * y)) := by ring
    _ ≤ n * (Real.exp (c / 4 * y) * Real.exp (-(c / 2) * y)) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 3; ring

/-- **Boundedly many lines.** The gates `g i` at the positions of a list have supports in the sets `S i`,
and `pos i` is a site of `S i`. If cones have radius `R s`, if the gates of one cell cost at most `K s`, and
if the positions in a set of diameter `d` belong to at most `n (1 + d / s)` cells, then the gates lie along
lines. -/
theorem AlongLines.of_cells {L q : ℕ} [NeZero L] {ι κ : Type*} [DecidableEq κ] {l : List ι}
    {g : ι → Gate (Site L) q} {S : ι → Finset (Site L)} (hS : ∀ i ∈ l, (g i).supp ⊆ S i) {pos : ι → Site L}
    (hpos : ∀ i ∈ l, pos i ∈ S i) {cell : ι → κ} {X : Finset (Site L)} {n R s : ℕ} (hs : 0 < s) {K : ℝ}
    (hK : 0 ≤ K)
    (hcone : ∀ W ⊆ X, W ∪ suppUnion S (reached S (fun _ => False) l W) ⊆ thicken W (R * s))
    (hcost : ∀ k, ((l.filter fun i => decide (cell i = k)).map fun i => logCost (g i)).sum ≤ K * s)
    (hline : ∀ (W : Finset (Site L)) (d : ℕ), DiamLE W d →
      #((l.filter fun i => decide (pos i ∈ W)).map cell).toFinset ≤ n * (1 + d / s)) :
    AlongLines (l.map g) X (n * (1 + 2 * R) * K) s := by
  classical
  intro W hWX d hd
  rw [hit_map, List.map_map]
  set m := reached (fun i => (g i).supp) (fun _ => False) l W with hm
  have hm₁ : m.Sublist (reached S (fun _ => False) l W) :=
    reached_sublist_reached (List.Sublist.refl l) Subset.rfl hS fun _ _ => id
  have hm₂ : m.Sublist l := reached_sublist _ _ _ _
  set W' := thicken W (R * s) with hW'
  have hm₃ : ∀ i ∈ m, pos i ∈ W' := fun i hi =>
    hcone W hWX (mem_union_right _ (subset_suppUnion (hm₁.subset hi) (hpos i (hm₂.subset hi))))
  set l' := l.filter fun i => decide (pos i ∈ W') with hl'
  have hm₄ : m.Sublist l' := by
    have h := hm₂.filter fun i => decide (pos i ∈ W')
    rwa [List.filter_eq_self.mpr fun i hi => decide_eq_true (hm₃ i hi)] at h
  have h₁ : (m.map fun i => logCost (g i)).sum ≤ (l'.map fun i => logCost (g i)).sum :=
    (hm₄.map _).sum_le_sum fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact logCost_nonneg _
  have h₂ := sum_eq_sum_cells cell (fun i => logCost (g i)) (l := l') (T := (l'.map cell).toFinset)
    fun i hi => List.mem_toFinset.mpr (List.mem_map_of_mem hi)
  have h₃ : ∀ k, ((l'.filter fun i => decide (cell i = k)).map fun i => logCost (g i)).sum ≤ K * s :=
    fun k => by
      refine le_trans (List.Sublist.sum_le_sum (((List.filter_sublist).filter _).map _) fun x hx => ?_)
        (hcost k)
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact logCost_nonneg _
  have h₄ := hline W' _ (hd.thicken (R * s))
  have h₅ : (d + 2 * (R * s)) / s = d / s + 2 * R := by
    rw [show 2 * (R * s) = 2 * R * s by ring, Nat.add_mul_div_right _ _ hs]
  rw [h₅] at h₄
  have h₆ : ((d / s : ℕ) : ℝ) * s ≤ d := by exact_mod_cast Nat.div_mul_le_self d s
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hKs : 0 ≤ K * s := by positivity
  refine h₁.trans ?_
  rw [h₂]
  calc _ ≤ ∑ k ∈ (l'.map cell).toFinset, K * s := sum_le_sum fun k _ => h₃ k
    _ = #(l'.map cell).toFinset * (K * s) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((n * (1 + (d / s + 2 * R)) : ℕ) : ℝ) * (K * s) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₄) hKs
    _ = n * K * (((d / s : ℕ) : ℝ) * s + (1 + 2 * R) * s) := by push_cast; ring
    _ ≤ n * K * ((1 + 2 * R) * d + (1 + 2 * R) * s) := by
        have h₇ : (d : ℝ) ≤ (1 + 2 * R) * d :=
          le_mul_of_one_le_left (Nat.cast_nonneg d) (by have : (0 : ℝ) ≤ R := Nat.cast_nonneg R; linarith)
        exact mul_le_mul_of_nonneg_left (add_le_add (h₆.trans h₇) le_rfl) (by positivity)
    _ = _ := by ring

/-! ### The error lists -/

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b)

section Changes
variable {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-- The corrections between the comparison levels `j` and `j + 1`, as layers of level `j`. -/
def changeAt (j : ℕ) : List (ℕ × List (Gate (Site L) q)) :=
  if hj : j + 1 ≤ G.p then atLevel j (G.corrLayers H hν hj) else []

/-- The corrections between the comparison levels `0` and `n`, the smallest lengths leftmost. -/
def changes (n : ℕ) : List (ℕ × List (Gate (Site L) q)) := (List.range n).flatMap (G.changeAt H hν)

theorem gprod_changes {n : ℕ} (hn : n ≤ G.p) :
    gprod (gatesOf (G.changes H hν n)) = G.ampInv H hν 0 * G.amp H hν n := by
  induction n with
  | zero => exact (ginv_mul_gprod _).symm
  | succ n ih =>
    have e : G.changes H hν (n + 1) = G.changes H hν n ++ G.changeAt H hν n := by
      rw [changes, List.range_succ, List.flatMap_append]; simp [changes]
    rw [e, gatesOf_append, gprod_append, ih (by omega), changeAt, dif_pos hn, gprod_atLevel,
      gprod_corrLayers]
    have h : G.amp H hν n * G.ampInv H hν n = 1 := gprod_mul_ginv _
    calc _ = G.ampInv H hν 0 * (G.amp H hν n * G.ampInv H hν n) * G.amp H hν (n + 1) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_one]

/-- The correction of a step vanishes together with the term. -/
theorem corr_op_eq_one (j : ℕ) {Z : Finset (Site L)} (h : H.term Z = 0) : (G.corr H hν j Z).op = 1 := by
  have h₁ : ∀ i, (G.stepGate H hν i Z).op = 1 := fun i => by
    change prop (stepGen ν (G.ham H i Z) (H.term Z)) 1 = 1
    rw [h, RegularAmplitude.stepGen_zero, RegularAmplitude.prop_zero_gen]
  have h₂ : (G.stepGate H hν j Z).inv = 1 := by
    have h₃ := (G.stepGate H hν j Z).op_inv
    rwa [h₁, Matrix.one_mul] at h₃
  have h₃ : ((G.stepGate H hν j Z).symm.mul (G.stepGate H hν (j + 1) Z)).op = 1 := by
    change (G.stepGate H hν j Z).inv * (G.stepGate H hν (j + 1) Z).op = 1
    rw [h₁, h₂, Matrix.one_mul]
  rw [corr, Gate.conj_op, h₃, Matrix.mul_one, ginv_mul_gprod]

theorem rightCorr_op_eq_one {Z : Finset (Site L)} (hZ : Z ∈ G.order) (h : H.term Z = 0) :
    (G.rightCorr H Z).op = 1 := by
  have h₁ : (G.correction.gate (G.ops H) Z).op = 1 := G.correction.gate_idle (G.ops H) Z hZ h
  change (Gate.conj _ (G.correction.gate (G.ops H) Z)).op = 1
  rw [Gate.conj_op, h₁, Matrix.mul_one, ginv_mul_gprod]

/-- If all nonzero terms lie in `X`, the matrices of the steps act in `X`. -/
theorem supportedOn_stepGate {X : Finset (Site L)} (hX : ∀ Z, H.term Z ≠ 0 → Z ⊆ X) (j : ℕ)
    (Z : Finset (Site L)) : SupportedOn X (G.stepGate H hν j Z).op := by
  have h : ∀ Y, SupportedOn X (H.term Y) := fun Y => by
    by_cases h₀ : H.term Y = 0
    · rw [h₀]; exact supportedOn_zero _
    · exact (H.support Y).mono (hX Y h₀)
  exact supportedOn_step hν (G.ham_isHermitian H j Z) (H.hermitian Z) (SupportedOn.sum fun Y _ => h Y) (h Z) 1

/-- Conjugated gates act in `X` if all gates do. -/
theorem supportedOn_conj_of {X : Finset (Site L)} {m : List (Gate (Site L) q)}
    (hm : ∀ g ∈ m, SupportedOn X g.op) {D : Gate (Site L) q} (hD : SupportedOn X D.op) :
    SupportedOn X (Gate.conj m D).op := by
  have h₁ : SupportedOn X (gprod m) := SupportedOn.list_prod fun M hM => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hM
    exact hm g hg
  exact ((h₁.of_mul_eq_one (gprod_mul_ginv m)).mul hD).mul h₁

theorem supportedOn_corr {X : Finset (Site L)} (hX : ∀ Z, H.term Z ≠ 0 → Z ⊆ X) (j : ℕ)
    (Z : Finset (Site L)) : SupportedOn X (G.corr H hν j Z).op := by
  refine supportedOn_conj_of (fun g hg => ?_) ?_
  · obtain ⟨Y, -, rfl⟩ := List.mem_map.mp hg
    exact G.supportedOn_stepGate H hν hX j Y
  · exact ((G.supportedOn_stepGate H hν hX j Z).of_mul_eq_one (G.stepGate H hν j Z).op_inv).mul
      (G.supportedOn_stepGate H hν hX (j + 1) Z)

theorem supportedOn_rightCorr {X : Finset (Site L)} (hX : ∀ Z, H.term Z ≠ 0 → Z ⊆ X)
    {Z : Finset (Site L)} (hZ : Z ∈ G.order) : SupportedOn X (G.rightCorr H Z).op := by
  refine supportedOn_conj_of (fun g hg => ?_) ?_
  · obtain ⟨Y, -, rfl⟩ := List.mem_map.mp hg
    exact G.supportedOn_stepGate H rapid_F hX 0 Y
  · exact G.correction.gate_inside (G.ops H) Z hZ X fun Y _ h₀ => hX Y h₀

variable {H} in
/-- The corrections between the comparison levels as weak layers. All nonzero terms lie in `X`. -/
theorem gradedLayers_changes {c : ℝ} (hsize : ∀ {j : ℕ} (hj : j + 1 ≤ G.p),
      ∀ g ∈ (G.corrLayers H hν hj).flatten, g.size ≤ Real.exp (-c * (G.len j * Real.log (G.len j))))
    {X : Finset (Site L)} (hX : ∀ Z, H.term Z ≠ 0 → Z ⊆ X) :
    GradedLayers G 256 (3 * G.M ^ 2 + 36) c X (G.changes H hν G.p) := by
  refine GradedLayers.flatMap (fun j hj => ?_) (fun j m hm => ?_) le_rfl
  · rw [changeAt, dif_pos (Nat.succ_le_of_lt hj)]
    refine G.gradedLayers_zoneLayers (fun _ hZ => G.corr_supp_subset H hν (Nat.succ_le_of_lt hj) hZ)
      (Nat.succ_le_of_lt hj) (List.Sublist.refl _) (hsize (Nat.succ_le_of_lt hj))
      (fun Z _ => G.supportedOn_corr H hν hX j Z) fun Z hZ h => ?_
    have hZ' := (G.late_sublist j).subset hZ
    exact hX Z (fun h₀ => h (G.corr_op_eq_one H hν j h₀))
      (anchor_mem (G.nonempty_of_lev_pos (G.mem_order.mp hZ').1))
  · rw [changeAt] at hm
    split_ifs at hm
    · obtain ⟨m', -, rfl⟩ := List.mem_map.mp hm; rfl
    · exact absurd hm List.not_mem_nil

end Changes

/-- **The left error** `Z = U† U_ex` as a list of layers of unitary gates, the smallest lengths leftmost. -/
def leftErr : List (ℕ × List (Gate (Site L) q)) := G.changes H rapid_A G.p

/-- **The right error** `E = V_ex⁻¹ ∏ V~` as a list of layers. The inverse corrections between the comparison
levels are followed by the corrections of the right gates. -/
def rightErr : List (ℕ × List (Gate (Site L) q)) :=
  reverseMap Gate.symm (G.changes H rapid_F G.p) ++
    if 0 + 1 ≤ G.p then atLevel 0 (G.rightLayers H) else []

/-- **The oriented amplitude** `L = U† S(0) ∏ V~` of Eq. (214). -/
def tiltAmp : Op (Site L) q := (G.stepRule rapid_A).amp G.tiltRule (G.ops H)

theorem tiltAmp_eq : G.tiltAmp H =
    (G.Uamp H 0)ᴴ * G.cellRoot H * gprod (G.order.map (G.tiltRule.gate (G.ops H))) := by
  rw [tiltAmp, GateRule.amp, stepRule_prod_A]; rfl

theorem gprod_leftErr : gprod (gatesOf (G.leftErr H)) = (G.work H).Z := by
  rw [leftErr, gprod_changes _ _ _ le_rfl, ampInv_A_eq, ← Uamp_eq, Patchwork.Z, work_Uamp, work_Uex]

theorem gprod_tiltRule : gprod (G.order.map (G.tiltRule.gate (G.ops H))) =
    G.Vamp H 0 * gprod (G.rightLayers H).flatten := by
  have h₁ : gprod (G.order.map (G.tiltRule.gate (G.ops H))) =
      gprod (G.order.map ((G.stepRule rapid_F).gate (G.ops H))) *
        gprod (G.order.map (G.patches.rightCorr (G.ops H) G.order)) :=
    G.patches.gprod_rightRule (k := G.ops H) G.nodup_order
  rw [h₁, gprod_rightLayers, G.late_zero, G.gprod_stepRule H rapid_F, Vamp_eq]
  congr 2
  refine List.map_congr_left fun Z _ => ?_
  rw [rightCorr, G.late_zero]

theorem gprod_rightErr :
    gprod (gatesOf (G.rightErr H)) = (G.work H).errorOf (G.tiltRule.gate (G.ops H)) := by
  have h₁ : gprod (gatesOf (if 0 + 1 ≤ G.p then atLevel 0 (G.rightLayers H) else [])) =
      gprod (G.rightLayers H).flatten := by
    split_ifs with hp
    · exact gprod_atLevel _ _
    · rw [rightLayers, G.zoneLayers_nil (G.late_eq_nil hp 0)]; rfl
  have h₂ : ginv (gatesOf (G.changes H rapid_F G.p)) = G.Vinv H G.p * G.Vamp H 0 := by
    have h₃ := G.gprod_changes H rapid_F le_rfl
    rw [← Vinv_eq, ← Vamp_eq] at h₃
    have h₄ := ginv_mul_gprod (gatesOf (G.changes H rapid_F G.p))
    rw [h₃] at h₄
    calc _ = ginv (gatesOf (G.changes H rapid_F G.p)) * (G.Vinv H 0 * (G.Vamp H G.p * G.Vinv H G.p) *
          G.Vamp H 0) := by rw [Vamp_mul_Vinv, Matrix.mul_one, Vinv_mul_Vamp, Matrix.mul_one]
      _ = ginv (gatesOf (G.changes H rapid_F G.p)) * (G.Vinv H 0 * G.Vamp H G.p) *
          (G.Vinv H G.p * G.Vamp H 0) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₄, Matrix.one_mul]
  rw [rightErr, gatesOf_append, gprod_append, gprod_reverseMap_symm, h₁, h₂, Patchwork.errorOf, work_VexInv,
    Matrix.mul_assoc, ← gprod_tiltRule]
  rfl

/-- **Eq. (249) for the oriented amplitude.** `L = Z e^{-K/2} E`, where `Z` and `E` are the ordered products
of the two error lists. -/
theorem tiltAmp_eq_errors : G.tiltAmp H =
    gprod (gatesOf (G.leftErr H)) * gibbsRoot H.energy * gprod (gatesOf (G.rightErr H)) := by
  have h := (G.work H).amp_rule_eq G.tiltRule
  rw [work_K, ← gprod_leftErr] at h
  exact h.trans (by rw [gprod_rightErr]; rfl)

theorem leftErr_isUnitary : ∀ g ∈ gatesOf (G.leftErr H), g.IsUnitary := by
  intro g hg
  obtain ⟨m, hm, hgm⟩ := List.mem_flatten.mp hg
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  obtain ⟨j, hj, hm''⟩ := List.mem_flatMap.mp hm'
  rw [changeAt] at hm''
  split_ifs at hm'' with hj'
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm''
    exact G.corrLayers_isUnitary H hj' g (List.mem_flatten.mpr ⟨l, hl, (proper_sublist l).subset hgm⟩)
  · exact absurd hm'' List.not_mem_nil

end Scales

/-! ### Keeping a part of the terms -/

section Only
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (A : Finset (Site L) → Prop)
  [DecidablePred A]

/-- The interaction that keeps the terms `Z` with `A Z` and replaces the others by zero. -/
def Interaction.only : Interaction L q r₀ b :=
  H.rescale (fun Z => if A Z then 1 else 0) fun Z => by dsimp only; split_ifs <;> simp

variable {H A} {Z : Finset (Site L)}

theorem Interaction.only_term_of_pos (h : A Z) : (H.only A).term Z = H.term Z := by
  rw [only, rescale_term, if_pos h, Complex.ofReal_one, one_smul]

theorem Interaction.only_term_of_neg (h : ¬ A Z) : (H.only A).term Z = 0 := by
  rw [only, rescale_term, if_neg h, Complex.ofReal_zero, zero_smul]

end Only

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b)

theorem ops_only (A : Finset (Site L) → Prop) [DecidablePred A] :
    G.ops (H.only A) = (G.ops H).keep A := by
  ext1 Z
  by_cases h : A Z
  · exact (Interaction.only_term_of_pos h).trans (Ops.keep_of_pos (k := G.ops H) h).symm
  · exact (Interaction.only_term_of_neg h).trans (Ops.keep_of_neg (k := G.ops H) h).symm

/-- Deleting the terms in `C` is the operation `Ops.cut`. -/
theorem ops_cut (C : Finset (Finset (Site L))) :
    G.ops (H.only fun Z => Z ∉ C) = (G.ops H).cut C := G.ops_only H _

/-- The amplitude of a part of the terms is the oriented amplitude of another interaction. -/
theorem tiltAmp_only (A : Finset (Site L) → Prop) [DecidablePred A] :
    G.tiltAmp (H.only A) = (G.stepRule rapid_A).amp G.tiltRule ((G.ops H).keep A) := by
  rw [tiltAmp, ops_only]

/-- **The pieces.** If every nonzero term lies in one of two disjoint sets, the oriented amplitude is the
product of the oriented amplitudes of the two parts. -/
theorem tiltAmp_split {X Y : Finset (Site L)} (hXY : Disjoint X Y)
    (h : ∀ Z, H.term Z ≠ 0 → Z ⊆ X ∨ Z ⊆ Y) :
    G.tiltAmp H = G.tiltAmp (H.only fun Z => Z ⊆ X) * G.tiltAmp (H.only fun Z => ¬ Z ⊆ X) ∧
      SupportedOn X (G.tiltAmp (H.only fun Z => Z ⊆ X)) ∧
      SupportedOn Y (G.tiltAmp (H.only fun Z => ¬ Z ⊆ X)) := by
  rw [tiltAmp_only, tiltAmp_only]
  refine amp_eq_keep_mul_keep (G.stepRule rapid_A) G.tiltRule hXY fun Z _ h₀ => ?_
  by_cases h₁ : Z ⊆ X
  · exact Or.inl ⟨h₁, h₁⟩
  · exact Or.inr ⟨h₁, (h Z h₀).resolve_left h₁⟩

/-! ### Cuts -/

omit G in
theorem thicken_subset_nbhd (W : Finset (Site L)) (r : ℕ) : thicken W r ⊆ nbhd W r := fun x hx => by
  obtain ⟨z, hz, h⟩ := mem_thicken.mp hx
  exact mem_nbhd.mpr ⟨z, hz, by rwa [Site.dist_comm]⟩

/-- **Cones of the patches**, in both directions of the list. -/
theorem reached_patch_subset {l : List (Finset (Site L))} (hl : l.Sublist G.order) (W : Finset (Site L)) :
    W ∪ suppUnion G.patch (reached G.patch (fun _ => False) l W) ⊆ thicken W (768 * G.M ^ 2 * G.s) ∧
      W ∪ suppUnion G.patch (reached G.patch (fun _ => False) l.reverse W) ⊆
        thicken W (768 * G.M ^ 2 * G.s) := by
  by_cases hp : 0 + 1 ≤ G.p
  · have h := G.cone_subset_of_zone (q := 0) (i := 0 + 1) (lo := 0 + 1) hp le_rfl (Nat.le_succ _) hl
      (fun Z hZ => (G.mem_order.mp (hl.subset hZ)).1) (g := fun Z => Gate.idle (G.patch Z))
      (fun Z hZ => (subset_thicken _ _).trans (G.thicken_patch_subset (hl.subset hZ))) W
    rw [← List.map_reverse, cone_map, cone_map] at h
    have h₁ : (0 + 1 + 4 - (0 + 1)) * 64 * (3 * G.side (0 + 1)) ≤ 768 * G.M ^ 2 * G.s := by
      have h₂ := G.side_one_le hp
      calc _ = 256 * (3 * G.side (0 + 1)) := by norm_num
        _ ≤ 256 * (3 * G.M ^ 2 * G.s) := Nat.mul_le_mul_left _ h₂
        _ = _ := by ring
    exact ⟨h.1.trans (thicken_mono Subset.rfl h₁), h.2.trans (thicken_mono Subset.rfl h₁)⟩
  · have h : l = [] := List.sublist_nil.mp (G.order_eq_nil hp ▸ hl)
    subst h
    simp only [List.reverse_nil, reached_nil, suppUnion_nil, union_empty, and_self]
    exact subset_thicken _ _

theorem tiltRule_region {Z : Finset (Site L)} (hZ : Z ∈ G.order) :
    (G.tiltRule (q := q)).Ω Z = G.patch Z := G.patches.rightRule_region hZ

theorem coneLE_stepRule {ν : ℝ → ℂ} (hν : RapidKernel ν) :
    (G.stepRule (q := q) hν).ConeLE (388 * G.side 0) := fun W =>
  (G.reached_region_subset (List.Sublist.refl _) W).1.trans (thicken_subset_nbhd _ _)

/-- Cones along the right gates have radius `O(s)`. -/
theorem coneLE_tiltRule : (G.tiltRule (q := q)).ConeLE (768 * G.M ^ 2 * G.s) := fun W => by
  refine Subset.trans (Eq.subset ?_) ((G.reached_patch_subset (List.Sublist.refl _) W).1.trans
    (thicken_subset_nbhd _ _))
  have e : reached (G.tiltRule (q := q)).Ω (fun _ => False) G.schedule.order W =
      reached G.patch (fun _ => False) G.order W :=
    reached_congr (fun Z hZ => G.tiltRule_region hZ) fun _ _ => Iff.rfl
  rw [Layout.coneOf, Layout.reachFrom, e]
  refine congrArg (W ∪ ·) (congrArg (fun l => List.foldr (· ∪ ·) ∅ l) (List.map_congr_left fun Z hZ => ?_))
  exact G.tiltRule_region ((reached_sublist _ _ _ _).subset hZ)

/-- **The gates change only near the deleted terms.** The anchors that are reached from a set `C` of crossing
terms have regions within distance `O(s)` of these terms, for the unitary steps and for the right gates. -/
theorem zone_subset {C : Finset (Finset (Site L))} (hC : ∀ Z ∈ C, 0 < G.lev Z) {ν : ℝ → ℂ}
    (hν : RapidKernel ν) :
    (G.stepRule (q := q) hν).zone C ⊆ nbhd (C.biUnion id) (769 * G.M ^ 2 * G.s) ∧
      (G.tiltRule (q := q)).zone C ⊆ nbhd (C.biUnion id) (769 * G.M ^ 2 * G.s) := by
  have hne : ∀ Z ∈ C, (G.schedule.S Z).Nonempty := fun Z hZ => G.nonempty_of_lev_pos (hC Z hZ)
  have h₁ : G.side 0 ≤ G.M * G.s := by have := G.side_zero_succ_le; omega
  have h₂ : 1560 * (G.M * G.s) ≤ G.M ^ 2 * G.s := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.mul_le_mul_right _ (le_trans (by norm_num) G.hM))
  have e : 769 * G.M ^ 2 * G.s = 768 * G.M ^ 2 * G.s + G.M ^ 2 * G.s := by ring
  constructor
  · refine ((G.coneLE_stepRule hν).zone_subset_cut C (r := 1560 * G.side 0) hne fun Z hZ _ => ?_).trans
      (nbhd_mono Subset.rfl ?_)
    · exact (G.patch_diamLE Z).subset (G.region_subset_patch hZ)
    · rw [e]
      have h₃ : 388 * G.side 0 ≤ 768 * G.M ^ 2 * G.s := by
        calc 388 * G.side 0 ≤ 1560 * (G.M * G.s) := Nat.mul_le_mul (by norm_num) h₁
          _ ≤ G.M ^ 2 * G.s := h₂
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      have h₄ : 1560 * G.side 0 ≤ G.M ^ 2 * G.s := (Nat.mul_le_mul_left _ h₁).trans h₂
      omega
  · refine (G.coneLE_tiltRule.zone_subset_cut C (r := 1560 * G.side 0) hne fun Z hZ _ => ?_).trans
      (nbhd_mono Subset.rfl ?_)
    · rw [G.tiltRule_region hZ]; exact G.patch_diamLE Z
    · rw [e]
      have h₄ : 1560 * G.side 0 ≤ G.M ^ 2 * G.s := (Nat.mul_le_mul_left _ h₁).trans h₂
      omega

/-- **Cuts of the oriented amplitude**, Eq. (251). Let `C` be a set of crossing terms. Then
`U_∂ L(H) = L(H') G_∂` exactly, where `H'` is the interaction without the terms in `C`. The unitary `U_∂`
and the matrices `G_∂`, `G_∂⁻¹` are the ratios of the products of the gates. They act within distance `O(s)`
of the deleted terms. -/
theorem tiltAmp_cut {C : Finset (Finset (Site L))} (hC : ∀ Z ∈ C, 0 < G.lev Z) :
    (G.stepRule rapid_A).ratio ((G.ops H).cut C) (G.ops H) * G.tiltAmp H =
        G.tiltAmp (H.only fun Z => Z ∉ C) * G.tiltRule.ratio ((G.ops H).cut C) (G.ops H) ∧
      (G.stepRule rapid_A).ratio ((G.ops H).cut C) (G.ops H) ∈ unitary (Op (Site L) q) ∧
      SupportedOn (nbhd (C.biUnion id) (769 * G.M ^ 2 * G.s))
        ((G.stepRule rapid_A).ratio ((G.ops H).cut C) (G.ops H)) ∧
      SupportedOn (nbhd (C.biUnion id) (769 * G.M ^ 2 * G.s))
        (G.tiltRule.ratio ((G.ops H).cut C) (G.ops H)) ∧
      SupportedOn (nbhd (C.biUnion id) (769 * G.M ^ 2 * G.s))
        (G.tiltRule.ratio (G.ops H) ((G.ops H).cut C)) := by
  have hU : (G.stepRule (q := q) rapid_A).IsUnitary := (G.work H).rule_isUnitary
  have hd : Disjoint C G.schedule.root := disjoint_left.mpr fun Z hZ h => by
    have h₁ := hC Z hZ
    rw [G.mem_internal.mp h] at h₁
    exact lt_irrefl _ h₁
  obtain ⟨h₁, h₂⟩ := G.zone_subset (q := q) hC rapid_A
  refine ⟨?_, hU.ratio_mem _ _, ((G.stepRule rapid_A).supportedOn_ratio_cut _ C).1.mono h₁,
    (G.tiltRule.supportedOn_ratio_cut _ C).1.mono h₂, (G.tiltRule.supportedOn_ratio_cut _ C).2.mono h₂⟩
  rw [tiltAmp_only]
  exact GateRule.exact_cut hU G.tiltRule (G.ops H) hd

end Scales

/-! ### The laws of the right gates, and their layers -/

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ}

/-- **Locality of the data.** The gate `V~_Z` only depends on the terms with supports in the ball
`G.patch Z`. -/
theorem tiltRule_congr {H H' : Interaction L q r₀ b} {Z : Finset (Site L)} (hZ : Z ∈ G.order)
    (h : ∀ Y ⊆ G.patch Z, H'.term Y = H.term Y) :
    (G.tiltRule.gate (G.ops H') Z).op = (G.tiltRule.gate (G.ops H) Z).op :=
  G.tiltRule.gate_congr (G.ops H) (G.ops H') Z hZ fun Y hY =>
    h Y ((G.tiltRule.data_subset Z hZ Y hY).trans (G.tiltRule_region hZ).subset)

/-- A vanishing term has the identity as its right gate. -/
theorem tiltRule_of_zero (H : Interaction L q r₀ b) {Z : Finset (Site L)} (hZ : Z ∈ G.order)
    (h : H.term Z = 0) : (G.tiltRule.gate (G.ops H) Z).op = 1 :=
  G.tiltRule.gate_idle (G.ops H) Z hZ h

/-- **Splitting.** Let every nonzero term in the ball `G.patch Z` lie in one of two disjoint sets `X` and `Y`,
and let `Z` lie in `X`. Then the gate `V~_Z` acts in `X`, and it does not change if all terms are deleted that
do not lie in `X`. -/
theorem tiltRule_split (H : Interaction L q r₀ b) {Z : Finset (Site L)} (hZ : Z ∈ G.order)
    {X Y : Finset (Site L)} (hXY : Disjoint X Y) (hZX : Z ⊆ X)
    (h : ∀ Z' ⊆ G.patch Z, H.term Z' ≠ 0 → Z' ⊆ X ∨ Z' ⊆ Y) :
    SupportedOn X (G.tiltRule.gate (G.ops H) Z).op ∧
      (G.tiltRule.gate (G.ops (H.only fun Z' => Z' ⊆ X)) Z).op = (G.tiltRule.gate (G.ops H) Z).op := by
  have hd : ∀ Z' ∈ (G.tiltRule (q := q)).data Z, Z' ⊆ G.patch Z := fun Z' hZ' =>
    (G.tiltRule.data_subset Z hZ Z' hZ').trans (G.tiltRule_region hZ).subset
  have h₁ : (G.tiltRule.gate (G.ops (H.only fun Z' => Z' ⊆ X)) Z).op =
      (G.tiltRule.gate (G.ops H) Z).op := by
    rw [ops_only]
    refine G.tiltRule.gate_split (G.ops H) Z hZ (fun Z' => Z' ⊆ X) X Y hXY hZX fun Z' hZ' h₀ => ?_
    by_cases h₂ : Z' ⊆ X
    · exact Or.inl ⟨h₂, h₂⟩
    · exact Or.inr ⟨h₂, (h Z' (hd Z' hZ') h₀).resolve_left h₂⟩
  refine ⟨?_, h₁⟩
  rw [← h₁]
  refine G.tiltRule.gate_inside _ Z hZ X fun Z' _ h₀ => ?_
  by_contra h₂
  exact h₀ (Interaction.only_term_of_neg (H := H) (A := fun Z' => Z' ⊆ X) h₂)

/-- In the situation of `tiltRule_split` the gate does not change if the terms in `Y` are deleted. -/
theorem tiltRule_delete (H : Interaction L q r₀ b) {Z : Finset (Site L)} (hZ : Z ∈ G.order)
    {X Y : Finset (Site L)} (hXY : Disjoint X Y) (hZX : Z ⊆ X)
    (h : ∀ Z' ⊆ G.patch Z, H.term Z' ≠ 0 → Z' ⊆ X ∨ Z' ⊆ Y) :
    (G.tiltRule.gate (G.ops (H.only fun Z' => ¬ Z' ⊆ Y)) Z).op = (G.tiltRule.gate (G.ops H) Z).op := by
  have hZY : ¬ Z ⊆ Y := fun h₀ => by
    obtain ⟨x, hx⟩ := G.nonempty_of_lev_pos (G.mem_order.mp hZ).1
    exact disjoint_left.mp hXY (hZX hx) (h₀ hx)
  rw [ops_only]
  refine G.tiltRule.gate_split (G.ops H) Z hZ (fun Z' => ¬ Z' ⊆ Y) X Y hXY hZY fun Z' hZ' h₀ => ?_
  by_cases h₂ : Z' ⊆ Y
  · exact Or.inr ⟨not_not.mpr h₂, h₂⟩
  · exact Or.inl ⟨h₂, (h Z' ((G.tiltRule.data_subset Z hZ Z' hZ').trans
      (G.tiltRule_region hZ).subset) h₀).resolve_right h₂⟩

variable (H : Interaction L q r₀ b)

theorem tiltRule_supp : ∀ Z ∈ G.late 0,
    (G.tiltRule.gate (G.ops H) Z).supp ⊆ G.zone (0 + 1) (G.block (0 + 1) Z).2 := fun Z hZ => by
  have hZ' := (G.late_sublist 0).subset hZ
  exact ((G.tiltRule.gate_supp (G.ops H) Z hZ').trans (G.tiltRule_region hZ').subset).trans
    ((subset_thicken _ _).trans (G.thicken_patch_subset hZ'))

/-- **The layers of the product `V~`.** The right gates are grouped by the tiles of level `1`. -/
def tiltLayers : List (List (Gate (Site L) q)) :=
  G.zoneLayers 0 (G.late 0) (G.tiltRule.gate (G.ops H)) (G.tiltRule_supp H)

theorem gprod_tiltLayers :
    gprod (G.tiltLayers H).flatten = gprod (G.order.map (G.tiltRule.gate (G.ops H))) := by
  by_cases hp : 0 + 1 ≤ G.p
  · rw [tiltLayers, G.gprod_zoneLayers _ hp (List.Sublist.refl _), G.late_zero]
  · rw [tiltLayers, G.zoneLayers_nil (G.late_eq_nil hp 0), G.order_eq_nil hp]; rfl

theorem layered_tiltLayers : Layered 256 (3 * G.M ^ 2 * G.s) (G.tiltLayers H) := by
  by_cases hp : 0 + 1 ≤ G.p
  · exact (G.layered_zoneLayers _ hp (List.Sublist.refl _)).mono le_rfl (G.side_one_le hp)
  · refine ⟨by simp [tiltLayers, zoneLayers, blockLayers], fun m hm => ?_⟩
    have h₁ := G.zoneLayers_nil (G.late_eq_nil hp 0) (G.tiltRule_supp H)
    have h₂ : m = [] := by
      rw [List.flatten_eq_nil_iff] at h₁
      exact h₁ m hm
    subst h₂
    exact ⟨disjointLayer_nil, by simp⟩

end Scales

/-! ### Costs along lines and cuts -/

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ}

/-- The strength of the crossing terms with anchors in one cell. -/
theorem sum_cell_le (H : Interaction L q r₀ b) {l : List (Finset (Site L))} (hl : l.Sublist G.order)
    (k : ℕ × ℕ) : ((l.filter fun Z => decide (G.idx 0 (anchor Z) = k)).map fun Z => ‖H.term Z‖).sum ≤
      324 * r₀ * G.M * (b * G.s) := by
  classical
  have h₁ : (l.filter fun Z => decide (G.idx 0 (anchor Z) = k)).Sublist G.order :=
    List.filter_sublist.trans hl
  refine (sum_map_le H (h₁.nodup G.nodup_order) (A := {Z ∈ G.crossing | 0 < G.lev Z ∧
    anchor Z ∈ tile L (G.num 0) k}) fun Z hZ => ?_).trans ?_
  · have h₂ := G.mem_order.mp (h₁.subset hZ)
    exact mem_filter.mpr ⟨G.mem_crossing.mpr h₂, h₂.1,
      mem_tile.mpr (of_decide_eq_true (List.mem_filter.mp hZ).2)⟩
  · have h₂ := G.sum_crossing_anchor_le H (j := 0) (W := tile L (G.num 0) k) (d := 2 * G.side 0)
      (tile_diamLE (G.num_pos 0) k)
    have h₃ : 2 * G.side 0 / G.side 0 = 2 := Nat.mul_div_cancel _ (G.side_pos 0)
    rw [h₃] at h₂
    refine h₂.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ G.side_zero_succ_le))) (strength_nonneg H)).trans_eq ?_)
    push_cast; ring

/-- The ratio `(∏ V~'_Z)⁻¹ ∏ V~_Z` of the right gates for the interactions `H'` and `H` as a list of gates.
The terms outside of `C` are the same. -/
def ratioList (H' H : Interaction L q r₀ b) (C : Finset (Finset (Site L))) : List (Gate (Site L) q) :=
  ((((G.tiltRule (q := q)).reach C).map (G.tiltRule.gate (G.ops H'))).reverse.map Gate.symm) ++
    ((G.tiltRule (q := q)).reach C).map (G.tiltRule.gate (G.ops H))

theorem gprod_ratioList {H' H : Interaction L q r₀ b} {C : Finset (Finset (Site L))}
    (h : ∀ Z, Z ∉ C → H'.term Z = H.term Z) :
    gprod (G.ratioList H' H C) = G.tiltRule.ratio (G.ops H') (G.ops H) := by
  rw [GateRule.ratio_eq_reach (R := G.tiltRule) (C := C) (k' := G.ops H') (k := G.ops H) h, ratioList,
    gprod_append, ← ginv_eq_gprod]

end Scales

/-- **The cost of the right gates of Lemma 13.** It is at most `flowConst ‖P_Z‖ + e^{-c s log s}`, and a gate
whose term vanishes has no cost. The total cost for one cell is `O((1 + b) s)`. -/
theorem OrientedBase.exists_cell_cost (r₀ M : ℕ) : ∃ (C₀ K : ℝ), 1 ≤ C₀ ∧ 0 ≤ K ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s →
        (∀ Z ∈ G.order, logCost (G.tiltRule.gate (G.ops H) Z) ≤
          if H.term Z = 0 then 0 else
            flowConst * ‖H.term Z‖ + Real.exp (-tiltRate r₀ * (G.s * Real.log G.s))) ∧
        ∀ {l : List (Finset (Site L))}, l.Sublist G.order → ∀ k : ℕ × ℕ,
          ((l.filter fun Z => decide (G.idx 0 (Scales.anchor Z) = k)).map fun Z =>
            logCost (G.tiltRule.gate (G.ops H) Z)).sum ≤ K * (1 + b) * G.s := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_size_le r₀ M
  obtain ⟨C₂, hC₂, h₂⟩ := exists_threshold_block ((M : ℝ) ^ 2 * 2 ^ (2 * r₀ + 1) ^ 2) 0 (by positivity)
    le_rfl (tiltRate_pos r₀)
  have hκ := flowConst_nonneg
  refine ⟨max C₁ C₂, flowConst * (324 * r₀ * M) + 1, hC₁.trans (le_max_left _ _), by positivity, ?_⟩
  intro L q _ b H G hM hs
  have hb := strength_nonneg H
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hs
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hs
  have hs1 : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
  obtain ⟨h₃, h₄⟩ := h₂ hb (by linarith) hs₂
  set x := (G.s : ℝ) * Real.log G.s with hx
  set ε := Real.exp (-tiltRate r₀ * x) with hε
  have hgate : ∀ Z ∈ G.order, logCost (G.tiltRule.gate (G.ops H) Z) ≤
      if H.term Z = 0 then 0 else flowConst * ‖H.term Z‖ + ε := fun Z hZ => by
    split_ifs with h₀
    · have h₅ : (G.tiltRule.gate (G.ops H) Z).op = 1 := G.tiltRule.gate_idle (G.ops H) Z hZ h₀
      have h₆ := (G.tiltRule.gate (G.ops H) Z).op_inv
      rw [h₅, Matrix.one_mul] at h₆
      refine logCost_le ⟨?_, ?_⟩ le_rfl
      · rw [h₅, Real.exp_zero]; exact GateCalculus.norm_one_le
      · rw [h₆, Real.exp_zero]; exact GateCalculus.norm_one_le
    · refine logCost_le ?_ (by positivity)
      refine Gate.CostLE.mul (G.stepGate_costLE H rapid_F 0 Z) ((Gate.costLE_size _).mono ?_)
      exact (le_of_eq (Gate.size_symm _)).trans (h₁ H G hM hs₁ Z hZ rapid_A).2
  refine ⟨hgate, fun {l} hl k => ?_⟩
  set m := l.filter fun Z => decide (G.idx 0 (Scales.anchor Z) = k) with hm
  have hm' : m.Sublist G.order := List.filter_sublist.trans hl
  have h₅ : (m.map fun Z => logCost (G.tiltRule.gate (G.ops H) Z)).sum ≤
      (m.map fun Z => flowConst * ‖H.term Z‖ + ε).sum := List.sum_le_sum fun Z hZ => by
    refine (hgate Z (hm'.subset hZ)).trans ?_
    split_ifs
    · positivity
    · exact le_rfl
  have h₆ : (m.length : ℝ) * ε ≤ 1 := by
    have h₇ : (m.length : ℝ) ≤ (M : ℝ) ^ 2 * 2 ^ (2 * r₀ + 1) ^ 2 * (G.s : ℝ) ^ 2 := by
      have h₈ := G.length_tile_le hl 0 k
      have h₉ : (G.side 0 + 1) ^ 2 * 2 ^ (2 * r₀ + 1) ^ 2 ≤ (M * G.s) ^ 2 * 2 ^ (2 * r₀ + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hM ▸ G.side_zero_succ_le) 2)
      calc (m.length : ℝ) ≤ (((M * G.s) ^ 2 * 2 ^ (2 * r₀ + 1) ^ 2 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (h₈.trans h₉)
        _ = _ := by push_cast; ring
    rw [zero_mul, mul_zero, Real.exp_zero, mul_one] at h₃
    have h₈ : Real.exp (-(tiltRate r₀ / 2) * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := tiltRate_pos r₀; nlinarith)
    have h₉ := mul_le_mul_of_nonneg_right h₇ (Real.exp_pos (-tiltRate r₀ * x)).le
    have h₁₀ : 0 ≤ (m.length : ℝ) * ε := by positivity
    linarith
  refine h₅.trans ?_
  rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate, nsmul_eq_mul]
  have h₇ := G.sum_cell_le H hl k
  rw [hM] at h₇
  have h₈ := mul_le_mul_of_nonneg_left h₇ hκ
  have h₉ : 0 ≤ flowConst * (324 * r₀ * M) * G.s := by positivity
  have h₁₀ : 1 ≤ (1 + b) * G.s := by nlinarith
  calc _ ≤ flowConst * (324 * r₀ * M * (b * G.s)) + 1 := add_le_add h₈ h₆
    _ ≤ flowConst * (324 * r₀ * M) * ((1 + b) * G.s) + 1 * ((1 + b) * G.s) := by
        rw [one_mul]
        refine add_le_add ?_ h₁₀
        nlinarith
    _ = _ := by ring

/-- **The right ratio of a cut lies along lines.** Let `C` be a set of crossing terms, such that a set of
diameter `d` contains sites near `C` from at most `n (1 + d / s)` cells, as for the terms that cross
boundedly many lines or closed curves. Then the list of the gates in the ratio of the right gates satisfies
`AlongLines`. -/
theorem OrientedBase.exists_alongLines_ratio (r₀ M n : ℕ) : ∃ (C₀ κ : ℝ), 1 ≤ C₀ ∧ 0 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H' H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {C : Finset (Finset (Site L))}, (∀ Z ∈ C, 0 < G.lev Z) →
        (∀ (W : Finset (Site L)) (d : ℕ), DiamLE W d →
          #((W ∩ nbhd (C.biUnion id) (769 * M ^ 2 * G.s)).image (G.idx 0)) ≤ n * (1 + d / G.s)) →
        AlongLines (G.ratioList H' H C) univ (κ * (1 + b)) G.s := by
  obtain ⟨C₀, K, hC₀, hK, h₁⟩ := exists_cell_cost r₀ M
  refine ⟨C₀, n * (1 + 2 * (1536 * M ^ 2 : ℕ)) * (2 * K), hC₀, by positivity, ?_⟩
  intro L q _ b H' H G hM hs C hC hline
  have hb := strength_nonneg H
  set r := (G.tiltRule (q := q)).reach C with hr
  have hr' : r.Sublist G.order := Layout.reach_sublist _ _
  -- positions with a sign
  let g : Bool × Finset (Site L) → Gate (Site L) q := fun i =>
    if i.1 then G.tiltRule.gate (G.ops H) i.2 else (G.tiltRule.gate (G.ops H') i.2).symm
  let l : List (Bool × Finset (Site L)) := r.reverse.map (Prod.mk false) ++ r.map (Prod.mk true)
  have e : G.ratioList H' H C = l.map g := by
    rw [Scales.ratioList, List.map_append, List.map_map, List.map_map, ← List.map_reverse, List.map_map]; rfl
  have hmem : ∀ i ∈ l, i.2 ∈ r := fun i hi => by
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hi; exact List.mem_reverse.mp hZ
    · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hi; exact hZ
  have hsupp : ∀ (H : Interaction L q r₀ b), ∀ Z ∈ G.order, (G.tiltRule.gate (G.ops H) Z).supp ⊆ G.patch Z :=
    fun H Z hZ => (G.tiltRule.gate_supp (G.ops H) Z hZ).trans (G.tiltRule_region hZ).subset
  rw [e]
  have h₂ := AlongLines.of_cells (l := l) (g := g) (S := fun i => G.patch i.2)
    (pos := fun i => Scales.anchor i.2) (cell := fun i => G.idx 0 (Scales.anchor i.2)) (X := univ) (n := n)
    (R := 1536 * M ^ 2) (K := 2 * (K * (1 + b)))
    (fun i hi => ?_) (fun i _ => G.anchor_mem_patch i.2) G.s_pos (by positivity) (fun W _ => ?_)
    (fun k => ?_) (fun W d hd => ?_)
  · intro W hW d hd
    exact (h₂ W hW d hd).trans_eq (by ring)
  · have hZ := hr'.subset (hmem i hi)
    dsimp only [g]
    split_ifs
    · exact hsupp H _ hZ
    · exact hsupp H' _ hZ
  · -- the cone through both halves
    set W₁ := W ∪ suppUnion G.patch (reached G.patch (fun _ => False) r.reverse W) with hW₁
    have h₃ := (G.reached_patch_subset hr' W).2
    have h₄ := (G.reached_patch_subset hr' W₁).1
    have e₁ : W ∪ suppUnion (fun i : Bool × Finset (Site L) => G.patch i.2)
        (reached (fun i => G.patch i.2) (fun _ => False) l W) =
        W₁ ∪ suppUnion G.patch (reached G.patch (fun _ => False) r W₁) := by
      rw [reached_append, suppUnion_append, ← union_assoc, reached_map, suppUnion_map, reached_map,
        suppUnion_map]
    rw [e₁]
    refine h₄.trans ((thicken_mono h₃ le_rfl).trans ((thicken_thicken_subset _ _ _).trans
      (thicken_mono Subset.rfl (le_of_eq ?_))))
    rw [hM]; ring
  · -- the cost of one cell
    have h₃ : ∀ (s : Bool) (m : List (Finset (Site L))), m.Sublist G.order ∨ m.reverse.Sublist G.order →
        (((m.map (Prod.mk s)).filter fun i => decide (G.idx 0 (Scales.anchor i.2) = k)).map fun i =>
          logCost (g i)).sum ≤ K * (1 + b) * G.s := fun s m hm => by
      have e₂ : ∀ m : List (Finset (Site L)), (((m.map (Prod.mk s)).filter fun i =>
          decide (G.idx 0 (Scales.anchor i.2) = k)).map fun i => logCost (g i)).sum =
          ((m.filter fun Z => decide (G.idx 0 (Scales.anchor Z) = k)).map fun Z => logCost (g (s, Z))).sum :=
        fun m => by rw [List.filter_map, List.map_map]; rfl
      have e₃ : ∀ Z, logCost (g (s, Z)) =
          logCost (G.tiltRule.gate (G.ops (if s then H else H')) Z) := fun Z => by
        cases s
        · change logCost (G.tiltRule.gate (G.ops H') Z).symm = _
          rw [logCost_symm]; rfl
        · rfl
      rw [e₂]
      simp only [e₃]
      rcases hm with hm | hm
      · exact (h₁ _ G hM hs).2 hm k
      · have h₄ := (h₁ (if s then H else H') G hM hs).2 hm k
        rwa [List.filter_reverse, List.map_reverse, List.sum_reverse] at h₄
    have h₄ := h₃ false r.reverse (Or.inr (by rwa [List.reverse_reverse]))
    have h₅ := h₃ true r (Or.inl hr')
    rw [List.filter_append, List.map_append, List.sum_append]
    linarith
  · -- the cells near the cut
    refine le_trans (card_le_card fun c hc => ?_) (hline W d hd)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨hi₁, hi₂⟩ := List.mem_filter.mp hi
    have hZ := hmem i hi₁
    refine mem_image_of_mem _ (mem_inter.mpr ⟨of_decide_eq_true hi₂, ?_⟩)
    have h₃ := (G.zone_subset (q := q) hC rapid_A).2
    rw [hM] at h₃
    refine h₃ (Layout.region_subset_zone hZ ?_)
    rw [G.tiltRule_region (hr'.subset hZ)]
    exact G.anchor_mem_patch _

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ}

/-- The oriented amplitude only depends on the terms. -/
theorem tiltAmp_congr {b' : ℝ} {H : Interaction L q r₀ b} {H' : Interaction L q r₀ b'}
    (h : ∀ Z, H'.term Z = H.term Z) : G.tiltAmp H' = G.tiltAmp H := by
  have e : G.ops H' = G.ops H := Ops.ext h
  rw [tiltAmp, tiltAmp, e]

/-- **The steps at the anchors along lines.** Take a part of the restoration such that the anchors in a set of
diameter `d` belong to at most `n (1 + d / s)` cells. Then its steps at comparison level `0` satisfy
`AlongLines`, for either kernel. -/
theorem alongLines_steps (H : Interaction L q r₀ b) {ν : ℝ → ℂ} (hν : RapidKernel ν)
    {l : List (Finset (Site L))} (hl : l.Sublist G.order) {n : ℕ}
    (hline : ∀ (W : Finset (Site L)) (d : ℕ), DiamLE W d →
      #((l.filter fun Z => decide (anchor Z ∈ W)).map fun Z => G.idx 0 (anchor Z)).toFinset ≤
        n * (1 + d / G.s)) :
    AlongLines (l.map (G.stepGate H hν 0)) univ
      (n * (1 + 2 * (388 * G.M : ℕ)) * (flowConst * (324 * r₀ * G.M * b))) G.s := by
  have hb := strength_nonneg H
  have hκ := flowConst_nonneg
  refine AlongLines.of_cells (S := G.region 0) (pos := anchor) (cell := fun Z => G.idx 0 (anchor Z))
    (R := 388 * G.M) (fun Z _ => Subset.rfl) (fun Z hZ => ?_) G.s_pos (by positivity) (fun W _ => ?_)
    (fun k => ?_) hline
  · rw [G.region_of_lt (G.mem_order.mp (hl.subset hZ)).1, mem_ball, Site.dist_self]
    exact Nat.zero_le _
  · refine (G.reached_region_subset hl W).1.trans (thicken_mono Subset.rfl ?_)
    have h := G.side_zero_succ_le
    calc 388 * G.side 0 ≤ 388 * (G.M * G.s) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · have h₁ : ((l.filter fun Z => decide (G.idx 0 (anchor Z) = k)).map fun Z =>
        logCost (G.stepGate H hν 0 Z)).sum ≤
        ((l.filter fun Z => decide (G.idx 0 (anchor Z) = k)).map fun Z => flowConst * ‖H.term Z‖).sum :=
      List.sum_le_sum fun Z _ => logCost_le (G.stepGate_costLE H hν 0 Z)
        (mul_nonneg hκ (norm_nonneg _))
    refine h₁.trans ?_
    rw [List.sum_map_mul_left]
    refine (mul_le_mul_of_nonneg_left (G.sum_cell_le H hl k) hκ).trans_eq ?_
    ring

/-- The inverse of the ratio list. -/
theorem ginv_ratioList {H' H : Interaction L q r₀ b} {C : Finset (Finset (Site L))}
    (h : ∀ Z, Z ∉ C → H'.term Z = H.term Z) :
    ginv (G.ratioList H' H C) = G.tiltRule.ratio (G.ops H) (G.ops H') := by
  have h₁ := G.gprod_ratioList h
  have h₂ := gprod_mul_ginv (G.ratioList H' H C)
  have h₃ := (G.tiltRule (q := q)).ratio_mul_symm (G.ops H') (G.ops H)
  rw [h₁] at h₂
  calc ginv (G.ratioList H' H C) = (G.tiltRule.ratio (G.ops H) (G.ops H') *
        G.tiltRule.ratio (G.ops H') (G.ops H)) * ginv (G.ratioList H' H C) := by rw [h₃, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h₂, Matrix.mul_one]

end Scales

/-- **The norm of the right ratio of a cut** is at most the exponential of `O((1 + b) s)` for each cell near
the deleted terms. The same holds for the inverse. -/
theorem OrientedBase.exists_norm_ratio_le (r₀ M : ℕ) : ∃ (C₀ K : ℝ), 1 ≤ C₀ ∧ 0 ≤ K ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H' H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {C : Finset (Finset (Site L))}, (∀ Z ∈ C, 0 < G.lev Z) →
        (∀ Z, Z ∉ C → H'.term Z = H.term Z) →
          ‖G.tiltRule.ratio (G.ops H') (G.ops H)‖ ≤ Real.exp (K * (1 + b) * G.s *
            #((nbhd (C.biUnion id) (769 * M ^ 2 * G.s)).image (G.idx 0))) := by
  obtain ⟨C₀, K, hC₀, hK, h₁⟩ := exists_cell_cost r₀ M
  refine ⟨C₀, 2 * K, hC₀, by positivity, ?_⟩
  intro L q _ b H' H G hM hs C hC h
  have hb := strength_nonneg H
  set r := (G.tiltRule (q := q)).reach C with hr
  have hr' : r.Sublist G.order := Layout.reach_sublist _ _
  set T := (nbhd (C.biUnion id) (769 * M ^ 2 * G.s)).image (G.idx 0) with hT
  have hcell : ∀ Z ∈ r, G.idx 0 (Scales.anchor Z) ∈ T := fun Z hZ => by
    have h₃ := (G.zone_subset (q := q) hC rapid_A).2
    rw [hM] at h₃
    refine mem_image_of_mem _ (h₃ (Layout.region_subset_zone hZ ?_))
    rw [G.tiltRule_region (hr'.subset hZ)]
    exact G.anchor_mem_patch _
  have hsum : ∀ H : Interaction L q r₀ b,
      (r.map fun Z => logCost (G.tiltRule.gate (G.ops H) Z)).sum ≤ #T * (K * (1 + b) * G.s) := fun H => by
    rw [sum_eq_sum_cells (fun Z => G.idx 0 (Scales.anchor Z)) _ hcell, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun k _ => (h₁ H G hM hs).2 hr' k
  have h₂ := Restoration.gprod_map_le (MatNorm.op _) (G := G.tiltRule.gate (G.ops H)) (l := r)
    (c := fun Z => logCost (G.tiltRule.gate (G.ops H) Z)) fun Z _ => (costLE_logCost _).1
  have h₃ := Restoration.ginv_map_le (MatNorm.op _) (G := G.tiltRule.gate (G.ops H')) (l := r)
    (c := fun Z => logCost (G.tiltRule.gate (G.ops H') Z)) fun Z _ => (costLE_logCost _).2
  simp only [MatNorm.op_apply] at h₂ h₃
  rw [GateRule.ratio_eq_reach (R := G.tiltRule) (C := C) (k' := G.ops H') (k := G.ops H) h]
  calc _ ≤ Real.exp (#T * (K * (1 + b) * G.s)) * Real.exp (#T * (K * (1 + b) * G.s)) :=
        (norm_mul_le _ _).trans (mul_le_mul (h₃.trans (Real.exp_le_exp.mpr (hsum H')))
          (h₂.trans (Real.exp_le_exp.mpr (hsum H))) (norm_nonneg _) (Real.exp_pos _).le)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b)

/-! ### The terms of early stages -/

/-- The steps of the terms of stages up to `i` do not see the later terms. -/
theorem gprod_early {ν : ℝ → ℂ} (hν : RapidKernel ν) (i : ℕ) :
    gprod ((G.order.filter fun Z => decide (G.lev Z ≤ i)).map ((G.stepRule hν).gate (G.ops H))) =
      gprod (G.order.map ((G.stepRule hν).gate (G.ops (H.only fun Z => G.lev Z ≤ i)))) := by
  have h₀ : ∀ Z, ¬ G.lev Z ≤ i → (G.ops (H.only fun Z => G.lev Z ≤ i)) Z = 0 := fun Z h =>
    Interaction.only_term_of_neg (H := H) (A := fun Z => G.lev Z ≤ i) h
  rw [← RegularAmplitude.gprod_map_filter (fun Z => decide (G.lev Z ≤ i))
    ((G.stepRule hν).gate (G.ops (H.only fun Z => G.lev Z ≤ i))) G.order fun Z hZ h =>
      (G.stepRule hν).gate_idle _ Z hZ (h₀ Z (of_decide_eq_false h))]
  refine gprod_map_congr fun Z hZ => ?_
  obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hZ
  refine (G.stepRule hν).gate_congr _ _ Z h₁ fun Y hY => ?_
  have h₂ : G.lev Z ≤ i := of_decide_eq_true h₂
  refine (Interaction.only_term_of_pos (H := H) (A := fun Z => G.lev Z ≤ i) ?_).symm
  rcases mem_insert.mp (mem_filter.mp hY).1 with rfl | h₃
  · exact h₂
  · exact (G.lev_le_of_mem_present h₁ h₃).trans h₂

/-- **The amplitude of the terms of stages up to `i`.** It is `V† S(0) U` for the interaction without the
later terms. -/
theorem partAmp_early (i : ℕ) :
    G.patches.partAmp (G.ops H) (G.order.filter fun Z => decide (G.lev Z ≤ i)) =
      (G.Vamp (H.only fun Z => G.lev Z ≤ i) 0)ᴴ * G.cellRoot (H.only fun Z => G.lev Z ≤ i) *
        G.Uamp (H.only fun Z => G.lev Z ≤ i) 0 := by
  have h₁ := G.gprod_early H rapid_A i
  have h₂ := G.gprod_early H rapid_F i
  have h₃ : (G.ops H).S₀ = G.cellRoot (H.only fun Z => G.lev Z ≤ i) := by
    refine congrArg gibbsRoot (sum_congr rfl fun Z hZ => ?_)
    exact (Interaction.only_term_of_pos (H := H) (A := fun Z => G.lev Z ≤ i)
      (show G.lev Z ≤ i by rw [G.mem_internal.mp hZ]; exact Nat.zero_le i)).symm
  rw [← stepRule_prod_A, ← stepRule_prod_F, ← h₃]
  change (gprod (List.map _ _))ᴴ * _ * gprod (List.map _ _) = _
  rw [show gprod ((G.order.filter fun Z => decide (G.lev Z ≤ i)).map
      ((G.patches.stepRule rapid_F).gate (G.ops H))) = _ from h₂,
    show gprod ((G.order.filter fun Z => decide (G.lev Z ≤ i)).map
      ((G.patches.stepRule rapid_A).gate (G.ops H))) = _ from h₁]
  rfl

/-- **Eq. (214), exact form**, for the terms of stages after `i`. The steps of the terms of stages up to `i`
are not moved. For `i = 0` all steps are moved. -/
theorem base_eq (hr : ∀ Z ∈ G.order, G.patches.Regular (G.ops H) Z) (i : ℕ) :
    (G.Vamp H 0)ᴴ * G.cellRoot H * G.Uamp H 0 = gprod (G.physLayers H i).flatten *
      ((gprod ((G.late i).map (G.stepGate H rapid_A 0)))ᴴ *
        ((G.Vamp (H.only fun Z => G.lev Z ≤ i) 0)ᴴ * G.cellRoot (H.only fun Z => G.lev Z ≤ i) *
          G.Uamp (H.only fun Z => G.lev Z ≤ i) 0) *
        gprod ((G.late i).map (G.tiltRule.gate (G.ops H)))) := by
  have h := G.patches.partAmp_eq_mul (k := G.ops H) (G.order_eq_append i) fun Z hZ =>
    hr Z ((G.late_sublist i).subset hZ)
  rw [← partAmp_order, gprod_physLayers, ← partAmp_early, ← G.gprod_stepRule H rapid_A]
  exact h

/-- **Eq. (214), exact form**, for all steps. The terms of stage `0` lie inside the cells, so the factor in
the middle is the root `S`. -/
theorem base_eq_zero (hr : ∀ Z ∈ G.order, G.patches.Regular (G.ops H) Z) :
    (G.Vamp H 0)ᴴ * G.cellRoot H * G.Uamp H 0 = gprod (G.physLayers H 0).flatten * G.tiltAmp H := by
  have h := G.patches.partAmp_eq_mul (k := G.ops H) (l₁ := []) (l₂ := G.late 0) (by
    rw [G.late_zero]; rfl) fun Z hZ => hr Z ((G.late_sublist 0).subset hZ)
  have e : G.patches.partAmp (G.ops H) [] = G.cellRoot H := by
    rw [Schedule.Patches.partAmp]
    simp only [List.map_nil, gprod_nil, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rfl
  rw [e, G.late_zero] at h
  rw [← partAmp_order, gprod_physLayers, tiltAmp_eq, G.late_zero, ← G.stepRule_prod_A H]
  refine Eq.trans h ?_
  have h₂ : gprod (G.order.map (G.leftCorr H 0)) =
      gprod (G.order.map (G.patches.leftCorr (G.ops H) G.order)) := by
    refine congrArg gprod (List.map_congr_left fun Z _ => ?_)
    rw [leftCorr, G.late_zero]
  rw [h₂]
  rfl

end Scales

/-! ### Lemma 13 -/

/-- **Lemma 13 (Moving the unitary to the physical side).** The constants depend only on the range `r₀` and
on the ratio `M` of the lengths. Let `K = H.energy` have strength `b` at every site, and let the cell size
`s = G.s` satisfy `log s ≥ C₀ (1 + b)`. Write `U`, `V` for the products `G.Uamp H 0`, `G.Vamp H 0` of the
steps at comparison level `0`, `S = G.cellRoot H`, and `L = G.tiltAmp H = U† S ∏ V~_Z`, where the gates
`V~_Z = G.tiltRule.gate (G.ops H) Z` are taken in the order `G.order` of the restoration.

(a) The gate `V~_Z` acts in the ball of radius `C s` about the anchor of `Z`, and
`‖V_Z⁻¹ V~_Z - 1‖ + ‖V~_Z⁻¹ V_Z - 1‖ ≤ e^{-c s log s}` for the step `V_Z`. By the laws of a `GateRule` it
only depends on the terms in this ball, it is the identity if `H.term Z = 0`, and it does not see the terms
of a separate group, see `Scales.tiltRule_congr`, `Scales.tiltRule_of_zero` and `Scales.tiltRule_split`.

(b) `V† S U = F L` exactly. The matrix `F` is a product of `256` layers of gates of diameter at most `C s`
with `‖D - 1‖ + ‖D⁻¹ - 1‖ ≤ e^{-c s log s}`, Eq. (214).

(c) The base density of Proposition 5 is `F L L† F†`. -/
theorem oriented_base (r₀ M : ℕ) : ∃ (C₀ : ℝ) (C : ℕ) (c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s →
        (∀ Z ∈ G.order,
          (G.tiltRule.gate (G.ops H) Z).supp ⊆ thicken {Scales.anchor Z} (C * G.s) ∧
          ((G.stepGate H rapid_F 0 Z).symm.mul (G.tiltRule.gate (G.ops H) Z)).size ≤
            Real.exp (-c * (G.s * Real.log G.s))) ∧
        (Layered 256 (C * G.s) (G.physLayers H 0) ∧
          ∀ g ∈ (G.physLayers H 0).flatten, g.size ≤ Real.exp (-c * (G.s * Real.log G.s))) ∧
        (G.Vamp H 0)ᴴ * G.cellRoot H * G.Uamp H 0 =
          gprod (G.physLayers H 0).flatten * G.tiltAmp H ∧
        gprod (G.initLayers H).flatten * (gprod (G.initLayers H).flatten)ᴴ =
          gprod (G.physLayers H 0).flatten * (G.tiltAmp H * (G.tiltAmp H)ᴴ) *
            (gprod (G.physLayers H 0).flatten)ᴴ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_size_le r₀ M
  obtain ⟨C₂, hC₂, h₂⟩ := exists_layers_size_le r₀ M
  refine ⟨max C₁ C₂, 780 * M + 3 * M ^ 2, tiltRate r₀ / 2, hC₁.trans (le_max_left _ _),
    half_pos (tiltRate_pos r₀), ?_⟩
  intro L q _ b H G hM hs
  have hb := strength_nonneg H
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hs
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hs
  have hx : 0 ≤ (G.s : ℝ) * Real.log G.s :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast G.s_pos))
  have hr : ∀ Z ∈ G.order, G.patches.Regular (G.ops H) Z := fun Z hZ =>
    ⟨G.fits hZ, (h₁ H G hM hs₁ Z hZ rapid_A).1, (h₁ H G hM hs₁ Z hZ rapid_F).1⟩
  have h₃ := G.base_eq_zero H hr
  refine ⟨fun Z hZ => ⟨?_, ?_⟩, ⟨?_, (h₂ H G hM hs₂).1 0⟩, h₃, ?_⟩
  · refine (G.tiltRule.gate_supp (G.ops H) Z hZ).trans ?_
    rw [G.tiltRule_region hZ]
    refine thicken_mono Subset.rfl ?_
    have h₄ := G.side_zero_succ_le
    rw [hM] at h₄
    calc 780 * G.side 0 ≤ 780 * (M * G.s) := Nat.mul_le_mul_left _ (by omega)
      _ = 780 * M * G.s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · -- the relative change is the correction
    have h₄ : ((G.stepGate H rapid_F 0 Z).symm.mul (G.tiltRule.gate (G.ops H) Z)).op =
        (G.correction.gate (G.ops H) Z).op := Schedule.Patches.ginv_mul_gprod_mul_self _ _
    have h₅ : ((G.stepGate H rapid_F 0 Z).symm.mul (G.tiltRule.gate (G.ops H) Z)).size =
        (G.correction.gate (G.ops H) Z).size := by
      rw [Gate.size, Gate.size, h₄, Gate.inv_eq_of_op_eq h₄]
    rw [h₅]
    refine ((le_of_eq (Gate.size_symm _)).trans (h₁ H G hM hs₁ Z hZ rapid_A).2).trans
      (Real.exp_le_exp.mpr ?_)
    have := tiltRate_pos r₀
    nlinarith
  · refine (G.layered_physLayers H 0).mono le_rfl ?_
    rw [hM]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · have hU : G.Uamp H 0 * (G.Uamp H 0)ᴴ = 1 := (G.Uamp_mem_unitary H 0).2
    rw [G.gprod_initLayers H]
    calc _ = (G.Vamp H 0)ᴴ * G.cellRoot H * (G.Uamp H 0 * (G.Uamp H 0)ᴴ) *
          ((G.Vamp H 0)ᴴ * G.cellRoot H)ᴴ := by rw [hU, Matrix.mul_one]
      _ = ((G.Vamp H 0)ᴴ * G.cellRoot H * G.Uamp H 0) *
          ((G.Vamp H 0)ᴴ * G.cellRoot H * G.Uamp H 0)ᴴ := by
          rw [conjTranspose_mul ((G.Vamp H 0)ᴴ * G.cellRoot H)]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₃, conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- **The product `V~` of Lemma 13 has bounded layers.** The product of the gates `V~_Z` in the order of the
restoration is a product of `256` layers of gates of diameter at most `C s` and logarithmic cost at most
`C (1 + b) s`. -/
theorem oriented_layers (r₀ M : ℕ) : ∃ (C₀ : ℝ) (C : ℕ), 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s →
        Layered 256 (C * G.s) (G.tiltLayers H) ∧
        (∀ g ∈ (G.tiltLayers H).flatten, g.CostLE (C * (1 + b) * G.s)) ∧
        gprod (G.tiltLayers H).flatten = gprod (G.order.map (G.tiltRule.gate (G.ops H))) := by
  obtain ⟨C₀, K, hC₀, hK, h₁⟩ := exists_cell_cost r₀ M
  refine ⟨C₀, 3 * M ^ 2 + 9 * (1 + 2 * M ^ 2) ^ 2 * ⌈K⌉₊, hC₀, ?_⟩
  intro L q _ b H G hM hs
  have hb := strength_nonneg H
  refine ⟨?_, fun g hg => ?_, G.gprod_tiltLayers H⟩
  · refine (G.layered_tiltLayers H).mono le_rfl ?_
    rw [hM]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  obtain ⟨t, ⟨Z₀, hZ₀, -⟩, -, rfl⟩ := mem_blockLayers hg
  have hp := G.one_le_p ((G.late_sublist 0).subset hZ₀)
  set m := (G.late 0).filter fun Z => decide (G.block (0 + 1) Z = t) with hm
  have hm' : m.Sublist G.order := List.filter_sublist.trans (G.late_sublist 0)
  -- the cells of the tile
  set T := (tile L (G.num (0 + 1)) t.2).image (G.idx 0) with hT
  have hcell : ∀ Z ∈ m, G.idx 0 (Scales.anchor Z) ∈ T := fun Z hZ =>
    mem_image_of_mem _ (mem_tile.mpr (congrArg Prod.snd (of_decide_eq_true (List.mem_filter.mp hZ).2)))
  have hTcard : #T ≤ 9 * (1 + 2 * M ^ 2) ^ 2 := by
    have h₂ := card_tileIdx_thicken_le (G.num_pos 0) (G.side_pos 0) le_rfl
      (tile_diamLE (G.num_pos (0 + 1)) t.2) 0
    refine (card_le_card (image_subset_image (subset_thicken _ 0))).trans (h₂.trans ?_)
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left ?_ 1) 2)
    refine Nat.div_le_of_le_mul ?_
    have h₃ := G.side_succ_le hp
    have h₄ := G.len_le_side (Nat.zero_le G.p)
    rw [hM] at h₃
    calc 0 + 2 * G.side (0 + 1) ≤ 2 * (M ^ 2 * G.len 0) := by omega
      _ ≤ 2 * (M ^ 2 * G.side 0) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₄)
      _ = _ := by ring
  have hsum : (m.map fun Z => logCost (G.tiltRule.gate (G.ops H) Z)).sum ≤
      ((3 * M ^ 2 + 9 * (1 + 2 * M ^ 2) ^ 2 * ⌈K⌉₊ : ℕ) : ℝ) * (1 + b) * G.s := by
    rw [sum_eq_sum_cells (fun Z => G.idx 0 (Scales.anchor Z)) _ hcell]
    refine (sum_le_card_nsmul _ _ (K * (1 + b) * G.s) fun k _ => (h₁ H G hM hs).2 hm' k).trans ?_
    rw [nsmul_eq_mul]
    have h₂ : (#T : ℝ) ≤ (9 * (1 + 2 * M ^ 2) ^ 2 : ℕ) := Nat.cast_le.mpr hTcard
    have h₃ : K ≤ ⌈K⌉₊ := Nat.le_ceil K
    have h₄ : 0 ≤ (1 + b) * (G.s : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    calc (#T : ℝ) * (K * (1 + b) * G.s) = #T * K * ((1 + b) * G.s) := by ring
      _ ≤ (9 * (1 + 2 * M ^ 2) ^ 2 : ℕ) * ⌈K⌉₊ * ((1 + b) * G.s) := by gcongr
      _ ≤ ((3 * M ^ 2 + 9 * (1 + 2 * M ^ 2) ^ 2 * ⌈K⌉₊ : ℕ) : ℝ) * ((1 + b) * G.s) := by
          refine mul_le_mul_of_nonneg_right ?_ h₄
          exact_mod_cast Nat.le_add_left _ _
      _ = _ := by ring
  have h₂ := norm_gprod_map_le_exp (m := m) (G := G.tiltRule.gate (G.ops H))
    (c := fun Z => logCost (G.tiltRule.gate (G.ops H) Z)) fun Z _ => costLE_logCost _
  have h₃ := norm_ginv_map_le_exp (m := m) (G := G.tiltRule.gate (G.ops H))
    (c := fun Z => logCost (G.tiltRule.gate (G.ops H) Z)) fun Z _ => costLE_logCost _
  exact ⟨h₂.trans (Real.exp_le_exp.mpr hsum), h₃.trans (Real.exp_le_exp.mpr hsum)⟩

/-- **Lemma 13 for the terms of late stages.** The steps of the terms of stages up to `i` can be left on their
side. Then `V† S U = F (U₂† A ∏ V~_Z)`, where `U₂` is the product of the unitary steps of the terms of stages
after `i`, and `A` is the amplitude `V† S U` for the interaction without these terms. The remaining terms lie
inside the tiles of level `i`. The matrix `F` has the properties of `oriented_base`. -/
theorem oriented_base_late (r₀ M : ℕ) : ∃ (C₀ : ℝ) (C : ℕ) (c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ i : ℕ,
        Layered 256 (C * G.s) (G.physLayers H i) ∧
        (∀ g ∈ (G.physLayers H i).flatten, g.size ≤ Real.exp (-c * (G.s * Real.log G.s))) ∧
        (G.Vamp H 0)ᴴ * G.cellRoot H * G.Uamp H 0 = gprod (G.physLayers H i).flatten *
          ((gprod ((G.late i).map (G.stepGate H rapid_A 0)))ᴴ *
            ((G.Vamp (H.only fun Z => G.lev Z ≤ i) 0)ᴴ * G.cellRoot (H.only fun Z => G.lev Z ≤ i) *
              G.Uamp (H.only fun Z => G.lev Z ≤ i) 0) *
            gprod ((G.late i).map (G.tiltRule.gate (G.ops H)))) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_size_le r₀ M
  obtain ⟨C₂, hC₂, h₂⟩ := exists_layers_size_le r₀ M
  refine ⟨max C₁ C₂, 3 * M ^ 2, tiltRate r₀ / 2, hC₁.trans (le_max_left _ _),
    half_pos (tiltRate_pos r₀), ?_⟩
  intro L q _ b H G hM hs i
  have hb := strength_nonneg H
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hs
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hs
  exact ⟨hM ▸ G.layered_physLayers H i, (h₂ H G hM hs₂).1 i, G.base_eq H (fun Z hZ =>
    ⟨G.fits hZ, (h₁ H G hM hs₁ Z hZ rapid_A).1, (h₁ H G hM hs₁ Z hZ rapid_F).1⟩) i⟩

/-! ### Regularity of the oriented amplitude -/

/-- **The oriented amplitude is regular**, Eq. (249). Let all nonzero terms of `H` lie in `X`. For a
deletion of terms take the interaction `Interaction.only`. Then `L = Z e^{-K/2} E`, where `Z` is an ordered
product of unitary gates and `E` an ordered product of invertible gates, both sorted into layers with
lengths, see `GradedLayers`. For each length `ℓ = G.len j` there are at most `512` layers. Their gates have
diameter at most `C ℓ` and size at most `e^{-c ℓ log ℓ}`, and at most `C (1 + d / ℓ)²` gates of a layer meet
a set of diameter `d`. -/
theorem oriented_regular (r₀ M : ℕ) : ∃ (C₀ : ℝ) (C : ℕ) (c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s →
        G.tiltAmp H = gprod (gatesOf (G.leftErr H)) * gibbsRoot H.energy * gprod (gatesOf (G.rightErr H)) ∧
        (∀ g ∈ gatesOf (G.leftErr H), g.IsUnitary) ∧
        ∀ {X : Finset (Site L)}, (∀ Z, H.term Z ≠ 0 → Z ⊆ X) →
          GradedLayers G 512 C c X (G.leftErr H) ∧ GradedLayers G 512 C c X (G.rightErr H) := by
  obtain ⟨C₁, hC₁, h₁⟩ := correction_size r₀ M
  obtain ⟨C₂, hC₂, h₂⟩ := exists_layers_size_le r₀ M
  refine ⟨max C₁ C₂, 3 * M ^ 2 + 36, tiltRate r₀ / 2, hC₁.trans (le_max_left _ _),
    half_pos (tiltRate_pos r₀), ?_⟩
  intro L q _ b H G hM hs
  have hb := strength_nonneg H
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hs
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hs
  refine ⟨G.tiltAmp_eq_errors H, G.leftErr_isUnitary H, fun {X} hX => ?_⟩
  have hc : tiltRate r₀ / 2 ≤ tailRate r₀ / 2 := by
    have := tailRate_pos r₀
    rw [tiltRate]; linarith
  have h₃ := fun {ν : ℝ → ℂ} (hν : RapidKernel ν) => (G.gradedLayers_changes hν (c := tailRate r₀ / 2)
    (fun {j} hj g hg => h₁ H G hM hs₁ hj hν g hg) hX).mono (le_refl 256) (le_refl _) hc
  rw [hM] at h₃
  refine ⟨(h₃ rapid_A).mono (by norm_num) le_rfl le_rfl, ?_⟩
  refine (h₃ rapid_F).symm.append (k' := 256) ?_
  split_ifs with hp
  · have h₄ := G.gradedLayers_zoneLayers (G.rightCorr_supp H) hp (List.Sublist.refl _)
      (c := tiltRate r₀ / 2) (fun g hg => by rw [G.len_zero]; exact (h₂ H G hM hs₂).2 g hg) (X := X)
      (fun Z hZ => G.supportedOn_rightCorr H hX ((G.late_sublist 0).subset hZ)) fun Z hZ h => ?_
    · rw [hM] at h₄; exact h₄
    · have hZ' := (G.late_sublist 0).subset hZ
      exact hX Z (fun h₀ => h (G.rightCorr_op_eq_one H hZ' h₀))
        (Scales.anchor_mem (G.nonempty_of_lev_pos (G.mem_order.mp hZ').1))
  · exact GradedLayers.nil

/-- **The errors of the oriented amplitude after a similarity.** Let all nonzero terms of `H` lie in `X`,
and let `N` be a list of gates along lines, such that for every subset of `X` of diameter `d` the gates of
`N` in its cone cost at most `κ (1 + b) (d + s)`. Then the left error `Z` and the right error `E` of
`L = Z e^{-K/2} E`, their inverses and their adjoints are close to one after the similarity by `N`. The
number of cells that are involved is the number of cells that meet `X`. If it is at most `e^{c s log s}`,
the bound is at most twice this number times `e^{-c s log s}`. -/
theorem oriented_errors (r₀ M : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : ∃ (C₀ : ℝ) (c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {X : Finset (Site L)}, (∀ Z, H.term Z ≠ 0 → Z ⊆ X) →
        ∀ {N : List (Gate (Site L) q)}, AlongLines N X (κ * (1 + b)) G.s →
          ∀ Y ∈ [gprod (gatesOf (G.rightErr H)), ginv (gatesOf (G.rightErr H)),
              (gprod (gatesOf (G.rightErr H)))ᴴ, (ginv (gatesOf (G.rightErr H)))ᴴ,
              gprod (gatesOf (G.leftErr H)), (gprod (gatesOf (G.leftErr H)))ᴴ],
            ‖ginv N * (Y - 1) * gprod N‖ ≤
              Real.exp (#(X.image (G.idx 0)) * Real.exp (-c * (G.s * Real.log G.s))) - 1 := by
  obtain ⟨C₁, C, c, hC₁, hc, h₁⟩ := oriented_regular r₀ M
  obtain ⟨C₂, hC₂, h₂⟩ := GradedLayers.exists_conj_le r₀ 512 C hc hκ
  refine ⟨max C₁ C₂, c / 4, hC₁.trans (le_max_left _ _), by positivity, ?_⟩
  intro L q _ b H G hM hs X hX N hN Y hY
  have hb := strength_nonneg H
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hs
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hs
  obtain ⟨-, -, h₃⟩ := h₁ H G hM hs₁
  obtain ⟨hZ, hE⟩ := h₃ hX
  have key := fun {ls} (h : GradedLayers G 512 C c X ls) => h₂ G hb hs₂ h hN
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
  rcases hY with rfl | rfl | rfl | rfl | rfl | rfl
  · exact key hE
  · rw [← gprod_reverseMap_symm]; exact key hE.symm
  · rw [← gprod_reverseMap_adj]; exact key hE.adj
  · rw [← gprod_reverseMap_symm, ← gprod_reverseMap_adj]; exact key hE.symm.adj
  · exact key hZ
  · rw [← gprod_reverseMap_adj]; exact key hZ.adj

/-- The linear form of the bound in `oriented_errors`. -/
theorem OrientedBase.exp_sub_one_le_of_card {n : ℕ} {y : ℝ} (h : (n : ℝ) * Real.exp (-y) ≤ 1) :
    Real.exp (n * Real.exp (-y)) - 1 ≤ 2 * n * Real.exp (-y) := by
  have h1 := GateCalculus.exp_sub_one_le_two_mul (x := n * Real.exp (-y)) (by positivity) h
  linarith

/-- **The errors of a piece after a cut.** Let `C` be a set of crossing terms along lines, as in
`exists_alongLines_ratio`, and let `G_∂` be the ratio of the right gates in `Scales.tiltAmp_cut`. Take the
oriented amplitude `Z e^{-K'/2} E` for a part of the terms, all of them in `X`, for instance the terms on one
side of a closed curve. Then `G_∂⁻¹ (Y - 1) G_∂` is small for `Y = E`, `Z`, the inverses and the adjoints. -/
theorem oriented_cut_errors (r₀ M n : ℕ) : ∃ (C₀ : ℝ) (c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {C : Finset (Finset (Site L))}, (∀ Z ∈ C, 0 < G.lev Z) →
        (∀ (W : Finset (Site L)) (d : ℕ), DiamLE W d →
          #((W ∩ nbhd (C.biUnion id) (769 * M ^ 2 * G.s)).image (G.idx 0)) ≤ n * (1 + d / G.s)) →
        ∀ (A : Finset (Site L) → Prop) [DecidablePred A] {X : Finset (Site L)},
          (∀ Z, A Z → H.term Z ≠ 0 → Z ⊆ X) →
          ∀ Y ∈ [gprod (gatesOf (G.rightErr (H.only A))), ginv (gatesOf (G.rightErr (H.only A))),
              (gprod (gatesOf (G.rightErr (H.only A))))ᴴ, (ginv (gatesOf (G.rightErr (H.only A))))ᴴ,
              gprod (gatesOf (G.leftErr (H.only A))), (gprod (gatesOf (G.leftErr (H.only A))))ᴴ],
            ‖G.tiltRule.ratio (G.ops H) ((G.ops H).cut C) * (Y - 1) *
                G.tiltRule.ratio ((G.ops H).cut C) (G.ops H)‖ ≤
              Real.exp (#(X.image (G.idx 0)) * Real.exp (-c * (G.s * Real.log G.s))) - 1 := by
  obtain ⟨C₁, κ, hC₁, hκ, h₁⟩ := exists_alongLines_ratio r₀ M n
  obtain ⟨C₂, c, hC₂, hc, h₂⟩ := oriented_errors r₀ M hκ
  refine ⟨max C₁ C₂, c, hC₁.trans (le_max_left _ _), hc, ?_⟩
  intro L q _ b H G hM hs C hC hline A _ X hX Y hY
  have hb := strength_nonneg H
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hs
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hs
  have h₃ := (h₁ (H.only fun Z => Z ∉ C) H G hM hs₁ hC hline).anti (subset_univ X)
  have h₄ := h₂ (H.only A) G hM hs₂ (X := X) (fun Z hZ => by
    by_cases h₅ : A Z
    · rw [Interaction.only_term_of_pos h₅] at hZ; exact hX Z h₅ hZ
    · exact absurd (Interaction.only_term_of_neg h₅) hZ) h₃ Y hY
  have h₅ : ∀ Z, Z ∉ C → (H.only fun Z => Z ∉ C).term Z = H.term Z := fun Z hZ =>
    Interaction.only_term_of_pos (H := H) (A := fun Z => Z ∉ C) hZ
  rwa [G.gprod_ratioList h₅, G.ginv_ratioList h₅, G.ops_cut] at h₄

end GibbsDepth
