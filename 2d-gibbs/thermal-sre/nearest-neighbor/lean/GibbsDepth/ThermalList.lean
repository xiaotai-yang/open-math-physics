import GibbsDepth.ThermalAux

/-!
# Proposition 5: the thermal list with a factorial tail, geometric part

The Gibbs operator `e^{-K}` of an interaction of strength `b` is factored exactly as
`(D_p ⋯ D_1) V V† (D_p ⋯ D_1)†`, Eq. (10). The amplitude `V` starts with the roots of disjoint cells of side
`s` and restores all other terms with real-time Hamiltonians restricted to balls of radius `s / 100`. The
correction `D_{j+1}` enlarges these balls from length `r_j = M^j s` to `r_{j+1}`.

**Main results**
* `thermal_list`, `thermal_list_of_scales`: Proposition 5 for the explicit objects of `Restoration.lean`.
* `thermal_factorization`: the same without the internal objects.
* `correction_size_norm`: Eq. (11) in any submultiplicative norm that has the inputs `Scales.EvoBounds`.
  `Scales.corrLayers_size_of_gen` starts from bounds for the generators and has an explicit threshold.
* `correction_size`: Eq. (11) in the operator norm, for the left and the right products.
* `thermal_list_left`: the unitary left products, for Section 11.1.
* `Interaction.dropScalar_gibbs`: the scalar term of the interaction may be assumed to vanish.

**The objects**
* `Scales.corr`: the correction of a single step, Eq. (92). It is conjugated by the old steps after it.
* `Scales.corrLayers`: the corrections between two comparison levels, grouped by the stage and by the tile
  of the new level and sorted into `256` layers by the heights of the blocks. `Scales.lengthLayers` are
  their adjoints, which act on the physical side.
* `Scales.firstLayers`: the grouped steps at level `0`. `Scales.initLayers` is the amplitude `V`.
* `Scales.transfer`: the product of all corrections.

**The estimates**
* `Scales.norm_evo_pathHam_sub_le`, `Scales.norm_evo_pathHam_sub_le_exp`, `Scales.evoBounds_op`: the
  locality of the evolution of a slope, for real times up to `√r_j`.
* `stepGen_local`: two generators whose Hamiltonians agree near the slope are close.
* `Scales.sum_cone_le`: the strength of the old steps in the cone of a correction is `O(b r_j)`.
* `Scales.corr_sub_one_le`, `Scales.corrLayers_sub_one_le`: the size of one and of a group of corrections.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

open Restoration

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L]

/-- The terms of stages after `j`, in the order of restoration. -/
def late (j : ℕ) : List (Finset (Site L)) := G.order.filter fun Z => decide (j < G.lev Z)

theorem mem_late {j : ℕ} {Z : Finset (Site L)} : Z ∈ G.late j ↔ Z ∈ G.order ∧ j < G.lev Z := by
  rw [late, List.mem_filter, decide_eq_true_eq]

theorem late_sublist (j : ℕ) : (G.late j).Sublist G.order := List.filter_sublist

theorem nodup_late (j : ℕ) : (G.late j).Nodup := G.nodup_order.filter _

section Lists
variable {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-- The step of a term is the same at all comparison levels from its stage on. -/
theorem stepGate_succ {j : ℕ} {Z : Finset (Site L)} (h : G.lev Z ≤ j) :
    G.stepGate H hν (j + 1) Z = G.stepGate H hν j Z := by
  have e : G.region (j + 1) Z = G.region j Z := by
    rw [G.region_of_le h, G.region_of_le (h.trans (Nat.le_succ j))]
  have e' : G.gen H ν (j + 1) Z = G.gen H ν j Z := by rw [gen, gen, ham, ham, e]
  ext1
  · exact e
  · change prop _ 1 = prop _ 1; rw [e']
  · change propInv _ 1 = propInv _ 1; rw [e']

/-- **Eq. (92).** The correction of the step that restores `Z` when the comparison level is raised from `j`
to `j + 1`. It is `N⁻¹ V_old⁻¹ V_new N` with the old steps `N` after `Z`. -/
def corr (j : ℕ) (Z : Finset (Site L)) : Gate (Site L) q :=
  Gate.conj ((after (G.late j) Z).map (G.stepGate H hν j))
    ((G.stepGate H hν j Z).symm.mul (G.stepGate H hν (j + 1) Z))

/-- The change of the product between two comparison levels is the ordered product of the corrections. -/
theorem ampInv_mul_amp (j : ℕ) : G.ampInv H hν j * G.amp H hν (j + 1) =
    gprod ((G.late j).map (G.corr H hν j)) := by
  have h : G.order.Pairwise fun Y Z => G.lev Y ≤ G.lev Z :=
    G.sorted_order.imp fun h => G.lev_le_of_code_le h
  have e := filter_append_filter j h
  have e' : ((G.order.filter fun Z => decide (G.lev Z ≤ j)).map (G.stepGate H hν (j + 1))) =
      (G.order.filter fun Z => decide (G.lev Z ≤ j)).map (G.stepGate H hν j) :=
    List.map_congr_left fun Z hZ => G.stepGate_succ H hν (of_decide_eq_true (List.mem_filter.mp hZ).2)
  rw [ampInv, amp, ← e, List.map_append, List.map_append, gprod_append, ginv_append, e', Matrix.mul_assoc,
    ginv_mul_gprod_mul]
  exact ginv_mul_gprod_eq _ _ _ (G.nodup_late j)

/-- **Cones at comparison level `j`.** Through any part of the steps of stages after `j` cones have radius at
most `600 l_j`, in both directions of the list. -/
theorem cone_late_subset {j : ℕ} (hj : j ≤ G.p) {l : List (Finset (Site L))} (hl : l.Sublist (G.late j))
    (W : Finset (Site L)) :
    cone (l.map (G.stepGate H hν j)) W ⊆ thicken W (600 * G.side j) ∧
      cone (l.map (G.stepGate H hν j)).reverse W ⊆ thicken W (600 * G.side j) := by
  have hlev : ∀ Y ∈ l, j + 1 ≤ G.lev Y := fun Y hY => (G.mem_late.mp (hl.subset hY)).2
  have h := G.cone_subset_of_zone hj (Nat.le_succ j) le_rfl (hl.trans (G.late_sublist j)) hlev
    (g := G.stepGate H hν j)
    (fun Y hY => G.region_subset_zone hj ((Nat.le_succ j).trans (hlev Y hY))) W
  have e : (j + 4 - (j + 1)) * 64 * (3 * G.side j) ≤ 600 * G.side j := by
    rw [show j + 4 - (j + 1) = 3 by omega, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by norm_num)
  exact ⟨h.1.trans (thicken_mono Subset.rfl e), h.2.trans (thicken_mono Subset.rfl e)⟩

/-- The correction of a term lies in the zone of the tile of level `j + 1` that contains its anchor. -/
theorem corr_supp_subset {j : ℕ} (hj : j + 1 ≤ G.p) {Z : Finset (Site L)} (hZ : Z ∈ G.late j) :
    (G.corr H hν j Z).supp ⊆ G.zone (j + 1) (G.block (j + 1) Z).2 :=
  (G.cone_late_subset H hν ((Nat.le_succ j).trans hj) (after_sublist _ Z) _).1.trans
    (G.thicken_region_subset hj (G.mem_late.mp hZ).2)

/-- The corrections between the comparison levels `j` and `j + 1`, grouped by the stage and by the tile of
level `j + 1` and sorted into `256` layers. -/
def corrLayers {j : ℕ} (hj : j + 1 ≤ G.p) : List (List (Gate (Site L) q)) :=
  blockLayers (G.late j) (G.corr H hν j) (G.block (j + 1)) (fun b => G.zone (j + 1) b.2)
    (fun _ hZ => G.corr_supp_subset H hν hj hZ) (G.height (j + 1) (j + 1)) 256

theorem late_le {j : ℕ} : ∀ Z ∈ G.late j, j + 1 ≤ G.lev Z := fun _ hZ => (G.mem_late.mp hZ).2

theorem height_lt_256 {i : ℕ} (hi : i ≤ G.p) (b : ℕ × (ℕ × ℕ)) : G.height i i b < 256 := by
  have := G.height_lt hi le_rfl (Nat.le_succ i) b
  rwa [Nat.add_sub_cancel_left] at this

theorem height_lt_192 (b : ℕ × (ℕ × ℕ)) : G.height 0 1 b < 192 :=
  G.height_lt (Nat.zero_le _) (Nat.zero_le _) le_rfl b

theorem gprod_corrLayers {j : ℕ} (hj : j + 1 ≤ G.p) :
    gprod (G.corrLayers H hν hj).flatten = G.ampInv H hν j * G.amp H hν (j + 1) := by
  rw [ampInv_mul_amp]
  exact gprod_blockLayers _ (G.height_lt_256 hj)
    (G.pairwise_height hj le_rfl (Nat.le_succ _) (G.late_sublist j) G.late_le)

theorem layered_corrLayers {j : ℕ} (hj : j + 1 ≤ G.p) :
    Layered 256 (3 * G.side (j + 1)) (G.corrLayers H hν hj) :=
  layered_blockLayers _ (fun b => G.zone_diamLE (j + 1) b.2)
    (G.pairwise_height hj le_rfl (Nat.le_succ _) (G.late_sublist j) G.late_le)

/-- The steps of the comparison at level `0`, grouped by the stage and by the cell and sorted into `192`
layers. -/
def firstLayers : List (List (Gate (Site L) q)) :=
  blockLayers G.order (G.stepGate H hν 0) (G.block 0) (fun b => G.zone 0 b.2)
    (fun _ _ => G.region_subset_zone (Nat.zero_le _) (Nat.zero_le _)) (G.height 0 1) 192

theorem gprod_firstLayers : gprod (G.firstLayers H hν).flatten = G.amp H hν 0 :=
  gprod_blockLayers _ G.height_lt_192 (G.pairwise_height (Nat.zero_le _) (Nat.zero_le _) le_rfl
    (List.Sublist.refl _) fun _ hZ => (G.mem_order.mp hZ).1)

theorem layered_firstLayers : Layered 192 (3 * G.side 0) (G.firstLayers H hν) :=
  layered_blockLayers _ (fun b => G.zone_diamLE 0 b.2)
    (G.pairwise_height (Nat.zero_le _) (Nat.zero_le _) le_rfl (List.Sublist.refl _) fun _ hZ =>
      (G.mem_order.mp hZ).1)

end Lists

/-! ### The initial amplitude -/

section Initial
variable {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b)

/-- The terms inside one cell, without the scalar term. -/
def cellTerms (k : ℕ × ℕ) : Finset (Finset (Site L)) :=
  {Z ∈ G.internal | Z.Nonempty ∧ G.idx 0 (anchor Z) = k}

/-- The Hamiltonian of one cell. -/
def cellSum (k : ℕ × ℕ) : Op (Site L) q := ∑ Z ∈ G.cellTerms k, H.term Z

theorem supportedOn_cellSum (k : ℕ × ℕ) : SupportedOn (tile L (G.num 0) k) (G.cellSum H k) :=
  SupportedOn.sum fun Z hZ => (H.support Z).mono fun x hx => by
    obtain ⟨h₁, -, h₂⟩ := mem_filter.mp hZ
    rw [mem_tile]
    exact (G.idx_eq_anchor (G.mem_internal.mp h₁).le hx).trans h₂

theorem norm_cellSum_le (k : ℕ × ℕ) : ‖G.cellSum H k‖ ≤ (G.side 0 + 1 : ℕ) ^ 2 * b := by
  classical
  refine (norm_sum_le _ _).trans ?_
  have h₁ := sum_anchor_le H (A := {Z ∈ G.internal | Z.Nonempty}) (fun Z hZ => (mem_filter.mp hZ).2)
    (tile L (G.num 0) k)
  refine (sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun _ _ _ => norm_nonneg _).trans
    (h₁.trans (mul_le_mul_of_nonneg_right ?_ (strength_nonneg H)))
  · obtain ⟨h₁, h₂, h₃⟩ := mem_filter.mp hZ
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h₁, h₂⟩, mem_tile.mpr h₃⟩
  · exact_mod_cast card_tile_le (G.num_pos 0) k

theorem cellHam_eq : G.cellHam H =
    H.term ∅ + ((tileIndices (G.num 0)).toList.map (G.cellSum H)).sum := by
  classical
  rw [sum_map_toList, cellHam]
  have h : ∅ ∈ G.internal := G.mem_internal.mpr G.lev_empty
  rw [← add_sum_erase _ _ h]
  congr 1
  have h₁ : G.internal.erase ∅ = {Z ∈ G.internal | Z.Nonempty} := by
    ext Z
    rw [mem_erase, mem_filter, nonempty_iff_ne_empty, and_comm]
  rw [h₁, ← sum_fiberwise_of_maps_to (g := fun Z => G.idx 0 (anchor Z))
    (t := tileIndices (G.num 0)) fun Z _ => tileIdx_mem (G.num_pos 0) _]
  exact sum_congr rfl fun k _ => by rw [cellSum, cellTerms, filter_filter]

/-- The roots of the cells, and one gate with empty support for the scalar term. -/
def cellLayer : List (Gate (Site L) q) :=
  rootGate ∅ (H.term ∅) (H.support ∅) ::
    (tileIndices (G.num 0)).toList.map fun k => rootGate (tile L (G.num 0) k) (G.cellSum H k)
      (G.supportedOn_cellSum H k)

theorem gprod_cellLayer : gprod (G.cellLayer H) = G.cellRoot H := by
  have h₁ : ((tileIndices (G.num 0)).toList).Pairwise fun k k' =>
      Commute (G.cellSum H k) (G.cellSum H k') := (nodup_toList _).imp fun h =>
    (G.supportedOn_cellSum H _).commute (G.supportedOn_cellSum H _) (disjoint_tile h)
  rw [cellRoot, cellHam_eq, gibbsRoot_add, gibbsRoot_list_sum _ _ h₁, cellLayer, gprod_cons, gprod,
    List.map_map]
  · rfl
  · refine Commute.list_sum_right _ _ fun A hA => ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hA
    exact (H.support ∅).commute (G.supportedOn_cellSum H k) (disjoint_empty_left _)

/-- **The layers of the initial amplitude** `V = (V^[0])† S(0)` of Eq. (91). -/
def initLayers : List (List (Gate (Site L) q)) :=
  adjLayers (G.firstLayers H rapid_F) ++ [G.cellLayer H]

theorem gprod_initLayers : gprod (G.initLayers H).flatten = (G.Vamp H 0)ᴴ * G.cellRoot H := by
  rw [initLayers, List.flatten_append, gprod_append, gprod_adjLayers, gprod_firstLayers, Vamp_eq]
  simp [gprod_cellLayer]

theorem layered_initLayers : Layered 193 (3 * G.side 0) (G.initLayers H) := by
  refine (layered_adjLayers (G.layered_firstLayers H rapid_F)).append (k' := 1) ⟨by simp, fun m hm => ?_⟩
  rw [List.mem_singleton.mp hm]
  constructor
  · refine List.pairwise_cons.mpr ⟨fun g _ => disjoint_empty_left _, List.pairwise_map.mpr ?_⟩
    exact (nodup_toList _).imp fun h => disjoint_tile h
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact diamLE_empty _
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hg
      exact (tile_diamLE (G.num_pos 0) k).mono (Nat.mul_le_mul_right _ (by norm_num))

/-! ### All corrections -/

/-- The layers of the correction between the levels `j` and `j + 1`. They implement
`((V^[j])⁻¹ V^[j+1])†`. -/
def lengthLayers (j : ℕ) : List (List (Gate (Site L) q)) :=
  if hj : j + 1 ≤ G.p then adjLayers (G.corrLayers H rapid_F hj) else []

theorem gprod_lengthLayers {j : ℕ} (hj : j < G.p) :
    gprod (G.lengthLayers H j).flatten = (G.Vinv H j * G.Vamp H (j + 1))ᴴ := by
  rw [lengthLayers, dif_pos (Nat.succ_le_of_lt hj), gprod_adjLayers, gprod_corrLayers, Vamp_eq, Vinv_eq]

theorem layered_lengthLayers (j : ℕ) : Layered 256 (3 * G.side (j + 1)) (G.lengthLayers H j) := by
  rw [lengthLayers]
  split_ifs with hj
  · exact layered_adjLayers (G.layered_corrLayers H rapid_F hj)
  · exact ⟨by simp, by simp⟩

/-- The product of all corrections up to level `m`, the largest scale leftmost. -/
def transfer (m : ℕ) : Op (Site L) q :=
  ((List.range m).reverse.map fun j => gprod (G.lengthLayers H j).flatten).prod

theorem transfer_succ (m : ℕ) :
    G.transfer H (m + 1) = gprod (G.lengthLayers H m).flatten * G.transfer H m := by
  rw [transfer, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, List.prod_cons, transfer]

theorem conjTranspose_Vamp {m : ℕ} (hm : m ≤ G.p) :
    (G.Vamp H m)ᴴ = G.transfer H m * (G.Vamp H 0)ᴴ := by
  induction m with
  | zero => simp [transfer]
  | succ m ih =>
    have e : G.Vamp H (m + 1) = G.Vamp H m * (G.Vinv H m * G.Vamp H (m + 1)) := by
      rw [← Matrix.mul_assoc, Vamp_mul_Vinv, Matrix.one_mul]
    rw [e, conjTranspose_mul, ih (by omega), transfer_succ, G.gprod_lengthLayers H (by omega),
      Matrix.mul_assoc]

/-- **Eq. (10).** `e^{-K} = (D_p ⋯ D_1) V V† (D_p ⋯ D_1)†` with `V = (V^[0])† S(0)`. -/
theorem exp_eq_transfer : NormedSpace.exp (-H.energy) = G.transfer H G.p *
    (((G.Vamp H 0)ᴴ * G.cellRoot H) * ((G.Vamp H 0)ᴴ * G.cellRoot H)ᴴ) * (G.transfer H G.p)ᴴ := by
  have h : G.Vamp H G.p = G.Vamp H 0 * (G.transfer H G.p)ᴴ := by
    rw [← conjTranspose_conjTranspose (G.Vamp H G.p), conjTranspose_Vamp _ _ le_rfl, conjTranspose_mul,
      conjTranspose_conjTranspose]
  rw [exp_neg_energy, conjTranspose_Vamp _ _ le_rfl, h, conjTranspose_mul, conjTranspose_conjTranspose,
    cellRoot_isHermitian]
  simp only [Matrix.mul_assoc]

end Initial

/-! ### The number of corrections near a region -/

theorem length_blocks_le {i d : ℕ} {A : Finset (Site L)} (hA : DiamLE A d)
    {bs : List (ℕ × (ℕ × ℕ))} (h : ∀ b ∈ bs, b.2 ∈ tileIndices (G.num i) ∧ ¬ Disjoint (G.zone i b.2) A)
    (hd : bs.Pairwise fun b b' => Disjoint (G.zone i b.2) (G.zone i b'.2)) :
    bs.length ≤ 36 * (1 + d / G.side i) ^ 2 := by
  classical
  have h₁ : (bs.map Prod.snd).Nodup := by
    refine List.pairwise_map.mpr (hd.imp_of_mem fun {b b'} hb hb' h₁ e => ?_)
    rw [e] at h₁
    obtain ⟨x, hx, -⟩ := not_disjoint_iff.mp (h b' hb').2
    exact disjoint_left.mp h₁ hx hx
  rw [← List.length_map (f := Prod.snd), ← List.toFinset_card_of_nodup h₁]
  refine (card_le_card fun k hk => ?_).trans ((card_tiles_meeting_le (G.num_pos i) (G.side_pos i) le_rfl
    hA (G.side i / 8)).trans ?_)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    obtain ⟨h₂, h₃⟩ := h b hb
    obtain ⟨x, hx, hxA⟩ := not_disjoint_iff.mp h₃
    obtain ⟨y, hy, h₄⟩ := mem_thicken.mp hx
    exact mem_filter.mpr ⟨h₂, y, hy, x, hxA, by rwa [Site.dist_comm]⟩
  · have h₂ : (G.side i / 8 + d) / G.side i ≤ 1 + d / G.side i := by
      have h₃ := Nat.add_div_le_add_div (G.side i) d (G.side i)
      have h₄ : (G.side i / 8 + d) / G.side i ≤ (d + G.side i) / G.side i :=
        Nat.div_le_div_right (by omega)
      rw [Nat.add_div_right _ (G.side_pos i)] at h₄
      omega
    calc 9 * (1 + (G.side i / 8 + d) / G.side i) ^ 2 ≤ 9 * (2 * (1 + d / G.side i)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by linarith [Nat.zero_le (d / G.side i)]) 2)
      _ = _ := by ring

section Count
variable {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-- At most `9216 (1 + d / l_{j+1})²` of the grouped corrections meet a region of diameter `d`. -/
theorem count_corrLayers {j : ℕ} (hj : j + 1 ≤ G.p) {A : Finset (Site L)} {d : ℕ} (hA : DiamLE A d) :
    ((G.corrLayers H hν hj).flatten.filter fun g => decide (¬ Disjoint g.supp A)).length ≤
      9216 * (1 + d / G.side (j + 1)) ^ 2 := by
  refine (length_filter_blockLayers_le _ (B := 36 * (1 + d / G.side (j + 1)) ^ 2) A
    fun bs h₁ h₂ h₃ => ?_).trans_eq (by ring)
  obtain ⟨a, ha⟩ := h₃
  refine G.length_blocks_le hA (fun b hb => ?_) ?_
  · obtain ⟨⟨Z, -, rfl⟩, h₃⟩ := h₂ b hb
    exact ⟨tileIdx_mem (G.num_pos _) _, h₃⟩
  · refine h₁.imp_of_mem fun {b b'} hb hb' hne => ?_
    obtain ⟨⟨Y, hY, rfl⟩, -⟩ := h₂ b hb
    obtain ⟨⟨Z, hZ, rfl⟩, -⟩ := h₂ b' hb'
    have e : G.height (j + 1) (j + 1) (G.block (j + 1) Y) =
        G.height (j + 1) (j + 1) (G.block (j + 1) Z) := (ha _ hb).trans (ha _ hb').symm
    let r (Y Z : Finset (Site L)) : Prop :=
      ¬ Disjoint (G.zone (j + 1) (G.block (j + 1) Y).2) (G.zone (j + 1) (G.block (j + 1) Z).2) →
      G.block (j + 1) Y = G.block (j + 1) Z ∨ G.height (j + 1) (j + 1) (G.block (j + 1) Y) <
        G.height (j + 1) (j + 1) (G.block (j + 1) Z)
    have h₄ := List.Pairwise.forall (R := fun Y Z => r Y Z ∨ r Z Y) (fun Y Z h => h.symm)
      ((G.pairwise_height hj le_rfl (Nat.le_succ _) (G.late_sublist j) G.late_le).imp
        fun h => Or.inl h)
    by_contra hd
    rcases h₄ hY hZ (fun e => hne (congrArg _ e)) with h₅ | h₅
    · rcases h₅ hd with h₆ | h₆
      · exact hne h₆
      · omega
    · rcases h₅ (fun h => hd h.symm) with h₆ | h₆
      · exact hne h₆.symm
      · omega

theorem count_lengthLayers (j : ℕ) {A : Finset (Site L)} {d : ℕ} (hA : DiamLE A d) :
    ((G.lengthLayers H j).flatten.filter fun g => decide (¬ Disjoint g.supp A)).length ≤
      9216 * (1 + d / G.side (j + 1)) ^ 2 := by
  rw [lengthLayers]
  split_ifs with hj
  · rw [length_filter_adjLayers]
    exact G.count_corrLayers H rapid_F hj hA
  · simp

end Count

/-! ### The size of a correction in a general norm -/

section Estimate
variable {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ} (hν : RapidKernel ν)
  (P : MatNorm (Word (Site L) q))

/-- A bound on the strength of the terms of stages after `j` near one tile of level `j + 1`. -/
def nearStrength (b : ℝ) (j : ℕ) : ℝ :=
  (9 * (1 + 3 * G.side (j + 1) / G.side j) ^ 2 * (4 * r₀ * (G.side j + 1)) : ℕ) * b

omit G in
/-- A sum of norms over a list without repetitions is a sum over its set. -/
theorem _root_.GibbsDepth.Restoration.sum_map_le {m : List (Finset (Site L))} (hm : m.Nodup)
    {A : Finset (Finset (Site L))} (h : ∀ Z ∈ m, Z ∈ A) :
    (m.map fun Z => ‖H.term Z‖).sum ≤ ∑ Z ∈ A, ‖H.term Z‖ := by
  rw [← List.sum_toFinset _ hm]
  exact sum_le_sum_of_subset_of_nonneg (fun Z hZ => h Z (List.mem_toFinset.mp hZ))
    fun _ _ _ => norm_nonneg _

/-- The old steps in the cone of a correction have total strength at most `nearStrength`. -/
theorem sum_cone_le {j : ℕ} (hj : j + 1 ≤ G.p) {Z : Finset (Site L)} (hZ : Z ∈ G.late j)
    {m : List (Finset (Site L))} (hm : m.Sublist (after (G.late j) Z))
    (h : ∀ Y ∈ m, (G.stepGate H hν j Y).supp ⊆ (G.corr H hν j Z).supp) :
    (m.map fun Y => ‖H.term Y‖).sum ≤ G.nearStrength b j := by
  have h₁ := hm.trans (after_sublist _ _)
  refine (sum_map_le H (h₁.nodup (G.nodup_late j)) (A := {Y ∈ G.crossing | j < G.lev Y ∧
    anchor Y ∈ G.zone (j + 1) (G.block (j + 1) Z).2}) fun Y hY => ?_).trans
    (G.sum_crossing_anchor_le H (G.zone_diamLE (j + 1) _))
  obtain ⟨h₂, h₃⟩ := G.mem_late.mp (h₁.subset hY)
  refine mem_filter.mpr ⟨G.mem_crossing.mpr (G.mem_order.mp h₂), h₃,
    G.corr_supp_subset H hν hj hZ (h Y hY ?_)⟩
  change anchor Y ∈ G.region j Y
  rw [G.region_of_lt h₃, mem_ball, Site.dist_self]
  exact Nat.zero_le _

variable {A η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η)

include hA hη in
/-- **The size of a single correction.** Let the old generators have norm at most `A ‖P_Z‖` and let the
new ones differ from them by at most `η ‖P_Z‖`. -/
theorem corr_sub_one_le {j : ℕ} (hj : j + 1 ≤ G.p)
    (h : ∀ Z ∈ G.late j, ∀ w ∈ Set.Icc (0 : ℝ) 1, P (G.gen H ν j Z w) ≤ A * ‖H.term Z‖)
    (h' : ∀ Z ∈ G.late j, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      P (G.gen H ν (j + 1) Z w - G.gen H ν j Z w) ≤ η * ‖H.term Z‖)
    {Z : Finset (Site L)} (hZ : Z ∈ G.late j) :
    P ((G.corr H hν j Z).op - 1) ≤ Real.exp (2 * (A * G.nearStrength b j)) *
        (Real.exp (Real.exp (4 * (A * ‖H.term Z‖)) * (η * ‖H.term Z‖)) - 1) ∧
      P ((G.corr H hν j Z).inv - 1) ≤ Real.exp (2 * (A * G.nearStrength b j)) *
        (Real.exp (Real.exp (4 * (A * ‖H.term Z‖)) * (η * ‖H.term Z‖)) - 1) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨r₁, r₂⟩ := ratio_sub_one_le P (G.continuous_gen H hν (j + 1) Z) (G.continuous_gen H hν j Z)
    (h Z hZ) (mul_nonneg hη (norm_nonneg _)) (h' Z hZ)
  have hc : ∀ Y ∈ after (G.late j) Z, P (G.stepGate H hν j Y).op ≤ Real.exp (A * ‖H.term Y‖) ∧
      P (G.stepGate H hν j Y).inv ≤ Real.exp (A * ‖H.term Y‖) := fun Y hY => by
    have hY' := (after_sublist _ _).subset hY
    exact ⟨prop_le_of_mem P (G.continuous_gen H hν j Y) (h Y hY') h1,
      propInv_le_of_mem P (G.continuous_gen H hν j Y) (h Y hY') h1⟩
  have hS : ∀ m : List (Finset (Site L)), m.Sublist (after (G.late j) Z) →
      (∀ Y ∈ m, (G.stepGate H hν j Y).supp ⊆ cone ((after (G.late j) Z).map (G.stepGate H hν j))
        ((G.stepGate H hν j Z).symm.mul (G.stepGate H hν (j + 1) Z)).supp) →
      (m.map fun Y => A * ‖H.term Y‖).sum ≤ A * G.nearStrength b j := fun m hm h₁ => by
    rw [List.sum_map_mul_left]
    exact mul_le_mul_of_nonneg_left (G.sum_cone_le H hν hj hZ hm h₁) hA
  constructor
  · rw [corr, Gate.conj_op_sub_one]
    refine (conj_le P hc (Gate.supp_op _ |>.sub (SupportedOn.one _)) hS).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact r₁
  · rw [corr, Gate.conj_inv_sub_one]
    refine (conj_le P hc (Gate.supp_inv _ |>.sub (SupportedOn.one _)) hS).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact r₂

omit G in
theorem _root_.GibbsDepth.Restoration.norm_term_le {Z : Finset (Site L)} (hZ : Z.Nonempty) :
    ‖H.term Z‖ ≤ b := by
  obtain ⟨x, hx⟩ := hZ
  exact (single_le_sum (f := fun Z => ‖H.term Z‖) (fun _ _ => norm_nonneg _)
    (mem_filter.mpr ⟨mem_univ _, hx⟩)).trans (H.strength x)

/-- The terms of one block have anchors in one tile. -/
theorem sum_block_le {i : ℕ} {l : List (Finset (Site L))} (hl : l.Sublist G.order) (k : ℕ × (ℕ × ℕ)) :
    ((l.filter fun Z => decide (G.block i Z = k)).map fun Z => ‖H.term Z‖).sum ≤
      ((G.side i + 1) ^ 2 : ℕ) * b := by
  classical
  have h₁ : (l.filter fun Z => decide (G.block i Z = k)).Sublist G.order := List.filter_sublist.trans hl
  refine (sum_map_le H (h₁.nodup G.nodup_order) (A := {Z ∈ G.crossing | anchor Z ∈ tile L (G.num i) k.2})
    fun Z hZ => ?_).trans ((sum_anchor_le H (fun Z hZ =>
      G.nonempty_of_lev_pos (G.mem_crossing.mp hZ).1) _).trans ?_)
  · refine mem_filter.mpr ⟨G.mem_crossing.mpr (G.mem_order.mp (h₁.subset hZ)), mem_tile.mpr ?_⟩
    exact congrArg Prod.snd (of_decide_eq_true (List.mem_filter.mp hZ).2)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_tile_le (G.num_pos i) k.2)
      (strength_nonneg H)

include hA hη in
/-- **The size of a grouped correction.** -/
theorem corrLayers_sub_one_le {j : ℕ} (hj : j + 1 ≤ G.p)
    (h : ∀ Z ∈ G.late j, ∀ w ∈ Set.Icc (0 : ℝ) 1, P (G.gen H ν j Z w) ≤ A * ‖H.term Z‖)
    (h' : ∀ Z ∈ G.late j, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      P (G.gen H ν (j + 1) Z w - G.gen H ν j Z w) ≤ η * ‖H.term Z‖)
    (hsmall : Real.exp (4 * (A * b)) * (η * b) ≤ 1) {g : Gate (Site L) q}
    (hg : g ∈ (G.corrLayers H hν hj).flatten) :
    P (g.op - 1) + P (g.inv - 1) ≤ 2 * (Real.exp (Real.exp (2 * (A * G.nearStrength b j)) *
      (2 * (Real.exp (4 * (A * b)) * η)) * (((G.side (j + 1) + 1) ^ 2 : ℕ) * b)) - 1) := by
  obtain ⟨k, -, -, rfl⟩ := mem_blockLayers hg
  set l := (G.late j).filter fun Z => decide (G.block (j + 1) Z = k) with hl
  set E := Real.exp (2 * (A * G.nearStrength b j)) with hE
  have hb := strength_nonneg H
  have key : ∀ Z ∈ l, E * (Real.exp (Real.exp (4 * (A * ‖H.term Z‖)) * (η * ‖H.term Z‖)) - 1) ≤
      Real.exp (E * (2 * (Real.exp (4 * (A * b)) * η)) * ‖H.term Z‖) - 1 := by
    intro Z hZ
    have hZ' := (List.mem_filter.mp hZ).1
    have h₁ := norm_term_le H (G.nonempty_of_lev_pos (G.mem_order.mp (G.mem_late.mp hZ').1).1)
    have h₀ := norm_nonneg (H.term Z)
    have h₂ : Real.exp (4 * (A * ‖H.term Z‖)) * (η * ‖H.term Z‖) ≤
        Real.exp (4 * (A * b)) * (η * ‖H.term Z‖) := by gcongr
    have h₃ : Real.exp (4 * (A * b)) * (η * ‖H.term Z‖) ≤ 1 :=
      le_trans (by gcongr) hsmall
    have h₄ := GateCalculus.exp_sub_one_le_two_mul (x := Real.exp (4 * (A * ‖H.term Z‖)) *
      (η * ‖H.term Z‖)) (by positivity) (h₂.trans h₃)
    have h₅ : E * (Real.exp (Real.exp (4 * (A * ‖H.term Z‖)) * (η * ‖H.term Z‖)) - 1) ≤
        E * (2 * (Real.exp (4 * (A * b)) * (η * ‖H.term Z‖))) :=
      mul_le_mul_of_nonneg_left (h₄.trans (by linarith)) (Real.exp_pos _).le
    refine h₅.trans (le_trans (le_of_eq (by ring)) (le_sub_iff_add_le.mpr (Real.add_one_le_exp _)))
  have hsum : (l.map fun Z => E * (2 * (Real.exp (4 * (A * b)) * η)) * ‖H.term Z‖).sum ≤
      E * (2 * (Real.exp (4 * (A * b)) * η)) * (((G.side (j + 1) + 1) ^ 2 : ℕ) * b) := by
    rw [List.sum_map_mul_left]
    exact mul_le_mul_of_nonneg_left (G.sum_block_le H (G.late_sublist j) k) (by positivity)
  have hle := sub_le_sub_right (Real.exp_le_exp.mpr hsum) 1
  have h₁ := gprod_map_sub_one_le P (G := G.corr H hν j) (l := l) fun Z hZ =>
    ((G.corr_sub_one_le H hν P hA hη hj h h' (List.mem_filter.mp hZ).1).1).trans (key Z hZ)
  have h₂ := ginv_map_sub_one_le P (G := G.corr H hν j) (l := l) fun Z hZ =>
    ((G.corr_sub_one_le H hν P hA hη hj h h' (List.mem_filter.mp hZ).1).2).trans (key Z hZ)
  change P (gprod (l.map (G.corr H hν j)) - 1) + P (ginv (l.map (G.corr H hν j)) - 1) ≤ _
  linarith

end Estimate

/-! ### The inputs for a general norm -/

section Inputs
variable {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ}
  (P : MatNorm (Word (Site L) q))

/-- The real-time Hamiltonian of the step that restores `Z` at comparison level `j`, when the slope has
been restored up to the fraction `w`. -/
def pathHam (j : ℕ) (Z : Finset (Site L)) (w : ℝ) : Op (Site L) q :=
  G.ham H j Z + (w : ℂ) • H.term Z

theorem pathHam_isHermitian (j : ℕ) (Z : Finset (Site L)) (w : ℝ) : (G.pathHam H j Z w).IsHermitian :=
  isHermitian_path (G.ham_isHermitian H j Z) (H.hermitian Z) w

/-- **The inputs for a general norm at level `j`.** All bounds are relative to the operator norm of the
slope `P_Z = H.term Z`, for the terms of stages after `j`, along the whole path of the restoration.
* `short`: up to real time `T` the evolution of the slope has norm at most `C₁ ‖P_Z‖`.
* `long`: at all times it has norm at most `M₁ ‖P_Z‖`, for both comparison levels.
* `diff`: up to time `T` the evolutions of the two comparison levels differ by at most `δ ‖P_Z‖`. -/
structure EvoBounds (j : ℕ) (T C₁ M₁ δ : ℝ) : Prop where
  short : ∀ Z ∈ G.late j, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ t, |t| ≤ T →
    P (evo (G.pathHam H j Z w) t (H.term Z)) ≤ C₁ * ‖H.term Z‖
  long : ∀ i, i = j ∨ i = j + 1 → ∀ Z ∈ G.late j, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ t,
    P (evo (G.pathHam H i Z w) t (H.term Z)) ≤ M₁ * ‖H.term Z‖
  diff : ∀ Z ∈ G.late j, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ t, |t| ≤ T →
    P (evo (G.pathHam H (j + 1) Z w) t (H.term Z) - evo (G.pathHam H j Z w) t (H.term Z)) ≤
      δ * ‖H.term Z‖

variable {G H P} {j : ℕ} {T C₁ M₁ δ : ℝ}

/-- The evolution of a slope is Hermitian, so the inputs also hold for the norm of the adjoint. -/
theorem EvoBounds.star (h : G.EvoBounds H P j T C₁ M₁ δ) : G.EvoBounds H (starNorm P) j T C₁ M₁ δ where
  short Z hZ w hw t ht := by
    rw [starNorm_of_isHermitian P (evo_isHermitian (G.pathHam_isHermitian H j Z w) t (H.hermitian Z))]
    exact h.short Z hZ w hw t ht
  long i hi Z hZ w hw t := by
    rw [starNorm_of_isHermitian P (evo_isHermitian (G.pathHam_isHermitian H i Z w) t (H.hermitian Z))]
    exact h.long i hi Z hZ w hw t
  diff Z hZ w hw t ht := by
    rw [starNorm_of_isHermitian P ((evo_isHermitian (G.pathHam_isHermitian H (j + 1) Z w) t
      (H.hermitian Z)).sub (evo_isHermitian (G.pathHam_isHermitian H j Z w) t (H.hermitian Z)))]
    exact h.diff Z hZ w hw t ht

/-- The bound for the generators of the old steps. -/
theorem EvoBounds.gen_le (h : G.EvoBounds H P j T C₁ M₁ δ) (hν : RapidKernel ν) (hT : 0 ≤ T)
    (hC : 0 ≤ C₁) (hM : 0 ≤ M₁) {Z : Finset (Site L)} (hZ : Z ∈ G.late j) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) : P (G.gen H ν j Z w) ≤
      flowConst * (C₁ + M₁ * Real.exp (-(1 / 5) * Real.exp T)) * ‖H.term Z‖ := by
  refine (P.flowGen_le hν (G.pathHam_isHermitian H j Z w) (H.term Z) hT
    (mul_nonneg hC (norm_nonneg _)) (mul_nonneg hM (norm_nonneg _)) (h.short Z hZ w hw)
    (h.long j (Or.inl rfl) Z hZ w hw)).trans_eq (by ring)

/-- The bound for the difference of the generators of two comparison levels. -/
theorem EvoBounds.gen_sub_le (h : G.EvoBounds H P j T C₁ M₁ δ) (hν : RapidKernel ν) (hT : 0 ≤ T)
    (hδ : 0 ≤ δ) (hM : 0 ≤ M₁) {Z : Finset (Site L)} (hZ : Z ∈ G.late j) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) : P (G.gen H ν (j + 1) Z w - G.gen H ν j Z w) ≤
      flowConst * (δ + 2 * (M₁ * Real.exp (-(1 / 5) * Real.exp T))) * ‖H.term Z‖ := by
  have h₁ := P.flowGen_sub_le hν (G.pathHam_isHermitian H (j + 1) Z w) (G.pathHam_isHermitian H j Z w)
    (H.term Z) hT (mul_nonneg hδ (norm_nonneg (H.term Z)))
    (mul_nonneg (mul_nonneg zero_le_two hM) (norm_nonneg (H.term Z))) 1 1
    (fun t ht => by rw [Matrix.one_mul, Matrix.mul_one]; exact h.diff Z hZ w hw t ht)
    (fun t => by
      rw [Matrix.one_mul, Matrix.mul_one]
      refine (P.sub_le _ _).trans ?_
      have h₂ := h.long (j + 1) (Or.inr rfl) Z hZ w hw t
      have h₃ := h.long j (Or.inl rfl) Z hZ w hw t
      linarith)
  rw [Matrix.one_mul, Matrix.mul_one] at h₁
  exact h₁.trans_eq (by ring)

end Inputs

/-! ### The inputs for the operator norm -/

section Operator
variable {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b)

/-- The present terms that both regions of a comparison at level `j` contain. -/
def commonTerms (j : ℕ) (Z : Finset (Site L)) : Finset (Finset (Site L)) :=
  {Y ∈ G.present Z | Y ⊆ G.region (j + 1) Z ∧ Y ⊆ G.region j Z}

/-- The terms in the old region that are not in the new one do not act on the slope. If the new region is
a tile of the stage of the term, they lie in other tiles, and otherwise there are none. -/
theorem evo_pathHam_eq {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (w t : ℝ) :
    evo (G.pathHam H j Z w) t (H.term Z) =
      evo (∑ Y ∈ G.commonTerms j Z, H.term Y + (w : ℂ) • H.term Z) t (H.term Z) := by
  classical
  obtain ⟨hZ, hj⟩ := G.mem_late.mp hZ
  have hd := (G.mem_order.mp hZ).2
  set R := G.region (j + 1) Z with hR
  have e : G.ham H j Z = ∑ Y ∈ G.commonTerms j Z, H.term Y +
      ∑ Y ∈ {Y ∈ G.present Z | Y ⊆ G.region j Z} with ¬ Y ⊆ R, H.term Y := by
    rw [ham, ← sum_filter_add_sum_filter_not _ (fun Y => Y ⊆ R)]
    congr 2
    rw [commonTerms, filter_filter]
    exact filter_congr fun Y _ => and_comm
  rcases (Nat.succ_le_of_lt hj).eq_or_lt with h | h
  · -- the new region is the tile of the stage
    have h₁ : SupportedOn Rᶜ (∑ Y ∈ {Y ∈ G.present Z | Y ⊆ G.region j Z} with ¬ Y ⊆ R, H.term Y) :=
      SupportedOn.sum fun Y hY => by
        obtain ⟨h₁, h₂⟩ := mem_filter.mp hY
        refine (H.support Y).compl_of_disjoint ?_
        rw [hR, G.region_of_le h.ge] at h₂ ⊢
        exact G.disjoint_of_not_subset hZ (mem_filter.mp h₁).1 h₂
    have h₂ : SupportedOn R (∑ Y ∈ G.commonTerms j Z, H.term Y) := SupportedOn.sum fun Y hY =>
      (H.support Y).mono (mem_filter.mp hY).2.1
    have h₃ := G.supportedOn_term H (j + 1) hd
    rw [pathHam, e, add_right_comm]
    exact evo_add_eq_left t ((h₁.commute h₂ disjoint_compl_left).add_right
      ((h₁.commute h₃ disjoint_compl_left).smul_right _)) (h₁.commute h₃ disjoint_compl_left)
  · -- the new region is a larger ball
    have h₁ : ({Y ∈ {Y ∈ G.present Z | Y ⊆ G.region j Z} | ¬ Y ⊆ R} : Finset (Finset (Site L))) = ∅ := by
      refine filter_eq_empty_iff.mpr fun Y hY h₂ => h₂ ((mem_filter.mp hY).2.trans ?_)
      rw [hR, G.region_of_lt hj, G.region_of_lt h]
      exact thicken_mono Subset.rfl (Nat.div_le_div_right (G.len_mono (Nat.le_succ j)))
    rw [pathHam, e, h₁, sum_empty, add_zero]

/-- The terms of the new region that are missing from the old one are far from the slope. -/
theorem lt_dist_of_notMem {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) {Y : Finset (Site L)}
    (hY : Y ∈ G.present Z) (hY' : Y ⊆ G.region (j + 1) Z) (h : Y ∉ G.commonTerms j Z)
    (h₀ : H.term Y ≠ 0) {x : Site L} (hx : x ∈ Z) {y : Site L} (hy : y ∈ Y) :
    G.len j / (200 * (r₀ + 1)) * r₀ < Site.dist x y := by
  obtain ⟨hZ, hj⟩ := G.mem_late.mp hZ
  have hd := (G.mem_order.mp hZ).2
  have h₁ : ¬ Y ⊆ G.region j Z := fun h₁ => h (mem_filter.mpr ⟨hY, hY', h₁⟩)
  rw [G.region_of_lt hj] at h₁
  obtain ⟨z, hz, h₂⟩ := not_subset.mp h₁
  rw [mem_ball, not_le] at h₂
  have h₃ := hd x hx _ (anchor_mem ⟨x, hx⟩)
  have h₄ := H.range Y h₀ y hy z hz
  have h₅ := Site.dist_triangle z y (anchor Z)
  have h₆ := Site.dist_triangle y x (anchor Z)
  have h₇ := Site.dist_comm z y
  have h₈ := Site.dist_comm y x
  have h₉ := G.r₀_le_len j
  have h₁₀ : G.len j / (200 * (r₀ + 1)) * (200 * (r₀ + 1)) ≤ G.len j := Nat.div_mul_le_self _ _
  have h₁₁ : 200 * (G.len j / (200 * (r₀ + 1)) * r₀) ≤ G.len j := by
    refine le_trans ?_ h₁₀
    calc _ = G.len j / (200 * (r₀ + 1)) * (200 * r₀) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  omega

theorem notMem_filter_present {Z : Finset (Site L)} (hZ : Z ∈ G.order) (p : Finset (Site L) → Prop)
    [DecidablePred p] : Z ∉ ({Y ∈ G.present Z | p Y} : Finset (Finset (Site L))) := fun h =>
  G.notMem_present hZ (mem_filter.mp h).1

/-- **Locality of the evolution of a slope.** The real-time evolutions for the two comparison levels
differ by the factorial tail of a path of length `r_j / 200`. -/
theorem norm_evo_pathHam_sub_le {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    ‖evo (G.pathHam H (j + 1) Z w) t (H.term Z) - evo (G.pathHam H j Z w) t (H.term Z)‖ ≤
      ‖H.term Z‖ * ((2 * r₀ + 1) ^ 2 * ((2 * (2 * r₀ + 1) ^ 2 * b * |t|) ^
        (G.len j / (200 * (r₀ + 1)) + 2) / (G.len j / (200 * (r₀ + 1)) + 2).factorial *
        Real.exp (2 * (2 * r₀ + 1) ^ 2 * b * |t|))) := by
  have hZ' := (G.mem_late.mp hZ).1
  have hb := strength_nonneg H
  have hcard : (#Z : ℝ) ≤ (2 * r₀ + 1) ^ 2 := by
    exact_mod_cast EvoAux.card_le_of_diamLE (G.mem_order.mp hZ').2
  rw [G.evo_pathHam_eq H hZ]
  refine (evo_path_sub_le H (F := G.commonTerms j Z)
    (F' := {Y ∈ G.present Z | Y ⊆ G.region (j + 1) Z}) (fun Y hY => ?_)
    (G.notMem_filter_present hZ' _) (m := G.len j / (200 * (r₀ + 1))) (fun Y hY h h₀ x hx y hy => ?_)
    hw t).trans ?_
  · obtain ⟨h₁, h₂, -⟩ := mem_filter.mp hY
    exact mem_filter.mpr ⟨h₁, h₂⟩
  · obtain ⟨h₁, h₂⟩ := mem_filter.mp hY
    exact G.lt_dist_of_notMem H hZ h₁ h₂ h h₀ hx hy
  · gcongr

/-- **Locality of the evolution of a slope, with exponents.** For real times up to `√r_j` the evolutions for
the two comparison levels differ by at most `‖P_Z‖ e^{-c r_j log r_j}`. -/
theorem norm_evo_pathHam_sub_le_exp {j : ℕ} (hlog : tailThreshold r₀ * (1 + b) ≤ Real.log (G.len j))
    {Z : Finset (Site L)} (hZ : Z ∈ G.late j) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) {t : ℝ}
    (ht : |t| ≤ √(G.len j)) :
    ‖evo (G.pathHam H (j + 1) Z w) t (H.term Z) - evo (G.pathHam H j Z w) t (H.term Z)‖ ≤
      ‖H.term Z‖ * Real.exp (-tailRate r₀ * (G.len j * Real.log (G.len j))) := by
  have hr0 : (0 : ℝ) < G.len j := by exact_mod_cast G.len_pos j
  refine (G.norm_evo_pathHam_sub_le H hZ hw t).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine factorial_tail_le (strength_nonneg H) hr0 hlog ?_ ht
  have h₁ := Nat.lt_div_mul_add (a := G.len j) (b := 200 * (r₀ + 1)) (by positivity)
  have h₂ : G.len j ≤ 200 * (r₀ + 1) * (G.len j / (200 * (r₀ + 1)) + 1) := by
    rw [mul_add, mul_one, mul_comm (200 * (r₀ + 1))]; exact h₁.le
  exact_mod_cast h₂

/-- **The inputs hold for the operator norm**, with constants `1`, up to any real time `T ≤ √r_j`. -/
theorem evoBounds_op {j : ℕ} (hlog : tailThreshold r₀ * (1 + b) ≤ Real.log (G.len j)) {T : ℝ}
    (hT : T ≤ √(G.len j)) : G.EvoBounds H (MatNorm.op _) j T 1 1
      (Real.exp (-tailRate r₀ * (G.len j * Real.log (G.len j)))) where
  short Z hZ w hw t _ := by
    rw [MatNorm.op_apply, norm_evo (G.pathHam_isHermitian H j Z w), one_mul]
  long i _ Z hZ w hw t := by
    rw [MatNorm.op_apply, norm_evo (G.pathHam_isHermitian H i Z w), one_mul]
  diff Z hZ w hw t ht := by
    rw [MatNorm.op_apply, mul_comm]
    exact G.norm_evo_pathHam_sub_le_exp H hlog hZ hw (ht.trans hT)

end Operator

/-! ### The size of the grouped corrections -/

section Sizes

omit [NeZero L] in
theorem side_succ_le {j : ℕ} (hj : j + 1 ≤ G.p) : G.side (j + 1) + 1 ≤ G.M ^ 2 * G.len j := by
  have h := G.side_lt hj
  rw [G.len_succ] at h
  calc G.side (j + 1) + 1 ≤ G.M * (G.M * G.len j) := h
    _ = _ := by ring

omit [NeZero L] in
theorem nearStrength_le {b : ℝ} (hb : 0 ≤ b) {j : ℕ} (hj : j + 1 ≤ G.p) :
    G.nearStrength b j ≤ 576 * r₀ * G.M ^ 5 * (b * G.len j) := by
  have h₁ := G.side_succ_le hj
  have h₂ : G.side j + 1 ≤ G.M * G.len j := G.side_lt ((Nat.le_succ j).trans hj)
  have h₃ := G.len_le_side ((Nat.le_succ j).trans hj)
  have h₄ : 3 * G.side (j + 1) / G.side j ≤ 3 * G.M ^ 2 := by
    refine Nat.div_le_of_le_mul ?_
    calc 3 * G.side (j + 1) ≤ 3 * (G.M ^ 2 * G.len j) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 3 * (G.M ^ 2 * G.side j) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₃)
      _ = _ := by ring
  have h₅ : 1 + 3 * G.side (j + 1) / G.side j ≤ 4 * G.M ^ 2 := by
    have : 1 ≤ G.M ^ 2 := Nat.one_le_pow _ _ G.M_pos
    omega
  have h₆ : 9 * (1 + 3 * G.side (j + 1) / G.side j) ^ 2 * (4 * r₀ * (G.side j + 1)) ≤
      576 * r₀ * G.M ^ 5 * G.len j := by
    calc _ ≤ 9 * (4 * G.M ^ 2) ^ 2 * (4 * r₀ * (G.M * G.len j)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₅ 2)) (Nat.mul_le_mul_left _ h₂)
      _ = _ := by ring
  calc G.nearStrength b j ≤ ((576 * r₀ * G.M ^ 5 * G.len j : ℕ) : ℝ) * b :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₆) hb
    _ = _ := by push_cast; ring

variable {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ} (hν : RapidKernel ν)
  (P : MatNorm (Word (Site L) q)) {j : ℕ}

/-- **The size of the corrections in a general norm, from bounds for the generators.** Suppose that the
generators of the old steps have norm at most `A ‖P_Z‖`, and that the generators of the two comparison
levels differ by at most `F e^{-c r log r} ‖P_Z‖` for `r = r_j`. If `log r` is at least the explicit
threshold times `1 + b`, all grouped corrections have size at most `e^{-(c/2) r log r}` in the norm `P`. -/
theorem corrLayers_size_of_gen {A F c : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F) (hc : 0 < c) (hj : j + 1 ≤ G.p)
    (hlog : sizeThreshold r₀ G.M A F c * (1 + b) ≤ Real.log (G.len j))
    (h : ∀ Z ∈ G.late j, ∀ w ∈ Set.Icc (0 : ℝ) 1, P (G.gen H ν j Z w) ≤ A * ‖H.term Z‖)
    (h' : ∀ Z ∈ G.late j, ∀ w ∈ Set.Icc (0 : ℝ) 1, P (G.gen H ν (j + 1) Z w - G.gen H ν j Z w) ≤
      F * Real.exp (-c * (G.len j * Real.log (G.len j))) * ‖H.term Z‖)
    {g : Gate (Site L) q} (hg : g ∈ (G.corrLayers H hν hj).flatten) :
    P (g.op - 1) + P (g.inv - 1) ≤ Real.exp (-(c / 2) * (G.len j * Real.log (G.len j))) := by
  have hb := strength_nonneg H
  have hr0 : (0 : ℝ) < G.len j := by exact_mod_cast G.len_pos j
  have hN : (((G.side (j + 1) + 1) ^ 2 : ℕ) : ℝ) ≤ (G.M : ℝ) ^ 4 * (G.len j : ℝ) ^ 2 := by
    have h₁ := Nat.pow_le_pow_left (G.side_succ_le hj) 2
    calc (((G.side (j + 1) + 1) ^ 2 : ℕ) : ℝ) ≤ (((G.M ^ 2 * G.len j) ^ 2 : ℕ) : ℝ) :=
          Nat.cast_le.mpr h₁
      _ = _ := by push_cast; ring
  have h₁ := exponent_le hA hF hc hb hr0 hlog (G.nearStrength_le hb hj) hN
  set X := (G.len j : ℝ) * Real.log (G.len j) with hX
  set η := F * Real.exp (-c * X) with hη
  set N := (((G.side (j + 1) + 1) ^ 2 : ℕ) : ℝ) with hNdef
  set S := G.nearStrength b j with hSdef
  have hS0 : 0 ≤ S := mul_nonneg (Nat.cast_nonneg _) hb
  have hη0 : 0 ≤ η := by positivity
  have hN1 : 1 ≤ N := by
    rw [hNdef]; exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  set Θ := Real.exp (2 * (A * S)) * (2 * (Real.exp (4 * (A * b)) * η)) * (N * b) with hΘ
  have hexp1 : Real.exp (-(c / 2) * X) ≤ 1 := by
    have h₂ := (le_mul_log (one_le_sizeThreshold _ _ _ _ _) hb hr0 hlog (ε := 1) zero_le_one (K := 1)
      (by rw [one_mul]; exact one_le_sizeThreshold _ _ _ _ _)).1
    rw [← hX] at h₂
    refine Real.exp_le_one_iff.mpr ?_
    nlinarith
  have hΘ0 : 0 ≤ Θ := by positivity
  have hsmall : Real.exp (4 * (A * b)) * (η * b) ≤ 1 := by
    refine le_trans ?_ (h₁.trans hexp1)
    have e₁ : 1 ≤ Real.exp (2 * (A * S)) := Real.one_le_exp (by positivity)
    have e₂ : 0 ≤ Real.exp (4 * (A * b)) * (η * b) := by positivity
    calc Real.exp (4 * (A * b)) * (η * b)
        ≤ (8 * (Real.exp (2 * (A * S)) * N)) * (Real.exp (4 * (A * b)) * (η * b)) := by
          refine le_mul_of_one_le_left e₂ ?_
          nlinarith [mul_le_mul e₁ hN1 zero_le_one (by positivity)]
      _ = _ := by rw [hΘ]; ring
  have h₂ := G.corrLayers_sub_one_le H hν P hA hη0 hj h h' hsmall hg
  rw [← hNdef, ← hSdef, ← hΘ] at h₂
  have h₃ := GateCalculus.exp_sub_one_le_two_mul hΘ0 (by linarith)
  linarith

/-- **The size of the corrections in a general norm, from the inputs for the evolution.** The tail of the
kernel has to be as small as the difference of the evolutions. The adjoint corrections obey the same bound,
because the evolution of a slope is Hermitian. -/
theorem corrLayers_size_of_evo {C₁ c T M₁ : ℝ} (hC₁ : 0 ≤ C₁) (hc : 0 < c) (hT : 0 ≤ T) (hM₁ : 0 ≤ M₁)
    (hj : j + 1 ≤ G.p) (hlog : sizeThreshold r₀ G.M (flowConst * (C₁ + 1)) (3 * flowConst) c * (1 + b) ≤
      Real.log (G.len j))
    (htail : M₁ * Real.exp (-(1 / 5) * Real.exp T) ≤
      Real.exp (-c * (G.len j * Real.log (G.len j))))
    (hP : G.EvoBounds H P j T C₁ M₁ (Real.exp (-c * (G.len j * Real.log (G.len j)))))
    {g : Gate (Site L) q} (hg : g ∈ (G.corrLayers H hν hj).flatten) :
    P (g.op - 1) + P (g.inv - 1) ≤ Real.exp (-(c / 2) * (G.len j * Real.log (G.len j))) ∧
      P (g.adj.op - 1) + P (g.adj.inv - 1) ≤
        Real.exp (-(c / 2) * (G.len j * Real.log (G.len j))) := by
  have hκ := flowConst_nonneg
  have hb := strength_nonneg H
  have hr0 : (0 : ℝ) < G.len j := by exact_mod_cast G.len_pos j
  have h₂ := (le_mul_log (one_le_sizeThreshold _ _ _ _ _) hb hr0 hlog (ε := 1) zero_le_one (K := 1)
    (by rw [one_mul]; exact one_le_sizeThreshold _ _ _ _ _)).1
  set X := (G.len j : ℝ) * Real.log (G.len j) with hX
  have hδ1 : Real.exp (-c * X) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have key : ∀ P' : MatNorm (Word (Site L) q), G.EvoBounds H P' j T C₁ M₁ (Real.exp (-c * X)) →
      P' (g.op - 1) + P' (g.inv - 1) ≤ Real.exp (-(c / 2) * X) := fun P' hP' =>
    G.corrLayers_size_of_gen H hν P' (by positivity) (by positivity) hc hj hlog
      (fun Z hZ w hw => (hP'.gen_le hν hT hC₁ hM₁ hZ hw).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hκ) (norm_nonneg _)))
      (fun Z hZ w hw => (hP'.gen_sub_le hν hT (Real.exp_pos _).le hM₁ hZ hw).trans
        (mul_le_mul_of_nonneg_right (by
          calc flowConst * (Real.exp (-c * X) + 2 * (M₁ * Real.exp (-(1 / 5) * Real.exp T)))
              ≤ flowConst * (Real.exp (-c * X) + 2 * Real.exp (-c * X)) := by gcongr
            _ = _ := by ring) (norm_nonneg _))) hg
  refine ⟨key P hP, ?_⟩
  have h₃ := key (starNorm P) hP.star
  simp only [starNorm_apply, conjTranspose_sub, conjTranspose_one] at h₃
  exact h₃

end Sizes

end Scales

/-! ### Costs and unitarity -/

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L]

section Costs
variable {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-- **The cost of a step** is at most `flowConst ‖P_Z‖`, at every comparison level. -/
theorem stepGate_costLE (j : ℕ) (Z : Finset (Site L)) :
    (G.stepGate H hν j Z).CostLE (flowConst * ‖H.term Z‖) := by
  have h : ∀ s ∈ Set.Icc (0 : ℝ) 1, MatNorm.op _ (G.gen H ν j Z s) ≤ flowConst * ‖H.term Z‖ :=
    fun s _ => norm_flowGen_le_const hν (G.pathHam_isHermitian H j Z s) (H.term Z)
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact ⟨prop_le_of_mem _ (G.continuous_gen H hν j Z) h h1,
    propInv_le_of_mem _ (G.continuous_gen H hν j Z) h h1⟩

theorem Vinv_eq_inv (j : ℕ) : G.Vinv H j = (G.Vamp H j)⁻¹ :=
  (Matrix.inv_eq_right_inv (G.Vamp_mul_Vinv H j)).symm

theorem ampInv_A_eq (j : ℕ) : G.ampInv H rapid_A j = (G.Uamp H j)ᴴ := by
  rw [Uamp_eq, amp, ampInv]
  refine ginv_eq_conjTranspose fun g hg => ?_
  obtain ⟨Z, -, rfl⟩ := List.mem_map.mp hg
  exact G.stepGate_isUnitary H j Z

/-- The grouped steps of the left product at level `0` are unitary. -/
theorem firstLayers_isUnitary : ∀ g ∈ (G.firstLayers H rapid_A).flatten, g.IsUnitary := by
  intro g hg
  obtain ⟨k, -, -, rfl⟩ := mem_blockLayers hg
  refine Gate.isUnitary_group _ fun g' hg' => ?_
  obtain ⟨Z, -, rfl⟩ := List.mem_map.mp hg'
  exact G.stepGate_isUnitary H 0 Z

/-- The grouped corrections of the left products are unitary. -/
theorem corrLayers_isUnitary {j : ℕ} (hj : j + 1 ≤ G.p) :
    ∀ g ∈ (G.corrLayers H rapid_A hj).flatten, g.IsUnitary := by
  intro g hg
  obtain ⟨k, -, -, rfl⟩ := mem_blockLayers hg
  refine Gate.isUnitary_group _ fun g' hg' => ?_
  obtain ⟨Z, -, rfl⟩ := List.mem_map.mp hg'
  refine Gate.IsUnitary.conj ?_ fun g'' hg'' => ?_
  · exact mul_mem (G.stepGate_isUnitary H j Z).symm (G.stepGate_isUnitary H (j + 1) Z)
  · obtain ⟨Y, -, rfl⟩ := List.mem_map.mp hg''
    exact G.stepGate_isUnitary H j Y

theorem gprod_firstLayers_A : gprod (G.firstLayers H rapid_A).flatten = G.Uamp H 0 := by
  rw [gprod_firstLayers, Uamp_eq]

theorem gprod_corrLayers_A {j : ℕ} (hj : j + 1 ≤ G.p) :
    gprod (G.corrLayers H rapid_A hj).flatten = (G.Uamp H j)ᴴ * G.Uamp H (j + 1) := by
  rw [gprod_corrLayers, ampInv_A_eq, G.Uamp_eq H (j + 1)]

omit [NeZero L] in
theorem side_zero_succ_le : G.side 0 + 1 ≤ G.M * G.s := by
  have h := G.side_lt (Nat.zero_le G.p)
  rwa [G.len_zero] at h

omit [NeZero L] in
/-- The strength of the terms with anchors in one cell. -/
theorem cell_strength_le {b : ℝ} (hb : 0 ≤ b) :
    (((G.side 0 + 1) ^ 2 : ℕ) : ℝ) * b ≤ (G.M : ℝ) ^ 2 * (b * (G.s : ℝ) ^ 2) := by
  have h : (((G.side 0 + 1) ^ 2 : ℕ) : ℝ) ≤ (((G.M * G.s) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.pow_le_pow_left G.side_zero_succ_le 2)
  refine (mul_le_mul_of_nonneg_right h hb).trans_eq ?_
  push_cast; ring

/-- The cost of the grouped steps at level `0`. -/
theorem firstLayers_costLE : ∀ g ∈ (G.firstLayers H hν).flatten,
    g.CostLE (flowConst * ((G.M : ℝ) ^ 2 * (b * (G.s : ℝ) ^ 2))) := by
  intro g hg
  obtain ⟨k, -, -, rfl⟩ := mem_blockLayers hg
  set l := G.order.filter fun Z => decide (G.block 0 Z = k)
  have h₁ : ∀ Z ∈ l, (G.stepGate H hν 0 Z).CostLE (flowConst * ‖H.term Z‖) := fun Z _ =>
    G.stepGate_costLE H hν 0 Z
  have h₂ : (l.map fun Z => flowConst * ‖H.term Z‖).sum ≤
      flowConst * ((G.M : ℝ) ^ 2 * (b * (G.s : ℝ) ^ 2)) := by
    rw [List.sum_map_mul_left]
    exact mul_le_mul_of_nonneg_left ((G.sum_block_le H (List.Sublist.refl _) k).trans
      (G.cell_strength_le (strength_nonneg H))) flowConst_nonneg
  exact ⟨(norm_gprod_map_le_exp h₁).trans (Real.exp_le_exp.mpr h₂),
    (norm_ginv_map_le_exp h₁).trans (Real.exp_le_exp.mpr h₂)⟩

/-- **The slope of a block at its own level.** The terms of stages after `j` with anchors in one tile of
level `j` have total strength at most `4 r₀ (l_j + 1) b`, because they sit at the boundary of the tile. -/
theorem sum_block_strip_le {j : ℕ} {l : List (Finset (Site L))} (hl : l.Sublist G.order)
    (h : ∀ Z ∈ l, j < G.lev Z) (k : ℕ × (ℕ × ℕ)) :
    ((l.filter fun Z => decide (G.block j Z = k)).map fun Z => ‖H.term Z‖).sum ≤
      (4 * r₀ * (G.side j + 1) : ℕ) * b := by
  classical
  have h₁ : (l.filter fun Z => decide (G.block j Z = k)).Sublist l := List.filter_sublist
  refine (sum_map_le H ((h₁.trans hl).nodup G.nodup_order) (A := {Z ∈ G.crossing | anchor Z ∈
    ({x ∈ tile L (G.num j) k.2 | ∃ y ∉ tile L (G.num j) k.2, Site.dist x y ≤ r₀} : Finset (Site L))})
    fun Z hZ => ?_).trans ((sum_anchor_le H (fun Z hZ =>
      G.nonempty_of_lev_pos (G.mem_crossing.mp hZ).1) _).trans ?_)
  · have hZ' := G.mem_order.mp ((h₁.trans hl).subset hZ)
    have h₂ : G.idx j (anchor Z) = k.2 := congrArg Prod.snd (of_decide_eq_true (List.mem_filter.mp hZ).2)
    obtain ⟨y, hy, hne⟩ := G.exists_idx_ne (h Z (h₁.subset hZ))
    refine mem_filter.mpr ⟨G.mem_crossing.mpr hZ', mem_filter.mpr ⟨mem_tile.mpr h₂, y, fun h₃ => ?_,
      hZ'.2 _ (anchor_mem ⟨y, hy⟩) y hy⟩⟩
    exact hne ((mem_tile.mp h₃).trans h₂.symm)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_tile_boundary_le (G.num_pos j) k.2 r₀)
      (strength_nonneg H)

/-- **The cost of the grouped steps at level `0`** is only `O(b s)`, since all restored terms sit at the
boundaries of the cells. -/
theorem firstLayers_costLE_strip : ∀ g ∈ (G.firstLayers H hν).flatten,
    g.CostLE (flowConst * (4 * r₀ * G.M * (b * G.s))) := by
  intro g hg
  obtain ⟨k, -, -, rfl⟩ := mem_blockLayers hg
  set l := G.order.filter fun Z => decide (G.block 0 Z = k)
  have h₁ : ∀ Z ∈ l, (G.stepGate H hν 0 Z).CostLE (flowConst * ‖H.term Z‖) := fun Z _ =>
    G.stepGate_costLE H hν 0 Z
  have h₂ : (l.map fun Z => flowConst * ‖H.term Z‖).sum ≤ flowConst * (4 * r₀ * G.M * (b * G.s)) := by
    rw [List.sum_map_mul_left]
    refine mul_le_mul_of_nonneg_left ((G.sum_block_strip_le H (List.Sublist.refl _)
      (fun Z hZ => (G.mem_order.mp hZ).1) k).trans ?_) flowConst_nonneg
    have h₃ : ((4 * r₀ * (G.side 0 + 1) : ℕ) : ℝ) ≤ ((4 * r₀ * (G.M * G.s) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_left _ G.side_zero_succ_le)
    refine (mul_le_mul_of_nonneg_right h₃ (strength_nonneg H)).trans_eq ?_
    push_cast; ring
  exact ⟨(norm_gprod_map_le_exp h₁).trans (Real.exp_le_exp.mpr h₂),
    (norm_ginv_map_le_exp h₁).trans (Real.exp_le_exp.mpr h₂)⟩

/-- **The cost of the initial amplitude.** All gates cost `O(b s²)`. The scalar term `H.term ∅` is not
controlled by the strength `b`, and it costs its norm. -/
theorem initLayers_costLE : ∀ g ∈ (G.initLayers H).flatten,
    g.CostLE ((flowConst + 1) * ((G.M : ℝ) ^ 2 * (b * (G.s : ℝ) ^ 2)) + ‖H.term ∅‖) := by
  have hb := strength_nonneg H
  have h₀ : 0 ≤ (G.M : ℝ) ^ 2 * (b * (G.s : ℝ) ^ 2) := by positivity
  have h₁ : 0 ≤ flowConst * ((G.M : ℝ) ^ 2 * (b * (G.s : ℝ) ^ 2)) := mul_nonneg flowConst_nonneg h₀
  have h₂ := norm_nonneg (H.term ∅)
  intro g hg
  rw [initLayers, List.flatten_append, List.mem_append] at hg
  rcases hg with hg | hg
  · obtain ⟨g', hg', rfl⟩ := mem_adjLayers.mp hg
    exact (G.firstLayers_costLE H rapid_F g' hg').adj.mono (by linarith)
  · rw [List.flatten_singleton, cellLayer, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact (rootGate_costLE _ _ _).mono (by linarith)
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hg
      refine (rootGate_costLE _ _ _).mono ?_
      have h₃ := (G.norm_cellSum_le H k).trans (le_trans (le_of_eq (by push_cast; ring))
        (G.cell_strength_le hb))
      linarith

end Costs

/-! ### The scales for a given cell size -/

/-- The scales with ratio `M` and cell size `s`. The top level `p` is the largest integer with
`M ^ p * s ≤ L`. -/
def ofSize {L r₀ M s : ℕ} (hM : 10000 ≤ M) (hs : 1000 * (r₀ + 1) ≤ s) (hL : s ≤ L) : Scales L r₀ where
  M := M
  s := s
  p := Nat.log M (L / s)
  hM := hM
  hs := hs
  le_L := by
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
    exact (Nat.mul_le_mul_right s (Nat.pow_log_le_self M (Nat.div_pos hL hs0).ne')).trans
      (Nat.div_mul_le_self L s)
  lt_L := by
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
    exact (Nat.div_lt_iff_lt_mul hs0).mp (Nat.lt_pow_succ_log_self (by omega) _)

omit [NeZero L] in
/-- The ratio and the cell size determine the scales. -/
theorem ext_of_eq {G G' : Scales L r₀} (hM : G.M = G'.M) (hs : G.s = G'.s) : G = G' := by
  have h : ∀ {G G' : Scales L r₀}, G.M = G'.M → G.s = G'.s → G.p ≤ G'.p := fun {G G'} hM hs => by
    by_contra hlt
    have h₁ : G'.M ^ (G'.p + 1) * G'.s ≤ G'.M ^ G.p * G'.s :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right G'.M_pos (by omega))
    have h₂ := G.le_L
    have h₃ := G'.lt_L
    rw [hM, hs] at h₂
    omega
  have hp : G.p = G'.p := le_antisymm (h hM hs) (h hM.symm hs.symm)
  cases G; cases G'
  simp only at hM hs hp
  subst hM hs hp
  rfl

end Scales

/-! ### Locality of a generator -/

/-- **Locality of the generators, in the operator norm.** Two restricted Hamiltonians, possibly of two
different interactions, contain the same terms within distance `r / 200` of a site `x₀` of `Z`. Then the
generators for the slope `P_Z` differ by at most `‖P_Z‖ e^{-c r log r}`, for both kernels and along the
whole path of the restoration of `Z`. -/
theorem stepGen_local (r₀ : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H H' : Interaction L q r₀ b) {F F' : Finset (Finset (Site L))}
      {Z : Finset (Site L)} {x₀ : Site L} (r : ℕ), x₀ ∈ Z → Z ∉ F → Z ∉ F' → H.term Z = H'.term Z →
      C₀ * (1 + b) ≤ Real.log r →
      (∀ Y : Finset (Site L), (∃ y ∈ Y, 200 * Site.dist y x₀ ≤ r) →
        (if Y ∈ F then H.term Y else 0) = if Y ∈ F' then H'.term Y else 0) →
      ∀ {ν : ℝ → ℂ}, RapidKernel ν → ∀ w ∈ Set.Icc (0 : ℝ) 1,
        ‖stepGen ν (∑ Y ∈ F, H.term Y) (H.term Z) w - stepGen ν (∑ Y ∈ F', H'.term Y) (H.term Z) w‖ ≤
          ‖H.term Z‖ * Real.exp (-(tailRate r₀ / 8) * (r * Real.log r)) := by
  set C₁ := tailThreshold r₀ with hC₁def
  have hC₁ : 1 ≤ C₁ := one_le_tailThreshold r₀
  have hκ := flowConst_nonneg
  have hρ := tailRate_pos r₀
  set ρ := tailRate r₀ with hρdef
  refine ⟨2 * C₁ + 400 * (r₀ + 1) + 8 * (4 * flowConst) / ρ, ?_, ?_⟩
  · have : 0 ≤ 8 * (4 * flowConst) / ρ := by positivity
    have h₂ : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
    linarith
  intro L q _ b H H' F F' Z x₀ r hx₀ hZ hZ' hP hlog hnear ν hν w hw
  classical
  by_cases h₀ : H.term Z = 0
  · have e : ∀ K : Op (Site L) q, stepGen ν K (0 : Op (Site L) q) w = 0 := fun K => by
      simp [stepGen, flowGen, timeInt]
    rw [h₀, e, e, sub_zero, norm_zero, zero_mul]
  have hb := strength_nonneg H
  set C₀ := 2 * C₁ + 400 * (r₀ + 1) + 8 * (4 * flowConst) / ρ with hC₀
  have hq : 0 ≤ 8 * (4 * flowConst) / ρ := by positivity
  have hr₀ : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  have hC0 : 1 ≤ C₀ := by linarith
  have hC : C₀ ≤ Real.log r := le_trans (by nlinarith) hlog
  have hr : (0 : ℝ) < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hC; linarith
    · exact_mod_cast h
  have hr400 : 400 * (r₀ + 1) ≤ r := by
    have h₁ : (400 * (r₀ + 1) : ℝ) ≤ r := by
      have := Real.log_le_sub_one_of_pos hr
      linarith
    exact_mod_cast h₁
  -- the thresholds are used at `r / 2`
  have hr2 : (0 : ℝ) < r / 2 := by positivity
  have hlog2 : Real.log r / 2 ≤ Real.log (r / 2) := by
    rw [Real.log_div hr.ne' two_ne_zero]
    have := Real.log_two_lt_d9
    linarith
  have hlog3 : C₁ * (1 + b) ≤ Real.log (r / 2) := by
    refine le_trans ?_ hlog2
    have h₁ : 2 * C₁ * (1 + b) ≤ C₀ * (1 + b) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  set m := r / (400 * (r₀ + 1)) with hm
  have hm1 : (r / 2 : ℝ) ≤ 200 * (r₀ + 1) * (m + 1) := by
    have h₁ := Nat.lt_div_mul_add (a := r) (b := 400 * (r₀ + 1)) (by positivity)
    have h₂ : (r : ℝ) ≤ ((r / (400 * (r₀ + 1)) * (400 * (r₀ + 1)) + 400 * (r₀ + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr h₁.le
    rw [← hm] at h₂
    push_cast at h₂
    linarith
  set T := √(r / 2 : ℝ) with hT
  set δ := Real.exp (-ρ * (r / 2 * Real.log (r / 2))) with hδ
  have hd := H.range Z h₀
  have hcard : (#Z : ℝ) ≤ (2 * r₀ + 1) ^ 2 := by exact_mod_cast EvoAux.card_le_of_diamLE hd
  -- comparison of one Hamiltonian with its near part
  have key : ∀ (I : Interaction L q r₀ b) (A : Finset (Finset (Site L))), Z ∉ A →
      ∀ t : ℝ, |t| ≤ T → ‖evo (∑ Y ∈ A, I.term Y + (w : ℂ) • I.term Z) t (I.term Z) -
        evo (∑ Y ∈ A with ∃ y ∈ Y, 200 * Site.dist y x₀ ≤ r, I.term Y + (w : ℂ) • I.term Z) t
          (I.term Z)‖ ≤ ‖I.term Z‖ * δ := by
    intro I A hA t ht
    refine (evo_path_sub_le I (filter_subset _ A) hA (m := m) (fun Y hY hY' _ x hx y hy => ?_) hw t).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    · have h₁ : ¬ 200 * Site.dist y x₀ ≤ r := fun h => hY' (mem_filter.mpr ⟨hY, y, hy, h⟩)
      have h₂ := hd x hx x₀ hx₀
      have h₃ := Site.dist_triangle y x x₀
      have h₄ := Site.dist_comm y x
      have h₅ : m * (400 * (r₀ + 1)) ≤ r := Nat.div_mul_le_self _ _
      have h₆ : 400 * (m * r₀) ≤ r := le_trans (by
        calc 400 * (m * r₀) = m * (400 * r₀) := by ring
          _ ≤ m * (400 * (r₀ + 1)) := Nat.mul_le_mul_left _ (by omega)) h₅
      omega
    · refine le_trans ?_ (factorial_tail_le hb hr2 hlog3 hm1 ht)
      gcongr
  have hsum : ∑ Y ∈ F with ∃ y ∈ Y, 200 * Site.dist y x₀ ≤ r, H.term Y =
      ∑ Y ∈ F' with ∃ y ∈ Y, 200 * Site.dist y x₀ ≤ r, H'.term Y := by
    have e : ∀ (I : Interaction L q r₀ b) (A : Finset (Finset (Site L))),
        ∑ Y ∈ A with ∃ y ∈ Y, 200 * Site.dist y x₀ ≤ r, I.term Y =
          ∑ Y : Finset (Site L), if ∃ y ∈ Y, 200 * Site.dist y x₀ ≤ r then
            (if Y ∈ A then I.term Y else 0) else 0 := fun I A => by
      rw [← sum_filter, ← sum_filter, filter_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext Y; simp [and_comm]
    rw [e, e]
    refine sum_congr rfl fun Y _ => ?_
    by_cases h : ∃ y ∈ Y, 200 * Site.dist y x₀ ≤ r
    · rw [if_pos h, if_pos h]; exact hnear Y h
    · rw [if_neg h, if_neg h]
  have hKh : ∀ A : Finset (Finset (Site L)), (∑ Y ∈ A, H.term Y + (w : ℂ) • H.term Z).IsHermitian :=
    fun A => isHermitian_path (isHermitian_sum H A) (H.hermitian Z) w
  have hKh' : (∑ Y ∈ F', H'.term Y + (w : ℂ) • H.term Z).IsHermitian :=
    isHermitian_path (isHermitian_sum H' F') (H.hermitian Z) w
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have h₁ := (MatNorm.op _).flowGen_sub_le hν (hKh F) hKh' (H.term Z) hT0
    (δ := 2 * (‖H.term Z‖ * δ)) (M := 2 * ‖H.term Z‖) (by positivity) (by positivity) 1 1
    (fun t ht => by
      rw [Matrix.one_mul, Matrix.mul_one, MatNorm.op_apply]
      have a₁ := key H F hZ t ht
      have a₂ := key H' F' hZ' t ht
      rw [← hP, ← hsum] at a₂
      calc _ = ‖(evo (∑ Y ∈ F, H.term Y + (w : ℂ) • H.term Z) t (H.term Z) -
              evo (∑ Y ∈ F with ∃ y ∈ Y, 200 * Site.dist y x₀ ≤ r, H.term Y + (w : ℂ) • H.term Z) t
                (H.term Z)) - (evo (∑ Y ∈ F', H'.term Y + (w : ℂ) • H.term Z) t (H.term Z) -
              evo (∑ Y ∈ F with ∃ y ∈ Y, 200 * Site.dist y x₀ ≤ r, H.term Y + (w : ℂ) • H.term Z) t
                (H.term Z))‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith))
    (fun t => by
      rw [Matrix.one_mul, Matrix.mul_one, MatNorm.op_apply]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_evo (hKh F), norm_evo hKh', two_mul])
  rw [Matrix.one_mul, Matrix.mul_one, MatNorm.op_apply] at h₁
  refine (show _ ≤ _ from h₁).trans ?_
  have hr1 : (1 : ℝ) ≤ r / 2 := by
    have : (400 * (r₀ + 1) : ℝ) ≤ r := by exact_mod_cast hr400
    linarith
  have h₂ := kernel_tail_le r₀ hr1
  rw [← hT, ← hρdef, ← hδ] at h₂
  have h₃ : δ ≤ Real.exp (-(ρ / 4) * (r * Real.log r)) := by
    refine Real.exp_le_exp.mpr ?_
    have h₄ : r / 2 * (Real.log r / 2) ≤ r / 2 * Real.log (r / 2) :=
      mul_le_mul_of_nonneg_left hlog2 hr2.le
    nlinarith
  have h₅ : 4 * flowConst ≤ Real.exp (ρ / 8 * (r * Real.log r)) := by
    have h₆ := (le_mul_log hC0 hb hr hlog (ε := ρ / 8) (by positivity) (K := 4 * flowConst) (by
      calc 4 * flowConst = ρ / 8 * (8 * (4 * flowConst) / ρ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity))).1
    have := Real.add_one_le_exp (ρ / 8 * (r * Real.log r))
    linarith
  have hδ0 : 0 ≤ δ := (Real.exp_pos _).le
  calc flowConst * (2 * (‖H.term Z‖ * δ) + 2 * ‖H.term Z‖ * Real.exp (-(1 / 5) * Real.exp T))
      ≤ flowConst * (2 * (‖H.term Z‖ * δ) + 2 * ‖H.term Z‖ * δ) := by gcongr
    _ = ‖H.term Z‖ * (4 * flowConst * δ) := by ring
    _ ≤ ‖H.term Z‖ * (Real.exp (ρ / 8 * (r * Real.log r)) * Real.exp (-(ρ / 4) * (r * Real.log r))) := by
        gcongr
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-! ### The scalar term -/

section Scalar
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b)

/-- The interaction without its term of empty support, which is a multiple of the identity. -/
def Interaction.dropScalar : Interaction L q r₀ b where
  term Z := if Z = ∅ then 0 else H.term Z
  hermitian Z := by
    split_ifs
    exacts [isHermitian_zero, H.hermitian Z]
  support Z := by
    split_ifs
    exacts [supportedOn_zero Z, H.support Z]
  range Z h := H.range Z fun h₀ => h (by rw [h₀, ite_self])
  strength x := by
    refine (sum_le_sum fun Z _ => ?_).trans (H.strength x)
    split_ifs
    exacts [norm_zero.trans_le (norm_nonneg _), le_rfl]

theorem Interaction.dropScalar_term_empty : H.dropScalar.term ∅ = 0 := by
  simp [Interaction.dropScalar]

theorem Interaction.dropScalar_energy : H.energy = H.dropScalar.energy + H.term ∅ := by
  rw [Interaction.energy, Interaction.energy, ← add_sum_erase _ _ (mem_univ ∅),
    ← add_sum_erase _ (fun Z => H.dropScalar.term Z) (mem_univ ∅), H.dropScalar_term_empty, zero_add,
    add_comm]
  congr 1
  exact sum_congr rfl fun Z hZ => (if_neg (ne_of_mem_erase hZ)).symm

/-- The scalar term does not change the Gibbs state, so it may be assumed to vanish. -/
theorem Interaction.dropScalar_gibbs (β : ℝ) : H.dropScalar.gibbs β = H.gibbs β := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, H.term ∅ = c • 1 := ⟨_, (H.support ∅).eq_smul_one⟩
  set E := H.dropScalar.energy
  have e : NormedSpace.exp (-((β : ℂ) • H.energy)) =
      Complex.exp (-(β * c)) • NormedSpace.exp (-((β : ℂ) • E)) := by
    have e₁ : -((β : ℂ) • H.energy) = -((β : ℂ) • E) + (-(β * c)) • (1 : Op (Site L) q) := by
      rw [H.dropScalar_energy, hc, smul_add, smul_smul, neg_add, neg_smul]
    have e₂ : NormedSpace.exp ((-(β * c)) • (1 : Op (Site L) q)) = Complex.exp (-(β * c)) • 1 := by
      rw [show (-(β * c)) • (1 : Op (Site L) q) = diagonal fun _ => (-(β * c)) by
        ext i j; simp [diagonal_apply, one_apply], Matrix.exp_diagonal]
      ext i j
      simp [diagonal_apply, one_apply, Pi.coe_exp, Complex.exp_eq_exp_ℂ]
    rw [e₁, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), e₂, Matrix.mul_smul,
      Matrix.mul_one]
  have hne := Complex.exp_ne_zero (-(β * c))
  rw [Interaction.gibbs, Interaction.gibbs, e, trace_smul, smul_eq_mul, mul_inv, smul_smul,
    mul_right_comm, inv_mul_cancel₀ hne, one_mul]

end Scalar

/-! ### Proposition 5 -/

/-- **The size of the corrections in a general norm**, Eq. (11), part (b) of Proposition 5. Let `P` be a
submultiplicative norm that dominates the operator norm and has the inputs `Scales.EvoBounds` at level `j`,
with the difference of the evolutions and the kernel tail at most `e^{-c r log r}` for `r = r_j`. Then every
gate `D` of the correction between the levels `j` and `j + 1` satisfies
`P (D - 1) + P (D⁻¹ - 1) ≤ e^{-(c/2) r log r}`. The gates do not depend on `P`, and the threshold depends
only on the range, on the ratio of lengths, on `C₁` and on `c`. -/
theorem correction_size_norm (r₀ M : ℕ) {C₁ c : ℝ} (hC₁ : 0 ≤ C₁) (hc : 0 < c) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀),
      G.M = M → C₀ * (1 + b) ≤ Real.log G.s → ∀ (P : MatNorm (Word (Site L) q)) {j : ℕ}, j < G.p →
      ∀ {T M₁ : ℝ}, 0 ≤ T → 0 ≤ M₁ →
      M₁ * Real.exp (-(1 / 5) * Real.exp T) ≤ Real.exp (-c * (G.len j * Real.log (G.len j))) →
      G.EvoBounds H P j T C₁ M₁ (Real.exp (-c * (G.len j * Real.log (G.len j)))) →
      ∀ g ∈ (G.lengthLayers H j).flatten,
        P (g.op - 1) + P (g.inv - 1) ≤ Real.exp (-(c / 2) * (G.len j * Real.log (G.len j))) := by
  refine ⟨sizeThreshold r₀ M (flowConst * (C₁ + 1)) (3 * flowConst) c, one_le_sizeThreshold _ _ _ _ _, ?_⟩
  intro L q _ b H G hM hs P j hj T M₁ hT hM₁ htail hP g hg
  have hlog := hs.trans (Real.log_le_log (by exact_mod_cast G.s_pos)
    (by exact_mod_cast G.s_le_len j : (G.s : ℝ) ≤ G.len j))
  rw [Scales.lengthLayers, dif_pos (Nat.succ_le_of_lt hj)] at hg
  obtain ⟨g', hg', rfl⟩ := mem_adjLayers.mp hg
  exact (G.corrLayers_size_of_evo H rapid_F P hC₁ hc hT hM₁ (Nat.succ_le_of_lt hj) (by rw [hM]; exact hlog)
    htail hP hg').2

/-- **The size of the corrections in the operator norm**, Eq. (11), for the left and the right products. -/
theorem correction_size (r₀ M : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {j : ℕ} (hj : j + 1 ≤ G.p) {ν : ℝ → ℂ} (hν : RapidKernel ν),
      ∀ g ∈ (G.corrLayers H hν hj).flatten,
        g.size ≤ Real.exp (-(tailRate r₀ / 2) * (G.len j * Real.log (G.len j))) := by
  set C₁ := sizeThreshold r₀ M (flowConst * (1 + 1)) (3 * flowConst) (tailRate r₀) with hC₁
  have hC₁1 : 1 ≤ C₁ := one_le_sizeThreshold _ _ _ _ _
  refine ⟨max C₁ (tailThreshold r₀), hC₁1.trans (le_max_left _ _), ?_⟩
  intro L q _ b H G hM hs j hj ν hν g hg
  have hb := strength_nonneg H
  have hlog := hs.trans (Real.log_le_log (by exact_mod_cast G.s_pos)
    (by exact_mod_cast G.s_le_len j : (G.s : ℝ) ≤ G.len j))
  have hlog₁ : C₁ * (1 + b) ≤ Real.log (G.len j) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hlog
  have hlog₂ : tailThreshold r₀ * (1 + b) ≤ Real.log (G.len j) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hlog
  have hr1 : (1 : ℝ) ≤ G.len j := by exact_mod_cast G.len_pos j
  exact (G.corrLayers_size_of_evo H hν (MatNorm.op _) zero_le_one (tailRate_pos r₀) (Real.sqrt_nonneg _)
    zero_le_one hj (by rw [hM]; exact hlog₁) (by rw [one_mul]; exact kernel_tail_le r₀ hr1)
    (G.evoBounds_op H hlog₂ le_rfl) hg).1

/-- **Proposition 5, the geometric part, for given scales.** The constants depend only on the range `r₀`
and on the ratio `M` of successive lengths. Let `K = H.energy` have strength `b` at every site, let the
cell size `s = G.s` satisfy `log s ≥ C₀ (1 + b)`, Eq. (85), and write `r_j = M^j s = G.len j`.

(a) The amplitude `V = (V^[0])† S(0)` is a product of at most `256` layers of gates of diameter at most
`C s` and logarithmic cost at most `C (1 + b) s²`. The multiple `H.term ∅` of the identity is not
controlled by `b`, and its norm is an extra cost.

(b) For `j < p` the correction `((V^[j])⁻¹ V^[j+1])†` is a product of at most `256` layers of gates `D` of
diameter at most `C r_j` with `‖D - 1‖ + ‖D⁻¹ - 1‖ ≤ e^{-c r_j log r_j}`, Eq. (11). At most
`C (1 + d / r_j)²` of them meet a region of diameter `d`.

(c) `e^{-K} = T V V† T†`, where `T = G.transfer H p` is the product of all corrections with the largest
length leftmost, Eq. (10). -/
theorem thermal_list_of_scales (r₀ M : ℕ) : ∃ (C₀ : ℝ) (C : ℕ) (c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s →
        (Layered 256 (C * G.s) (G.initLayers H) ∧
          (∀ g ∈ (G.initLayers H).flatten, g.CostLE (C * (1 + b) * G.s ^ 2 + ‖H.term ∅‖)) ∧
          gprod (G.initLayers H).flatten = (G.Vamp H 0)ᴴ * G.cellRoot H) ∧
        (∀ j < G.p, Layered 256 (C * G.len j) (G.lengthLayers H j) ∧
          (∀ g ∈ (G.lengthLayers H j).flatten,
            g.size ≤ Real.exp (-c * (G.len j * Real.log (G.len j)))) ∧
          gprod (G.lengthLayers H j).flatten = ((G.Vamp H j)⁻¹ * G.Vamp H (j + 1))ᴴ ∧
          ∀ (A : Finset (Site L)) (d : ℕ), DiamLE A d →
            ((G.lengthLayers H j).flatten.filter fun g => decide (¬ Disjoint g.supp A)).length ≤
              C * (1 + d / G.len j) ^ 2) ∧
        NormedSpace.exp (-H.energy) = G.transfer H G.p *
          (gprod (G.initLayers H).flatten * (gprod (G.initLayers H).flatten)ᴴ) *
            (G.transfer H G.p)ᴴ := by
  obtain ⟨C₀, hC₀, h₁⟩ := correction_size r₀ M
  refine ⟨C₀, 3 * M ^ 2 + M ^ 2 * ⌈flowConst + 1⌉₊ + 9216, tailRate r₀ / 2, hC₀,
    half_pos (tailRate_pos r₀), ?_⟩
  intro L q _ b H G hM hs
  have hb := strength_nonneg H
  have hκ : flowConst + 1 ≤ ⌈flowConst + 1⌉₊ := Nat.le_ceil _
  have hκ0 := flowConst_nonneg
  have hMpos : 1 ≤ G.M := G.M_pos
  rw [← hM]
  set C := 3 * G.M ^ 2 + G.M ^ 2 * ⌈flowConst + 1⌉₊ + 9216 with hC
  refine ⟨⟨?_, ?_, G.gprod_initLayers H⟩, fun j hj => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine (G.layered_initLayers H).mono (by norm_num) ?_
    have h := G.side_zero_succ_le
    have h₂ : G.M ≤ G.M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hMpos
    calc 3 * G.side 0 ≤ 3 * (G.M * G.s) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * G.M * G.s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by rw [hC]; omega)
  · intro g hg
    refine (G.initLayers_costLE H g hg).mono (add_le_add_left ?_ _)
    have h₃ : 0 ≤ (G.s : ℝ) ^ 2 := by positivity
    calc (flowConst + 1) * ((G.M : ℝ) ^ 2 * (b * (G.s : ℝ) ^ 2))
        ≤ ⌈flowConst + 1⌉₊ * ((G.M : ℝ) ^ 2 * ((1 + b) * (G.s : ℝ) ^ 2)) := by gcongr; linarith
      _ = (G.M : ℝ) ^ 2 * ⌈flowConst + 1⌉₊ * (1 + b) * (G.s : ℝ) ^ 2 := by ring
      _ ≤ _ := by
          rw [hC]; push_cast
          gcongr
          have h₄ : 0 ≤ 3 * (G.M : ℝ) ^ 2 := by positivity
          linarith
  · refine (G.layered_lengthLayers H j).mono le_rfl ?_
    have h := G.side_succ_le (Nat.succ_le_of_lt hj)
    calc 3 * G.side (j + 1) ≤ 3 * (G.M ^ 2 * G.len j) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * G.M ^ 2 * G.len j := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by rw [hC]; omega)
  · intro g hg
    rw [Scales.lengthLayers, dif_pos (Nat.succ_le_of_lt hj)] at hg
    obtain ⟨g', hg', rfl⟩ := mem_adjLayers.mp hg
    rw [Gate.size_adj]
    exact h₁ H G hM hs (Nat.succ_le_of_lt hj) rapid_F g' hg'
  · rw [G.gprod_lengthLayers H hj, G.Vinv_eq_inv]
  · intro A d hA
    refine (G.count_lengthLayers H j hA).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left ?_ 2))
    refine Nat.add_le_add_left (Nat.div_le_div_left ?_ (G.len_pos j)) 1
    exact (G.len_mono (Nat.le_succ j)).trans (G.len_le_side (Nat.succ_le_of_lt hj))
  · rw [G.gprod_initLayers H]
    exact G.exp_eq_transfer H

/-- **The left products**, used in Section 11.1. With the scales and the constants of Proposition 5, the
product `U^[0]` of the unitary factors is a product of at most `256` layers of unitaries of diameter at most
`C s`. The change `(U^[j])† U^[j+1]` is a product of at most `256` layers of unitaries of diameter at most
`C r_j` that are within `e^{-c r_j log r_j}` of the identity. At the top level the two products satisfy
`U e^{-K/2} = S(0) V`, Eq. (89). -/
theorem thermal_list_left (r₀ M : ℕ) : ∃ (C₀ : ℝ) (C : ℕ) (c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s →
        (Layered 256 (C * G.s) (G.firstLayers H rapid_A) ∧
          (∀ g ∈ (G.firstLayers H rapid_A).flatten, g.IsUnitary) ∧
          gprod (G.firstLayers H rapid_A).flatten = G.Uamp H 0) ∧
        (∀ (j : ℕ) (hj : j + 1 ≤ G.p), Layered 256 (C * G.len j) (G.corrLayers H rapid_A hj) ∧
          (∀ g ∈ (G.corrLayers H rapid_A hj).flatten,
            g.IsUnitary ∧ g.size ≤ Real.exp (-c * (G.len j * Real.log (G.len j)))) ∧
          gprod (G.corrLayers H rapid_A hj).flatten = (G.Uamp H j)ᴴ * G.Uamp H (j + 1)) ∧
        G.Uamp H G.p * gibbsRoot H.energy = G.cellRoot H * G.Vamp H G.p := by
  obtain ⟨C₀, hC₀, h₁⟩ := correction_size r₀ M
  refine ⟨C₀, 3 * M ^ 2, tailRate r₀ / 2, hC₀, half_pos (tailRate_pos r₀), ?_⟩
  intro L q _ b H G hM hs
  rw [← hM]
  refine ⟨⟨(G.layered_firstLayers H rapid_A).mono (by norm_num) ?_, G.firstLayers_isUnitary H,
    G.gprod_firstLayers_A H⟩, fun j hj => ⟨(G.layered_corrLayers H rapid_A hj).mono le_rfl ?_,
    fun g hg => ⟨G.corrLayers_isUnitary H hj g hg, h₁ H G hM hs hj rapid_A g hg⟩,
    G.gprod_corrLayers_A H hj⟩, G.exact_relation H⟩
  · have h := G.side_zero_succ_le
    calc 3 * G.side 0 ≤ 3 * (G.M * G.s) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * G.M * G.s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by
          rw [sq]; exact Nat.le_mul_of_pos_left _ G.M_pos))
  · have h := G.side_succ_le hj
    calc 3 * G.side (j + 1) ≤ 3 * (G.M ^ 2 * G.len j) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

/-- A cell size with `log s ≥ C₀ (1 + b)` is large enough for the scales. -/
theorem Restoration.le_of_log {r₀ s : ℕ} {C₀ b : ℝ} (hC₀ : 1000 * (r₀ + 1) ≤ C₀) (hb : 0 ≤ b)
    (hs : C₀ * (1 + b) ≤ Real.log s) : 1000 * (r₀ + 1) ≤ s := by
  have hr₀ : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  have hs₂ : (1000 * (r₀ + 1) : ℝ) ≤ Real.log s := le_trans (by nlinarith) hs
  have hs0 : (0 : ℝ) < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hs₂; linarith
    · exact_mod_cast h
  have : (1000 * (r₀ + 1) : ℝ) ≤ s := by
    have := Real.log_le_sub_one_of_pos hs0
    linarith
  exact_mod_cast this

/-- **Proposition 5, the geometric part.** For every range `r₀` and every ratio `M ≥ 10000` there are
constants such that for all `L`, `H` and `s ≤ L` with `log s ≥ C₀ (1 + b)` the scales with ratio `M` and
cell size `s` have the properties (a), (b), (c) of `thermal_list_of_scales`. -/
theorem thermal_list (r₀ : ℕ) {M : ℕ} (hM : 10000 ≤ M) : ∃ (C₀ : ℝ) (C : ℕ) (c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (s : ℕ),
      C₀ * (1 + b) ≤ Real.log s → s ≤ L → ∃ G : Scales L r₀, G.M = M ∧ G.s = s ∧
        (Layered 256 (C * s) (G.initLayers H) ∧
          (∀ g ∈ (G.initLayers H).flatten, g.CostLE (C * (1 + b) * s ^ 2 + ‖H.term ∅‖)) ∧
          gprod (G.initLayers H).flatten = (G.Vamp H 0)ᴴ * G.cellRoot H) ∧
        (∀ j < G.p, Layered 256 (C * G.len j) (G.lengthLayers H j) ∧
          (∀ g ∈ (G.lengthLayers H j).flatten,
            g.size ≤ Real.exp (-c * (G.len j * Real.log (G.len j)))) ∧
          gprod (G.lengthLayers H j).flatten = ((G.Vamp H j)⁻¹ * G.Vamp H (j + 1))ᴴ ∧
          ∀ (A : Finset (Site L)) (d : ℕ), DiamLE A d →
            ((G.lengthLayers H j).flatten.filter fun g => decide (¬ Disjoint g.supp A)).length ≤
              C * (1 + d / G.len j) ^ 2) ∧
        NormedSpace.exp (-H.energy) = G.transfer H G.p *
          (gprod (G.initLayers H).flatten * (gprod (G.initLayers H).flatten)ᴴ) *
            (G.transfer H G.p)ᴴ := by
  obtain ⟨C₁, C, c, hC₁, hc, h⟩ := thermal_list_of_scales r₀ M
  have hr₀ : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  refine ⟨C₁ + 1000 * (r₀ + 1), C, c, by linarith, hc, ?_⟩
  intro L q _ b H s hs hsL
  have hb := strength_nonneg H
  have hs₁ : C₁ * (1 + b) ≤ Real.log s :=
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs
  exact ⟨Scales.ofSize hM (le_of_log (by linarith) hb hs) hsL, rfl, rfl,
    h H (Scales.ofSize hM (le_of_log (by linarith) hb hs) hsL) rfl hs₁⟩

/-- **Proposition 5, without the internal objects.** If the scalar term `H.term ∅` vanishes, then
`e^{-K} = (D_p ⋯ D_1) V V† (D_p ⋯ D_1)†`, Eq. (10), where `V` and every `D_j` are products of at most `256`
layers of local gates, and `p` is the largest integer with `M ^ p s ≤ L`. The gates of `V` have diameter at
most `C s` and logarithmic cost at most `C (1 + b) s²`. Those of `D_{j+1}` have diameter at most `C r` and
size at most `e^{-c r log r}` for `r = M ^ j s`, and at most `C (1 + d / r)²` of them meet a region of
diameter `d`. -/
theorem thermal_factorization (r₀ : ℕ) {M : ℕ} (hM : 10000 ≤ M) :
    ∃ (C₀ : ℝ) (C : ℕ) (c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (s : ℕ), H.term ∅ = 0 →
      C₀ * (1 + b) ≤ Real.log s → s ≤ L →
      ∃ (p : ℕ) (V : List (List (Gate (Site L) q))) (D : ℕ → List (List (Gate (Site L) q))),
        M ^ p * s ≤ L ∧ L < M ^ (p + 1) * s ∧
        Layered 256 (C * s) V ∧ (∀ g ∈ V.flatten, g.CostLE (C * (1 + b) * s ^ 2)) ∧
        (∀ j < p, Layered 256 (C * (M ^ j * s)) (D (j + 1)) ∧
          (∀ g ∈ (D (j + 1)).flatten,
            g.size ≤ Real.exp (-c * ((M ^ j * s : ℕ) * Real.log (M ^ j * s : ℕ)))) ∧
          ∀ (A : Finset (Site L)) (d : ℕ), DiamLE A d →
            ((D (j + 1)).flatten.filter fun g => decide (¬ Disjoint g.supp A)).length ≤
              C * (1 + d / (M ^ j * s)) ^ 2) ∧
        NormedSpace.exp (-H.energy) =
          ((List.range p).reverse.map fun j => gprod (D (j + 1)).flatten).prod *
            (gprod V.flatten * (gprod V.flatten)ᴴ) *
              (((List.range p).reverse.map fun j => gprod (D (j + 1)).flatten).prod)ᴴ := by
  obtain ⟨C₀, C, c, hC₀, hc, h⟩ := thermal_list r₀ hM
  refine ⟨C₀, C, c, hC₀, hc, ?_⟩
  intro L q _ b H s h₀ hs hsL
  obtain ⟨G, hGM, hGs, ⟨h₁, h₂, -⟩, h₃, h₄⟩ := h H s hs hsL
  have hlen : ∀ j, G.len j = M ^ j * s := fun j => by rw [Scales.len, hGM, hGs]
  refine ⟨G.p, G.initLayers H, fun j => G.lengthLayers H (j - 1), ?_, ?_, h₁, fun g hg => ?_,
    fun j hj => ?_, h₄⟩
  · have := G.le_L; rwa [hGM, hGs] at this
  · have := G.lt_L; rwa [hGM, hGs] at this
  · have := h₂ g hg; rwa [h₀, norm_zero, add_zero] at this
  · obtain ⟨h₅, h₆, -, h₇⟩ := h₃ j hj
    rw [hlen] at h₅ h₆ h₇
    exact ⟨h₅, h₆, h₇⟩

end GibbsDepth
