import GibbsDepth.LinkedAmplitude
import GibbsDepth.OpenedRegular

/-!
# Regularity of the factors in the corridors, and the input of Proposition 10

The second pass cuts the replaced amplitude of `MeshAmplitude.lean` at the corridors of the edges between
opened disks. This file bounds the errors of all factors that appear there. It applies `exists_part_errors` of
`OpenedRegular.lean` with the lists of gates of `MeshLists.lean`.

**The conditions** are those of `OpenedRegular.lean`: `log s ≥ C₀ (1 + b)`, `t.Tight Cs`, and
`log m ≤ s ^ (1 / 8)` for the pitch `m` of the mesh. The constants depend only on the range `ρ₀`, on the ratio
`M` of the lengths and on `Cs`. There is no condition on the norms of the fields.

**Results** for an edge `e` with both ends not in `exc`.
* `exists_gateList_corridor`: the gates of the ratio at the corridor, those of the ratios at the outer edges
  of its bands, and all of them together are lists of gates near the two ends of the edge, with cones of
  radius `O(s)` and with costs `O(1 + b)` per unit length. `SeamScales.lineEnd_subset_ends` gives the end
  regions of the lines of the edge.
* `exists_cutRegular_corridor`: the factor `t.cRin H exc ξ e` in the corridor is regular at its two cut lines,
  `CutRegular`, for the Hamiltonian `(corridorHam h₁ h₂ H ξ).K` of the corridor. This is a hypothesis of the
  relative order at the corridor.
* `exists_corridor_close`: the input of `AmpCut.Bounds` for the cut at the corridor, that is the costs of the
  ratios, the hypothesis of the locality theorem for the list of all gates, and the bounds
  `RegularForm.CloseAfter` for the two sides of the isolated bands and for the corridor, after the
  similarities by all four lists. The regions `D` of the cut are arbitrary, up to the four conditions that fix
  the inside, the wide bands and the outer cuts.
* `exists_part_gate`: every part is a gate on its region, and its log cost is at most half the norm of its
  Hamiltonian, up to `e^{-s}`. `MeshRegular.norm_partHam_le` bounds this norm by the number of sites and by
  the norms of the fields.

`exists_gateList_left_boundary` completes the lists of `MeshLists.lean`: the left ratio `A.du H v` at the
boundary of an opened disk is a product of unitary gates near this disk.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Schedule Assembly OrientedBase LineLists

/-! ### The left ratio at the boundary of a disk -/

section
open MeshData SeamScales MeshRegular MeshLists MeshLocality

/-- **The left ratio at the boundary of an opened disk**, `A.du H v`, is a product of unitary gates near this
disk. This complements `exists_gateList_boundary` for the right ratio `A.dg H v`. -/
theorem exists_gateList_left_boundary (ρ₀ M Cs : ℕ) : ∃ κ : ℝ, 0 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A) {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {V : Finset (Vtx A.n)}, G.M = M →
      t.h₀ ≤ Cs * G.s → (∀ v ∈ V, v ∉ exc) → #V ≤ 2 → ∀ v ∈ V, ∃ N : List (Gate (Site L) q),
        N = (G.stepRule rapid_A).ratioList ((G.ops H).cut (A.dcut v)) (G.ops H) (A.dcut v) ∧
        gprod N = A.du H v ∧ (∀ g ∈ N, g.IsUnitary) ∧
        t.GateList exc ξ V N (1536 * M ^ 2 * G.s) (κ * (1 + b)) := by
  have hcp := cellPrice_nonneg ρ₀ M
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (endFactor M Cs * (seamCells (769 * M ^ 2) * 3) : ℕ) * cellPrice ρ₀ M :=
    ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  refine ⟨2 * κ, by positivity, ?_⟩
  intro L q _ b H G A t exc ξ V hM hh hV hV' v hv
  subst hM
  have hb := WeightedEvolution.strength_nonneg H
  have hflow := flowConst_nonneg
  have e : 768 * G.M ^ 2 * G.s + 768 * G.M ^ 2 * G.s = 1536 * G.M ^ 2 * G.s := by ring
  have hM' : margin G = 40000 * G.M ^ 2 * G.s := rfl
  set r := (G.stepRule (q := q) rapid_A).reach (A.dcut v) with hr
  have hr' : r.Sublist G.order := Layout.reach_sublist _ _
  have hU := MeshAmplitude.stepRule_isUnitary G q
  refine ⟨_, rfl, (GateRule.gprod_ratioList fun _ h => Ops.cut_of_notMem h).1, fun g hg => ?_, ?_⟩
  · -- all gates are unitary
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hg
      have h₁ := hU ((G.ops H).cut (A.dcut v)) Z (hr'.subset (List.mem_reverse.mp hZ))
      exact h₁.symm
    · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hg
      exact hU (G.ops H) Z (hr'.subset hZ)
  have hp : ∀ Z ∈ r, G.region 0 Z ⊆ nbhd ((A.termsAt exc ξ V).biUnion id) (769 * G.M ^ 2 * G.s) := fun Z hZ =>
    ((Layout.region_subset_zone hZ).trans (G.zone_subset (q := q) (C := A.dcut v)
      (fun Z hZ => lev_pos_of_mem_dcut hZ) rapid_A).1).trans
        (nbhd_mono (biUnion_subset_biUnion_of_subset_left _ (dcut_subset hv (hV v hv))) le_rfl)
  have ha : ∀ Z ∈ r, Scales.anchor Z ∈ G.region 0 Z := fun Z hZ => by
    rw [G.region_of_lt (G.mem_order.mp (hr'.subset hZ)).1, Scales.mem_ball, Site.dist_self]
    exact Nat.zero_le _
  have key : ∀ k : G.schedule.Ops q, t.GateList exc ξ V (r.map ((G.stepRule rapid_A).gate k))
      (768 * G.M ^ 2 * G.s) (κ * b) := fun k => by
    have h₄ := (G.tame_steps hr' (fewCells_termsAt (A := A) (exc := exc) (ξ := ξ) hV' (769 * G.M ^ 2))
      (fun Z hZ => hp Z hZ (ha Z hZ)) H (γ := A.gateSites exc ξ V) (fun Z hZ => (hp Z hZ).trans (by
        rw [gateSites, lineSites, nbhd_eq_thicken]
        exact thicken_mono Subset.rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))))
          0).withEnds
      (E' := t.ends ξ V) (T := margin G) (n := 97) (endRadius_le hh) (t.inBalls_ends ξ hV hV')
    refine (GateList.of_tame t hV' h₄ (fun Z hZ => ⟨_, ha Z hZ⟩)
      (fun Z hZ => (G.stepRule rapid_A).gate_supp _ Z (hr'.subset hZ)) fun Z hZ => ?_).mono ?_ (le_of_eq ?_)
    · exact (hU _ Z (hr'.subset hZ)).costLE (by positivity)
    · have h₅ : G.M ≤ G.M ^ 2 := Nat.le_self_pow (by norm_num) _
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) h₅)
    · rw [hκ, endFactor, cellPrice]; push_cast; ring
  have h₂ := (key ((G.ops H).cut (A.dcut v))).ratio (key (G.ops H)) (by rw [e, hM']; gcongr; norm_num)
  rw [e] at h₂
  rw [MeshLists.ratioList_eq]
  refine h₂.mono le_rfl ?_
  nlinarith

end

/-! ### Tools for the corridors -/

section
open MeshData SeamScales MeshRegular MeshLists MeshLocality

namespace MeshRegular

section Sizes
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L]

/-- A corridor with its bands has fewer than `m ^ 2` sites. -/
theorem card_edge_le (A : MeshData G) (e : Edg A.n) : #(A.corr e ∪ A.band e) ≤ A.m ^ 2 := by
  have h₁ := A.sizes
  have h₂ : #(A.corr e ∪ A.band e) ≤ #(range (A.m + 1) ×ˢ Icc (-(A.m : ℤ) / 1000) (A.m / 1000)) := by
    refine card_le_card_of_injOn (fun x => ((lon e.2 x - A.start (lon e.2 e.1)).valMinAbs.toNat, A.tr e x))
      (fun x hx => ?_) fun x hx y hy h => ?_
    · obtain ⟨h₃, h₄, -⟩ := tr_le_of_mem (mem_coe.mp hx)
      have h₅ := disp_of_col h₃
      have h₆ := (len_bounds (A := A) (lon e.2 e.1)).2
      exact mem_coe.mpr (mem_product.mpr ⟨mem_range.mpr (by dsimp only; omega),
        mem_Icc.mpr (by dsimp only; omega)⟩)
    · have h₃ := disp_of_col (tr_le_of_mem (mem_coe.mp hx)).1
      have h₄ := disp_of_col (tr_le_of_mem (mem_coe.mp hy)).1
      obtain ⟨h₅, h₆⟩ := Prod.ext_iff.mp h
      dsimp only at h₅ h₆
      have h₇ : (lon e.2 x - A.start (lon e.2 e.1)).valMinAbs =
        (lon e.2 y - A.start (lon e.2 e.1)).valMinAbs := by
        omega
      exact CorridorChambers.ext_edge (sub_left_injective (ZMod.injective_valMinAbs h₇)) h₆
  rw [card_product, card_range, Int.card_Icc] at h₂
  calc #(A.corr e ∪ A.band e) ≤ (2 * A.m) * (A.m / 2) := h₂.trans (Nat.mul_le_mul (by omega) (by omega))
    _ = A.m * (2 * (A.m / 2)) := by ring
    _ ≤ A.m * A.m := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_two _).symm

/-- A corridor with its bands meets only the two disks at the ends of the edge. -/
theorem disjoint_disk_of_subset {A : MeshData G} {e : Edg A.n} {X : Finset (Site L)}
    (hX : X ⊆ A.corr e ∪ A.band e) {v : Vtx A.n} (hv : v ∉ ({e.1, tip e} : Finset (Vtx A.n))) :
    Disjoint X (A.dsk v).disk := by
  rw [mem_insert, mem_singleton, not_or] at hv
  exact ((disjoint_corr_rim hv.1 hv.2 (Nat.zero_le _)).mono_left hX).mono_right subset_union_right

end Sizes

section Forms
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {B : Finset (Site L) → Prop}
  [DecidablePred B] {X : Finset (Site L)} {N : List (Gate (Site L) q)} {ε : ℝ}

/-- The six errors of a part give the bounds for its regular form. -/
theorem closeAfter_ofSeams (hX : ∀ c ∈ (t.seams exc ξ).full.atoms, (t.ops exc ξ H).keep B c ≠ 0 → c ⊆ X)
    (h : ∀ Y ∈ [(G.work H).fullE (t.seams exc ξ) G.tiltRule ((t.ops exc ξ H).keep B),
      (G.work H).fullEinv (t.seams exc ξ) G.tiltRule ((t.ops exc ξ H).keep B),
      ((G.work H).fullE (t.seams exc ξ) G.tiltRule ((t.ops exc ξ H).keep B))ᴴ,
      ((G.work H).fullEinv (t.seams exc ξ) G.tiltRule ((t.ops exc ξ H).keep B))ᴴ,
      (G.work H).fullZ (t.seams exc ξ) ((t.ops exc ξ H).keep B),
      ((G.work H).fullZ (t.seams exc ξ) ((t.ops exc ξ H).keep B))ᴴ], ‖ginv N * (Y - 1) * gprod N‖ ≤ ε) :
    (RegularForm.ofSeams (P := G.work H) (T := t.seams exc ξ) (R₀ := G.tiltRule) ((t.fits exc ξ H).keep B)
      hX).CloseAfter N ε := fun Y hY => by
  refine h Y ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hY ⊢
  rcases hY with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr h))))

end Forms

end MeshRegular

end

/-! ### The ratios at a corridor -/

section
open MeshData SeamScales MeshRegular MeshLists MeshLocality

/-- The end regions of the lines of an edge belong to the end regions of the lists of gates at this edge. -/
theorem SeamScales.lineEnd_subset_ends {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G}
    (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) {e : Edg A.n} {v : Vtx A.n} {l : Fin 4 × Fin 6}
    (h : edgeAt v l.1 = e) :
    ∃ j, t.lineEnd ξ v l ⊆ t.ends ξ {e.1, tip e} j := by
  refine ⟨(v, l), (ends_of_mem ?_).symm.subset⟩
  rcases edgeAt_spec v l.1 with ⟨h₁, -⟩ | ⟨h₁, -⟩
  · rw [← h, h₁]; exact mem_insert_self _ _
  · rw [← h, h₁]; exact mem_insert_of_mem (mem_singleton_self _)

/-- **The gates of the ratios at a corridor**, for the cut at the corridor and for the cuts at the outer edges
of its bands. All of them are lists of gates near the two ends of the edge. -/
theorem exists_gateList_corridor (ρ₀ M Cs : ℕ) : ∃ C₀ κ : ℝ, 1 ≤ C₀ ∧ 0 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A) {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {e : Edg A.n}, G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → t.h₀ ≤ Cs * G.s → e.1 ∉ exc → tip e ∉ exc →
        t.GateList exc ξ {e.1, tip e} ((t.rightRule exc ξ).ratioList ((t.ops exc ξ H).cut (A.ecut exc ξ e))
          (t.ops exc ξ H) (A.ecut exc ξ e)) (4608 * M ^ 2 * G.s) (κ * (1 + b)) ∧
        ∀ D : CutRegions (t.leftRule exc ξ) (t.rightRule exc ξ) (t.ops exc ξ H) (A.ecut exc ξ e),
          D.Cout = A.pcutOut exc ξ e → D.Cinn = A.pcutIn exc ξ e →
            t.GateList exc ξ {e.1, tip e} D.gates (4608 * M ^ 2 * G.s) (κ * (1 + b)) ∧
            t.GateList exc ξ {e.1, tip e} D.edgeGates (9216 * M ^ 2 * G.s) (κ * (1 + b)) ∧
            t.GateList exc ξ {e.1, tip e} D.allGates (13824 * M ^ 2 * G.s) (κ * (1 + b)) := by
  obtain ⟨C₀, κ, hC₀, hκ, h₁⟩ := exists_gateList_lines ρ₀ M Cs
  refine ⟨C₀, 3 * κ, hC₀, by positivity, ?_⟩
  intro L q _ b H G A t exc ξ e hM hs hh he he'
  have hb := WeightedEvolution.strength_nonneg H
  have hκb : 0 ≤ κ * (1 + b) := by positivity
  have hM' : margin G = 40000 * M ^ 2 * G.s := by rw [margin, hM]
  have e₁ : 4608 * M ^ 2 * G.s + 4608 * M ^ 2 * G.s = 9216 * M ^ 2 * G.s := by ring
  have e₂ : 9216 * M ^ 2 * G.s + 4608 * M ^ 2 * G.s = 13824 * M ^ 2 * G.s := by ring
  -- the ratio for a cut along two of the lines, after the deletion of further terms
  have key : ∀ (i j : Fin 6) (C' : Finset (Finset (Site L))), t.GateList exc ξ {e.1, tip e}
      ((t.rightRule exc ξ).ratioList (((t.ops exc ξ H).cut C').cut (A.lcut exc ξ e i ∪ A.lcut exc ξ e j))
        ((t.ops exc ξ H).cut C') (A.lcut exc ξ e i ∪ A.lcut exc ξ e j)) (4608 * M ^ 2 * G.s) (κ * (1 + b)) :=
    fun i j C' => by
      rw [Ops.cut_cut]
      exact h₁ H t hM hs hh he he' (fun Z hZ => (mem_union.mp hZ).elim (fun h => ⟨i, h⟩) fun h => ⟨j, h⟩)
        (fun Z => Z ∉ A.lcut exc ξ e i ∪ A.lcut exc ξ e j ∪ C') fun Z => Z ∉ C'
  have k₁ := key 1 4 ∅
  rw [Ops.cut_empty] at k₁
  refine ⟨k₁.mono le_rfl (by linarith), fun D ho hi => ?_⟩
  have k₂ : t.GateList exc ξ {e.1, tip e} D.gatesOut (4608 * M ^ 2 * G.s) (κ * (1 + b)) := by
    rw [CutRegions.gatesOut, ho]; exact key 0 5 _
  have k₃ : t.GateList exc ξ {e.1, tip e} D.gatesInn (4608 * M ^ 2 * G.s) (κ * (1 + b)) := by
    rw [CutRegions.gatesInn, hi]; exact key 2 3 _
  have k₄ := k₂.append k₃ (by rw [e₁, hM']; gcongr; norm_num)
  rw [e₁] at k₄
  have k₅ := k₄.append k₁ (by rw [e₂, hM']; gcongr; norm_num)
  rw [e₂] at k₅
  exact ⟨k₁.mono le_rfl (by linarith), k₄.mono le_rfl (by linarith), k₅.mono le_rfl (by linarith)⟩

/-! ### The corridor factors -/

/-- **The factor in a corridor is regular at its two cut lines**, Eq. (249) for the second cuts. The amplitude
`t.cRin H exc ξ e` is `U e^{-K/2} E` with a unitary `U` and an error `E`, both on the corridor, where `K` is
the Hamiltonian of the corridor: the kept terms in the corridor minus the fields in it. The error is
`e^{-c s log s}`, also after the similarity by any gate `g` with the matrix `t.cg H exc ξ e`, the ratio at the
two cut lines. The openings and the fields are arbitrary. -/
theorem exists_cutRegular_corridor (ρ₀ M Cs : ℕ) : ∃ C₀ c : ℝ, 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A), G.M = M → C₀ * (1 + b) ≤ Real.log G.s → t.Tight Cs →
        Real.log A.m ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) → ∀ {exc : Finset (Vtx A.n)} (ξ : ∀ v, Cfg (A.dsk v) q)
          {e : Edg A.n} (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) {g : Gate (Site L) q}, g.op = t.cg H exc ξ e →
            CutRegular (A.corr e) g (corridorHam h₁ h₂ H ξ).K (Real.exp (-(c * (G.s * Real.log G.s))))
              (t.cRin H exc ξ e) := by
  obtain ⟨C₁, κ, hC₁, hκ, h₁⟩ := exists_gateList_corridor ρ₀ M Cs
  obtain ⟨C₂, c, hC₂, hc, h₂⟩ := exists_part_errors ρ₀ M Cs hκ
  refine ⟨C₁ + C₂, c, by linarith, hc, ?_⟩
  intro L q _ b H G A t hM hs ht hm exc ξ e he he' g hg
  have hb := WeightedEvolution.strength_nonneg H
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s := (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s := (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs
  have hV := ends_notMem he he'
  have hV' : #({e.1, tip e} : Finset (Vtx A.n)) ≤ 2 := card_le_two
  have hB : ∀ Z, A.kop H exc ξ Z ≠ 0 → (Z.Nonempty ∧ Z ⊆ A.corr e) → Z ⊆ A.corr e := fun _ _ h => h.2
  have hX : ∀ v ∉ exc, v ∉ ({e.1, tip e} : Finset (Vtx A.n)) → Disjoint (A.corr e) (A.dsk v).disk :=
    fun v _ hv => disjoint_disk_of_subset subset_union_left hv
  have hc' : #(A.corr e) ≤ A.m ^ 2 := (card_le_card subset_union_left).trans (card_edge_le A e)
  have h₃ := (h₁ H t (ξ := ξ) hM hs₁ ht.h₀_le he he').1
  have h₄ := cutRegular_part t H exc ξ hB (g := g) (N := (t.rightRule exc ξ).ratioList
    ((t.ops exc ξ H).cut (A.ecut exc ξ e)) (t.ops exc ξ H) (A.ecut exc ξ e))
    (hg.trans (GateRule.gprod_ratioList fun _ h => Ops.cut_of_notMem h).1.symm)
    (ε := Real.exp (-(c * (G.s * Real.log G.s)))) fun m hm' => by
      rcases List.mem_cons.mp hm' with rfl | hm'
      · exact h₂ H t hM hs₂ ht hm hV hV' hB hX hc' (GateList.nil t _ ξ _) (Nat.zero_le _)
          (by positivity) _ (by simp)
      · obtain rfl := List.mem_singleton.mp hm'
        exact h₂ H t hM hs₂ ht hm hV hV' hB hX hc' h₃ (by gcongr; norm_num) le_rfl _ (by simp)
  rw [← corridorHam_K he he' H ξ] at h₄
  exact h₄

/-! ### The bands of a corridor, after further cuts -/

/-- **The estimates for the linked operations at a corridor**, the input of `AmpCut.Bounds` in
`LinkedAmplitude.lean`. Let `D` be the regions of the cut at the corridor of the edge `e`, with the cuts
`A.pcutOut` and `A.pcutIn` at the outer edges of the wide bands. Let `N` be one of the lists of gates for the
ratios: the empty list, the gates at the cut, the gates at the outer edges, or all of them.
* The ratio at the cut and the ratio at the outer edges cost at most `κ (1 + b) m`.
* The list of all gates satisfies the hypothesis of the locality theorem.
* After the similarity by `N` the errors of the three regular forms are at most `e^{-c s log s}`: those of the
  two sides of the isolated wide bands and those of the whole corridor. -/
theorem exists_corridor_close (ρ₀ M Cs : ℕ) : ∃ C₀ κ c : ℝ, 1 ≤ C₀ ∧ 1 ≤ κ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A), G.M = M → C₀ * (1 + b) ≤ Real.log G.s → t.Tight Cs →
        Real.log A.m ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) → ∀ {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q}
          {e : Edg A.n}, e.1 ∉ exc → tip e ∉ exc →
          ∀ D : CutRegions (t.leftRule exc ξ) (t.rightRule exc ξ) (t.ops exc ξ H) (A.ecut exc ξ e),
            D.N = A.corr e → D.P ⊆ A.corrP e → D.Cout = A.pcutOut exc ξ e → D.Cinn = A.pcutIn exc ξ e →
            (Gate.ofList D.gates).CostLE (κ * (1 + b) * A.m) ∧
            (Gate.ofList D.edgeGates).CostLE (κ * (1 + b) * A.m) ∧
            t.LineGates exc ξ (A.curvesAt {e.1, tip e}) (A.linesAt {e.1, tip e}) (t.ends ξ {e.1, tip e})
              D.allGates (770 * M ^ 2) 48 48 (40000 * M ^ 2) Cs κ b ∧
            ∀ N ∈ [[], D.gates, D.edgeGates, D.allGates],
              (AmpCut.ofSeams (P := G.work H) (T := t.seams exc ξ) (R₀ := G.tiltRule) (t.fits exc ξ H)
                D).formOut.CloseAfter N (Real.exp (-(c * (G.s * Real.log G.s)))) ∧
              (AmpCut.ofSeams (P := G.work H) (T := t.seams exc ξ) (R₀ := G.tiltRule) (t.fits exc ξ H)
                D).formInn.CloseAfter N (Real.exp (-(c * (G.s * Real.log G.s)))) ∧
              (AmpCut.ofSeams (P := G.work H) (T := t.seams exc ξ) (R₀ := G.tiltRule) (t.fits exc ξ H)
                D).form.CloseAfter N (Real.exp (-(c * (G.s * Real.log G.s)))) := by
  obtain ⟨C₁, κ, hC₁, hκ, h₁⟩ := exists_gateList_corridor ρ₀ M Cs
  obtain ⟨C₂, c, hC₂, hc, h₂⟩ := exists_part_errors ρ₀ M Cs hκ
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = cellConst ρ₀ (770 * M ^ 2) 48 48 (40000 * M ^ 2) Cs (10 * κ + 1) := ⟨_, rfl⟩
  have p₃ := abs_nonneg C₃
  refine ⟨C₁ + C₂ + |C₃|, 10 * κ + 1, c, by linarith, by linarith, hc, ?_⟩
  intro L q _ b H G A t hM hs ht hm exc ξ e he he' D hN hP ho hi
  subst hM
  have hb := WeightedEvolution.strength_nonneg H
  have hs' : ∀ {C : ℝ}, C ≤ C₁ + C₂ + |C₃| → C * (1 + b) ≤ Real.log G.s := fun h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  have hs₁ := hs' (C := C₁) (by linarith)
  have hs₂ := hs' (C := C₂) (by linarith)
  have hs₃ := hs' (C := C₃) (by linarith [le_abs_self C₃])
  rw [hC₃] at hs₃
  have hV := ends_notMem he he'
  have hV' : #({e.1, tip e} : Finset (Vtx A.n)) ≤ 2 := card_le_two
  obtain ⟨g₁, g₂, g₃⟩ := (h₁ H t (ξ := ξ) rfl hs₁ ht.h₀_le he he').2 D ho hi
  have hκb : κ * (1 + b) ≤ (10 * κ + 1) * (1 + b) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hcost : 10 * (κ * (1 + b)) * A.m ≤ (10 * κ + 1) * (1 + b) * A.m := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    linarith
  -- the errors of a part inside of the corridor and its bands
  have key : ∀ (B : Finset (Site L) → Prop) [DecidablePred B] {X : Finset (Site L)}
      (hB : ∀ Z ∈ (t.seams exc ξ).full.atoms, (t.ops exc ξ H).keep B Z ≠ 0 → Z ⊆ X), X ⊆ A.corr e ∪ A.band e →
      ∀ N ∈ [[], D.gates, D.edgeGates, D.allGates], (RegularForm.ofSeams (P := G.work H) (T := t.seams exc ξ)
        (R₀ := G.tiltRule) ((t.fits exc ξ H).keep B) hB).CloseAfter N
          (Real.exp (-(c * (G.s * Real.log G.s)))) :=
    fun B _ X hB hX N hN => by
      have hB' : ∀ Z, A.kop H exc ξ Z ≠ 0 → B Z → Z ⊆ X := fun Z h0 h => hB Z (mem_atoms_of_ne h0) (by
        rw [Ops.keep_of_pos h]; exact h0)
      have k := fun {m : List (Gate (Site L) q)} {R : ℕ} {K : ℝ} =>
        h₂ H t (ξ := ξ) (m := m) (R := R) (K := K) rfl hs₂ ht hm hV hV' hB'
          (fun v _ hv => disjoint_disk_of_subset hX hv) ((card_le_card hX).trans (card_edge_le A e))
      refine closeAfter_ofSeams hB ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
      rcases hN with rfl | rfl | rfl | rfl
      · exact k (GateList.nil t _ ξ _) (Nat.zero_le _) (by positivity)
      · exact k g₁ (by gcongr; norm_num) le_rfl
      · exact k g₂ (by gcongr; norm_num) le_rfl
      · exact k g₃ (by gcongr; norm_num) le_rfl
  have hP' : D.P ⊆ A.corr e ∪ A.band e := (hP.trans (A.corrP₀_subset e).2).trans subset_union_right
  refine ⟨g₁.costLE.mono hcost, g₂.costLE.mono hcost,
    g₃.lineGates ht (by linarith) hs₃ hV' ?_ hκb, fun N hN' => ?_⟩
  · rw [margin]; gcongr; norm_num
  · exact ⟨key _ D.bandOut_supp (sdiff_subset.trans hP') N hN',
      key _ D.bandInn_supp (inter_subset_left.trans hP') N hN',
      key _ D.inner_supp (hN.subset.trans subset_union_left) N hN'⟩

end

/-! ### The costs of the factors -/

section
open MeshData SeamScales MeshRegular MeshLists MeshLocality

namespace MeshRegular

/-- The Gibbs root of a Hamiltonian on `X` as a gate. -/
theorem exists_rootGate {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {X : Finset V} {K : Op V q}
    (hK : SupportedOn X K) : ∃ g : Gate V q, g.supp = X ∧ g.op = gibbsRoot K ∧ g.CostLE (‖K‖ / 2) := by
  have h : ∀ K : Op V q, ‖gibbsRoot K‖ ≤ Real.exp (‖K‖ / 2) := fun K => by
    refine (Restoration.norm_exp_le_exp _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, show ‖(-(1 / 2) : ℂ)‖ = 1 / 2 by norm_num]
    exact le_of_eq (by ring)
  have h₁ : gibbsRoot K * gibbsRoot (-K) = 1 := by
    have h₂ : Commute ((-(1 / 2) : ℂ) • K) (-((-(1 / 2) : ℂ) • K)) := (Commute.refl _).neg_right
    rw [gibbsRoot, gibbsRoot, smul_neg, ← Matrix.exp_add_of_commute _ _ h₂, add_neg_cancel,
      NormedSpace.exp_zero]
  refine ⟨Gate.ofMulEqOne X _ _ (OrderOnSpins.supportedOn_gibbsRoot hK) h₁, rfl, rfl, h K, ?_⟩
  have h₃ := h (-K)
  rwa [norm_neg] at h₃

/-- **The norm of the Hamiltonian of a part.** The ordinary terms contribute at most `b` for every site of the
region, and the fields contribute their norms. -/
theorem norm_partHam_le {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ}
    (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)
    {B : Finset (Site L) → Prop} [DecidablePred B] {X : Finset (Site L)}
    (hB : ∀ Z, A.kop H exc ξ Z ≠ 0 → B Z → Z.Nonempty ∧ Z ⊆ X) :
    ‖partHam H exc ξ B‖ ≤ #X * b + ∑ v ∈ excᶜ, ∑ a with B ((A.dsk v).fld (ξ v).σ a), ‖(ξ v).P a‖ := by
  classical
  rw [partHam]
  refine (norm_sub_le _ _).trans
    (add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun v _ => norm_sum_le _ _)))
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_filter_of_ne (p := fun Z => H.term Z ≠ 0) fun Z _ h h' => h (by rw [h', norm_zero])]
  refine CorridorChambers.sum_norm_term_le H fun Z hZ => ?_
  obtain ⟨h₁, h₄⟩ := mem_filter.mp hZ
  obtain ⟨h₂, h₃⟩ := (mem_filter.mp h₁).2
  obtain ⟨h₅, h₆⟩ := hB Z (by rwa [kop_of_kept (H.range Z h₄) h₃]) h₂
  rwa [inter_eq_left.mpr h₆]

end MeshRegular

/-- **The factors as gates.** A part of the replaced amplitude, with all nonzero atoms in a region `X` that
meets at most two opened disks, is a gate on `X`. Its log cost is at most half the norm of its Hamiltonian, up
to `e^{-s}`. See `MeshRegular.norm_partHam_le` for the norm of the Hamiltonian. -/
theorem exists_part_gate (ρ₀ M Cs : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A) {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {V : Finset (Vtx A.n)}, G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → t.Tight Cs → Real.log A.m ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) →
      (∀ v ∈ V, v ∉ exc) → #V ≤ 2 → ∀ {B : Finset (Site L) → Prop} [DecidablePred B] {X : Finset (Site L)},
        (∀ Z, A.kop H exc ξ Z ≠ 0 → B Z → Z ⊆ X) → (∀ v ∉ exc, v ∉ V → Disjoint X (A.dsk v).disk) →
        #X ≤ A.m ^ 2 → ∃ F : Gate (Site L) q, F.supp = X ∧ F.op = t.part H exc ξ B ∧
          F.CostLE (‖partHam H exc ξ B‖ / 2 + Real.exp (-G.s)) := by
  obtain ⟨C₂, c, hC₂, hc, h₂⟩ := exists_part_errors ρ₀ M Cs le_rfl
  have p : 0 ≤ 1 / c := by positivity
  refine ⟨C₂ + 1 / c, by linarith, ?_⟩
  intro L q _ b H G A t exc ξ V hM hs ht hm hV hV' B _ X hB hX hXm
  have hb := WeightedEvolution.strength_nonneg H
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s := (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs
  have hs₃ : 1 / c ≤ Real.log G.s := (le_mul_of_one_le_right p (by linarith)).trans
    ((mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs)
  have h₃ := fun Y hY => (h₂ H t hM hs₂ ht hm hV hV' hB hX hXm (GateList.nil t exc ξ V) (Nat.zero_le _)
    (by simp) Y hY).trans (exp_rate_le (Nat.cast_nonneg _) (by rwa [div_le_iff₀' hc] at hs₃))
  simp only [ginv_nil, gprod_nil, Matrix.one_mul, Matrix.mul_one] at h₃
  obtain ⟨h₄, h₅, h₆, -⟩ := t.part_regular H exc ξ hB
  have hK : SupportedOn X (partHam H exc ξ B) := by
    rw [← t.keep_K_eq H exc ξ B]
    exact Ops.supportedOn_sum fun Z _ h0 => hB Z (kop_of_keep_ne h0).2.1 (kop_of_keep_ne h0).1
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_rootGate hK
  set E := (G.work H).fullE (t.seams exc ξ) G.tiltRule ((t.ops exc ξ H).keep B) with hE
  set Ei := (G.work H).fullEinv (t.seams exc ξ) G.tiltRule ((t.ops exc ξ H).keep B) with hEi
  have hEE : E * Ei = 1 := Patchwork.fullE_mul_fullEinv
  have hEc : (Gate.ofMulEqOne X E Ei h₆ hEE).CostLE (Real.exp (-G.s)) :=
    ⟨LinkedAmplitude.norm_le_exp_of_sub_one (h₃ E (by simp)),
      LinkedAmplitude.norm_le_exp_of_sub_one (h₃ Ei (by simp))⟩
  have hU := Patchwork.fullZ_mem_unitary (P := G.work H) (T := t.seams exc ξ) (k := (t.ops exc ξ H).keep B)
  refine ⟨((Gate.ofUnitary X _ h₅ hU).mul g).mul (Gate.ofMulEqOne X E Ei h₆ hEE), ?_, ?_, ?_⟩
  · change (X ∪ g.supp) ∪ X = X
    rw [hg₁, union_self, union_self]
  · change _ * g.op * E = _
    rw [hg₂, h₄]; rfl
  · have h₇ := (((Gate.isUnitary_ofUnitary X _ h₅ hU).costLE le_rfl).mul hg₃).mul hEc
    rwa [zero_add] at h₇

end

end GibbsDepth
