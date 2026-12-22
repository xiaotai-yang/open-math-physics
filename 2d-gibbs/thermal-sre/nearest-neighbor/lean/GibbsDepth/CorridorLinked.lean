import GibbsDepth.CorridorLinkedAux
import GibbsDepth.MeshRegular

/-!
# The second pass: Proposition 10 for the cuts at all corridors

The amplitude `t.mamp exc ξ H` with opened disks is cut at the corridors of all tested edges, those without an
end in `exc`. The exact identity is `SeamScales.corridor_cut` in `MeshAmplitude.lean`. This file writes the
cuts as a `CutFamily` with the index type `Tested exc`. It proves Proposition 10 for all of them, and the
condition for the insertion of their insides. In contrast to the first pass the amplitude has seams, and the
fields of the opened disks are large terms.

**The regions.** The inside of the cut at the edge `e` is the corridor `A.corr e`, and the deleted terms are
`A.ecut exc ξ e`. The narrow bands `A.corrP₀ e` lie about the two cut lines, the wide bands `A.corrP e`
between the lines `0`, `2` and `3`, `5` of the edge, and all gates act in the bands `A.band e`.
* `SeamScales.corridorRegions`: the data `CutRegions` of one corridor. `SeamScales.corridorCuts`: the family
  `CutFamily` of all tested corridors. Its ratios and factors are `t.cu`, `t.cg`, `t.cRO` and `t.cRin`, see
  `corridorCuts_u` to `corridorCuts_Rin`.
* `SeamScales.corridorCut`: the resulting `LinkedCut` for one corridor. By `corridorCut_Q` its outside weight
  is the weight `cutWeight` of `OrderOnSpins.lean`, for every gate equal to the ratio `t.cg H exc ξ e`.

**The lengths.** Let `s = G.s` be the size of the cells and `m = A.m` the pitch of the mesh. The conditions
are `t.Tight Cs` from `MeshLocality.lean` and `A.CorridorScale`, that is `s D ≤ r` and `log m ≤ s ^ (1 / 8)`.
The lengths of `MeshScales.lean` have both properties for `log s ≥ C (1 + b)`, by `exists_tight_of_lengths`
and `LengthConsts.exists_corridorScale`.

**The estimates.** The time is `s ^ (1 / 4)`.
* `SeamScales.CorridorInput`: the analytic input for one corridor. The ratios have log cost `O((1 + b) m)`,
  the errors of the three regular forms are at most `e^{-s}` after the similarities by the ratios, and the
  terms across the edges of the narrow bands have locality data. `CorridorLinked.exists_input` proves this for
  all corridors. The costs and the errors come from `exists_corridor_close` in `MeshRegular.lean`.
* `CorridorLinked.quiet_of_lineGates`: the locality data. A term across an edge of the narrow bands lies near
  the end of its line in an opened disk, or it is far from all fields. The region of its evolution lies in a
  strip about its line that misses all gates.
* `CorridorLinked.bounds_of_input`: the hypothesis `AmpCut.Bounds`.

**The results.**
* `SeamScales.exists_corridor_linked`: Proposition 10 for all tested corridors at once. The fields have norms
  at most `r ^ p` with any exponent `p`. The error is `e^{-s ^ (1 / 5)}`, which is smaller than every power of
  `m` by `exp_root_le_pow`, and the physical operations have log cost at most `m ^ (p + 4)`.
* `SeamScales.exists_corridor_fresh`: the condition `CutPass.Fresh` without temporary and mixed sites. The
  density of the inside is small by Lemma 15 for the sites in the middle of the corridor.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth
open Schedule Assembly OrientedBase

/-! ### The cuts at all tested corridors -/

namespace SeamScales
open MeshData DiskData MeshAmplitude

section Defs
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} (t : SeamScales A) {b : ℝ}
  (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)

/-- **The regions of the cut at the corridor of the edge `e`.** The inside is the corridor. The narrow bands
lie about the two cut lines, the wide bands between the lines `0`, `2` and `3`, `5`, and the region `W`
consists of the bands of the edge. -/
def corridorRegions (e : Tested exc) :
    CutRegions (t.leftRule exc ξ) (t.rightRule exc ξ) (t.ops exc ξ H) (A.ecut exc ξ e.1) :=
  have hz := t.zone_ecut ξ e.2.1 e.2.2
  have hs := t.lineZone_union_subset ξ e.1
  have hr := disjoint_union_left.mp (t.disjoint_ecut_root ξ e.1 (exc := exc))
  have hr' := disjoint_union_left.mp hr.2
  { N := A.corr e.1
    P₀ := A.corrP₀ e.1
    P := A.corrP e.1
    W := A.band e.1
    Cout := A.pcutOut exc ξ e.1
    Cinn := A.pcutIn exc ξ e.1
    X := A.xcut exc ξ e.1
    narrow_subset := (A.corrP₀_subset e.1).1
    band_subset := (A.corrP₀_subset e.1).2
    root := hr.1
    root_out := hr'.1
    root_inn := hr'.2
    side := fun Z _ h h0 => (corridor_regions e.2.1 e.2.2 h0).1 h
    band := fun Z _ _ h h' h0 => (corridor_regions e.2.1 e.2.2 h0).2.1 h h'
    narrow := fun Z _ _ _ _ h h0 _ => (corridor_regions e.2.1 e.2.2 h0).2.2 h
    zone_left := (hz _ (by simp)).1.trans (t.lineZone_subset_band ξ e.1)
    zone_right := (hz _ (by simp)).1.trans hs.1
    zone_left_out := ((hz _ (by simp)).2.1.trans hs.2.1).trans
      (sdiff_subset_sdiff Subset.rfl subset_union_right)
    zone_right_out := (hz _ (by simp)).2.1.trans hs.2.1
    zone_left_inn := (hz _ (by simp)).2.2.trans hs.2.2
    zone_right_inn := (hz _ (by simp)).2.2.trans hs.2.2
    reach_left := (t.notMem_reach_ecut ξ e.2.1 e.2.2 e.2.1 e.2.2 _ (by simp)).2.1
    reach_right := (t.notMem_reach_ecut ξ e.2.1 e.2.2 e.2.1 e.2.2 _ (by simp)).2.1 }

/-- **The cuts at all tested corridors** of the amplitude `t.mamp exc ξ H` with opened disks. The regular
forms of Eq. (249) are those of an amplitude with seams. -/
def corridorCuts : CutFamily (t.leftRule exc ξ) (t.rightRule exc ξ) (t.ops exc ξ H)
    (fun e : Tested exc => A.ecut exc ξ e.1) where
  cut e := AmpCut.ofSeams (P := G.work H) (T := t.seams exc ξ) (R₀ := G.tiltRule) (t.fits exc ξ H)
    (t.corridorRegions H exc ξ e)
  nonempty Z hZ := by
    rcases Seams.mem_full_order.mp hZ with h | h
    · exact G.nonempty_of_lev_pos (G.mem_order.mp h.1).1
    · exact G.nonempty_of_lev_pos (G.mem_order.mp (mem_seams.mp h).1).1
  disjoint e e' h := (disjoint_corr fun h' => h (Subtype.ext h')).mono (union_comm _ _).le
    (union_comm _ _).le

/-- **The data of Proposition 10 for the corridor `e`**, for the amplitude after all cuts. -/
abbrev corridorCut [NeZero q] (e : Tested exc) : LinkedCut (Site L) q :=
  (t.corridorCuts H exc ξ).linkedCut (t.leftRule_isUnitary exc ξ) e

end Defs

section Basic
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} (t : SeamScales A) {b : ℝ}
  (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q) (e : Tested exc)

theorem corridorCuts_N : ((t.corridorCuts H exc ξ).cut e).N = A.corr e.1 := rfl

theorem corridorCuts_P₀ : ((t.corridorCuts H exc ξ).cut e).P₀ = A.corrP₀ e.1 := rfl

theorem corridorCuts_P : ((t.corridorCuts H exc ξ).cut e).P = A.corrP e.1 := rfl

theorem corridorCuts_W : ((t.corridorCuts H exc ξ).cut e).W = A.band e.1 := rfl

/-- The ratios of the family are those of the exact identity `corridor_cut`. -/
theorem corridorCuts_u : (t.corridorCuts H exc ξ).u = fun e => t.cu H exc ξ e.1 := rfl

theorem corridorCuts_g : (t.corridorCuts H exc ξ).g = fun e => t.cg H exc ξ e.1 := rfl

/-- The outside factor of the family is that of `corridor_cut`. -/
theorem corridorCuts_RO : (t.corridorCuts H exc ξ).RO = t.cRO H exc ξ := by
  refine part_congr fun Z _ => ⟨fun h => h.2, fun h => ⟨fun h' => ?_, h⟩⟩
  obtain ⟨e, -, h'⟩ := mem_biUnion.mp h'
  exact (CorridorLinked.straddles_of_mem_ecut e.2.1 e.2.2 h').1 (h e)

/-- The inside factors of the family are those of `corridor_cut`. -/
theorem corridorCuts_Rin : (t.corridorCuts H exc ξ).Rin = fun e => t.cRin H exc ξ e.1 := funext fun e => by
  refine part_congr fun Z hZ => ⟨fun h => ?_, fun h =>
    ⟨fun h' => (CorridorLinked.straddles_of_mem_ecut e.2.1 e.2.2 h').2 h.2, ?_⟩⟩
  · obtain ⟨x, hx, -⟩ := not_disjoint_iff.mp h.2
    exact ⟨⟨x, hx⟩, ((corridor_regions e.2.1 e.2.2 hZ).1 h.1).resolve_right h.2⟩
  · obtain ⟨⟨x, hx⟩, h₂⟩ := h
    exact not_disjoint_iff.mpr ⟨x, hx, h₂ hx⟩

theorem corridorCut_G [NeZero q] : (t.corridorCut H exc ξ e).G.op = t.cg H exc ξ e.1 :=
  CutFamily.linkedCut_G _ _ e

theorem corridorCut_R [NeZero q] : (t.corridorCut H exc ξ e).R =
    t.cRO H exc ξ * cprod univ fun e : Tested exc => t.cRin H exc ξ e.1 := by
  rw [CutFamily.linkedCut_R, corridorCuts_RO, corridorCuts_Rin]

/-- **The outside weight** of the corridor `e` in the notation of `OrderOnSpins.lean`. The gate `Γ` can be any
gate that is equal to the ratio. By `CutFamily.linkedCut_Q` this is the weight in `CutFamily.order`. -/
theorem corridorCut_Q [NeZero q] {Γ : Gate (Site L) q} (hΓ : Γ.op = t.cg H exc ξ e.1) :
    (t.corridorCut H exc ξ e).Q = cutWeight (A.corr e.1) Γ (t.cRin H exc ξ e.1) := by
  set D := ((t.corridorCuts H exc ξ).cut e).linkedCut (t.leftRule_isUnitary exc ξ) with hD
  have h₁ : D.M = t.cRin H exc ξ e.1 := congrFun (t.corridorCuts_Rin H exc ξ) e
  have h₂ : D.G.op = t.cg H exc ξ e.1 := AmpCut.linkedCut_G _ _
  have h₃ : D.Q = cutWeight (A.corr e.1) D.G D.M := (cutWeight_eq D.trace_M D.supp_M).symm
  rw [CutFamily.linkedCut_Q, ← hD, h₃, h₁, cutWeight, cutWeight, h₂, hΓ]

end Basic

end SeamScales

/-! ### The conditions on the lengths -/

/-- **The conditions on the lengths for the second pass.** The radius `r` of the disks is much larger than the
width `D` of the bands around the disks, and `log m ≤ s ^ (1 / 8)` for the pitch `m` of the mesh. The lengths
of `MeshScales.lean` have these properties, see `LengthConsts.exists_corridorScale`. -/
structure MeshData.CorridorScale {L ρ₀ : ℕ} {G : Scales L ρ₀} (A : MeshData G) : Prop where
  radius_ge : G.s * A.D ≤ A.r
  log_mesh_le : Real.log A.m ≤ (G.s : ℝ) ^ (1 / 8 : ℝ)

/-- **The lengths of the mesh satisfy the conditions of the second pass**: the hypothesis `CorridorScale` of
`SeamScales.exists_corridor_linked` holds for `log s ≥ C y`. The constant depends only on the constants `K`.
For the condition `Tight` see `SeamScales.exists_tight_of_lengths`. -/
theorem LengthConsts.exists_corridorScale (K : LengthConsts) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {L r₀ : ℕ} {y : ℝ} {G : Scales L r₀} (h : K.Good y G.s r₀) (hM : G.M = 10000)
      (hL : 100 * K.ringRadius y G.s ≤ L), C * y ≤ Real.log G.s → ∀ A : MeshData G,
        A.toDiskLengths = K.diskLengths y G h hM hL → A.m ≤ 10 ^ 8 * K.ringRadius y G.s →
          A.CorridorScale := by
  obtain ⟨C, hC, h₁⟩ := exists_log_ringRadius_le K
  refine ⟨1 + 3932160 * (19 + C), by linarith, ?_⟩
  intro L r₀ y G h hM hL hs A hA hm
  have hy := h.one_le_y
  have hs₀ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
  have hD : A.D = K.margin y G.s := congrArg DiskLengths.D hA
  have hr : A.r = K.ringRadius y G.s := congrArg DiskLengths.r hA
  refine ⟨?_, ?_⟩
  · rw [hD, hr, ringRadius, mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by norm_num)
  · obtain ⟨h₂, h₃⟩ := h₁ h
    have e₃ : (G.s : ℝ) ^ (1 / 8 : ℝ) = Real.exp (Real.log G.s / 8) := by
      rw [CorridorLinked.rpow_eq_exp hs₀]; congr 1; ring
    rw [e₃]
    have hm₀ : (0 : ℝ) < A.m := by exact_mod_cast (by have := A.sizes; omega : 0 < A.m)
    have hr₀ : (0 : ℝ) < K.ringRadius y G.s := by exact_mod_cast h₂
    have h₄ : Real.log A.m ≤ Real.log (10 ^ 8) + Real.log (K.ringRadius y G.s) := by
      rw [← Real.log_mul (by positivity) hr₀.ne']
      exact Real.log_le_log hm₀ (by exact_mod_cast hm)
    have h₅ : Real.log (10 ^ 8 : ℝ) ≤ 19 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have h₆ : (2.7182818283 : ℝ) ^ 19 ≤ Real.exp 1 ^ 19 :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 19
      rw [← Real.exp_nat_mul] at h₆
      norm_num at h₆ ⊢
      linarith
    set x := Real.log G.s with hx
    have hx₁ : 1 + 3932160 * (19 + C) ≤ x := (le_mul_of_one_le_right (by linarith) hy).trans hs
    have hyx : y ≤ x := (le_mul_of_one_le_left (by linarith) (by linarith)).trans hs
    have hx₀ : 0 ≤ x := by linarith
    have hx₂ : 1 ≤ x := by linarith
    have h₆ : y ^ 2 * x ^ 2 ≤ x ^ 4 := by
      calc y ^ 2 * x ^ 2 ≤ x ^ 2 * x ^ 2 := by gcongr
        _ = x ^ 4 := by ring
    have h₇ : (x / 8) ^ 5 / 120 ≤ Real.exp (x / 8) := by
      have h₈ := Real.pow_div_factorial_le_exp (x / 8) (by positivity) 5
      norm_num [Nat.factorial] at h₈
      exact h₈
    have h₈ : (19 + C) * x ^ 4 ≤ (x / 8) ^ 5 / 120 := by
      calc (19 + C) * x ^ 4 ≤ x / 3932160 * x ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have h₉ : (19 : ℝ) ≤ 19 * x ^ 4 := by have := one_le_pow₀ hx₂ (n := 4); linarith
    have h₁₀ : C * (y ^ 2 * x ^ 2) ≤ C * x ^ 4 := mul_le_mul_of_nonneg_left h₆ hC
    linarith

/-! ### The analytic input for one corridor -/

/-- **The analytic input for the corridor `e`.** The ratios at the two cut lines and at the outer edges of the
bands cost at most `Λ`. After the similarities by the ratios the errors of the three regular forms are at most
`ε`. The evolutions of the terms across the edges of the narrow bands are quiet up to the time `T`, with
regions of radius at least `s`. By `CorridorLinked.exists_input` this holds for all corridors. -/
structure SeamScales.CorridorInput {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G}
    (t : SeamScales A) {b : ℝ} (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)
    (Λ ε T : ℝ) (e : Tested exc) : Prop where
  /-- The costs of the ratios. -/
  cost_gates : (Gate.ofList ((t.corridorCuts H exc ξ).cut e).gates).CostLE Λ
  cost_edges : (Gate.ofList ((t.corridorCuts H exc ξ).cut e).edgeGates).CostLE Λ
  /-- The errors of the regular forms of the two sides of the bands and of the corridor. -/
  close : ∀ N ∈ [[], ((t.corridorCuts H exc ξ).cut e).gates, ((t.corridorCuts H exc ξ).cut e).edgeGates,
    ((t.corridorCuts H exc ξ).cut e).allGates], ((t.corridorCuts H exc ξ).cut e).formOut.CloseAfter N ε ∧
      ((t.corridorCuts H exc ξ).cut e).formInn.CloseAfter N ε ∧
        ((t.corridorCuts H exc ξ).cut e).form.CloseAfter N ε
  /-- The locality data for the terms across the edges of the narrow bands. -/
  quiet : ∀ Z ∈ ((t.corridorCuts H exc ξ).cut e).crossing, A.kop H exc ξ Z ≠ 0 → ∃ l₀, G.s ≤ l₀ ∧
    Nonempty ((CoreHam.ofAtoms H (t.ops exc ξ H) ((t.corridorCuts H exc ξ).cut e).openAtoms
      fun Z => DiamLE Z ρ₀).QuietData (A.corrP e.1) ((t.corridorCuts H exc ξ).cut e).allGates T Z l₀)

namespace CorridorLinked
open MeshData SeamScales MeshLocality

/-! #### The terms across the edges of the narrow bands -/

section Quiet
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {e : Tested exc}
  {Z : Finset (Site L)}

/-- **The terms across the edges of the narrow bands** are kept terms that cross the line of one of four
central marks. -/
theorem of_mem_crossing (hZ : Z ∈ ((t.corridorCuts H exc ξ).cut e).crossing) : ∃ k : Fin A.K,
    (k = A.loMark 1 ∨ k = A.hiMark 1 ∨ k = A.loMark 4 ∨ k = A.hiMark 4) ∧ A.Central k ∧
      Z ∈ A.mcut exc ξ e.1 k := by
  have hX : Z ∈ A.xcut exc ξ e.1 := (mem_filter.mp hZ).2
  rcases mem_union.mp hX with h | h <;> rcases mem_union.mp h with h | h
  exacts [⟨_, .inl rfl, central_loMark A 1, h⟩, ⟨_, .inr (.inl rfl), central_hiMark A 1, h⟩,
    ⟨_, .inr (.inr (.inl rfl)), central_loMark A 4, h⟩,
    ⟨_, .inr (.inr (.inr rfl)), central_hiMark A 4, h⟩]

/-- **All gates of the ratios miss the strips about the edges of the narrow bands.** -/
theorem miss_strip {k : Fin A.K}
    (hk : k = A.loMark 1 ∨ k = A.hiMark 1 ∨ k = A.loMark 4 ∨ k = A.hiMark 4) :
    ∀ g ∈ ((t.corridorCuts H exc ξ).cut e).allGates, Disjoint g.supp (A.markStrip e.1 k (A.D₁ / 50)) := by
  have hz := t.zone_ecut (q := q) ξ e.2.1 e.2.2 (t.rightRule exc ξ).toLayout (by simp)
  have far : ∀ i j : Fin 6,
      Disjoint (t.lineZone ξ e.1 i ∪ t.lineZone ξ e.1 j) (A.markStrip e.1 k (A.D₁ / 50)) := fun i j =>
    disjoint_union_left.mpr ⟨(t.disjoint_edge_lineZone ξ hk e.1 e.1 i).symm,
      (t.disjoint_edge_lineZone ξ hk e.1 e.1 j).symm⟩
  exact CutRegions.miss_of_zones _ ((far 1 4).mono_left hz.1) ((far 0 5).mono_left hz.2.1)
    ((far 2 3).mono_left hz.2.2)

/-- **The locality data for the terms across the edges of the narrow bands**, the field `quiet` of
`CorridorInput`. The Hamiltonian of the open bands consists of kept terms and fields. A crossing term lies
near the end of its line in one of the two disks, or it is far from all fields. In both cases the region of
its evolution lies in a strip about the line that misses all gates. -/
theorem quiet_of_lineGates (hA : A.CorridorScale) (hs : 24 ≤ Real.log G.s) {I₁ : Finset (Vtx A.n × ℕ)}
    {I₂ : Finset (Edg A.n × Fin 6)} {J : Type*} [Fintype J] {F : J → Finset (Site L)} {κ k₀ k₁ a Cs : ℕ}
    {κ₀ : ℝ} (h : t.LineGates exc ξ I₁ I₂ F ((t.corridorCuts H exc ξ).cut e).allGates κ k₀ k₁ a Cs κ₀ b) :
    ∀ Z ∈ ((t.corridorCuts H exc ξ).cut e).crossing, A.kop H exc ξ Z ≠ 0 → ∃ l₀, G.s ≤ l₀ ∧
      Nonempty ((CoreHam.ofAtoms H (t.ops exc ξ H) ((t.corridorCuts H exc ξ).cut e).openAtoms
        fun Z => DiamLE Z ρ₀).QuietData (A.corrP e.1) ((t.corridorCuts H exc ξ).cut e).allGates
          ((G.s : ℝ) ^ (1 / 4 : ℝ)) Z l₀) := fun Z hZ _ => by
  have hs₀ : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
  have hs₁ : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
  obtain ⟨k, hk, hc, hZ⟩ := of_mem_crossing hZ
  have hP := (isMeshHam_ofAtoms (A := A) (H := H) (exc := exc) (ξ := ξ) (k := t.ops exc ξ H)
    (I := ((t.corridorCuts H exc ξ).cut e).openAtoms) (fun _ => rfl) fun _ _ _ => rfl).1
  have hcard : #(A.corrP e.1) ≤ A.m ^ 2 :=
    (card_le_card (A.corrP₀_subset e.1).2).trans (card_le_sq A e.1).1
  exact h.exists_quietData_of_crossesMark hP (log_card_le hA.log_mesh_le hs hcard) e.2.1 e.2.2 hc hZ
    (miss_strip hk) (by linarith [(one_le_rpow hs₁).1]) (two_mul_rpow_le hs₀ (by linarith))

end Quiet

/-- **The analytic input for all corridors.** The ratios cost at most `κ (1 + b) m`, the errors of the regular
forms are at most `e^{-s}`, and the crossing terms are quiet up to the time `s ^ (1 / 4)`. The costs and the
errors are those of `exists_corridor_close`. The norms of the fields do not matter. -/
theorem exists_input (ρ₀ M Cs : ℕ) : ∃ C₀ κ : ℝ, 1 ≤ C₀ ∧ 1 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A) {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q}, G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → t.Tight Cs → A.CorridorScale → ∀ e : Tested exc,
        t.CorridorInput H exc ξ (κ * (1 + b) * A.m) (Real.exp (-G.s)) ((G.s : ℝ) ^ (1 / 4 : ℝ)) e := by
  obtain ⟨C₁, κ, c, hC₁, hκ, hc, h₁⟩ := exists_corridor_close ρ₀ M Cs
  have hc' : 0 < 1 / c := by positivity
  refine ⟨C₁ + 1 / c + 24, κ, by linarith, hκ, ?_⟩
  intro L q _ b H G A t exc ξ hM hs ht hA e
  have hb := WeightedEvolution.strength_nonneg H
  have hs₀ : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
  have hs' : ∀ {C : ℝ}, 0 ≤ C → C ≤ C₁ + 1 / c + 24 → C ≤ Real.log G.s := fun h₀ h =>
    (le_mul_of_one_le_right h₀ (by linarith)).trans ((mul_le_mul_of_nonneg_right h (by linarith)).trans hs)
  have hexp : Real.exp (-(c * (G.s * Real.log G.s))) ≤ Real.exp (-G.s) := by
    have h₂ := hs' hc'.le (by linarith)
    rw [div_le_iff₀' hc] at h₂
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    calc (G.s : ℝ) = G.s * 1 := (mul_one _).symm
      _ ≤ G.s * (c * Real.log G.s) := mul_le_mul_of_nonneg_left h₂ hs₀.le
      _ = _ := by ring
  obtain ⟨k₁, k₂, k₃, k₄⟩ := h₁ H t hM ((mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs) ht
    hA.log_mesh_le e.2.1 e.2.2 (t.corridorRegions H exc ξ e) rfl Subset.rfl rfl rfl
  refine ⟨k₁, k₂, fun N hN => ?_, quiet_of_lineGates hA (hs' (by norm_num) (by linarith)) k₃⟩
  obtain ⟨a₁, a₂, a₃⟩ := k₄ N hN
  exact ⟨fun Y hY => (a₁ Y hY).trans hexp, fun Y hY => (a₂ Y hY).trans hexp, fun Y hY => (a₃ Y hY).trans hexp⟩

/-! ### Proposition 10 -/

/-- The constant in the condition on the size of the cells, for fields with norms at most `r ^ p`. -/
def linkedScale (ρ₀ p : ℕ) (κ : ℝ) : ℝ := linkedConst + κ + 20 * (p + 17 : ℕ) + 2 / quietRate ρ₀ + 12

theorem linkedScale_ge {ρ₀ p : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) : linkedConst ≤ linkedScale ρ₀ p κ ∧
    κ ≤ linkedScale ρ₀ p κ ∧ 20 * (p + 17 : ℕ) ≤ linkedScale ρ₀ p κ ∧
      2 / quietRate ρ₀ ≤ linkedScale ρ₀ p κ ∧ 12 ≤ linkedScale ρ₀ p κ := by
  have h₁ := LinkedCutAux.linkedConst_ge
  have h₂ : 0 < 2 / quietRate ρ₀ := div_pos two_pos (quietRate_pos ρ₀)
  have h₃ : (0 : ℝ) ≤ 20 * (p + 17 : ℕ) := by positivity
  unfold linkedScale
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

section Bounds
variable {L ρ₀ q p : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b κ : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q}

/-- **The norm of the band.** It consists of the ordinary terms and of the fields that meet the wide bands. -/
theorem norm_corridor_band_le {cap : ℝ} (hcap : ∀ v ∉ exc, ∀ a, ‖(ξ v).P a‖ ≤ cap) (h0 : 0 ≤ cap)
    (e : Tested exc) : ∑ Z ∈ ((t.corridorCuts H exc ξ).cut e).bandAtoms, ‖t.ops exc ξ H Z‖ ≤
      9 * (A.m * A.D₁) * (b + cap) := by
  have hb := WeightedEvolution.strength_nonneg H
  refine (sum_kop_le (A := A) (X := A.corrP e.1) H hcap h0 fun Z hZ =>
    ((CutRegions.mem_bandAtoms _).mp hZ).2.2).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact_mod_cast (card_le_card (A.corrP₀_subset e.1).2).trans (card_band_le A e.1)

/-- Powers of the pitch up to the exponent `p + 17` are at most `e^{s ^ (1 / 4)}`. -/
theorem pow_le_exp (hκ : 1 ≤ κ) (hb : 0 ≤ b) (hA : A.CorridorScale)
    (hs : linkedScale ρ₀ p κ * (1 + b) ≤ Real.log G.s) :
    (A.m : ℝ) ^ (p + 17) ≤ Real.exp ((G.s : ℝ) ^ (1 / 4 : ℝ)) := by
  obtain ⟨-, -, c₃, -, c₅⟩ := linkedScale_ge (ρ₀ := ρ₀) (p := p) hκ
  obtain ⟨e₁, -, -, -, e₅, -, -, hs₀⟩ := sizes A (by linarith : 1 ≤ 1 + b) (by linarith) hs
  have h₁ := (pow_mul_exp_le (P := p + 17) hs₀ (by linarith : (0 : ℝ) < A.m) (c₃.trans e₁)
    hA.log_mesh_le).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hs₀.le _)))
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h₁

/-- **The estimates `AmpCut.Bounds` for the corridors.** The time is `s ^ (1 / 4)`, the error is `3 e^{-s}`,
the ratios cost at most `κ (1 + b) m`, and the norm of the band is at most `m ^ (p + 3)`. -/
theorem bounds_of_input (hκ : 1 ≤ κ) (hA : A.CorridorScale)
    (hs : linkedScale ρ₀ p κ * (1 + b) ≤ Real.log G.s)
    (hcap : ∀ v ∉ exc, ∀ a, ‖(ξ v).P a‖ ≤ (A.r : ℝ) ^ p) {e : Tested exc}
    (h : t.CorridorInput H exc ξ (κ * (1 + b) * A.m) (Real.exp (-G.s)) ((G.s : ℝ) ^ (1 / 4 : ℝ)) e) :
    ((t.corridorCuts H exc ξ).cut e).Bounds (3 * Real.exp (-G.s)) (κ * (1 + b) * A.m)
      ((A.m : ℝ) ^ (p + 3)) ((G.s : ℝ) ^ (1 / 4 : ℝ)) := by
  have hb := WeightedEvolution.strength_nonneg H
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := linkedScale_ge (ρ₀ := ρ₀) (p := p) hκ
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, hs₀⟩ := sizes A (by linarith : 1 ≤ 1 + b) (by linarith) hs
  obtain ⟨t₁, t₂⟩ := one_le_rpow (s := (G.s : ℝ)) (by linarith)
  have h4 : (A.m : ℝ) ^ 4 ≤ Real.exp ((G.s : ℝ) ^ (1 / 4 : ℝ)) :=
    (pow_le_pow_right₀ (by linarith) (by omega)).trans (pow_le_exp hκ hb hA hs)
  refine AmpCut.bounds_of_close t₁ (tail_le e₅ (by linarith) (by linarith) (by linarith) e₄ h4)
    ((norm_corridor_band_le hcap (by positivity) e).trans (band_le hb (Nat.cast_nonneg _) e₆ (by linarith)
      (by linarith) (Nat.cast_nonneg _) e₇ le_rfl)) h.cost_gates h.cost_edges ?_ fun N hN => ?_
  · have h₁ : Real.exp (-(G.s : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h₂ : 1 * 1 * (100 : ℝ) ≤ κ * (1 + b) * A.m := by gcongr; linarith
    linarith
  · have e : 3 * Real.exp (-(G.s : ℝ)) / 3 = Real.exp (-(G.s : ℝ)) := by ring
    rw [e]
    exact h.close N hN

/-- The error of the linked operations at the corridors. -/
theorem linkedErr_corridor_le (hκ : 1 ≤ κ) (hb : 0 ≤ b) (hA : A.CorridorScale)
    (hs : linkedScale ρ₀ p κ * (1 + b) ≤ Real.log G.s) :
    linkedErr (3 * Real.exp (-G.s)) (κ * (1 + b) * A.m) ((A.m : ℝ) ^ (p + 3)) ((G.s : ℝ) ^ (1 / 4 : ℝ)) ≤
      Real.exp (-((G.s : ℝ) ^ (1 / 5 : ℝ))) := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := linkedScale_ge (ρ₀ := ρ₀) (p := p) hκ
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, hs₀⟩ := sizes A (by linarith : 1 ≤ 1 + b) (by linarith) hs
  obtain ⟨t₁, t₂⟩ := one_le_rpow (s := (G.s : ℝ)) (by linarith)
  exact (linkedErr_le_pow e₅ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) t₂ e₄).trans (pow_mul_exp_le hs₀ (by linarith) (c₃.trans e₁) hA.log_mesh_le)

/-- **Proposition 10 for the cuts at all tested corridors**, from the analytic input for every corridor. -/
theorem exists_linked_of_input [NeZero q] (hκ : 1 ≤ κ) (hA : A.CorridorScale)
    (hs : linkedScale ρ₀ p κ * (1 + b) ≤ Real.log G.s)
    (hcap : ∀ v ∉ exc, ∀ a, ‖(ξ v).P a‖ ≤ (A.r : ℝ) ^ p)
    (h : ∀ e, t.CorridorInput H exc ξ (κ * (1 + b) * A.m) (Real.exp (-G.s)) ((G.s : ℝ) ^ (1 / 4 : ℝ)) e) :
    ∃ T D κ' : Tested exc → Gate (Site L) q,
      (∀ e, (t.corridorCut H exc ξ e).Linked (T e) (D e) (κ' e) (Real.exp (-((G.s : ℝ) ^ (1 / 5 : ℝ))))
        (κ * (1 + b) * A.m)) ∧ ∀ e, (T e).CostLE ((A.m : ℝ) ^ (p + 4)) := by
  classical
  have hb := WeightedEvolution.strength_nonneg H
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := linkedScale_ge (ρ₀ := ρ₀) (p := p) hκ
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, hs₀⟩ := sizes A (by linarith : 1 ≤ 1 + b) (by linarith) hs
  have hbd := fun e => bounds_of_input hκ hA hs hcap (h e)
  have herr := linkedErr_corridor_le (A := A) hκ hb hA hs
  -- the radius for every crossing term
  set F := t.corridorCuts H exc ξ with hF
  let l₀ : Tested exc → Finset (Site L) → ℕ := fun e Z =>
    if h' : Z ∈ (F.cut e).crossing ∧ A.kop H exc ξ Z ≠ 0 then ((h e).quiet Z h'.1 h'.2).choose else G.s
  have hl₀ : ∀ e Z, G.s ≤ l₀ e Z := fun e Z => by
    by_cases h' : Z ∈ (F.cut e).crossing ∧ A.kop H exc ξ Z ≠ 0
    · simp only [l₀, dif_pos h']; exact ((h e).quiet Z h'.1 h'.2).choose_spec.1
    · simp only [l₀, dif_neg h']; exact le_rfl
  -- the sum of the errors
  have hsum : ∀ e, ∑ Z ∈ (F.cut e).crossing, ‖t.ops exc ξ H Z‖ *
      Real.exp (-(quietRate ρ₀ * l₀ e Z * Real.log (l₀ e Z))) ≤ 3 * Real.exp (-G.s) := fun e => by
    have h₃ : ∑ Z ∈ (F.cut e).crossing, ‖t.ops exc ξ H Z‖ *
        Real.exp (-(quietRate ρ₀ * l₀ e Z * Real.log (l₀ e Z))) ≤
          (A.m : ℝ) ^ (p + 3) * Real.exp (-(quietRate ρ₀ * G.s * Real.log G.s)) := by
      refine (sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left (quietErr_le (ρ₀ := ρ₀) G.s_pos (hl₀ e Z))
        (norm_nonneg _)).trans ?_
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        norm_nonneg _).trans (hbd e).norm_band
    refine h₃.trans (quiet_le hs₀.le ?_ ?_)
    · have h₄ : 2 / quietRate ρ₀ ≤ Real.log G.s := c₄.trans e₁
      rwa [div_le_iff₀' (quietRate_pos ρ₀)] at h₄
    · exact ((pow_le_pow_right₀ (by linarith) (by omega)).trans (pow_le_exp hκ hb hA hs)).trans
        (Real.exp_le_exp.mpr (one_le_rpow (by linarith)).2)
  obtain ⟨T, D, κ', h₁, h₂⟩ := CutFamily.exists_linked_of_atoms (F := F) (t.leftRule_isUnitary exc ξ) (H := H)
    (ord := fun Z => DiamLE Z ρ₀) (l₀ := l₀) (fun Z _ hZ h0 => ops_of_diamLE hZ h0)
    (fun _ _ _ _ _ _ _ _ h => h) hbd (fun e Z hZ h0 => by
      have h' : Z ∈ (F.cut e).crossing ∧ A.kop H exc ξ Z ≠ 0 := ⟨hZ, h0⟩
      have e' : l₀ e Z = ((h e).quiet Z h'.1 h'.2).choose := dif_pos h'
      rw [e']
      exact ((h e).quiet Z h'.1 h'.2).choose_spec.2.some) hsum
    (herr.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hs₀.le _))))
  exact ⟨T, D, κ', fun e => linked_mono (h₁ e) herr, fun e => (h₂ e).mono
    (cost_le e₅ (by linarith) (by linarith) (by linarith))⟩

end Bounds

end CorridorLinked

namespace SeamScales
open MeshData CorridorLinked

/-- **Proposition 10 for the cuts at all tested corridors**, the second pass for the replaced amplitude
`t.mamp exc ξ H` with opened disks. The fields have norms at most `r ^ p`, with any exponent `p`. For
`log s ≥ C₀ (1 + b)` and the lengths in `Tight` and `CorridorScale` there are gates `T e`, `D e` and `κ' e` on
the bands `A.band e` of the edge with Eqs. (291), (235) and (236), for the amplitude after all cuts. The error
`e^{-s ^ (1 / 5)}` is smaller than every power of the pitch `m`, see `exp_root_le_pow`. The ratios have log
cost at most `κ (1 + b) m`, and the physical operation `T e` has log cost at most `m ^ (p + 4)`. The constant
`κ` depends only on the range, on the ratio `M` of the lengths and on `Cs`, and `C₀` depends on `p` as well.
-/
theorem exists_corridor_linked (ρ₀ M Cs : ℕ) : ∃ κ : ℝ, 1 ≤ κ ∧ ∀ p : ℕ, ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A) {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q}, G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → t.Tight Cs → A.CorridorScale →
      (∀ v ∉ exc, ∀ a, ‖(ξ v).P a‖ ≤ (A.r : ℝ) ^ p) → ∃ T D κ' : Tested exc → Gate (Site L) q,
        (∀ e, (t.corridorCut H exc ξ e).Linked (T e) (D e) (κ' e)
          (Real.exp (-((G.s : ℝ) ^ (1 / 5 : ℝ)))) (κ * (1 + b) * A.m)) ∧
        ∀ e, (T e).CostLE ((A.m : ℝ) ^ (p + 4)) := by
  obtain ⟨C₁, κ, hC₁, hκ, h₁⟩ := exists_input ρ₀ M Cs
  refine ⟨κ, hκ, fun p => ⟨C₁ + linkedScale ρ₀ p κ, ?_, ?_⟩⟩
  · have := (linkedScale_ge (ρ₀ := ρ₀) (p := p) hκ).2.2.2.2
    linarith
  intro L q _ _ b H G A t exc ξ hM hs ht hA hcap
  have hb := WeightedEvolution.strength_nonneg H
  have hl := (linkedScale_ge (ρ₀ := ρ₀) (p := p) hκ).2.2.2.2
  exact exists_linked_of_input hκ hA ((mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs) hcap
    (h₁ H t hM ((mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs) ht hA)

/-- **The error is smaller than every power of the pitch** `m` of the mesh. -/
theorem exp_root_le_pow {L ρ₀ : ℕ} {G : Scales L ρ₀} {A : MeshData G} (hA : A.CorridorScale) {a : ℕ}
    (hs : 20 * a ≤ Real.log G.s) : Real.exp (-((G.s : ℝ) ^ (1 / 5 : ℝ))) ≤ ((A.m : ℝ) ^ a)⁻¹ :=
  inv_pow_ge (by exact_mod_cast G.s_pos) (by exact_mod_cast (by have := A.sizes; omega : 1 ≤ A.m)) hs
    hA.log_mesh_le

end SeamScales

/-! ### The insertion of the insides -/

namespace CorridorLinked
open MeshData SeamScales

/-- The constant in the condition on the size of the cells for the insertion. It depends on the dimension `q`.
-/
def freshScale (κ : ℝ) (q : ℕ) : ℝ := 8 + (5 + 4 * κ + 9 * Real.log q)

section Fresh
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] [NeZero q] {A : MeshData G} {t : SeamScales A} {b κ : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {e : Tested exc}

/-- **The density of the inside of a corridor**, by Lemma 15 for the sites far from all disks. -/
theorem norm_corridor_m_le (hq : 2 ≤ q) (hE : ‖((t.corridorCuts H exc ξ).cut e).form.E - 1‖ ≤ 1 / 4) :
    ‖(((t.corridorCuts H exc ξ).cut e).linkedCut (t.leftRule_isUnitary exc ξ)).m‖ ≤
      3 * Real.exp (-(3 * (A.r * A.m / 100 * Real.exp (-8 * (1 + b))))) := by
  have hb := WeightedEvolution.strength_nonneg H
  have hstr : ∀ x ∈ A.midCorr e.1, ∑ Z ∈ (t.seams exc ξ).full.atoms with x ∈ (t.seams exc ξ).full.S Z,
      ‖t.ops exc ξ H Z‖ ≤ b := fun x hx => strength_midCorr_le (ξ := ξ) H hx _
  have hY : A.midCorr e.1 ⊆ ((t.corridorCuts H exc ξ).cut e).N := fun x hx => (mem_midCorr.mp hx).1
  refine (AmpCut.norm_m_le ((t.corridorCuts H exc ξ).cut e) (t.leftRule_isUnitary exc ξ) hq hY hstr hb
    hE).trans ?_
  have h₂ : ((A.r * A.m : ℕ) : ℝ) ≤ ((100 * #(A.midCorr e.1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (A.le_card_midCorr e.1)
  push_cast at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (-8 * (1 + b))).le
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num)
  linarith

/-- The number of sites of the bands in the corridor. -/
theorem card_zone_le (t : SeamScales A) (H : Interaction L q ρ₀ b) (ξ : ∀ v, Cfg (A.dsk v) q)
    (e : Tested exc) :
    ((#(((t.corridorCuts H exc ξ).cut e).W ∩ ((t.corridorCuts H exc ξ).cut e).N) : ℕ) : ℝ) ≤
      9 * (A.m * A.D₁) := by
  have h₂ : ((#(A.band e.1 ∩ A.corr e.1) : ℕ) : ℝ) ≤ ((9 * (A.m * A.D₁) : ℕ) : ℝ) :=
    Nat.cast_le.mpr ((card_le_card inter_subset_left).trans (card_band_le A e.1))
  push_cast at h₂
  exact h₂

/-- **The insertion of the inside of a corridor**, if the relative error of its regular form is small. -/
theorem fresh_of_input (hq : 2 ≤ q) (hκ : 1 ≤ κ) (hA : A.CorridorScale)
    (hs : freshScale κ q * (1 + b) ≤ Real.log G.s)
    (hE : ‖((t.corridorCuts H exc ξ).cut e).form.E - 1‖ ≤ 1 / 4) {T D κ' : Gate (Site L) q}
    (h : (t.corridorCut H exc ξ e).Linked T D κ' (Real.exp (-((G.s : ℝ) ^ (1 / 5 : ℝ))))
      (κ * (1 + b) * A.m)) {δ Λ' : ℝ} {c : ℕ} {P : CutPass (Site L) q (Tested exc) δ Λ' c}
    (hN : P.N e = A.corr e.1) (hW : P.zone e = A.band e.1) (hT : P.T e = T.op)
    (hR : P.Rin e = (t.corridorCuts H exc ξ).Rin e) :
    P.Fresh e ∅ ∅ (2 * Real.exp (-((G.s : ℝ) ^ (1 / 5 : ℝ)))) := by
  have hb := WeightedEvolution.strength_nonneg H
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hK : 0 ≤ 5 + 4 * κ + 9 * Real.log q := by linarith
  have hy : 1 ≤ 1 + b := by linarith
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, hs₀⟩ := sizes A hy (by unfold freshScale; linarith) hs
  have hC : 8 ≤ freshScale κ q := by unfold freshScale; linarith
  have h₀ := A.toDiskLengths.scales
  have hss := G.s_le_side 0
  have hsD : (G.s : ℝ) ≤ A.D₁ := by exact_mod_cast (by omega : G.s ≤ A.D₁)
  have hm₁ : (1 : ℝ) ≤ A.m := by linarith
  have hs₁ : (1 : ℝ) ≤ G.s := by linarith
  have hsu : (G.s : ℝ) ≤ A.m * A.D₁ := hsD.trans (le_mul_of_one_le_left (by linarith) hm₁)
  have h₃ : ((G.s * A.D : ℕ) : ℝ) ≤ A.r := Nat.cast_le.mpr hA.radius_ge
  have h₄ : ((100 * A.D₁ : ℕ) : ℝ) ≤ A.D := Nat.cast_le.mpr (by omega)
  push_cast at h₃ h₄
  have hwu := entropy_ge hK hy hs₀ hs h₃ h₄ (Nat.cast_nonneg A.D₁) (Nat.cast_nonneg A.m)
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = A.r * A.m / 100 * Real.exp (-8 * (1 + b)) := ⟨_, rfl⟩
  have hm := norm_corridor_m_le (t := t) (H := H) (ξ := ξ) (e := e) hq hE
  rw [← hw] at hwu hm
  have hm : ‖(((t.corridorCuts H exc ξ).cut e).linkedCut (t.leftRule_isUnitary exc ξ)).m‖ ≤
      Real.exp (-(2 * w)) := by
    refine hm.trans ?_
    have h₅ : (3 : ℝ) ≤ Real.exp w := by
      have h₆ := Real.add_one_le_exp w
      have h₇ : 5 * 1 ≤ (5 + 4 * κ + 9 * Real.log q) * (A.m * A.D₁) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) hK
      linarith
    calc _ ≤ Real.exp w * Real.exp (-(3 * w)) := mul_le_mul_of_nonneg_right h₅ (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hΛ : κ * (1 + b) * A.m ≤ κ * (A.m * A.D₁) := by
    have h₂ : (1 + b) * A.m ≤ A.m * A.D₁ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left ((e₂.trans e₃).trans hsD) (by linarith)
    calc _ = κ * ((1 + b) * A.m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by linarith)
  have hsmall := insertion_small (Site L) (q := q) (by omega) hs₁ hsu (card_zone_le t H ξ e) hΛ hwu
  obtain ⟨r₁, r₂⟩ := exp_root_le hs₀ (by linarith)
  refine CutFamily.fresh (F := t.corridorCuts H exc ξ) (T := T) h hN hW hT hR (empty_subset _)
    (empty_subset _) (H := 2 * w) hm ?_ r₂
  exact (add_le_add (le_refl _) (hsmall.trans r₁)).trans (le_of_eq (two_mul _).symm)

end Fresh

end CorridorLinked

namespace SeamScales
open MeshData CorridorLinked

/-- **The insertion of the inside of a corridor**, the condition `CutPass.Fresh` for the second pass. There
are no temporary and no mixed sites. By Lemma 15 for the sites in the middle of the corridor, which are far
from all disks, the density of the inside has norm at most `e^{-2 w}` with `w = r m e^{-8 (1 + b)} / 100`.
This beats all costs because of `s D ≤ r`. The four equations for `P` hold by definition for the pass
`(t.corridorCuts H exc ξ).pass …`. The constant depends on the range, on `M` and `Cs`, on the constant `κ` in
the costs, and on the dimension `q ≥ 2` of a spin. -/
theorem exists_corridor_fresh (ρ₀ M Cs q : ℕ) (hq : 2 ≤ q) {κ : ℝ} (hκ : 1 ≤ κ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L : ℕ} [NeZero L] [NeZero q] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A) {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q}, G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → t.Tight Cs → A.CorridorScale →
      ∀ {e : Tested exc} {T D κ' : Gate (Site L) q},
        (t.corridorCut H exc ξ e).Linked T D κ' (Real.exp (-((G.s : ℝ) ^ (1 / 5 : ℝ))))
          (κ * (1 + b) * A.m) →
        ∀ {δ Λ' : ℝ} {c : ℕ} {P : CutPass (Site L) q (Tested exc) δ Λ' c}, P.N e = A.corr e.1 →
          P.zone e = A.band e.1 → P.T e = T.op → P.Rin e = (t.corridorCuts H exc ξ).Rin e →
            P.Fresh e ∅ ∅ (2 * Real.exp (-((G.s : ℝ) ^ (1 / 5 : ℝ)))) := by
  obtain ⟨C₁, κ₁, hC₁, hκ₁, h₁⟩ := exists_input ρ₀ M Cs
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hf : 8 ≤ freshScale κ q := by unfold freshScale; linarith
  refine ⟨C₁ + freshScale κ q, by linarith, ?_⟩
  intro L _ _ b H G A t exc ξ hM hs ht hA e T D κ' h δ Λ' c P hN hW hT hR
  have hb := WeightedEvolution.strength_nonneg H
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s := (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs
  have hs₂ : freshScale κ q * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs
  have hs₀ : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
  refine fresh_of_input hq hκ hA hs₂ ?_ h hN hW hT hR
  -- the error of the regular form
  have h₂ := ((h₁ H t (ξ := ξ) hM hs₁ ht hA e).close [] (by simp)).2.2 _ (by simp :
    ((t.corridorCuts H exc ξ).cut e).form.E ∈ _)
  have e₁ : ginv [] * (((t.corridorCuts H exc ξ).cut e).form.E - 1) * gprod [] =
      ((t.corridorCuts H exc ξ).cut e).form.E - 1 := by simp [ginv, gprod]
  rw [e₁] at h₂
  refine h₂.trans ?_
  obtain ⟨r₁, r₂⟩ := exp_root_le hs₀ (by
    have : 8 ≤ freshScale κ q * (1 + b) := hf.trans (le_mul_of_one_le_right (by linarith) (by linarith))
    linarith)
  linarith

end SeamScales

end GibbsDepth
