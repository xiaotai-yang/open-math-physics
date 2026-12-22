import GibbsDepth.MeshAmplitude
import GibbsDepth.BandGeometry
import GibbsDepth.LineLists
import GibbsDepth.LinkedAmplitudeAux

/-!
# Tools for the locality on the opened mesh

This file contains the setting, the geometry and the choice of the constants for `MeshLocality.lean`.

**The data for one start.** `CoreHam.LocalData P W N T S₀ E l₀ l₁ κ` collects the hypotheses of Lemma 17 for a
start `S₀` with the region `E` of the restricted evolution, for a list `N` of gates and times up to `T`.
* `LocalData.norm_conj_sub_le`, `norm_sub_le`, `norm_conj_self_le`: the three estimates that follow.
* `LocalData.quietData`: the input `CoreHam.QuietData` of Proposition 10. Its time is `T / 2`.
* `CoreHam.similarity_locality_of_cost`: the region `E` does not have to lie near the start and the cores, if
  the similarity is not expensive on it. This is used at the ends of the lines, where the region is defined
  with all fields of a disk, although some of them can be absent in the Hamiltonian.
* `MeshLocality.coneCost_of_fewBalls`: the costs of a tame list from the few-balls property.

**The setting on the mesh**, for `A : MeshData G`, a set `exc` of disks that are not opened, and
configurations `ξ`.
* `MeshData.IsMeshHam exc ξ P`: the ordinary terms of `P` are kept terms, and the large terms act on fields.
  `isMeshHam_ofAtoms`: the sums of the operators `kop` over any set of atoms have this form.
* `MeshData.allFields`: the supports of all fields. `MeshData.crossTerms`, `lineSites`: the kept terms that
  cross given curves or lines, and the sites near them. `MeshData.innerCorr e k`: the corridor without its `k`
  outer chambers.

**Geometry.**
* `MeshData.le_dist_of_crossesBox`: the closed curves are far from all fields.
* `MeshData.near_field_of_crossesMark`, `dist_rim_le_of_crosses`: a crossing term near a field lies above an
  opening, and it is as close to the rim of the opening as to the field, up to a factor.
* `MeshData.fewBalls_allFields`: so the crossing terms near the fields lie in two balls for every line.
* `MeshData.le_dist_of_crossesLine_of_inner`: the inner chambers of a corridor are far from all designated
  lines.
* `SeamScales.walls_corrEnd`, `isCut_corrEnd`: the walls between the chambers of a corridor. For the ends of
  the lines the corresponding results are `walls_markEnd` and `isCut_markEnd` in `MeshAmplitude.lean`.

**Constants.** `SeamScales.Tight t Cs`: the end blocks have height at most `Cs s`, and there are at least
`s ^ 5 / Cs` walls. `MeshLocality.cellConst` is the constant in the condition on the size `s` of the cells.
The results are `MeshLocality.lineScale`, `Tight.walls` and `Tight.mul_s_le`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Assembly OrientedBase

/-! ### The data for one start -/

namespace CoreHam

section Data
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} [Fintype B] {P : CoreHam L q r₀ b B}
  {S₀ W E X S : Finset (Site L)} {A Y : Op (Site L) q} {t T κ : ℝ} {l₀ l₁ : ℕ}
  {N : List (Gate (Site L) q)}

/-- **Locality after a similarity.** This is `similarity_locality` without the condition that the region `E`
lies near the start and the cores. It is sufficient that the similarity is not expensive on a set `X ⊇ E`. -/
theorem similarity_locality_of_cost (P : CoreHam L q r₀ b B) (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
    (hs : LineScale (lineConst r₀) b T κ l₀ #W) {M Mi : Op (Site L) q} {cost : Finset (Site L) → ℝ}
    (hM : SimilarityCost (P.near S₀) W M Mi cost κ l₀ l₁) (hE : P.IsCut (lineConst r₀) T S₀ l₀ E)
    (hEX : E ⊆ X) (hX : cost X ≤ κ * (100 * l₀)) (hA : A.IsHermitian) (hAS : SupportedOn S₀ A)
    (hY : SupportedOn S₀ Y) (ht : |t| ≤ T) :
    ‖Mi * (evo (P.total + A) t Y - evo (P.ham E + A) t Y) * M‖ ≤
      ‖Y‖ * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) := by
  have h := (P.withBig S₀ A hA hAS).norm_conj_total_sub_le hW hs (M := M) (Mi := Mi) (cost := cost)
    (l₁ := l₁) (by rw [withBig_near]; exact hM) (hE.withBig hA hAS) hEX hX hY ht
  rwa [withBig_total, withBig_ham P hA hAS hE.start_subset] at h

/-- **The locality data of a start `S₀`** with the region `E` of the restricted evolution, for a list `N` of
gates and times up to `T`. The costs of the gates are bounded in the neighborhoods of the start and of the
region, both together with the cores. -/
structure LocalData (P : CoreHam L q r₀ b B) (W : Finset (Site L)) (N : List (Gate (Site L) q)) (T : ℝ)
    (S₀ E : Finset (Site L)) (l₀ l₁ : ℕ) (κ : ℝ) : Prop where
  /-- The relations between the parameters. -/
  scale : LineScale (lineConst r₀) b T κ l₀ #W
  /-- The region `E` contains what matters for the evolution from `S₀`. -/
  isCut : P.IsCut (lineConst r₀) T S₀ l₀ E
  /-- The costs near the start. -/
  cost_start : ConeCost (P.near S₀) W N logCost κ l₀ l₁
  /-- The costs near the region. -/
  cost_region : ConeCost (P.near E) W N logCost κ l₀ l₁

namespace LocalData

/-- The data for shorter times. -/
theorem mono_time {T' : ℝ} (h : P.LocalData W N T S₀ E l₀ l₁ κ) (h₁ : 1 ≤ T') (hT : T' ≤ T) :
    P.LocalData W N T' S₀ E l₀ l₁ κ where
  scale := { h.scale with
    time_ge := h₁
    time_le := by
      have hb : 0 ≤ b := WeightedEvolution.strength_nonneg P.H
      have hC := (lineConst_pos r₀).le
      refine (pow_le_pow_left₀ (by positivity) ?_ 2).trans h.scale.time_le
      exact mul_le_mul_of_nonneg_left hT (by positivity) }
  isCut := by
    have hC := (lineConst_pos r₀).le
    obtain ⟨τ, k, g, h₂, h₃⟩ := h.isCut
    have hg := h₂.nonneg
    exact ⟨τ, k, g, h₂, le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hT (by positivity)) (Nat.cast_nonneg _)) h₃⟩
  cost_start := h.cost_start
  cost_region := h.cost_region

variable (h : P.LocalData W N T S₀ E l₀ l₁ κ) (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
include h hW

/-- **Locality after the similarity by the gates.** -/
theorem norm_conj_sub_le (hA : A.IsHermitian) (hAS : SupportedOn S₀ A) (hY : SupportedOn S₀ Y)
    (ht : |t| ≤ T) : ‖ginv N * (evo (P.total + A) t Y - evo (P.ham E + A) t Y) * gprod N‖ ≤
      ‖Y‖ * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) := by
  refine P.similarity_locality_of_cost hW h.scale h.cost_start.similarityCost h.isCut (P.subset_near E l₀) ?_
    hA hAS hY ht
  refine (h.cost_region.near l₀ le_rfl h.cost_region.le).trans
    (mul_le_mul_of_nonneg_left ?_ h.scale.cost_nonneg)
  have : (0 : ℝ) ≤ l₀ := Nat.cast_nonneg _
  linarith

/-- **Locality without a similarity.** -/
theorem norm_sub_le (hA : A.IsHermitian) (hAS : SupportedOn S₀ A) (hY : SupportedOn S₀ Y)
    (ht : |t| ≤ T) : ‖evo (P.total + A) t Y - evo (P.ham E + A) t Y‖ ≤
      ‖Y‖ * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) :=
  P.norm_evo_total_sub_le hW h.scale h.isCut hA hAS hY ht

/-- **Eq. (247).** Gates that miss the region hardly change the evolved operator. -/
theorem norm_conj_self_le (hN : ∀ g ∈ N, Disjoint g.supp E) (hA : A.IsHermitian) (hAS : SupportedOn S₀ A)
    (hY : SupportedOn S₀ Y) (ht : |t| ≤ T) :
    ‖ginv N * evo (P.total + A) t Y * gprod N - evo (P.total + A) t Y‖ ≤
      2 * ‖Y‖ * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) :=
  P.line_locality_self hW h.scale h.cost_start h.isCut hN hA hAS hY ht

omit hW in
/-- **The data for `Proposition 10`**: the time is `2 T`. -/
def quietData {T : ℝ} (h : P.LocalData W N (2 * T) S₀ E l₀ l₁ κ) (hS : S ⊆ S₀)
    (hN : ∀ g ∈ N, Disjoint g.supp E) : P.QuietData W N T S l₀ where
  S₀ := S₀
  E := E
  S₁ := E
  l₁ := l₁
  cost := logCost
  κ := κ
  supp := hS
  scale := h.scale
  isCut := h.isCut
  subset := Subset.rfl
  coneCost := h.cost_region
  miss := hN

end LocalData

end Data

end CoreHam

/-! ### Few balls and the costs of a list -/

namespace MeshLocality
open LineLists

section Cost
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} [Fintype B] {P : CoreHam L q r₀ b B}
  {S₀ W E γ Φ : Finset (Site L)} {J : Type*} [Fintype J] {F : J → Finset (Site L)}
  {N : List (Gate (Site L) q)} {Tm s R n₀ n₁ C a h l₀ l₁ : ℕ} {K : ℝ}

/-- The constant for the costs of a list of gates. -/
def costConst (n₀ n₁ C a : ℕ) : ℕ := n₀ * (2 * C * (a + 1) + a) + (n₁ + 3) * (18 * a + 2)

/-- **From few balls to the costs.** Let the gates be small and close to the set `γ`, or lie in one of at most
`n₁` end regions. Let `γ` have the few-balls property as seen from the start and from a set `Φ` that contains
the cores. Then the costs are bounded in the neighborhoods of every set that lies near `S₀ ∪ Φ`. -/
theorem coneCost_of_fewBalls (hN : TameList (thicken γ h) F Tm s N R K) (hR : R ≤ Tm)
    (hb : FewBalls γ (S₀ ∪ Φ) n₀ C (l₀ + R) (2 * l₁)) (hΦ : P.cores ⊆ Φ) (hE : E ⊆ thicken (S₀ ∪ Φ) l₀)
    (hF : #{j | (F j).Nonempty} ≤ n₁) (hsa : s ≤ a * l₀) (hRa : R ≤ a * l₀) (hh : h ≤ a * (l₀ + R))
    (hl : l₀ ≤ l₁) (h5 : 5 ≤ l₁) (hL : l₁ ≤ L) (hsum : l₀ + R + h ≤ l₁) :
    ConeCost (P.near E) W N logCost (costConst n₀ n₁ (C * 2 * (a + 1) + a) a * K) l₀ l₁ := by
  have h1 : FewBalls γ (thicken (S₀ ∪ Φ) l₀) n₀ (C * 2) (l₀ + R) (l₁ + R + h) :=
    (hb.thicken_right (a := 1) (h := l₀) (l₁' := l₁ + R + h) (by omega) (by omega)).mono Subset.rfl Subset.rfl
      le_rfl le_rfl le_rfl le_rfl
  have h2 := h1.thicken_left (a := a) (h := h) (l₁' := l₁ + R) hh le_rfl
  have h3 : E ∪ P.cores ⊆ thicken (S₀ ∪ Φ) l₀ :=
    union_subset hE ((hΦ.trans subset_union_right).trans (subset_thicken _ _))
  have h4 := hN.coneCost hR P (S₀ := E) W hsa hRa hl h5 hL
    (h2.mono Subset.rfl h3 le_rfl le_rfl le_rfl le_rfl) hF
  refine h4.mono_const (le_of_eq ?_)
  rw [costConst]; push_cast; ring

end Cost

end MeshLocality

/-! ### The setting -/

namespace MeshData
open RingData DiskData RingGeometry

section Defs
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] (A : MeshData G) {b : ℝ} (exc : Finset (Vtx A.n))
  (ξ : ∀ v, Cfg (A.dsk v) q)

/-- **A Hamiltonian of the opened mesh.** The ordinary terms are kept terms, and every large term acts on the
support of a field of an opened disk. The large terms are arbitrary. There can be several of them on one
field, and some fields can be absent. -/
structure IsMeshHam {B : Type*} (P : CoreHam L q ρ₀ b B) : Prop where
  kept : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → A.Kept exc ξ Z
  core : ∀ i, ∃ v ∉ exc, ∃ a, P.core i ⊆ (A.dsk v).fld (ξ v).σ a

/-- The supports of all fields of the opened disks. -/
def allFields : Finset (Site L) := excᶜ.biUnion fun v => (A.dsk v).flds (ξ v).σ

open Classical in
/-- **The kept terms that cross one of the given curves or lines.** The pair `(v, n)` in `I₁` stands for the
closed curve at distance `n` from the junction `v`, and `(e, j)` in `I₂` for the designated line `j` of the
edge `e`. -/
def crossTerms (I₁ : Finset (Vtx A.n × ℕ)) (I₂ : Finset (Edg A.n × Fin 6)) : Finset (Finset (Site L)) :=
  {Z | DiamLE Z ρ₀ ∧ A.Kept exc ξ Z ∧
    ((∃ i ∈ I₁, A.CrossesBox i.1 i.2 Z) ∨ ∃ i ∈ I₂, A.CrossesLine i.1 i.2 Z)}

/-- **The sites near the curves and lines**: within `κ s` of a kept term that crosses one of them. -/
def lineSites (I₁ : Finset (Vtx A.n × ℕ)) (I₂ : Finset (Edg A.n × Fin 6)) (κ : ℕ) : Finset (Site L) :=
  thicken ((A.crossTerms exc ξ I₁ I₂).biUnion id) (κ * G.s)

/-- The corridor without the first `k` and the last `k` chambers. -/
def innerCorr (e : Edg A.n) (k : ℕ) : Finset (Site L) :=
  {x ∈ A.corr e | k ≤ A.chamber e x ∧ A.chamber e x + k < A.numCh}

end Defs

section Facts
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {exc : Finset (Vtx A.n)}
  {ξ : ∀ v, Cfg (A.dsk v) q} {I₁ I₁' : Finset (Vtx A.n × ℕ)} {I₂ I₂' : Finset (Edg A.n × Fin 6)}
  {κ κ' n l : ℕ}
  {v v' : Vtx A.n} {e e' : Edg A.n} {k : Fin A.K} {j : Fin 6} {Z : Finset (Site L)} {x y p : Site L}

theorem mem_allFields : x ∈ A.allFields exc ξ ↔ ∃ v ∉ exc, ∃ a, x ∈ (A.dsk v).fld (ξ v).σ a := by
  simp only [allFields, mem_biUnion, mem_compl, mem_flds]

theorem mem_crossTerms : Z ∈ A.crossTerms exc ξ I₁ I₂ ↔ DiamLE Z ρ₀ ∧ A.Kept exc ξ Z ∧
    ((∃ i ∈ I₁, A.CrossesBox i.1 i.2 Z) ∨ ∃ i ∈ I₂, A.CrossesLine i.1 i.2 Z) := by
  classical exact mem_filter_univ Z

theorem mem_innerCorr {k : ℕ} : x ∈ A.innerCorr e k ↔
    x ∈ A.corr e ∧ k ≤ A.chamber e x ∧ A.chamber e x + k < A.numCh := mem_filter

theorem innerCorr_subset (e : Edg A.n) (k : ℕ) : A.innerCorr e k ⊆ A.corr e := filter_subset _ _

theorem innerCorr_mono {k k' : ℕ} (h : k ≤ k') : A.innerCorr e k' ⊆ A.innerCorr e k := fun x hx => by
  obtain ⟨h₁, h₂, h₃⟩ := mem_innerCorr.mp hx
  exact mem_innerCorr.mpr ⟨h₁, by omega, by omega⟩

/-- The region `A.middle e` of `CorridorChambers.lean` lies in the inner chambers. -/
theorem middle_subset_innerCorr (A : MeshData G) (e : Edg A.n) : A.middle e ⊆ A.innerCorr e (A.numCh / 8) :=
  fun _ hx => mem_innerCorr.mpr ⟨(mem_middle.mp hx).1, (middle_spec hx).1⟩

theorem IsMeshHam.cores_subset {B : Type*} [Fintype B] {P : CoreHam L q ρ₀ b B} (h : A.IsMeshHam exc ξ P) :
    P.cores ⊆ A.allFields exc ξ := fun x hx => by
  obtain ⟨i, -, hi⟩ := mem_biUnion.mp hx
  obtain ⟨v, hv, a, h⟩ := h.core i
  exact mem_allFields.mpr ⟨v, hv, a, h hi⟩

theorem crossTerms_mono (h₁ : I₁ ⊆ I₁') (h₂ : I₂ ⊆ I₂') :
    A.crossTerms exc ξ I₁ I₂ ⊆ A.crossTerms exc ξ I₁' I₂' := fun Z hZ => by
  obtain ⟨h₃, h₄, h₅⟩ := mem_crossTerms.mp hZ
  exact mem_crossTerms.mpr ⟨h₃, h₄, h₅.imp (fun ⟨i, hi, h⟩ => ⟨i, h₁ hi, h⟩) fun ⟨i, hi, h⟩ => ⟨i, h₂ hi, h⟩⟩

theorem lineSites_mono (h₁ : I₁ ⊆ I₁') (h₂ : I₂ ⊆ I₂') (hκ : κ ≤ κ') :
    A.lineSites exc ξ I₁ I₂ κ ⊆ A.lineSites exc ξ I₁' I₂' κ' :=
  thicken_mono (biUnion_subset_biUnion_of_subset_left _ (crossTerms_mono h₁ h₂)) (Nat.mul_le_mul_right _ hκ)

/-- The neighborhoods of the crossing terms. -/
theorem thicken_subset_lineSites (hZ : Z ∈ A.crossTerms exc ξ I₁ I₂) (hl : l ≤ κ * G.s) :
    thicken Z l ⊆ A.lineSites exc ξ I₁ I₂ κ :=
  thicken_mono (subset_biUnion_of_mem id hZ) hl

/-- The neighborhoods of a set of crossing terms, in the form of the lists for the ratios of cuts. -/
theorem nbhd_subset_lineSites {C : Finset (Finset (Site L))} (hC : C ⊆ A.crossTerms exc ξ I₁ I₂)
    (hl : l ≤ κ * G.s) : nbhd (C.biUnion id) l ⊆ A.lineSites exc ξ I₁ I₂ κ := by
  rw [LineLists.nbhd_eq_thicken]
  exact thicken_mono (biUnion_subset_biUnion_of_subset_left _ hC) hl

/-! ### Curves, lines and fields -/

/-- **The closed curves are far from all fields.** -/
theorem le_dist_of_crossesBox (hZ : DiamLE Z ρ₀) (hn : A.r + A.D / 4 ≤ n) (hn' : n ≤ A.r + 2 * A.D)
    (h : A.CrossesBox v n Z) (hx : x ∈ Z) {σ : (A.dsk v').Choice} {a : (A.dsk v').Arc}
    (hy : y ∈ (A.dsk v').fld σ a) : A.D ≤ 5 * Site.dist x y := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  obtain ⟨h₁, h₂⟩ := rho_of_cross_box hZ h hx
  have h₃ : (A.dsk v').rho y ≤ A.r + 30 * A.hmax := (rho_of_mem_fld hy).2
  by_cases e : v = v'
  · subst e
    have h₄ := (A.dsk v).toRingData.rho_le_add x y
    have h₅ := supDist_le_dist x y
    omega
  · have := le_dist_of_rho_le (R := 2 * A.r) e (p := x) (q := y) (by omega) (by omega)
    omega

/-- **Crossing terms near a field.** If a kept term crosses the line of a central mark and comes close to a
field, then it is a term of the opened disk that contains this field, and it crosses the line of this mark on
the face at the edge. -/
theorem near_field_of_crossesMark (hk : A.Central k) (hZ : DiamLE Z ρ₀) (hK : A.Kept exc ξ Z)
    (hc : A.CrossesMark e k Z) (hv : v ∉ exc) {a : (A.dsk v).Arc} (hx : x ∈ Z)
    (hy : y ∈ (A.dsk v).fld (ξ v).σ a) (hd : 8 * Site.dist x y ≤ A.D) : ∃ f, edgeAt v f = e ∧
      Z ⊆ (A.dsk v).disk ∧ (A.dsk v).IsOuter (ξ v).σ Z ∧ (A.dsk v).Crosses (f, k) Z := by
  have h₀ := A.toDiskLengths.scales
  have h₁ : (A.dsk v).rho y ≤ A.r + 30 * A.hmax := (rho_of_mem_fld hy).2
  have hrho : ∀ z ∈ Z, (A.dsk v).rho z < A.r + A.D := fun z hz => by
    have h₂ := (A.dsk v).toRingData.rho_le_add x y
    have h₃ := supDist_le_dist x y
    have h₄ := (A.dsk v).toRingData.rho_le_add z x
    have h₅ := (supDist_le_dist z x).trans (hZ z hz x hx)
    omega
  have hZd : Z ⊆ (A.dsk v).disk := fun z hz => mem_disk_of_rho_lt (hrho z hz)
  have ho := (kept_iff_isOuter hv ⟨x, hx⟩ hZd).mp hK
  have hr : Disjoint Z A.removed := (hK.disjoint_removed_or hZ).resolve_right fun ⟨v', hv', h⟩ =>
    hv (vtx_of_subset_disk ⟨x, hx⟩ hZd h ▸ hv')
  obtain ⟨f, rfl⟩ : ∃ f, edgeAt v f = e := by
    rcases vtx_of_crossesMark (v := v) hk hZ hc hx (by have := hrho x hx; omega) with rfl | rfl
    exacts [⟨_, edgeAt_fst e⟩, ⟨_, edgeAt_tip e⟩]
  exact ⟨f, rfl, hZd, ho, (crossesMark_edgeAt_iff hk hZ hr hZd).mp hc⟩

/-- **The distance to the end of a line.** In the situation of `near_field_of_crossesMark` the term is as
close to the rim of the opening as to the field, up to a factor. -/
theorem dist_rim_le_of_crosses (hZ : DiamLE Z ρ₀) {f : Fin 4} (hd : Z ⊆ (A.dsk v).disk)
    (ho : (A.dsk v).IsOuter (ξ v).σ Z) (hc : (A.dsk v).Crosses (f, k) Z) {a : (A.dsk v).Arc} (hx : x ∈ Z)
    (hy : y ∈ (A.dsk v).fld (ξ v).σ a) : (A.dsk v).elev (ξ v).σ (f, k) x ≤ 2 * Site.dist x y ∧
      Site.dist x ((A.dsk v).rim (ξ v).σ (f, k)) ≤ 2 * (Site.dist x y + (ρ₀ + A.w + 1)) := by
  obtain ⟨-, h₁, h₂⟩ := elev_of_crosses_disk hZ ho hd hc hx
  have h₃ := (elev_bounds_disk hZ ho hd hc hx).1 a y hy
  have h₄ := dist_rim_le (R := (A.dsk v).toRingData) (σ := (ξ v).σ) (μ := (f, k)) (x := x) (by omega)
  have h₅ : (A.dsk v).w = A.w := rfl
  omega

end Facts

end MeshData

/-! ### Hamiltonians given by atoms -/

section Atoms
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {ι : Type*} {σ : Schedule (Site L) ι}
  {H : Interaction L q r₀ b} {k : σ.Ops q} {I : Finset ι} {ord : ι → Prop}

open Classical in
/-- **The terms of `CoreHam.ofAtoms` inside a region.** -/
theorem MeshLocality.ofAtoms_ham (hk : ∀ c ∈ I, ord c → k c ≠ 0 → k c = H.term (σ.S c))
    (hS : ∀ c ∈ I, ∀ c' ∈ I, ord c → ord c' → k c ≠ 0 → k c' ≠ 0 → σ.S c = σ.S c' → c = c')
    (Ω : Finset (Site L)) : (CoreHam.ofAtoms H k I ord).ham Ω = ∑ c ∈ I with σ.S c ⊆ Ω, k c := by
  have h1 : ∑ Z ∈ (CoreHam.ofAtoms H k I ord).F with Z ⊆ Ω, H.term Z =
      ∑ c ∈ I with (ord c ∧ k c ≠ 0) ∧ σ.S c ⊆ Ω, k c := by
    change ∑ Z ∈ ((I.filter fun c => ord c ∧ k c ≠ 0).image σ.S) with Z ⊆ Ω, H.term Z = _
    rw [filter_image, sum_image fun c hc c' hc' h => ?_, filter_filter]
    · refine sum_congr rfl fun c hc => ?_
      obtain ⟨h1, ⟨h2, h3⟩, -⟩ := mem_filter.mp hc
      exact (hk c h1 h2 h3).symm
    · obtain ⟨h1, h2, h3⟩ := mem_filter.mp (mem_filter.mp hc).1
      obtain ⟨h1', h2', h3'⟩ := mem_filter.mp (mem_filter.mp hc').1
      exact hS c h1 c' h1' h2 h2' h3 h3' h
  have h2 : ∑ i with (CoreHam.ofAtoms H k I ord).core i ⊆ Ω, (CoreHam.ofAtoms H k I ord).big i =
      ∑ c ∈ I with (¬ ord c ∧ k c ≠ 0) ∧ σ.S c ⊆ Ω, k c := by
    change ∑ i ∈ (univ : Finset (I.filter fun c => ¬ ord c ∧ k c ≠ 0)) with σ.S i.1 ⊆ Ω, k i.1 = _
    rw [sum_filter, sum_coe_sort (I.filter fun c => ¬ ord c ∧ k c ≠ 0) fun c => if σ.S c ⊆ Ω then k c else 0,
      ← sum_filter, filter_filter]
  have h3 : ∑ c ∈ I with σ.S c ⊆ Ω, k c = ∑ c ∈ I with k c ≠ 0 ∧ σ.S c ⊆ Ω, k c := by
    rw [← sum_filter_ne_zero, filter_filter]
    exact sum_congr (filter_congr fun c _ => and_comm) fun _ _ => rfl
  change ∑ Z ∈ (CoreHam.ofAtoms H k I ord).F with Z ⊆ Ω, H.term Z +
    ∑ i with (CoreHam.ofAtoms H k I ord).core i ⊆ Ω, (CoreHam.ofAtoms H k I ord).big i = _
  rw [h1, h2, h3, ← sum_filter_add_sum_filter_not (I.filter fun c => k c ≠ 0 ∧ σ.S c ⊆ Ω) ord, filter_filter,
    filter_filter]
  congr 1 <;> refine sum_congr (filter_congr fun c _ => ?_) fun _ _ => rfl <;> tauto

end Atoms

namespace MeshData
open RingData DiskData RingGeometry

section Atoms
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {σ : Schedule (Site L) (Finset (Site L))} {k : σ.Ops q}
  {I : Finset (Finset (Site L))}

/-- **Sums of the operators `kop`** over any set `I` of atoms are Hamiltonians of the opened mesh. The
operators can also be zero, so this applies after cuts and to parts of the amplitude. The index of an atom is
its support. -/
theorem isMeshHam_ofAtoms (hσ : ∀ Z, σ.S Z = Z) (hk : ∀ Z ∈ I, k Z ≠ 0 → k Z = A.kop H exc ξ Z) :
    A.IsMeshHam exc ξ (CoreHam.ofAtoms H k I fun Z => DiamLE Z ρ₀) ∧
      (CoreHam.ofAtoms H k I fun Z => DiamLE Z ρ₀).total = ∑ Z ∈ I, k Z ∧
      ∀ Ω, (CoreHam.ofAtoms H k I fun Z => DiamLE Z ρ₀).ham Ω = ∑ Z ∈ I with Z ⊆ Ω, k Z := by
  classical
  have key : ∀ Z ∈ I, DiamLE Z ρ₀ → k Z ≠ 0 → A.Kept exc ξ Z ∧ k Z = H.term Z := fun Z hZ hd h0 => by
    have e := hk Z hZ h0
    rw [e] at h0
    rcases kop_cases h0 with ⟨v, -, a, rfl, -⟩ | ⟨-, h₁, -, h₂⟩
    · exact absurd hd ((A.dsk v).not_diamLE_fld _ a)
    · exact ⟨h₁, e.trans h₂⟩
  have h₁ : ∀ c ∈ I, DiamLE c ρ₀ → k c ≠ 0 → k c = H.term (σ.S c) := fun c hc hd h0 => by
    rw [hσ]; exact (key c hc hd h0).2
  have h₂ : ∀ c ∈ I, ∀ c' ∈ I, DiamLE c ρ₀ → DiamLE c' ρ₀ → k c ≠ 0 → k c' ≠ 0 → σ.S c = σ.S c' → c = c' :=
    fun c _ c' _ _ _ _ _ h => by rwa [hσ, hσ] at h
  refine ⟨⟨fun Z hZ _ => ?_, fun i => ?_⟩, CoreHam.ofAtoms_total h₁ h₂, fun Ω => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp hZ
    obtain ⟨h₃, h₄, h₅⟩ := mem_filter.mp hc
    rw [hσ]; exact (key c h₃ h₄ h₅).1
  · obtain ⟨h₃, h₄, h₅⟩ := mem_filter.mp i.2
    have e := hk _ h₃ h₅
    rw [e] at h₅
    rcases kop_cases h₅ with ⟨v, hv, a, h₆, -⟩ | ⟨hd, -⟩
    · exact ⟨v, hv, a, by change σ.S i.1 ⊆ _; rw [hσ, h₆]⟩
    · exact absurd hd h₄
  · rw [MeshLocality.ofAtoms_ham h₁ h₂]
    exact sum_congr (filter_congr fun c _ => by rw [hσ]) fun _ _ => rfl

end Atoms

end MeshData

/-! ### Positions of the curves and lines -/

namespace MeshLocality
open RingData DiskData RingGeometry MeshData

section Positions
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {exc : Finset (Vtx A.n)}
  {ξ : ∀ v, Cfg (A.dsk v) q} {I₁ : Finset (Vtx A.n × ℕ)} {I₂ : Finset (Edg A.n × Fin 6)} {κ n l₀ l₁ : ℕ}
  {v v' : Vtx A.n} {e e' : Edg A.n} {k : Fin A.K} {j : Fin 6} {Z S₀ : Finset (Site L)} {x y p : Site L}
  {f : Fin 4}

/-- The rims of the openings at the two ends of a line. -/
def endRim (A : MeshData G) (ξ : ∀ v, Cfg (A.dsk v) q) (i : (Edg A.n × Fin 6) × Bool) : Site L :=
  if i.2 then (A.dsk (tip i.1.1)).rim (ξ (tip i.1.1)).σ (inn i.1.1.2, A.labAt i.1.2)
  else (A.dsk i.1.1.1).rim (ξ i.1.1.1).σ (out i.1.1.2, A.labAt i.1.2)

/-- The normal coordinate in the column of an edge. -/
theorem nrm_nonneg_of_col (h : A.col (lon (edgeAt v f).2 p) = lon (edgeAt v f).2 (edgeAt v f).1) :
    0 ≤ (A.dsk v).nrm f p := by
  rcases edgeAt_spec v f with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · generalize edgeAt v f = e at *
    subst h₁ h₂
    rw [(coords_fst e p).1]
    exact (disp_of_col h).1
  · generalize edgeAt v f = e at *
    subst h₁ h₂
    rw [(coords_tip e p).1]
    have h₃ := disp_of_col h
    have h₄ := disp_of_col' h
    change A.lg' e p = _ at h₄
    omega

/-- The position of the inner chambers. -/
theorem tr_of_mem_innerCorr (h : y ∈ A.innerCorr e (A.numCh / 8 - 1)) :
    A.linePos e 1 + (A.r / 100 : ℕ) ≤ A.tr e y ∧ A.tr e y + (A.r / 100 : ℕ) < A.linePos e 4 := by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨h₁, h₂, h₃⟩ := mem_innerCorr.mp h
  obtain ⟨n₁, n₂, n₃⟩ := A.numCh_bounds
  obtain ⟨c, hc⟩ : ∃ c, A.numCh / 8 - 1 = c := ⟨_, rfl⟩
  rw [hc] at h₂ h₃
  have h₄ := tr_of_notMem_terminals (k := c) h₁ (by omega) fun h => by
    have := (mem_terminals.mp h).2; omega
  have h₅ : A.u * A.numCh ≤ A.u * (8 * c + 15) := Nat.mul_le_mul_left _ (by omega)
  have h₆ : A.u * (8 * c + 15) = 8 * (A.u * c) + 15 * A.u := by ring
  have h₇ : (A.u : ℤ) * (c : ℤ) = ((A.u * c : ℕ) : ℤ) := (Nat.cast_mul _ _).symm
  rw [h₇] at h₄
  omega

/-- Every designated line lies near one of the two cut lines, or outside of them. -/
theorem linePos_near_cut (e : Edg A.n) (j : Fin 6) :
    A.linePos e j ≤ A.linePos e 1 + 2 * A.D₁ ∨ A.linePos e 4 ≤ A.linePos e j + 2 * A.D₁ := by
  have h₀ := A.toDiskLengths.scales
  have l₁ := linePos_near e 1
  have l₄ := linePos_near e 4
  have lj := linePos_near e j
  have h : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases h j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [lineTarget, Matrix.cons_val] at l₁ l₄ lj
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr (by omega)
  · exact .inr (by omega)
  · exact .inr (by omega)

/-- The inner chambers are far from the lines of the same edge. -/
theorem le_dist_line_same (hy : y ∈ A.innerCorr e (A.numCh / 8 - 1))
    (hp : (A.tr e p - A.linePos e j).natAbs ≤ ρ₀) : A.r ≤ 200 * Site.dist p y := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  obtain ⟨-, y₂, -⟩ := tr_le_of_mem (mem_union_left (A.band e) (innerCorr_subset e _ hy))
  have t₁ := tr_of_mem_innerCorr hy
  have hl := linePos_near_cut e j
  have hlj := natAbs_linePos_le e j
  have h₁ : cyc (tra e.2 p - tra e.2 y) = (A.tr e p - A.tr e y).natAbs := cyc_sub_eq_displ
    (by change 2 * (A.tr e p - A.tr e y).natAbs < L; omega)
  have h₂ := dist_eq e.2 p y
  omega

/-- A site of a corridor is far from the other lines inside a disk. -/
theorem le_dist_line_disk {f f' : Fin 4} (hf : f ≠ f')
    (hy : A.col (lon (edgeAt v f).2 y) = lon (edgeAt v f).2 (edgeAt v f).1)
    (hy' : 4 * (A.tr (edgeAt v f) y).natAbs ≤ A.r) (hyr : y ∉ A.removed) (hyv : (A.dsk v).rho y ≤ 2 * A.r)
    (hp : A.col (lon (edgeAt v f').2 p) = lon (edgeAt v f').2 (edgeAt v f').1)
    (hp' : 4 * (A.tr (edgeAt v f') p).natAbs ≤ A.r) (hpv : (A.dsk v).rho p ≤ 2 * A.r) :
    A.r ≤ 2 * Site.dist p y := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := le_nrm_of_notMem hy hy' hyr
  have h₂ := nrm_nonneg_of_col hp
  have h₃ := (A.dsk v).toRingData.nrm_le_of_ne hf p
  have h₄ : (A.dsk v).tan f' p = A.tr (edgeAt v f') p := (edgeAt_coords v f' p).1
  have hsup := supDist_le_dist p y
  rw [(A.dsk v).toRingData.supDist_eq_face f (by omega)] at hsup
  rw [h₄] at h₃
  omega

/-- A set that is away from a closed curve is far from the terms that cross it. -/
theorem le_dist_of_crossesBox_of_rho (hZ : DiamLE Z ρ₀) (h : A.CrossesBox v n Z) (hx : x ∈ Z)
    (hy : (A.dsk v).rho y + A.D / 8 ≤ n ∨ n + A.D / 8 ≤ (A.dsk v).rho y) : A.D ≤ 10 * Site.dist x y := by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨h₁, h₂⟩ := rho_of_cross_box hZ h hx
  have h₃ := (A.dsk v).toRingData.rho_le_add x y
  have h₄ := (A.dsk v).toRingData.rho_le_add' x y
  have h₅ := supDist_le_dist x y
  omega

end Positions

end MeshLocality

/-! ### Few balls at the fields, and the inner chambers -/

namespace MeshData
open RingData DiskData RingGeometry MeshLocality

section Balls
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {exc : Finset (Vtx A.n)}
  {ξ : ∀ v, Cfg (A.dsk v) q} {I₁ : Finset (Vtx A.n × ℕ)} {I₂ : Finset (Edg A.n × Fin 6)} {κ n l₀ l₁ : ℕ}
  {v v' : Vtx A.n} {e e' : Edg A.n} {k : Fin A.K} {j : Fin 6} {Z S₀ : Finset (Site L)} {x y p : Site L}
  {f : Fin 4}

/-- **Few balls at the fields.** As seen from the fields, the curves are far away, and the lines come close
only at their ends. So the crossing terms near the fields lie in two balls for every line. -/
theorem fewBalls_allFields (hI₁ : ∀ i ∈ I₁, A.r + A.D / 4 ≤ i.2 ∧ i.2 ≤ A.r + 2 * A.D) {c : ℕ}
    (hl₀ : ρ₀ + A.w + 1 ≤ c * l₀) (hl₁ : 8 * l₁ ≤ A.D) :
    FewBalls ((A.crossTerms exc ξ I₁ I₂).biUnion id) (A.allFields exc ξ) (2 * #I₂) (2 * (c + 1)) l₀ l₁ := by
  have h₀ := A.toDiskLengths.scales
  refine (FewBalls.of_tips (I := I₂ ×ˢ (univ : Finset Bool)) (C := 2) (a := c) (w := ρ₀ + A.w + 1)
    (endRim A ξ) hl₀ fun x hx y hy hxy => ?_).mono Subset.rfl Subset.rfl
      (by rw [card_product, card_univ, Fintype.card_bool, Nat.mul_comm]) le_rfl le_rfl le_rfl
  obtain ⟨Z, hZ, hx⟩ := mem_biUnion.mp hx
  obtain ⟨hZ, hK, hc⟩ := mem_crossTerms.mp hZ
  obtain ⟨v, hv, a, hy⟩ := mem_allFields.mp hy
  rcases hc with ⟨i, hi, hc⟩ | ⟨i, hi, hc⟩
  · have h₁ := le_dist_of_crossesBox hZ (hI₁ i hi).1 (hI₁ i hi).2 hc hx hy
    omega
  · obtain ⟨f, hf, hd, ho, hc⟩ := near_field_of_crossesMark (central_labAt A i.2) hZ hK hc hv hx hy (by omega)
    have h₁ := (dist_rim_le_of_crosses hZ hd ho hc hx hy).2
    rcases edgeAt_eq_iff.mp hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(i, false), mem_product.mpr ⟨hi, mem_univ _⟩, h₁⟩
    · exact ⟨(i, true), mem_product.mpr ⟨hi, mem_univ _⟩, h₁⟩

/-- **The inner chambers of a corridor are far from all designated lines**, also from those in other corridors
and inside the disks. -/
theorem le_dist_of_crossesLine_of_inner (hZ : DiamLE Z ρ₀) (h : A.CrossesLine e' j Z) (hx : x ∈ Z)
    (hy : y ∈ A.innerCorr e (A.numCh / 8 - 1)) : A.D ≤ Site.dist x y := by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨p, hp, hp₁, hp₂⟩ := tr_le_of_crossesMark hZ h
  rw [← linePos_eq] at hp₂
  by_contra hcon
  have hpy : Site.dist p y < A.D + ρ₀ := by
    have h₁ := hZ p hp x hx
    have h₂ := Site.dist_triangle p x y
    omega
  by_cases he : e' = e
  · subst he
    have := le_dist_line_same hy hp₂
    omega
  have hyc := innerCorr_subset e _ hy
  obtain ⟨y₁, y₂, y₃⟩ := tr_le_of_mem (mem_union_left (A.band e) hyc)
  have hlj := natAbs_linePos_le e' j
  by_cases hpr : p ∈ A.removed
  · -- inside a disk
    obtain ⟨v, hv⟩ := mem_removed.mp hpr
    have hyv : (A.dsk v).rho y ≤ 2 * A.r := by
      have h₁ := (A.dsk v).toRingData.rho_le_add' p y
      have h₂ := supDist_le_dist p y
      omega
    obtain ⟨f, hf⟩ : ∃ f, edgeAt v f = e := by
      rcases vtx_of_near_axis (v := v) y₁ (by omega) (by omega) with rfl | rfl
      exacts [⟨_, edgeAt_fst e⟩, ⟨_, edgeAt_tip e⟩]
    obtain ⟨f', hf'⟩ : ∃ f', edgeAt v f' = e' := by
      rcases vtx_of_near_axis (v := v) hp₁ (by omega) (by omega) with rfl | rfl
      exacts [⟨_, edgeAt_fst e'⟩, ⟨_, edgeAt_tip e'⟩]
    subst hf hf'
    have := le_dist_line_disk (p := p) (y := y) (v := v) (f := f) (f' := f') (fun h => he (by rw [h])) y₁
      (by omega) y₃ hyv hp₁ (by omega) (by omega)
    omega
  · -- in the bands of another edge
    have h₁ : p ∈ A.band e' := strip_subset_band (w := ρ₀) (j := j) (by omega)
      (mem_markStrip.mpr ⟨hp₁, by rwa [← linePos_eq], hpr⟩)
    have h₂ := dist_corr_corr (Ne.symm he) (mem_union_left _ hyc) (mem_union_right _ h₁)
    rw [Site.dist_comm] at h₂
    omega

end Balls

end MeshData

/-! ### The inner part of a corridor as a region cut at walls -/

namespace MeshLocality
open RingData DiskData RingGeometry MeshData SeamScales

/-- The number of mark lines between a chamber and the chambers `n / 8 - 2, …, n - n / 8 + 1`, where
`n = numCh`. -/
def chWall (n c : ℕ) : ℕ := max (n / 8 - 2 - c) (c + n / 8 - 1 - n)

/-- **The level function in a corridor.** Outside of the corridor it is large. -/
def corrLevel {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] (A : MeshData G) (e : Edg A.n) (x : Site L) : ℕ :=
  if x ∈ A.corr e then chWall A.numCh (A.chamber e x) else A.numCh

theorem corrLevel_of_mem {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {e : Edg A.n} {x : Site L}
    (h : x ∈ A.corr e) : corrLevel A e x = chWall A.numCh (A.chamber e x) := if_pos h

section Chambers
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {e : Edg A.n} {v : Vtx A.n} {x y : Site L}
  {Z : Finset (Site L)}

/-- The chambers of a term differ by at most one. -/
theorem chamber_le_add_one (hZ : DiamLE Z ρ₀) (hc : Z ⊆ A.corr e) (hx : x ∈ Z) (hy : y ∈ Z) :
    A.chamber e x ≤ A.chamber e y + 1 := by
  have h₀ := A.toDiskLengths.scales
  by_contra h
  have h₁ := mul_le_dist_of_chamber (k := 1) (hc hx) (hc hy) (.inr (by omega))
  have h₂ := hZ x hx y hy
  omega

/-- The disk of a field in a corridor is one of the two disks at its ends. -/
theorem exists_isEnd (hx : x ∈ A.corr e) (hv : x ∈ (A.dsk v).disk) : v = e.1 ∧ A.IsEnd e v (out e.2) ∨
    v = tip e ∧ A.IsEnd e v (inn e.2) := by
  rcases vtx_of_mem_slab (central_labAt A 1) (central_labAt A 4) hx hv with rfl | rfl
  exacts [.inl ⟨rfl, isEnd_fst e⟩, .inr ⟨rfl, isEnd_tip e⟩]

/-- The sites above the openings of the two marks between the chambers `c` and `c + 1`. -/
def chBox (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (e : Edg A.n) (c : ℕ) : Finset (Site L) :=
  (A.dsk e.1).lineBox (ξ e.1).σ (A.endMark e.1 (out e.2) (c + 1)) (3 * t.h₀) ∪
    (A.dsk (tip e)).lineBox (ξ (tip e)).σ (A.endMark (tip e) (inn e.2) (c + 1)) (3 * t.h₀)

theorem card_chBox_le (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (e : Edg A.n) (c : ℕ) :
    #(chBox t ξ e c) ≤ t.wallSize ρ₀ := by
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_lineBox_le (R := (A.dsk e.1).toRingData) _ _ _)
    (card_lineBox_le (R := (A.dsk (tip e)).toRingData) _ _ _)).trans (le_of_eq ?_))
  change (2 * ρ₀ + 1) * (2 * (3 * t.h₀) + ρ₀) + (2 * ρ₀ + 1) * (2 * (3 * t.h₀) + ρ₀) = _
  rw [wallSize]; ring

/-- There are more chambers than walls at the end of a line. -/
theorem kw_le_chambers (t : SeamScales A) : t.kw ≤ A.numCh / 8 - 2 - A.numCh / 16 := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.kw_le
  have h₂ := A.numCh_bounds.1
  have h₃ : A.u * (10 ^ 8 * (t.kw + 1)) ≤ A.u * A.numCh := by
    have e₁ : A.u * (10 ^ 8 * (t.kw + 1)) = 10 ^ 6 * (100 * A.u * (t.kw + 1)) := by ring
    omega
  have h₄ := Nat.le_of_mul_le_mul_left h₃ (by omega)
  omega

end Chambers

end MeshLocality

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshLocality

section Corridor
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {exc : Finset (Vtx A.n)}
  {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {e : Edg A.n} {v : Vtx A.n} {x y : Site L}
  {S₀ Z : Finset (Site L)} {B : Type*} [Fintype B] {P : CoreHam L q ρ₀ b B}

/-- **The region for a start in the inner chambers of a corridor**: the sites within `3 h₀` of the start or of
a core, without the outer sixteenths of the chambers. -/
def corrEnd (t : SeamScales A) (P : CoreHam L q ρ₀ b B) (e : Edg A.n) (S₀ : Finset (Site L)) :
    Finset (Site L) :=
  A.innerCorr e (A.numCh / 16) ∩ P.near S₀ (3 * t.h₀)

/-- **The walls in a corridor.** Let the start lie in the inner chambers, and let all terms lie in the
corridor. The terms between two chambers that come close to a field lie above the opening of the mark between
them. -/
theorem walls_corrEnd (t : SeamScales A) (hP : A.IsMeshHam exc ξ P)
    (hS : S₀ ⊆ A.innerCorr e (A.numCh / 8 - 1))
    (hF : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ A.corr e) (hcore : ∀ i, P.core i ⊆ A.corr e) :
    P.Walls S₀ (t.corrEnd P e S₀) (3 * t.h₀) (corrLevel A e) (A.numCh / 8 - 2 - A.numCh / 16)
      (2 * t.wallSize ρ₀ * b) := by
  classical
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.scales
  have hn := A.numCh_bounds.2.2
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg P.H
  refine ⟨by positivity, fun x hx => ?_, fun i x hx y hy => ?_, fun Z hZ hn h0 x hx y hy => ?_,
    fun j hj => ?_, fun x hx hk => ?_⟩
  · -- the start
    obtain ⟨h₂, h₃, h₄⟩ := mem_innerCorr.mp (hS hx)
    rw [corrLevel_of_mem h₂, chWall]
    omega
  · -- the cores
    have hxc := hcore i hx
    have hyc := hcore i hy
    obtain ⟨v, hv, a, hc⟩ := hP.core i
    have hxd := cbox_subset v ((A.dsk v).fld_subset_cbox _ a (hc hx))
    rw [corrLevel_of_mem hxc, corrLevel_of_mem hyc]
    rcases exists_isEnd hxc hxd with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h.chamber_eq hxc hyc (hc hx) (hc hy)]
  · -- the ordinary terms
    have hc := hF Z hZ h0
    have h₂ := chamber_le_add_one (P.H.range Z h0) hc hx hy
    have h₃ := chamber_le_add_one (P.H.range Z h0) hc hy hx
    rw [corrLevel_of_mem (hc hx), corrLevel_of_mem (hc hy), chWall, chWall]
    omega
  · -- one wall
    set c₁ := A.numCh / 8 - 3 - j with hc₁
    set c₂ := A.numCh - A.numCh / 8 + 1 + j with hc₂
    set W := chBox t ξ e c₁ ∪ chBox t ξ e c₂ with hW
    have hsub : ∀ Z ∈ P.F, (Z ⊆ P.near S₀ (3 * t.h₀) ∧ (∃ x ∈ Z, corrLevel A e x = j) ∧
        ∃ y ∈ Z, corrLevel A e y = j + 1) → P.H.term Z ≠ 0 → Z.Nonempty ∧ Z ⊆ W := by
      rintro Z hZ ⟨hnear, ⟨x, hx, hxj⟩, y, hy, hyj⟩ h0
      have hc := hF Z hZ h0
      have hd := P.H.range Z h0
      have h₂ := chamber_le_add_one hd hc hx hy
      have h₃ := chamber_le_add_one hd hc hy hx
      rw [corrLevel_of_mem (hc hx), chWall] at hxj
      rw [corrLevel_of_mem (hc hy), chWall] at hyj
      -- the two chambers
      obtain ⟨c, p, hp, p', hp', h₄, h₅, hcW⟩ : ∃ c, ∃ p ∈ Z, ∃ p' ∈ Z, A.chamber e p = c ∧
          A.chamber e p' = c + 1 ∧ chBox t ξ e c ⊆ W := by
        by_cases h : A.chamber e y < A.numCh / 8
        · exact ⟨c₁, y, hy, x, hx, by omega, by omega, subset_union_left⟩
        · exact ⟨c₂, x, hx, y, hy, by omega, by omega, subset_union_right⟩
      refine ⟨⟨x, hx⟩, Subset.trans ?_ hcW⟩
      -- the term is close to a core
      obtain ⟨z, hz, hyz⟩ := P.mem_near.mp (hnear hy)
      have hz : z ∈ P.cores := (mem_union.mp hz).resolve_left fun hz => by
        obtain ⟨z₁, z₂, z₃⟩ := mem_innerCorr.mp (hS hz)
        have := mul_le_dist_of_chamber (k := 1) (hc hy) z₁ (by omega)
        omega
      obtain ⟨i, -, hz⟩ := mem_biUnion.mp hz
      obtain ⟨v, hv, a, hcv⟩ := hP.core i
      have hzd := cbox_subset v ((A.dsk v).fld_subset_cbox _ a (hcv hz))
      have ho := (hP.kept Z hZ h0).1 v hv
      rcases exists_isEnd (hcore i hz) hzd with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact (h.subset_lineBox hd hc ho hp hp' h₄ h₅ hy (hcv hz) (by omega) hyz).trans subset_union_left
      · exact (h.subset_lineBox hd hc ho hp hp' h₄ h₅ hy (hcv hz) (by omega) hyz).trans subset_union_right
    calc ∑ Z ∈ P.F with Z ⊆ P.near S₀ (3 * t.h₀) ∧ (∃ x ∈ Z, corrLevel A e x = j) ∧
          ∃ y ∈ Z, corrLevel A e y = j + 1, ‖P.H.term Z‖
        ≤ ∑ Z ∈ (univ.filter fun Z : Finset (Site L) => Z.Nonempty) with Scales.anchor Z ∈ W,
            ‖P.H.term Z‖ := by
          rw [← sum_filter_ne_zero]
          refine sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun _ _ _ => norm_nonneg _
          obtain ⟨hZ, h0⟩ := mem_filter.mp hZ
          obtain ⟨hZ, hZ'⟩ := mem_filter.mp hZ
          obtain ⟨h₂, h₃⟩ := hsub Z hZ hZ' (norm_ne_zero_iff.mp h0)
          exact mem_filter.mpr ⟨(mem_filter_univ Z).mpr h₂, h₃ (Scales.anchor_mem h₂)⟩
      _ ≤ #W * b := Scales.sum_anchor_le P.H (fun Z hZ => (mem_filter_univ Z).mp hZ) W
      _ ≤ 2 * t.wallSize ρ₀ * b := by
          refine mul_le_mul_of_nonneg_right ?_ hb
          have := (card_union_le (chBox t ξ e c₁) (chBox t ξ e c₂)).trans
            (Nat.add_le_add (card_chBox_le t ξ e c₁) (card_chBox_le t ξ e c₂))
          rw [← two_mul] at this
          exact_mod_cast this
  · -- the low levels lie in the region
    have hc : x ∈ A.corr e := by
      by_contra h
      rw [corrLevel, if_neg h] at hk
      omega
    rw [corrLevel_of_mem hc, chWall] at hk
    exact mem_inter.mpr ⟨mem_innerCorr.mpr ⟨hc, by omega, by omega⟩, hx⟩

/-- **The region in a corridor has the form of `CoreHam.IsCut`.** -/
theorem isCut_corrEnd (t : SeamScales A) (hP : A.IsMeshHam exc ξ P)
    (hS : S₀ ⊆ A.innerCorr e (A.numCh / 8 - 1))
    (hF : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ A.corr e) (hcore : ∀ i, P.core i ⊆ A.corr e) {C₀ T : ℝ}
    (hT : C₀ * (1 + 2 * t.wallSize ρ₀ * b) * T * (3 * t.h₀ : ℕ) ≤ t.kw) :
    P.IsCut C₀ T S₀ (3 * t.h₀) (t.corrEnd P e S₀) :=
  ⟨_, _, _, t.walls_corrEnd hP hS hF hcore, hT.trans (by exact_mod_cast kw_le_chambers t)⟩

end Corridor

end SeamScales

/-! ### The parameters -/

namespace MeshLocality

/-- The cost of the gates per unit length is this constant times the bound `K` of the tame list. -/
def costFactor (κ k₀ k₁ a Cs : ℕ) : ℕ :=
  costConst (1 + 2 * k₀) k₁ (2 * (Cs + 2) * 2 * (κ + a + 1 + 1) + (κ + a + 1)) (κ + a + 1)

/-- The constant in the condition on the size of the cells. -/
def cellConst (ρ₀ κ k₀ k₁ a Cs : ℕ) (κ₀ : ℝ) : ℝ :=
  5 * lineConst ρ₀ * (1 + costFactor κ k₀ k₁ a Cs * κ₀) +
    84 * lineConst ρ₀ * (2 * ρ₀ + 1) * Cs ^ 3 + 1000 * (κ + a + 1) * Cs

theorem one_le_cellConst (ρ₀ κ k₀ k₁ a Cs : ℕ) {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀) :
    1 ≤ cellConst ρ₀ κ k₀ k₁ a Cs κ₀ := by
  have h₁ : 1 ≤ lineConst ρ₀ := by
    have := LineLocality.one_le_range ρ₀
    rw [lineConst]; nlinarith
  have h₂ : (0 : ℝ) ≤ costFactor κ k₀ k₁ a Cs * κ₀ := by positivity
  have h₃ : (0 : ℝ) ≤ 84 * lineConst ρ₀ * (2 * ρ₀ + 1) * Cs ^ 3 := by positivity
  have h₄ : (0 : ℝ) ≤ 1000 * (κ + a + 1) * Cs := by positivity
  rw [cellConst]
  nlinarith

section Scalars
variable {ρ₀ κ k₀ k₁ a Cs s : ℕ} {κ₀ b T : ℝ}

/-- The size of the cells. -/
theorem le_of_log {C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (hs : C * (1 + b) ≤ Real.log s) :
    C ≤ s ∧ C ≤ Real.log s := by
  have h₁ : C ≤ C * (1 + b) := le_mul_of_one_le_right hC (by linarith)
  exact ⟨(h₁.trans hs).trans (Real.log_le_self (Nat.cast_nonneg s)), h₁.trans hs⟩

/-- **The relations between the parameters** of the locality theorem, for times up to `s ^ (1 / 3)`. -/
theorem lineScale (hb : 0 ≤ b) (hκ₀ : 0 ≤ κ₀) (hs : cellConst ρ₀ κ k₀ k₁ a Cs κ₀ * (1 + b) ≤ Real.log s)
    (hT : 1 ≤ T) (hT' : T ≤ (s : ℝ) ^ (1 / 3 : ℝ)) {l₀ v : ℕ} (hl₀ : s ≤ l₀) (hv : Real.log (v + 2) ≤ s) :
    LineScale (lineConst ρ₀) b T (costFactor κ k₀ k₁ a Cs * (κ₀ * (1 + b))) l₀ v := by
  set C := lineConst ρ₀ with hC
  set Cκ : ℝ := costFactor κ k₀ k₁ a Cs * κ₀ with hCκ
  have hC0 : 0 < C := lineConst_pos ρ₀
  have hCκ0 : 0 ≤ Cκ := by positivity
  have hCc : 5 * C * (1 + Cκ) ≤ cellConst ρ₀ κ k₀ k₁ a Cs κ₀ := by
    have h₃ : (0 : ℝ) ≤ 84 * C * (2 * ρ₀ + 1) * Cs ^ 3 := by positivity
    have h₄ : (0 : ℝ) ≤ 1000 * (κ + a + 1) * Cs := by positivity
    rw [cellConst]
    linarith
  have h₁ : 5 * C * (1 + Cκ) * (1 + b) ≤ Real.log s :=
    (mul_le_mul_of_nonneg_right hCc (by linarith)).trans hs
  have hs0 : (0 : ℝ) < s := by
    have := (le_of_log (s := s) hb (by positivity) h₁).1
    have h₂ : 0 < 5 * C * (1 + Cκ) := by positivity
    linarith
  have hsl : (s : ℝ) ≤ l₀ := by exact_mod_cast hl₀
  have h₂ : 0 ≤ C * (1 + b) := by positivity
  have h₃ : 5 * (C * (1 + b)) ≤ Real.log s := by
    refine le_trans ?_ h₁
    have : 0 ≤ C * Cκ * (1 + b) := by positivity
    nlinarith
  refine ⟨hT, by positivity, ?_, ?_, hv.trans hsl⟩
  · -- the times
    set x := Real.log s with hx
    have e₁ : (s : ℝ) ^ (1 / 3 : ℝ) = Real.exp (x / 3) := by
      rw [Real.rpow_def_of_pos hs0]; congr 1; ring
    have e₂ : Real.exp (x / 3) ^ 2 * Real.exp (x / 3) = s := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_log hs0]
      congr 1; push_cast; ring
    have h₄ : (C * (1 + b)) ^ 2 ≤ Real.exp (x / 3) := by
      have h₅ : 0 ≤ x / 3 := by linarith
      have h₆ := Real.quadratic_le_exp_of_nonneg h₅
      nlinarith
    calc (C * (1 + b) * T) ^ 2 = (C * (1 + b)) ^ 2 * T ^ 2 := by ring
      _ ≤ Real.exp (x / 3) * Real.exp (x / 3) ^ 2 := by
          refine mul_le_mul h₄ (pow_le_pow_left₀ (by linarith) (hT'.trans_eq e₁) 2) (sq_nonneg _)
            (Real.exp_pos _).le
      _ = s := by rw [mul_comm, e₂]
      _ ≤ l₀ := hsl
  · -- the costs
    refine le_trans ?_ (Real.log_le_log hs0 hsl)
    refine le_trans ?_ h₁
    have h₄ : C * (1 + Cκ * (1 + b)) ≤ C * (1 + Cκ) * (1 + b) := by
      have : 0 ≤ C * b := by positivity
      nlinarith
    have h₅ : 0 ≤ C * (1 + Cκ) * (1 + b) := by positivity
    have e : (costFactor κ k₀ k₁ a Cs : ℝ) * (κ₀ * (1 + b)) = Cκ * (1 + b) := by rw [hCκ]; ring
    rw [e]
    linarith

/-- The error in terms of the size of the cells. -/
theorem exp_neg_le {l : ℕ} (hs : 1 ≤ s) (h : s ≤ l) : Real.exp (-(lineRate ρ₀ * l * Real.log l)) ≤
    Real.exp (-(lineRate ρ₀ * s * Real.log s)) := by
  have h₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h₂ : (s : ℝ) ≤ l := by exact_mod_cast h
  have h₃ := (lineRate_pos ρ₀).le
  have h₄ := Real.log_nonneg h₁
  have h₅ := Real.log_le_log (by linarith) h₂
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  gcongr

end Scalars

end MeshLocality

namespace SeamScales
open MeshLocality

section Sizes
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} {A : MeshData G} {κ k₀ k₁ a Cs : ℕ} {κ₀ b T : ℝ}

/-- **The numerical conditions on the parameters of the seams.** The end blocks have height `O(s)`, and there
are at least about `s ^ 5` walls. -/
structure Tight (t : SeamScales A) (Cs : ℕ) : Prop where
  h₀_le : t.h₀ ≤ Cs * G.s
  le_kw : G.s ^ 5 ≤ Cs * t.kw

variable {t : SeamScales A} (ht : t.Tight Cs) (hb : 0 ≤ b) (hκ₀ : 0 ≤ κ₀)
  (hs : cellConst ρ₀ κ k₀ k₁ a Cs κ₀ * (1 + b) ≤ Real.log G.s)
include ht hb hκ₀ hs

/-- The radii are small compared with the width of the disks. -/
theorem Tight.mul_s_le : 1000 * ((κ + a + 1) * G.s) ≤ A.D := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.kw_le
  have hs0 := G.s_pos
  have h₂ : 1000 * (κ + a + 1) * Cs ≤ G.s := by
    have h₃ := (le_of_log (s := G.s) hb (zero_le_one.trans (one_le_cellConst ρ₀ κ k₀ k₁ a Cs hκ₀)) hs).1
    have h₄ : (1000 * (κ + a + 1) * Cs : ℝ) ≤ cellConst ρ₀ κ k₀ k₁ a Cs κ₀ := by
      have hC := (lineConst_pos ρ₀).le
      have h₅ : (0 : ℝ) ≤ 5 * lineConst ρ₀ * (1 + costFactor κ k₀ k₁ a Cs * κ₀) := by positivity
      have h₆ : (0 : ℝ) ≤ 84 * lineConst ρ₀ * (2 * ρ₀ + 1) * Cs ^ 3 := by positivity
      rw [cellConst]
      linarith
    exact_mod_cast h₄.trans h₃
  have hCs : 0 < Cs := Nat.pos_of_ne_zero fun h => by
    have := ht.le_kw
    rw [h, Nat.zero_mul] at this
    exact absurd this (not_le.mpr (by positivity))
  -- there are more walls than the constant
  have h₃ : 1000 * (κ + a + 1) ≤ t.kw := by
    refine Nat.le_of_mul_le_mul_left ?_ hCs
    calc Cs * (1000 * (κ + a + 1)) = 1000 * (κ + a + 1) * Cs := by ring
      _ ≤ G.s ^ 1 := by rwa [pow_one]
      _ ≤ G.s ^ 5 := Nat.pow_le_pow_right hs0 (by norm_num)
      _ ≤ Cs * t.kw := ht.le_kw
  have h₄ : G.s ≤ A.u := by have := G.s_le_side 0; omega
  calc 1000 * ((κ + a + 1) * G.s) = 1000 * (κ + a + 1) * G.s := by ring
    _ ≤ t.kw * A.u := Nat.mul_le_mul h₃ h₄
    _ ≤ 100 * A.u * (t.kw + 1) := by nlinarith
    _ ≤ A.D₁ := h₁
    _ ≤ A.D := by omega

/-- **There are enough walls** for times up to `s ^ (1 / 3)`. -/
theorem Tight.walls (hT : 1 ≤ T) (hT' : T ≤ (G.s : ℝ) ^ (1 / 3 : ℝ)) :
    lineConst ρ₀ * (1 + 2 * t.wallSize ρ₀ * b) * T * (3 * t.h₀ : ℕ) ≤ t.kw := by
  have h₀ := A.toDiskLengths.scales
  have hw : ρ₀ ≤ A.w := A.range_le
  have hwh := t.w_le
  set C := lineConst ρ₀ with hC
  have hC0 : 0 < C := lineConst_pos ρ₀
  have hs0 : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
  have hs1 : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
  obtain ⟨h₁, -⟩ := le_of_log (s := G.s) hb (zero_le_one.trans (one_le_cellConst ρ₀ κ k₀ k₁ a Cs hκ₀)) hs
  have h₂ : 84 * C * (2 * ρ₀ + 1) * Cs ^ 3 ≤ G.s := by
    refine le_trans ?_ h₁
    have h₅ : (0 : ℝ) ≤ 5 * C * (1 + costFactor κ k₀ k₁ a Cs * κ₀) := by positivity
    have h₆ : (0 : ℝ) ≤ 1000 * (κ + a + 1) * Cs := by positivity
    rw [cellConst]
    linarith
  -- the slope and the time
  have hy : 1 + b ≤ G.s := by
    have h₃ := one_le_cellConst ρ₀ κ k₀ k₁ a Cs hκ₀
    have h₄ : 1 + b ≤ cellConst ρ₀ κ k₀ k₁ a Cs κ₀ * (1 + b) := le_mul_of_one_le_left (by linarith) h₃
    exact (h₄.trans hs).trans (Real.log_le_self hs0.le)
  have hTs : T ≤ G.s := by
    refine hT'.trans ?_
    calc (G.s : ℝ) ^ (1 / 3 : ℝ) ≤ (G.s : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
      _ = G.s := Real.rpow_one _
  have hh : (t.h₀ : ℝ) ≤ Cs * G.s := by exact_mod_cast ht.h₀_le
  have hh1 : (1 : ℝ) ≤ t.h₀ := by exact_mod_cast (by omega : 1 ≤ t.h₀)
  have hkw : (G.s : ℝ) ^ 5 ≤ Cs * t.kw := by exact_mod_cast ht.le_kw
  have hCs : (0 : ℝ) < Cs := by
    by_contra h
    have h₃ : (Cs : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [h₃, zero_mul] at hkw
    exact absurd hkw (not_le.mpr (by positivity))
  -- the strength of the walls
  have h₃ : 1 + 2 * (t.wallSize ρ₀ : ℝ) * b ≤ 28 * (2 * ρ₀ + 1) * t.h₀ * (1 + b) := by
    have h₄ : (t.wallSize ρ₀ : ℝ) ≤ 14 * (2 * ρ₀ + 1) * t.h₀ := by
      have h₅ : t.wallSize ρ₀ ≤ 14 * (2 * ρ₀ + 1) * t.h₀ := by
        rw [wallSize]
        calc 2 * ((2 * ρ₀ + 1) * (2 * (3 * t.h₀) + ρ₀)) ≤ 2 * ((2 * ρ₀ + 1) * (7 * t.h₀)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
          _ = _ := by ring
      exact_mod_cast h₅
    have h₅ : (1 : ℝ) ≤ 28 * (2 * ρ₀ + 1) * t.h₀ := by
      have : (0 : ℝ) ≤ ρ₀ := Nat.cast_nonneg _
      nlinarith
    nlinarith
  have h₄ : C * (1 + 2 * t.wallSize ρ₀ * b) * T * (3 * t.h₀ : ℕ) ≤
      84 * C * (2 * ρ₀ + 1) * Cs ^ 2 * G.s ^ 4 := by
    push_cast
    calc C * (1 + 2 * t.wallSize ρ₀ * b) * T * (3 * t.h₀)
        ≤ C * (28 * (2 * ρ₀ + 1) * (Cs * G.s) * G.s) * G.s * (3 * (Cs * G.s)) := by
          have h₅ : 28 * (2 * ρ₀ + 1) * t.h₀ * (1 + b) ≤ 28 * (2 * ρ₀ + 1) * (Cs * G.s) * (G.s : ℝ) := by
            gcongr
          have h₆ := h₃.trans h₅
          have h₇ : 0 ≤ 1 + 2 * (t.wallSize ρ₀ : ℝ) * b := by positivity
          gcongr
      _ = _ := by ring
  refine h₄.trans (le_of_mul_le_mul_left ?_ hCs)
  have h₅ : (0 : ℝ) ≤ (G.s : ℝ) ^ 4 := by positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h₂ h₅).trans ((le_of_eq ?_).trans hkw)) <;> ring

end Sizes

end SeamScales

end GibbsDepth
