import GibbsDepth.MeshAmplitudeAux
import GibbsDepth.LineLocality
import GibbsDepth.MeshScales
import GibbsDepth.CorridorChambers

/-!
# The amplitude on the mesh with opened disks (Section 16.2)

Let `H` be an interaction on the torus and `A : MeshData G` a mesh of disks, corridors and bands. The
amplitude `G.tiltAmp H` is cut at the boundaries of all disks, and in the disks outside of an exceptional set
`exc` the inner factor is replaced by the factor of an opened disk with fields. This file defines the
amplitude `mamp` that results, and it proves the exact identities, the supports and the zones that Section
16.2 uses. There are no analytic estimates.

**The configurations.** `Cfg (A.dsk v) q` is a choice of the openings at the junction `v` with Hermitian
fields on the arcs. A family `ξ` has one configuration for every junction. Those at the junctions in `exc`
have no effect.

**The operators.** An atom is a finite set of sites, the support of a term or of a field.
* `MeshData.Kept exc ξ Z`: the terms that are kept. At an opened disk they have to be terms of the opened
  disk, and at a disk in `exc` the terms across its boundary are deleted.
* `MeshData.kop H exc ξ Z`: the operator of the atom `Z`, a kept term or minus a field. `MeshData.kop_cases`
  lists the cases, `kop_of_kept` and `kop_fld` give the values.

**The seams.** `SeamScales A` contains the radius `lb` of the balls, the height `h₀` of the end blocks and the
number `kw` of walls. The terms in the box of an opened disk that cross no designated line, and the fields,
are root atoms of the full schedule (`mem_extra`). The other terms in the box or across the curve `c` are
seams (`mem_seams`), in the order `upper`, `lower`, `curve`.
* `SeamScales.IsUpper`, `IsLower`: the terms across a designated line that lie above the height `h₀`, or not.
* `SeamScales.region`: the region of a seam. It is the end region `lineEnd` of the line for a lower term
  (`region_of_lower`), and the neighborhood of radius `lb` for the others (`region_of_not_lower`).
* `SeamScales.seams`, `ops`, `leftRule`, `rightRule`: the full schedule, its operators and its two rules.
* `SeamScales.mamp`: **the amplitude with opened disks.** `SeamScales.fits`: `Seams.amp_eq` applies to it and
  to all cuts and parts of it. `SeamScales.atom_cases`: the kinds of the nonzero atoms.
* `SeamScales.part B`: the amplitude of the atoms with the property `B`. All factors below have this form.
  `SeamScales.part_regular`: Eq. (249) for them, with the explicit Hamiltonian `SeamScales.partHam`.

**The first pass, the cuts at all disks.**
* `MeshData.disk_cut`: Eq. (251), `(∏ u_v) L = R_O (∏ R_v) (∏ g_v)` for the original amplitude `L`, with
  supports. `MeshData.disk_ratios`: `u_v` is unitary, and `u_v` and `g_v` act in the ring `rim` at the
  boundary of the disk.
* `SeamScales.opened_eq`: `mamp exc ξ = (∏ u_v)† (R_O ∏ R_v) (∏ M_v(ξ_v)) (∏ g_v)`. The ratios are those of
  the original amplitude, and `M_v(ξ_v)` depends on `v` and `ξ_v` only.
* `SeamScales.supportedOn_M`: `M_v(c)` acts in the part of the disk that is used. `SeamScales.M_regular`: it
  is the regular amplitude of the opened Hamiltonian minus the fields.

**The second pass, the cuts at all tested corridors.**
* `MeshData.mcut`, `lcut`: the kept terms across the line of a mark, or across a designated line.
  `MeshData.ecut`: those across the two cut lines. `pcutOut`, `pcutIn`, `xcut`: those across the edges of the
  bands.
* `MeshData.slab_or_disjoint`, `corridor_regions`: the regions of the atoms that are not cut, for Proposition
  10.
* `SeamScales.lineZone`, `zone_lcut`, `zone_ecut`: the zones of the cuts for both rules.
  `lineZone_union_subset`: their positions in the narrow bands `corrP₀` and the bands of the edge.
  `notMem_reach_lcut`, `notMem_reach_ecut`: different cuts reach different anchors.
* `SeamScales.corridor_cut`: Eq. (251) for all tested corridors, with supports. `corridor_ratios`: `u_e` and
  `g_e`.
* `SeamScales.partHam_corr`, `corridorHam_K`: the Hamiltonian of the factor in a corridor is `CorridorHam.K`.
* `SeamScales.components`: the product of the outside factor and the factors of the corridors that are not
  good splits over the components.

**The regions of the seams.**
* `SeamScales.isCut_markEnd`: the end region of a line has the form of `CoreHam.IsCut`, with the walls of
  `SeamScales.walls_markEnd`. `isCut_ball`, `isCut_of_far`: the same for the balls.
* `SeamScales.start_or_far`: a term across a line lies in the start of an end region, or it is far from all
  fields.
* `SeamScales.dist_lineEnd`, `dist_fld_of_mem_seams`, `reach_ball_subset`: distances for the later estimates.
* `SeamScales.exists_of_lengths`: the parameters exist for the lengths of `MeshScales.lean`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

open Schedule Assembly

/-! ### Definitions -/

/-- **A configuration of an opened disk**: the selected openings, and a field on every arc. There is no bound
for the norms of the fields. -/
structure Cfg {L ρ₀ : ℕ} [NeZero L] {G : Scales L ρ₀} (S : DiskData G) (q : ℕ) where
  σ : S.Choice
  P : S.Arc → Op (Site L) q
  herm : ∀ a, (P a).IsHermitian
  supp : ∀ a, SupportedOn (S.fld σ a) (P a)

instance {L ρ₀ : ℕ} [NeZero L] {G : Scales L ρ₀} (S : DiskData G) (q : ℕ) : Inhabited (Cfg S q) :=
  ⟨fun _ => ⟨0, S.one_le_N⟩, fun _ => 0, fun _ => isHermitian_zero, fun _ => supportedOn_zero _⟩

/-- The width of the zones of all cuts, apart from the end regions. -/
def Scales.zw {L ρ₀ : ℕ} (G : Scales L ρ₀) : ℕ := 1600 * G.M ^ 2 * G.s

/-- **The parameters of the seams.** -/
structure SeamScales {L ρ₀ : ℕ} {G : Scales L ρ₀} (A : MeshData G) where
  /-- The radius of the balls at the seams. -/
  lb : ℕ
  /-- The height of the end blocks. -/
  h₀ : ℕ
  /-- The number of walls on each side of an end block. -/
  kw : ℕ
  side_le : G.side 0 ≤ lb
  /-- The balls lie in the enlarged tiles of level `1`. This bounds the cones along the seams. -/
  lb_le : 8 * (lb + ρ₀) ≤ G.side 1
  /-- The balls above the end blocks do not reach the fields. -/
  lb_le_h₀ : 8 * lb ≤ h₀
  /-- The end blocks are higher than the openings. -/
  w_le : A.w ≤ h₀
  h₀_le : 3 * h₀ ≤ A.N * A.g
  zw_le : G.zw ≤ A.N * A.g
  kw_le : 100 * A.u * (kw + 1) ≤ A.D₁

namespace MeshData

section Defs
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] (A : MeshData G) {b : ℝ} (H : Interaction L q ρ₀ b)
  (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)

/-- **The kept terms.** In an opened disk the terms inside the curve `c` have to be terms of the opened disk.
The disks in `exc` are not opened, but the terms across their boundaries are deleted. -/
def Kept (Z : Finset (Site L)) : Prop :=
  (∀ v ∉ exc, Disjoint Z (A.dsk v).cbox ∨ (A.dsk v).IsOuter (ξ v).σ Z) ∧
    ∀ v ∈ exc, ¬ Straddles (A.dsk v).disk Z

instance : DecidablePred (A.Kept exc ξ) := fun _ => Classical.dec _

/-- The sum of the fields with support `Z`. At most one field has the support `Z`. -/
def fieldAt (Z : Finset (Site L)) : Op (Site L) q :=
  ∑ v ∈ excᶜ, ∑ a, if Z = (A.dsk v).fld (ξ v).σ a then (ξ v).P a else 0

/-- **The operators of the replaced amplitude.** The index of a term is its support, and the index of a field
is the support of the field. -/
def kop (Z : Finset (Site L)) : Op (Site L) q :=
  (if A.Kept exc ξ Z then H.term Z else 0) - A.fieldAt exc ξ Z

/-- The further root atoms: the fields, and the terms inside the curves `c` that cross no designated line. -/
def Extra (Z : Finset (Site L)) : Prop :=
  ∃ v ∉ exc, (∃ a, Z = (A.dsk v).fld (ξ v).σ a) ∨ (A.dsk v).Inner (ξ v).σ Z

instance : DecidablePred (A.Extra exc ξ) := fun _ => Classical.dec _

/-- The terms that cross one of the curves `c`. -/
def IsCurve (Z : Finset (Site L)) : Prop := ∃ v ∉ exc, Straddles (A.dsk v).cbox Z

instance : DecidablePred (A.IsCurve exc) := fun _ => Classical.dec _

end Defs

end MeshData

namespace SeamScales

section Defs
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} (t : SeamScales A)
  (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)

/-- The start of the line of the mark `μ` of the disk at `v`: heights at most `2 h₀`. -/
def markStart (v : Vtx A.n) (μ : (A.dsk v).Mark) : Finset (Site L) := (A.dsk v).lineStart (ξ v).σ μ t.h₀

/-- **The end region of the line of the mark `μ`** of the disk at `v`: the sites within `3 h₀` of the start or
of a field, with at most `kw` mark lines between the site and the line. -/
def markEnd (v : Vtx A.n) (μ : (A.dsk v).Mark) : Finset (Site L) :=
  (A.dsk v).lineEnd (ξ v).σ μ t.h₀ t.kw

/-- The end region of the designated line `l` of the disk at `v`. -/
abbrev lineEnd (v : Vtx A.n) (l : Fin 4 × Fin 6) : Finset (Site L) := t.markEnd ξ v ((A.dsk v).line l)

/-- The terms that cross a designated line above the end blocks. -/
def IsUpper (Z : Finset (Site L)) : Prop := ∃ v ∉ exc, ∃ l, (A.dsk v).Upper (ξ v).σ t.h₀ l Z

/-- The terms that cross a designated line in an end block. -/
def IsLower (Z : Finset (Site L)) : Prop := ∃ v ∉ exc, ∃ l, (A.dsk v).Lower (ξ v).σ t.h₀ l Z

instance : DecidablePred (t.IsUpper exc ξ) := fun _ => Classical.dec _

instance : DecidablePred (t.IsLower exc ξ) := fun _ => Classical.dec _

open Classical in
/-- **The regions of the seams**: a neighborhood of radius `lb`, or the end region of the line for a term in
an end block. -/
def region (Z : Finset (Site L)) : Finset (Site L) :=
  if t.IsLower exc ξ Z then
    ({x | ∃ v ∉ exc, ∃ l, (A.dsk v).Lower (ξ v).σ t.h₀ l Z ∧ x ∈ t.lineEnd ξ v l} : Finset (Site L))
  else thicken Z t.lb

/-- The seams above the end blocks, those in the end blocks, and those at the curves `c`. -/
def upper : List (Finset (Site L)) := G.order.filter fun Z => t.IsUpper exc ξ Z

/-- The seams in the end blocks. -/
def lower : List (Finset (Site L)) := G.order.filter fun Z => t.IsLower exc ξ Z

end Defs

end SeamScales

/-- The seams at the curves `c`. -/
def MeshData.curve {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] (A : MeshData G) (exc : Finset (Vtx A.n)) :
    List (Finset (Site L)) := G.order.filter fun Z => A.IsCurve exc Z

/-! ### The kinds of terms -/

namespace MeshData
open RingData DiskData RingGeometry

section Kinds
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {v v' : Vtx A.n}
  {Z : Finset (Site L)} {p x : Site L} {l l' : Fin 4 × Fin 6}

/-- Different disks are disjoint. -/
theorem vtx_of_mem_disk (h : x ∈ (A.dsk v).disk) (h' : x ∈ (A.dsk v').disk) : v = v' :=
  vtx_unique (x := x) (by have := rho_le_of_mem h; omega) (by have := rho_le_of_mem h'; omega)

theorem disjoint_disk (h : v ≠ v') : Disjoint (A.dsk v).disk (A.dsk v').disk :=
  disjoint_left.mpr fun _ h₁ h₂ => h (vtx_of_mem_disk h₁ h₂)

theorem vtx_of_subset_disk (hne : Z.Nonempty) (h : Z ⊆ (A.dsk v).disk) (h' : Z ⊆ (A.dsk v').disk) :
    v = v' := by
  obtain ⟨x, hx⟩ := hne
  exact vtx_of_mem_disk (h hx) (h' hx)

theorem cbox_subset (v : Vtx A.n) : (A.dsk v).cbox ⊆ (A.dsk v).disk := (A.dsk v).cbox_subset_disk

/-- The support of a new root atom lies inside one of the curves `c`. -/
theorem Extra.exists_subset (h : A.Extra exc ξ Z) : ∃ v ∉ exc, Z.Nonempty ∧ Z ⊆ (A.dsk v).cbox := by
  obtain ⟨v, hv, ⟨a, rfl⟩ | h⟩ := h
  · exact ⟨v, hv, (A.dsk v).fld_nonempty _ a, (A.dsk v).fld_subset_cbox _ a⟩
  · exact ⟨v, hv, h.2.2.1.nonempty, h.2.1⟩

theorem disjoint_of_subset_disk (h : v ≠ v') (hZ : Z ⊆ (A.dsk v).disk) : Disjoint Z (A.dsk v').disk :=
  disjoint_of_subset_left hZ (disjoint_disk h)

/-! #### The operators -/

/-- Different fields have different supports. -/
theorem fld_inj {a : (A.dsk v).Arc} {a' : (A.dsk v').Arc} {σ : (A.dsk v).Choice} {σ' : (A.dsk v').Choice}
    (h : (A.dsk v).fld σ a = (A.dsk v').fld σ' a') : v = v' :=
  vtx_of_subset_disk ((A.dsk v).fld_nonempty σ a) (((A.dsk v).fld_subset_cbox σ a).trans (cbox_subset v))
    (h ▸ ((A.dsk v').fld_subset_cbox σ' a').trans (cbox_subset v'))

theorem fieldAt_fld (hv : v ∉ exc) (a : (A.dsk v).Arc) :
    A.fieldAt exc ξ ((A.dsk v).fld (ξ v).σ a) = (ξ v).P a := by
  rw [fieldAt, sum_eq_single_of_mem v (mem_compl.mpr hv), sum_eq_single_of_mem a (mem_univ a), if_pos rfl]
  · intro a' _ ha
    exact if_neg fun h => ha ((A.dsk v).fld_injective _ h).symm
  · intro v' _ hv'
    exact sum_eq_zero fun a' _ => if_neg fun h => hv' (fld_inj h).symm

theorem fieldAt_of_diamLE (hZ : DiamLE Z ρ₀) : A.fieldAt exc ξ Z = 0 :=
  sum_eq_zero fun v _ => sum_eq_zero fun a _ => if_neg fun h => (A.dsk v).not_diamLE_fld _ a (h ▸ hZ)

theorem fieldAt_ne_zero (h : A.fieldAt exc ξ Z ≠ 0) : ∃ v ∉ exc, ∃ a, Z = (A.dsk v).fld (ξ v).σ a := by
  by_contra hcon
  push Not at hcon
  exact h (sum_eq_zero fun v hv => sum_eq_zero fun a _ => if_neg (hcon v (mem_compl.mp hv) a))

/-- **The value at a field.** -/
theorem kop_fld (hv : v ∉ exc) (a : (A.dsk v).Arc) :
    A.kop H exc ξ ((A.dsk v).fld (ξ v).σ a) = -(ξ v).P a := by
  have h : H.term ((A.dsk v).fld (ξ v).σ a) = 0 := by
    by_contra h
    exact (A.dsk v).not_diamLE_fld _ a (H.range _ h)
  rw [kop, fieldAt_fld hv, h, ite_self, zero_sub]

/-- **The value at a kept term.** -/
theorem kop_of_kept (hZ : DiamLE Z ρ₀) (h : A.Kept exc ξ Z) : A.kop H exc ξ Z = H.term Z := by
  rw [kop, if_pos h, fieldAt_of_diamLE hZ, sub_zero]

/-- **The value at a deleted term.** -/
theorem kop_of_not_kept (hZ : DiamLE Z ρ₀) (h : ¬ A.Kept exc ξ Z) : A.kop H exc ξ Z = 0 := by
  rw [kop, if_neg h, fieldAt_of_diamLE hZ, sub_zero]

/-- **The nonzero atoms** are the fields and the kept terms. -/
theorem kop_cases (h : A.kop H exc ξ Z ≠ 0) :
    (∃ v ∉ exc, ∃ a, Z = (A.dsk v).fld (ξ v).σ a ∧ A.kop H exc ξ Z = -(ξ v).P a) ∨
      DiamLE Z ρ₀ ∧ A.Kept exc ξ Z ∧ H.term Z ≠ 0 ∧ A.kop H exc ξ Z = H.term Z := by
  by_cases h₁ : A.fieldAt exc ξ Z = 0
  · right
    have h₂ : A.kop H exc ξ Z = if A.Kept exc ξ Z then H.term Z else 0 := by rw [kop, h₁, sub_zero]
    rw [h₂] at h ⊢
    by_cases h₃ : A.Kept exc ξ Z
    · rw [if_pos h₃] at h ⊢
      exact ⟨H.range Z h, h₃, h, rfl⟩
    · exact absurd (if_neg h₃) h
  · obtain ⟨v, hv, a, rfl⟩ := fieldAt_ne_zero h₁
    exact .inl ⟨v, hv, a, rfl, kop_fld hv a⟩

theorem kop_isHermitian (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)
    (Z : Finset (Site L)) : (A.kop H exc ξ Z).IsHermitian := by
  by_cases h : A.kop H exc ξ Z = 0
  · rw [h]; exact isHermitian_zero
  · rcases kop_cases h with ⟨v, -, a, -, e⟩ | ⟨-, -, -, e⟩
    · rw [e]; exact ((ξ v).herm a).neg
    · rw [e]; exact H.hermitian Z

theorem supportedOn_kop (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)
    (Z : Finset (Site L)) : SupportedOn Z (A.kop H exc ξ Z) := by
  by_cases h : A.kop H exc ξ Z = 0
  · rw [h]; exact supportedOn_zero _
  · rcases kop_cases h with ⟨v, -, a, rfl, e⟩ | ⟨-, -, -, e⟩
    · rw [e]; exact ((ξ v).supp a).neg
    · rw [e]; exact H.support Z

/-! #### Kept terms -/

/-- A kept term that meets the box in an opened disk is a term of the opened disk. -/
theorem Kept.isOuter (h : A.Kept exc ξ Z) (hv : v ∉ exc) (hd : ¬ Disjoint Z (A.dsk v).cbox) :
    (A.dsk v).IsOuter (ξ v).σ Z := (h.1 v hv).resolve_left hd

/-- **Kept terms in an opened disk** are the terms of the opened disk. -/
theorem kept_iff_isOuter (hv : v ∉ exc) (hne : Z.Nonempty) (hd : Z ⊆ (A.dsk v).disk) :
    A.Kept exc ξ Z ↔ (A.dsk v).IsOuter (ξ v).σ Z := by
  constructor
  · intro h
    by_cases h₁ : Disjoint Z (A.dsk v).cbox
    · exact isOuter_of_disjoint _ hne h₁
    · exact h.isOuter hv h₁
  · refine fun h => ⟨fun v' _ => ?_, fun v' hv' h' => ?_⟩
    · by_cases e : v = v'
      · subst e; exact .inr h
      · exact .inl (disjoint_of_subset_right (cbox_subset v') (disjoint_of_subset_disk e hd))
    · have e : v ≠ v' := fun e => hv (e ▸ hv')
      exact h'.1 (disjoint_of_subset_disk e hd)

/-- All terms in a disk that is not opened are kept. -/
theorem kept_of_subset_exc (hv : v ∈ exc) (hd : Z ⊆ (A.dsk v).disk) : A.Kept exc ξ Z := by
  refine ⟨fun v' hv' => .inl ?_, fun v' _ h' => ?_⟩
  · have e : v ≠ v' := fun e => hv' (e ▸ hv)
    exact disjoint_of_subset_right (cbox_subset v') (disjoint_of_subset_disk e hd)
  · by_cases e : v = v'
    · subst e; exact h'.2 hd
    · exact h'.1 (disjoint_of_subset_disk e hd)

/-- Terms that meet no disk are kept. -/
theorem kept_of_disjoint (h : ∀ v, Disjoint Z (A.dsk v).disk) : A.Kept exc ξ Z :=
  ⟨fun v _ => .inl (disjoint_of_subset_right (cbox_subset v) (h v)), fun v _ h' => h'.1 (h v)⟩

/-- Terms that cross the boundary of an opened disk are kept. -/
theorem kept_of_straddles (hZ : DiamLE Z ρ₀) (hv : v ∉ exc) (h : Straddles (A.dsk v).disk Z) :
    A.Kept exc ξ Z := by
  have h₀ := A.toDiskLengths.scales
  have h₁ : ∀ p ∈ Z, A.r + A.D ≤ (A.dsk v).rho p + A.u ∧ (A.dsk v).rho p ≤ A.r + A.D + A.u :=
    fun p hp => rho_of_cross_disk hZ h.1 h.2 hp
  have h₂ : ∀ v', v' ≠ v → Disjoint Z (A.dsk v').disk := fun v' hv' => disjoint_left.mpr fun p hp hp' =>
    hv' (vtx_unique (x := p) (by have := rho_le_of_mem hp'; omega) (by have := h₁ p hp; omega))
  refine ⟨fun v' _ => .inl ?_, fun v' hv' h' => h'.1 (h₂ v' fun e => hv (e ▸ hv'))⟩
  by_cases e : v' = v
  · subst e
    refine disjoint_left.mpr fun p hp hp' => ?_
    have h₃ : (A.dsk v').rho p ≤ A.r + A.D / 2 + 2 * G.side 0 + 2 := rho_le_of_mem_cbox hp'
    have := h₁ p hp
    omega
  · exact disjoint_of_subset_right (cbox_subset v') (h₂ v' e)

/-- **A kept term without removed sites or in a disk that is not opened.** -/
theorem Kept.disjoint_removed_or (h : A.Kept exc ξ Z) (hZ : DiamLE Z ρ₀) :
    Disjoint Z A.removed ∨ ∃ v ∈ exc, Z ⊆ (A.dsk v).disk := by
  have h₀ := A.toDiskLengths.scales
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := not_or.mp hcon
  obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.mp h₁
  obtain ⟨v, hv⟩ := mem_removed.mp hp'
  have h₃ : Z ⊆ (A.dsk v).disk := fun q hq => mem_disk_of_rho_lt (by
    have h₃ := (A.dsk v).toRingData.rho_le_add' p q
    have h₄ := (supDist_le_dist p q).trans (hZ p hp q hq)
    change (A.dsk v).rho q < A.r + A.D
    omega)
  by_cases hve : v ∈ exc
  · exact h₂ ⟨v, hve, h₃⟩
  · have h₄ := (kept_iff_isOuter hve ⟨p, hp⟩ h₃).mp h
    have h₅ : A.r ≤ (A.dsk v).rho p + 4 * (A.N * A.g) := (mem_used.mp (outer_subset_used hZ h₄ h₃ hp)).2
    omega

/-- **The depth of the kept terms.** All sites of a kept term that is not contained in a disk of `exc` have
depth at most `N g + ρ₀` in every ring. -/
theorem Kept.le_rho (h : A.Kept exc ξ Z) (hZ : DiamLE Z ρ₀) (hd : ∀ v ∈ exc, ¬ Z ⊆ (A.dsk v).disk)
    (hp : p ∈ Z) (v : Vtx A.n) : A.r ≤ (A.dsk v).rho p + A.N * A.g + ρ₀ := by
  have h₀ := A.toDiskLengths.scales
  by_cases hve : v ∈ exc
  · have h₁ : Disjoint Z (A.dsk v).disk := by
      by_contra h₁
      exact h.2 v hve ⟨h₁, hd v hve⟩
    have h₂ : ¬ (A.dsk v).rho p < A.r + A.D := fun h₂ =>
      disjoint_left.mp h₁ hp (mem_disk_of_rho_lt h₂)
    omega
  · rcases h.1 v hve with h₁ | h₁
    · have h₂ : ¬ 2 * (A.dsk v).rho p < 2 * A.r + A.D := fun h₂ =>
        disjoint_left.mp h₁ hp (mem_cbox_of_rho_lt h₂)
      omega
    · have h₂ : A.r ≤ (A.dsk v).rho p + A.N * A.g + ρ₀ :=
        le_rho_of_outer (R := (A.dsk v).toRingData) hZ h₁ hp
      exact h₂

end Kinds

end MeshData

/-! ### The seams -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData

section Regions
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {v v' : Vtx A.n}
  {Z : Finset (Site L)} {p x : Site L} {l l' : Fin 4 × Fin 6}

theorem mem_upper : Z ∈ t.upper exc ξ ↔ Z ∈ G.order ∧ t.IsUpper exc ξ Z := by
  rw [upper, List.mem_filter, decide_eq_true_eq]

theorem mem_lower : Z ∈ t.lower exc ξ ↔ Z ∈ G.order ∧ t.IsLower exc ξ Z := by
  rw [lower, List.mem_filter, decide_eq_true_eq]

theorem mem_curve : Z ∈ A.curve exc ↔ Z ∈ G.order ∧ A.IsCurve exc Z := by
  rw [curve, List.mem_filter, decide_eq_true_eq]

/-- The line of a lower term is unique. -/
theorem lower_unique (hZ : DiamLE Z ρ₀) (h : (A.dsk v).Lower (ξ v).σ t.h₀ l Z)
    (h' : (A.dsk v').Lower (ξ v').σ t.h₀ l' Z) : (⟨v, l⟩ : Vtx A.n × (Fin 4 × Fin 6)) = ⟨v', l'⟩ := by
  have e : v = v' := vtx_of_subset_disk h.2.1.nonempty (h.1.trans (cbox_subset v))
    (h'.1.trans (cbox_subset v'))
  subst e
  rw [line_unique_of_cbox hZ h.1 h.2.1 h.2.2.1 h'.2.2.1]

/-- **The region of a lower term** is the end region of its line. -/
theorem region_of_lower (hZ : DiamLE Z ρ₀) (hv : v ∉ exc) (h : (A.dsk v).Lower (ξ v).σ t.h₀ l Z) :
    t.region exc ξ Z = t.lineEnd ξ v l := by
  classical
  rw [region, if_pos ⟨v, hv, l, h⟩]
  ext x
  rw [mem_filter_univ]
  constructor
  · rintro ⟨v', hv', l', h', hx⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ lower_unique hZ h h'
    exact hx
  · exact fun hx => ⟨v, hv, l, h, hx⟩

/-- **The region of every other seam** is a neighborhood of radius `lb`. -/
theorem region_of_not_lower (h : ¬ t.IsLower exc ξ Z) : t.region exc ξ Z = thicken Z t.lb := by
  classical
  exact if_neg h

theorem not_lower_of_upper (hZ : DiamLE Z ρ₀) (h : t.IsUpper exc ξ Z) : ¬ t.IsLower exc ξ Z := by
  rintro ⟨v', -, l', h'⟩
  obtain ⟨v, -, l, h⟩ := h
  have e : v = v' := vtx_of_subset_disk h.2.1.nonempty (h.1.trans (cbox_subset v))
    (h'.1.trans (cbox_subset v'))
  subst e
  exact not_upper_of_lower hZ h' h

/-- A term that crosses a curve `c` is not contained in one of the boxes. -/
theorem not_subset_of_curve (hZ : DiamLE Z ρ₀) (h : A.IsCurve exc Z) (v' : Vtx A.n) :
    ¬ Z ⊆ (A.dsk v').cbox := fun h' => by
  obtain ⟨v, -, h⟩ := h
  obtain ⟨p, hp, -⟩ := not_disjoint_iff.mp h.1
  have e : v = v' := vtx_of_subset_disk ⟨p, hp⟩ (subset_disk_of_straddles hZ h) (h'.trans (cbox_subset v'))
  exact h.2 (e ▸ h')

theorem not_lower_of_curve (hZ : DiamLE Z ρ₀) (h : A.IsCurve exc Z) : ¬ t.IsLower exc ξ Z :=
  fun ⟨v, _, _, h'⟩ => not_subset_of_curve hZ h v h'.1

theorem not_upper_of_curve (hZ : DiamLE Z ρ₀) (h : A.IsCurve exc Z) : ¬ t.IsUpper exc ξ Z :=
  fun ⟨v, _, _, h'⟩ => not_subset_of_curve hZ h v h'.1

theorem not_extra_of_curve (hZ : DiamLE Z ρ₀) (h : A.IsCurve exc Z) : ¬ A.Extra exc ξ Z := fun h' => by
  obtain ⟨v, -, -, h₁⟩ := h'.exists_subset
  exact not_subset_of_curve hZ h v h₁

/-- A term that crosses a designated line inside the curve `c` is no root atom. -/
theorem not_extra_of_crosses (hZ : DiamLE Z ρ₀) (hc : Z ⊆ (A.dsk v).cbox) (ho : (A.dsk v).IsOuter (ξ v).σ Z)
    (hl : (A.dsk v).Crosses ((A.dsk v).line l) Z) : ¬ A.Extra exc ξ Z := by
  rintro ⟨v', -, ⟨a, rfl⟩ | h⟩
  · exact (A.dsk v').not_diamLE_fld _ a hZ
  · have e : v = v' :=
      vtx_of_subset_disk ho.nonempty (hc.trans (cbox_subset v)) (h.2.1.trans (cbox_subset v'))
    subst e
    exact h.2.2.2 l hl

/-- **All seams have small diameter and lie in the order of restoration.** -/
theorem mem_order_of_upper (hZ : DiamLE Z ρ₀) (h : t.IsUpper exc ξ Z) : Z ∈ G.order := by
  obtain ⟨v, -, l, h⟩ := h
  exact G.mem_order.mpr ⟨lev_pos_of_crosses (h.1.trans (cbox_subset v)) h.2.2.1, hZ⟩

theorem mem_order_of_lower (hZ : DiamLE Z ρ₀) (h : t.IsLower exc ξ Z) : Z ∈ G.order := by
  obtain ⟨v, -, l, h⟩ := h
  exact G.mem_order.mpr ⟨lev_pos_of_crosses (h.1.trans (cbox_subset v)) h.2.2.1, hZ⟩

theorem mem_order_of_curve (hZ : DiamLE Z ρ₀) (h : A.IsCurve exc Z) : Z ∈ G.order := by
  obtain ⟨v, -, h⟩ := h
  exact G.mem_order.mpr ⟨lev_pos_of_cbox h, hZ⟩

/-- The support of a seam lies in its region. -/
theorem subset_region (hZ : DiamLE Z ρ₀) : Z ⊆ t.region exc ξ Z := by
  by_cases h : t.IsLower exc ξ Z
  · obtain ⟨v, hv, l, h⟩ := h
    rw [region_of_lower hZ hv h]
    exact h.subset_lineEnd t.w_le hZ
  · rw [region_of_not_lower h]
    exact subset_thicken _ _

variable (t exc ξ)

/-- **The seams of the replaced amplitude.** The further root atoms are the fields and the terms inside the
curves `c` that cross no designated line. The seams are the terms that cross a designated line, first those
above the end blocks and then those in the end blocks, and the terms that cross the curves `c`. -/
def seams : G.schedule.Seams where
  extra := univ.filter (A.Extra exc ξ)
  seams := t.upper exc ξ ++ (t.lower exc ξ ++ A.curve exc)
  nodup := by
    refine List.nodup_append.mpr ⟨G.nodup_order.filter _, List.nodup_append.mpr ⟨G.nodup_order.filter _,
      G.nodup_order.filter _, fun Y hY Z hZ e => ?_⟩, fun Y hY Z hZ e => ?_⟩
    · subst e
      exact not_lower_of_curve (G.mem_order.mp (mem_lower.mp hY).1).2 (mem_curve.mp hZ).2 (mem_lower.mp hY).2
    · subst e
      have h₁ := (G.mem_order.mp (mem_upper.mp hY).1).2
      rcases List.mem_append.mp hZ with hZ | hZ
      · exact not_lower_of_upper h₁ (mem_upper.mp hY).2 (mem_lower.mp hZ).2
      · exact not_upper_of_curve h₁ (mem_curve.mp hZ).2 (mem_upper.mp hY).2
  notMem_extra Z hZ h := by
    have h := (mem_filter_univ Z).mp h
    rcases List.mem_append.mp hZ with hZ | hZ
    · obtain ⟨h₁, v, hv, l, h₂⟩ := mem_upper.mp hZ
      exact not_extra_of_crosses (G.mem_order.mp h₁).2 h₂.1 h₂.2.1 h₂.2.2.1 h
    rcases List.mem_append.mp hZ with hZ | hZ
    · obtain ⟨h₁, v, hv, l, h₂⟩ := mem_lower.mp hZ
      exact not_extra_of_crosses (G.mem_order.mp h₁).2 h₂.1 h₂.2.1 h₂.2.2.1 h
    · obtain ⟨h₁, h₂⟩ := mem_curve.mp hZ
      exact not_extra_of_curve (G.mem_order.mp h₁).2 h₂ h
  Ω := t.region exc ξ
  subset Z hZ := by
    refine subset_region ?_
    rcases List.mem_append.mp hZ with hZ | hZ
    · exact (G.mem_order.mp (mem_upper.mp hZ).1).2
    rcases List.mem_append.mp hZ with hZ | hZ
    · exact (G.mem_order.mp (mem_lower.mp hZ).1).2
    · exact (G.mem_order.mp (mem_curve.mp hZ).1).2

/-- **The operators of the replaced amplitude** for the full schedule. -/
def ops (H : Interaction L q ρ₀ b) : (t.seams exc ξ).full.Ops q :=
  ⟨A.kop H exc ξ, kop_isHermitian H exc ξ, supportedOn_kop H exc ξ⟩

/-- The left rule of the replaced amplitude. -/
def leftRule : GateRule (t.seams exc ξ).full q := (t.seams exc ξ).left (G.stepRule rapid_A)

/-- The right rule of the replaced amplitude. -/
def rightRule : GateRule (t.seams exc ξ).full q := (t.seams exc ξ).right G.tiltRule

/-- **The replaced amplitude.** The disks at the junctions `v ∉ exc` are opened, with the configurations
`ξ v`. The other disks are cut out. -/
def mamp (H : Interaction L q ρ₀ b) : Op (Site L) q :=
  (t.leftRule exc ξ).amp (t.rightRule exc ξ) (t.ops exc ξ H)

variable {t exc ξ}

theorem mem_extra : Z ∈ (t.seams exc ξ).extra ↔ A.Extra exc ξ Z := mem_filter_univ Z

theorem mem_seams : Z ∈ (t.seams exc ξ).seams ↔
    Z ∈ G.order ∧ (t.IsUpper exc ξ Z ∨ t.IsLower exc ξ Z ∨ A.IsCurve exc Z) := by
  change Z ∈ t.upper exc ξ ++ (t.lower exc ξ ++ A.curve exc) ↔ _
  rw [List.mem_append, List.mem_append, mem_upper, mem_lower, mem_curve]
  tauto

theorem ops_apply (Z : Finset (Site L)) : t.ops exc ξ H Z = A.kop H exc ξ Z := rfl

theorem seams_region (Z : Finset (Site L)) : (t.seams exc ξ).Ω Z = t.region exc ξ Z := rfl

end Regions

end SeamScales

/-! ### The atoms of the full schedule -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshAmplitude

section Atoms
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {v v' : Vtx A.n}
  {Z : Finset (Site L)} {p x : Site L} {l l' : Fin 4 × Fin 6}

theorem scales (t : SeamScales A) : G.side 0 ≤ t.lb ∧ 8 * (t.lb + ρ₀) ≤ G.side 1 ∧ 8 * t.lb ≤ t.h₀ ∧
    A.w ≤ t.h₀ ∧ 3 * t.h₀ ≤ A.N * A.g ∧ 1600 * (G.M ^ 2 * G.s) ≤ A.N * A.g ∧ G.side 1 ≤ G.M ^ 2 * G.s ∧
    100 * A.u * (t.kw + 1) ≤ A.D₁ ∧ 10000 * G.side 0 ≤ G.M ^ 2 * G.s ∧ 1000 * (ρ₀ + 1) ≤ G.side 0 := by
  have hp : 0 + 1 ≤ G.p := by have := A.im_lt; omega
  have h₁ : G.side 1 ≤ G.M ^ 2 * G.s := by
    have h₂ := G.side_lt hp
    rw [G.len_succ, G.len_zero] at h₂
    calc G.side 1 ≤ G.M * (G.M * G.s) := h₂.le
      _ = _ := by ring
  have h₂ : 10000 * G.side 0 ≤ G.M ^ 2 * G.s :=
    ((Nat.mul_le_mul_right _ G.hM).trans (G.mul_side_le hp)).trans h₁
  exact ⟨t.side_le, t.lb_le, t.lb_le_h₀, t.w_le, t.h₀_le, (Nat.mul_assoc _ _ _).symm.trans_le t.zw_le, h₁,
    t.kw_le, h₂, G.hs.trans (G.s_le_side 0)⟩

/-- **All nonzero atoms belong to the full schedule.** -/
theorem mem_atoms_of_ne (h : A.kop H exc ξ Z ≠ 0) : Z ∈ (t.seams exc ξ).full.atoms := by
  rw [Seams.mem_full_atoms]
  rcases kop_cases h with ⟨v, hv, a, rfl, -⟩ | ⟨hZ, -, -, -⟩
  · exact .inr (.inl (mem_extra.mpr ⟨v, hv, .inl ⟨a, rfl⟩⟩))
  · by_cases ho : (t.seams exc ξ).Old Z
    · exact .inl ⟨mem_schedule_atoms hZ, ho⟩
    · right
      rw [Seams.Old] at ho
      tauto

/-- **The nonzero atoms of the base** are the kept terms that meet no box of an opened disk. -/
theorem old_iff (h : A.kop H exc ξ Z ≠ 0) : (t.seams exc ξ).Old Z ↔
    DiamLE Z ρ₀ ∧ ∀ v ∉ exc, Disjoint Z (A.dsk v).cbox := by
  constructor
  · intro ho
    rcases kop_cases h with ⟨v, hv, a, rfl, -⟩ | ⟨hZ, hk, -, -⟩
    · exact absurd (mem_extra.mpr ⟨v, hv, .inl ⟨a, rfl⟩⟩) ho.1
    refine ⟨hZ, fun v hv => ?_⟩
    by_contra hd
    by_cases hc : Z ⊆ (A.dsk v).cbox
    · -- a term inside the box
      rcases inner_or_crosses hZ hc (hk.isOuter hv hd) t.h₀ with h₁ | ⟨l, h₁ | h₁⟩
      · exact ho.1 (mem_extra.mpr ⟨v, hv, .inr h₁⟩)
      · have h₂ : t.IsUpper exc ξ Z := ⟨v, hv, l, h₁⟩
        exact ho.2 (mem_seams.mpr ⟨mem_order_of_upper hZ h₂, .inl h₂⟩)
      · have h₂ : t.IsLower exc ξ Z := ⟨v, hv, l, h₁⟩
        exact ho.2 (mem_seams.mpr ⟨mem_order_of_lower hZ h₂, .inr (.inl h₂)⟩)
    · have h₂ : A.IsCurve exc Z := ⟨v, hv, hd, hc⟩
      exact ho.2 (mem_seams.mpr ⟨mem_order_of_curve hZ h₂, .inr (.inr h₂)⟩)
  · rintro ⟨hZ, hd⟩
    have key : ∀ v ∉ exc, Z.Nonempty → ¬ Z ⊆ (A.dsk v).cbox := fun v hv ⟨x, hx⟩ h₁ =>
      disjoint_left.mp (hd v hv) hx (h₁ hx)
    refine ⟨fun h₁ => ?_, fun h₁ => ?_⟩
    · obtain ⟨v, hv, hne, h₂⟩ := (mem_extra.mp h₁).exists_subset
      exact key v hv hne h₂
    · rcases (mem_seams.mp h₁).2 with ⟨v, hv, l, h₂⟩ | ⟨v, hv, l, h₂⟩ | ⟨v, hv, h₂⟩
      · exact key v hv h₂.2.1.nonempty h₂.1
      · exact key v hv h₂.2.1.nonempty h₂.1
      · exact h₂.1 (hd v hv)

/-- **The kinds of the nonzero atoms.** An atom is a field, or it is a kept term of one of five kinds. The
terms that meet no box of an opened disk are atoms of the base. The terms inside a box that cross no
designated line are further root atoms, like the fields. The others are the three lists of seams. -/
theorem atom_cases (t : SeamScales A) (h : A.kop H exc ξ Z ≠ 0) :
    (∃ v ∉ exc, ∃ a, Z = (A.dsk v).fld (ξ v).σ a) ∨
      (DiamLE Z ρ₀ ∧ A.Kept exc ξ Z ∧ H.term Z ≠ 0) ∧ ((∀ v ∉ exc, Disjoint Z (A.dsk v).cbox) ∨
        (∃ v ∉ exc, (A.dsk v).Inner (ξ v).σ Z) ∨ t.IsUpper exc ξ Z ∨ t.IsLower exc ξ Z ∨
          A.IsCurve exc Z) := by
  rcases kop_cases h with ⟨v, hv, a, e, -⟩ | ⟨hZ, hk, h0, -⟩
  · exact .inl ⟨v, hv, a, e⟩
  refine .inr ⟨⟨hZ, hk, h0⟩, ?_⟩
  by_cases ho : (t.seams exc ξ).Old Z
  · exact .inl ((old_iff h).mp ho).2
  right
  by_cases he : A.Extra exc ξ Z
  · obtain ⟨v, hv, ⟨a, rfl⟩ | he⟩ := he
    · exact absurd hZ ((A.dsk v).not_diamLE_fld _ a)
    · exact .inl ⟨v, hv, he⟩
  · have hs : Z ∈ (t.seams exc ξ).seams := by
      by_contra hs
      exact ho ⟨fun h' => he (mem_extra.mp h'), hs⟩
    exact .inr (mem_seams.mp hs).2

/-- **The base atoms lie off the boxes of the opened disks**, and the further root atoms lie inside. So
`Seams.amp_eq` and `Patchwork.full_regular_piece` apply to the replaced amplitude and, by `Seams.Fits.keep`
and `Seams.Fits.cut`, to all its parts. -/
theorem fits (t : SeamScales A) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)
    (H : Interaction L q ρ₀ b) : (t.seams exc ξ).Fits (t.ops exc ξ H)
      (excᶜ.biUnion fun v => (A.dsk v).cbox)ᶜ (excᶜ.biUnion fun v => (A.dsk v).cbox) where
  disjoint := disjoint_compl_left
  base Z _ hne := by
    by_cases ho : (t.seams exc ξ).Old Z
    · rw [Seams.base_of_old ho] at hne
      have h₁ := ((old_iff hne).mp ho).2
      intro x hx
      rw [mem_compl, mem_biUnion]
      rintro ⟨v, hv, hx'⟩
      exact disjoint_left.mp (h₁ v (mem_compl.mp hv)) hx hx'
    · exact absurd (Seams.base_of_new ho) hne
  extra Z hZ _ := by
    obtain ⟨v, hv, -, h⟩ := (mem_extra.mp hZ).exists_subset
    exact h.trans (subset_biUnion_of_mem (fun v => (A.dsk v).cbox) (mem_compl.mpr hv))

/-- A set of crossing terms that are no further root atoms can be cut. -/
theorem disjoint_root {C : Finset (Finset (Site L))} (hC : ∀ Z ∈ C, Z ∈ G.order)
    (hC' : ∀ Z ∈ C, ¬ A.Extra exc ξ Z) : Disjoint C (t.seams exc ξ).full.root :=
  Seams.disjoint_full_root (disjoint_left.mpr fun Z hZ h => G.schedule.notMem_root Z (hC Z hZ) h)
    (disjoint_left.mpr fun Z hZ h => hC' Z hZ (mem_extra.mp h))

/-! #### Positions of the seams -/

/-- **Every seam belongs to one opened disk.** The seam and its region lie inside this disk, at distance at
least `D / 4` from the boundary. -/
theorem exists_vtx_of_mem_seams (h : Z ∈ (t.seams exc ξ).seams) : ∃ v ∉ exc, Z.Nonempty ∧
    Z ⊆ (A.dsk v).disk ∧ ∀ x ∈ t.region exc ξ Z, (A.dsk v).rho x ≤ A.r + A.D / 2 + 2 * A.u := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := t.scales
  obtain ⟨h₁, h₂⟩ := mem_seams.mp h
  have hZ := (G.mem_order.mp h₁).2
  have hne : Z.Nonempty := G.nonempty_of_lev_pos (G.mem_order.mp h₁).1
  -- the neighborhoods of radius `lb`
  have key : ∀ v, (∀ p ∈ Z, (A.dsk v).rho p ≤ A.r + A.D / 2 + A.u) →
      ∀ x ∈ thicken Z t.lb, (A.dsk v).rho x ≤ A.r + A.D / 2 + 2 * A.u := fun v hv x hx => by
    obtain ⟨p, hp, h₃⟩ := mem_thicken.mp hx
    have h₄ := (A.dsk v).toRingData.rho_le_add x p
    have h₅ := supDist_le_dist x p
    have h₆ := hv p hp
    omega
  have hbox : ∀ v, Z ⊆ (A.dsk v).cbox → ∀ p ∈ Z, (A.dsk v).rho p ≤ A.r + A.D / 2 + A.u := fun v hv p hp => by
    have h₃ : (A.dsk v).rho p ≤ A.r + A.D / 2 + 2 * G.side 0 + 2 := rho_le_of_mem_cbox (hv hp)
    omega
  rcases h₂ with h₂ | h₂ | h₂
  · rw [region_of_not_lower (not_lower_of_upper hZ h₂)]
    obtain ⟨v, hv, l, h₂⟩ := h₂
    exact ⟨v, hv, hne, h₂.1.trans (cbox_subset v), key v (hbox v h₂.1)⟩
  · obtain ⟨v, hv, l, h₂⟩ := h₂
    rw [region_of_lower hZ hv h₂]
    refine ⟨v, hv, hne, h₂.1.trans (cbox_subset v), fun x hx => ?_⟩
    have h₃ : (A.dsk v).rho x ≤ A.r + 3 * (A.N * A.g) :=
      (lineEnd_spec t.h₀_le ((A.dsk v).lt_wallCap_line l t.kw_le) hx).2.1
    omega
  · rw [region_of_not_lower (not_lower_of_curve hZ h₂)]
    obtain ⟨v, hv, h₂⟩ := h₂
    exact ⟨v, hv, hne, subset_disk_of_straddles hZ h₂, key v fun p hp =>
      (rho_of_cross_cbox hZ h₂.1 h₂.2 hp).2⟩

end Atoms

end SeamScales

/-! ### The first pass -/

namespace MeshData
open RingData DiskData RingGeometry MeshAmplitude

section Defs
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] (A : MeshData G) {b : ℝ} (H : Interaction L q ρ₀ b)

open Classical in
/-- **The cut at a disk**: the terms that cross the boundary of the disk at `v`. -/
def dcut (v : Vtx A.n) : Finset (Finset (Site L)) := {Z | DiamLE Z ρ₀ ∧ Straddles (A.dsk v).disk Z}

/-- The sites within `l` of the boundary of the disk at `v`. -/
def rim (v : Vtx A.n) (l : ℕ) : Finset (Site L) :=
  {x | A.r + A.D ≤ (A.dsk v).rho x + l ∧ (A.dsk v).rho x ≤ A.r + A.D + l}

/-- The left ratio of the original amplitude for the cut at a disk. -/
def du (v : Vtx A.n) : Op (Site L) q :=
  (G.stepRule rapid_A).ratio ((G.ops H).cut (A.dcut v)) (G.ops H)

/-- The right ratio of the original amplitude for the cut at a disk. -/
def dg (v : Vtx A.n) : Op (Site L) q := G.tiltRule.ratio ((G.ops H).cut (A.dcut v)) (G.ops H)

/-- **The outside factor of the first pass**: the original amplitude of the terms that meet no disk. -/
def dRO : Op (Site L) q := G.tiltAmp (H.only fun Z => ∀ v, Disjoint Z (A.dsk v).disk)

/-- **The inside factors of the first pass**: the original amplitude of the terms in one disk. -/
def dRin (v : Vtx A.n) : Op (Site L) q := G.tiltAmp (H.only fun Z => Z.Nonempty ∧ Z ⊆ (A.dsk v).disk)

end Defs

section Facts
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {v v' : Vtx A.n} {Z : Finset (Site L)} {p x : Site L} {l : ℕ}

theorem mem_dcut : Z ∈ A.dcut v ↔ DiamLE Z ρ₀ ∧ Straddles (A.dsk v).disk Z := by
  classical exact mem_filter_univ Z

theorem mem_rim : x ∈ A.rim v l ↔ A.r + A.D ≤ (A.dsk v).rho x + l ∧ (A.dsk v).rho x ≤ A.r + A.D + l :=
  mem_filter_univ x

theorem rim_mono {l' : ℕ} (h : l ≤ l') : A.rim v l ⊆ A.rim v l' := fun x hx => by
  have := mem_rim.mp hx
  exact mem_rim.mpr (by omega)

theorem lev_pos_of_mem_dcut (h : Z ∈ A.dcut v) : 0 < G.lev Z := lev_pos_of_disk (mem_dcut.mp h).2

/-- **The zone of the cut at a disk** lies within `zw = O(s)` of the boundary, for the left and for the right
gates of the original amplitude. -/
theorem zone_dcut {ν : ℝ → ℂ} (hν : RapidKernel ν) :
    (G.stepRule (q := q) hν).zone (A.dcut v) ⊆ A.rim v G.zw ∧
      (G.tiltRule (q := q)).zone (A.dcut v) ⊆ A.rim v G.zw := by
  have h₀ := A.toDiskLengths.scales
  have h₁ : nbhd ((A.dcut v).biUnion id) (769 * G.M ^ 2 * G.s) ⊆ A.rim v G.zw := fun x hx => by
    obtain ⟨p, hp, h₂⟩ := mem_nbhd.mp hx
    obtain ⟨Z, hZ, hp⟩ := mem_biUnion.mp hp
    obtain ⟨h₃, h₄⟩ := mem_dcut.mp hZ
    have h₅ := rho_of_cross_rect (S := A.dsk v) (A.dsk v).dl_ge (A.dsk v).dl_le h₃ h₄.1 h₄.2 hp
    have h₅ : A.r + A.D ≤ (A.dsk v).rho p + ρ₀ ∧ (A.dsk v).rho p ≤ A.r + A.D + 2 * G.side 0 + 2 + ρ₀ := h₅
    have h₆ := (A.dsk v).toRingData.rho_le_add p x
    have h₇ := (A.dsk v).toRingData.rho_le_add' p x
    have h₈ := supDist_le_dist p x
    have h₉ : 2 * G.side 0 + 2 + ρ₀ + 769 * G.M ^ 2 * G.s ≤ G.zw := by
      have hp : 0 + 1 ≤ G.p := by have := A.im_lt; omega
      have e₁ := (Nat.mul_le_mul_right _ G.hM).trans (G.mul_side_le hp)
      have e₂ := G.side_lt hp
      rw [G.len_succ, G.len_zero] at e₂
      have e₃ : G.M * (G.M * G.s) = G.M ^ 2 * G.s := by ring
      have e₄ := G.hs.trans (G.s_le_side 0)
      have e₅ : G.zw = 1600 * (G.M ^ 2 * G.s) := by rw [Scales.zw]; ring
      have e₆ : 769 * G.M ^ 2 * G.s = 769 * (G.M ^ 2 * G.s) := by ring
      omega
    exact mem_rim.mpr (by omega)
  obtain ⟨h₂, h₃⟩ := G.zone_subset (q := q) (fun Z hZ => lev_pos_of_mem_dcut hZ) hν
  exact ⟨h₂.trans h₁, h₃.trans h₁⟩

/-- Rims and disks at different junctions are disjoint. -/
theorem disjoint_rim_disk (h : v ≠ v') (hl : l ≤ A.D) :
    Disjoint (A.rim v l ∪ (A.dsk v).disk) (A.rim v' l ∪ (A.dsk v').disk) := by
  have h₀ := A.toDiskLengths.scales
  have key : ∀ v x, x ∈ A.rim v l ∪ (A.dsk v).disk → (A.dsk v).rho x ≤ 3 * A.r := fun v x hx => by
    rcases mem_union.mp hx with hx | hx
    · have := (mem_rim.mp hx).2; omega
    · have := rho_le_of_mem hx; omega
  exact disjoint_left.mpr fun x hx hx' => h (vtx_unique (key v x hx) (key v' x hx'))

/-- The part of the rim inside the disk is used by the opened disk. -/
theorem rim_inter_subset (hl : l ≤ A.D) : A.rim v l ∩ (A.dsk v).disk ⊆ (A.dsk v).used := fun x hx => by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨h₁, h₂⟩ := mem_inter.mp hx
  have h₃ := (mem_rim.mp h₁).1
  exact mem_used.mpr ⟨h₂, by change A.r ≤ (A.dsk v).rho x + 4 * (A.N * A.g); omega⟩

/-- The rim and the disk lie in the four squares around the junction. -/
theorem sq_mem_around_of_rim (hl : l ≤ A.D) (hx : x ∈ A.rim v l ∪ (A.dsk v).disk) : A.sq x ∈ around v := by
  have h₀ := A.sizes
  have h₀' := A.toDiskLengths.scales
  have h₁ : (A.dsk v).rho x ≤ 2 * A.r := by
    rcases mem_union.mp hx with hx | hx
    · have := (mem_rim.mp hx).2; omega
    · exact rho_le_of_mem hx
  rw [rho_dsk false, max_le_iff] at h₁
  have hr : 2 * A.r < A.m := by omega
  have h₂ : A.col x.1 = v.1 ∨ A.col x.1 = v.1 - 1 := col_of_cyc_lt (lt_of_le_of_lt h₁.1 hr)
  have h₃ : A.col x.2 = v.2 ∨ A.col x.2 = v.2 - 1 := col_of_cyc_lt (lt_of_le_of_lt h₁.2 hr)
  rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;> simp [around, sq, Prod.ext_iff, h₂, h₃]

/-- The rims of different disks are disjoint. -/
theorem disjoint_rim (h : v ≠ v') (hl : l ≤ A.D) : Disjoint (A.rim v l) (A.rim v' l) :=
  (disjoint_rim_disk h hl).mono subset_union_left subset_union_left

/-- **The ratios of the first pass.** They act near the boundary of the disk, and the left ratio is
unitary. -/
theorem disk_ratios (H : Interaction L q ρ₀ b) (v : Vtx A.n) :
    SupportedOn (A.rim v G.zw) (A.du H v) ∧ A.du H v ∈ unitary (Op (Site L) q) ∧
      SupportedOn (A.rim v G.zw) (A.dg H v) ∧ IsUnit (A.dg H v) := by
  obtain ⟨h₁, h₂⟩ := zone_dcut (A := A) (q := q) (v := v) rapid_A
  exact ⟨((G.stepRule rapid_A).supportedOn_ratio_cut _ _).1.mono h₁,
    (stepRule_isUnitary G q).ratio_mem _ _,
    (G.tiltRule.supportedOn_ratio_cut _ _).1.mono h₂, isUnit_ratio _ _ _⟩

/-- The inverse of the right ratio acts near the boundary of the disk as well. -/
theorem dg_mul_inv (H : Interaction L q ρ₀ b) (v : Vtx A.n) :
    A.dg H v * G.tiltRule.ratio (G.ops H) ((G.ops H).cut (A.dcut v)) = 1 ∧
      SupportedOn (A.rim v G.zw) (G.tiltRule.ratio (G.ops H) ((G.ops H).cut (A.dcut v))) :=
  ⟨G.tiltRule.ratio_mul_symm _ _, (G.tiltRule.supportedOn_ratio_cut _ _).2.mono (zone_dcut rapid_A).2⟩

/-- Every term that is not cut at a disk lies inside of the disk or does not meet it. -/
theorem disk_or_disjoint {H : Interaction L q ρ₀ b} (hne : H.term Z ≠ 0) (h : Z ∉ A.dcut v) :
    Z ⊆ (A.dsk v).disk ∨ Disjoint Z (A.dsk v).disk := by
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := not_or.mp hcon
  exact h (mem_dcut.mpr ⟨H.range Z hne, h₂, h₁⟩)

/-- **Eq. (251) for the first pass**, `(∏ u_v) L = (R_O ∏ R_v) ∏ g_v`. All matrices belong to the original
amplitude. The outside factor acts off all disks, and the inside factors act on the disks. -/
theorem disk_cut (hzw : G.zw ≤ A.u) (H : Interaction L q ρ₀ b) :
    cprod univ (A.du H) * G.tiltAmp H = A.dRO H * cprod univ (A.dRin H) * cprod univ (A.dg H) ∧
      SupportedOn (univ.biUnion fun v => (A.dsk v).disk)ᶜ (A.dRO H) ∧
      ∀ v, SupportedOn (A.dsk v).disk (A.dRin H v) := by
  have h₀ := A.toDiskLengths.scales
  have hz := fun v => zone_dcut (A := A) (q := q) (v := v) rapid_A
  have hne : ∀ {R : GateRule G.schedule q}, ∀ a ∈ G.schedule.order, (R.Ω a).Nonempty := fun {R} a ha =>
    (G.nonempty_of_lev_pos (G.mem_order.mp ha).1).mono (R.toLayout.subset ha)
  have key := exact_cuts_pieces (stepRule_isUnitary G q) G.tiltRule (G.ops H) (s := univ) (Cs := A.dcut)
    (X₀ := (univ.biUnion fun v => (A.dsk v).disk)ᶜ) (X := fun v => (A.dsk v).disk)
    (A₀ := fun Z => ∀ v, Disjoint Z (A.dsk v).disk) (A := fun v Z => Z.Nonempty ∧ Z ⊆ (A.dsk v).disk)
    (fun v _ v' _ h => Layout.notMem_reach_of_disjoint hne
      ((disjoint_rim h (by omega)).mono (hz v).1 (hz v').1))
    (fun v _ v' _ h => Layout.notMem_reach_of_disjoint hne
      ((disjoint_rim h (by omega)).mono (hz v).2 (hz v').2))
    (fun v _ => disjoint_left.mpr fun Z hZ h => absurd (G.mem_internal.mp h) (lev_pos_of_mem_dcut hZ).ne')
    (fun v v' h => disjoint_disk h)
    (fun v => disjoint_left.mpr fun x hx hx' => mem_compl.mp hx (mem_biUnion.mpr ⟨v, mem_univ v, hx'⟩))
    (fun Z _ hne hn => by
      by_contra hcon
      simp only [not_or, not_forall, not_exists] at hcon
      obtain ⟨⟨v, h₁⟩, h₂⟩ := hcon
      obtain ⟨x, hx, -⟩ := not_disjoint_iff.mp h₁
      exact hn v (mem_univ v) (mem_dcut.mpr ⟨H.range Z hne, h₁, fun h => h₂ v ⟨⟨x, hx⟩, h⟩⟩))
    (fun Z _ _ h => ⟨fun x hx => mem_compl.mpr fun h' => by
        obtain ⟨v, -, h'⟩ := mem_biUnion.mp h'
        exact disjoint_left.mp (h v) hx h',
      fun v _ h' => (mem_dcut.mp h').2.1 (h v),
      fun v ⟨⟨x, hx⟩, h'⟩ => disjoint_left.mp (h v) hx (h' hx)⟩)
    fun Z _ _ v h => ⟨h.2, fun v' _ h' => by
        by_cases e : v = v'
        · subst e; exact (mem_dcut.mp h').2.2 h.2
        · exact (mem_dcut.mp h').2.1 (disjoint_of_subset_disk e h.2),
      fun v' h' => vtx_of_subset_disk h.1 h'.2 h.2⟩
  simp only [← Scales.tiltAmp_only] at key
  exact key

end Facts

end MeshData

/-! ### The replaced amplitude in one disk -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshAmplitude

section Local
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc exc' : Finset (Vtx A.n)} {ξ ξ' : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {v v' : Vtx A.n}
  {Z : Finset (Site L)} {p x : Site L} {l l' : Fin 4 × Fin 6}

/-- Conditions at the junctions that force `Z` to be near the junction can be tested at the junction close to
`Z`. -/
theorem exists_iff_of_near {Pr : Vtx A.n → Prop} (hP : ∀ v', Pr v' → Z ⊆ (A.dsk v').disk) (hv : v ∉ exc)
    (hx : x ∈ Z) (h : (A.dsk v).rho x ≤ 3 * A.r) : (∃ v' ∉ exc, Pr v') ↔ Pr v := by
  constructor
  · rintro ⟨v', -, h'⟩
    have h₁ := rho_le_of_mem (hP v' h' hx)
    have e : v = v' := vtx_unique (x := x) h (by omega)
    exact e ▸ h'
  · exact fun h => ⟨v, hv, h⟩

/-- The kinds of a term near an opened disk depend on the openings of this disk only. -/
theorem kinds_of_near (hZ : DiamLE Z ρ₀) (hv : v ∉ exc) (hx : x ∈ Z) (h : (A.dsk v).rho x ≤ 3 * A.r) :
    (A.Extra exc ξ Z ↔ (∃ a, Z = (A.dsk v).fld (ξ v).σ a) ∨ (A.dsk v).Inner (ξ v).σ Z) ∧
      (t.IsUpper exc ξ Z ↔ ∃ l, (A.dsk v).Upper (ξ v).σ t.h₀ l Z) ∧
      (t.IsLower exc ξ Z ↔ ∃ l, (A.dsk v).Lower (ξ v).σ t.h₀ l Z) ∧
      (A.IsCurve exc Z ↔ Straddles (A.dsk v).cbox Z) := by
  refine ⟨exists_iff_of_near (fun v' h' => ?_) hv hx h, exists_iff_of_near (fun v' h' => ?_) hv hx h,
    exists_iff_of_near (fun v' h' => ?_) hv hx h, exists_iff_of_near (fun v' h' => ?_) hv hx h⟩
  · rcases h' with ⟨a, rfl⟩ | h'
    · exact ((A.dsk v').fld_subset_cbox _ a).trans (cbox_subset v')
    · exact h'.2.1.trans (cbox_subset v')
  · obtain ⟨l, h'⟩ := h'
    exact h'.1.trans (cbox_subset v')
  · obtain ⟨l, h'⟩ := h'
    exact h'.1.trans (cbox_subset v')
  · exact subset_disk_of_straddles hZ h'

/-- The kept terms near an opened disk depend on the openings of this disk only. -/
theorem kept_of_near (hZ : DiamLE Z ρ₀) (hv : v ∉ exc) (hx : x ∈ Z) (h : (A.dsk v).rho x ≤ 2 * A.r) :
    A.Kept exc ξ Z ↔ Disjoint Z (A.dsk v).cbox ∨ (A.dsk v).IsOuter (ξ v).σ Z := by
  have h₀ := A.toDiskLengths.scales
  have key : ∀ v', v ≠ v' → Disjoint Z (A.dsk v').disk := fun v' hne => disjoint_left.mpr fun p hp hp' => by
    have h₁ := rho_le_of_mem hp'
    have h₂ := (A.dsk v).toRingData.rho_le_add p x
    have h₃ := (supDist_le_dist p x).trans (hZ p hp x hx)
    exact hne (vtx_unique (x := p) (by omega) (by omega))
  refine ⟨fun h => h.1 v hv, fun h' => ⟨fun v' _ => ?_, fun v' hv' h'' => ?_⟩⟩
  · by_cases e : v = v'
    · subst e; exact h'
    · exact .inl (disjoint_of_subset_right (cbox_subset v') (key v' e))
  · exact h''.1 (key v' fun e => hv (e ▸ hv'))

/-- The sites near the disk at `v`. -/
def nearDisk (A : MeshData G) (v : Vtx A.n) : Finset (Site L) := {x | (A.dsk v).rho x ≤ 2 * A.r}

theorem mem_nearDisk {A : MeshData G} {v : Vtx A.n} : x ∈ nearDisk A v ↔ (A.dsk v).rho x ≤ 2 * A.r :=
  mem_filter_univ x

/-- The seams near an opened disk. -/
theorem seams_near (hv : v ∉ exc) (hZ : Z ∈ G.order) :
    ((t.seams exc ξ).seamLayout.Near (nearDisk A v) Z ∧ t.IsUpper exc ξ Z ↔
        ∃ l, (A.dsk v).Upper (ξ v).σ t.h₀ l Z) ∧
      ((t.seams exc ξ).seamLayout.Near (nearDisk A v) Z ∧ t.IsLower exc ξ Z ↔
        ∃ l, (A.dsk v).Lower (ξ v).σ t.h₀ l Z) ∧
      ((t.seams exc ξ).seamLayout.Near (nearDisk A v) Z ∧ A.IsCurve exc Z ↔ Straddles (A.dsk v).cbox Z) := by
  have h₀ := A.toDiskLengths.scales
  have hd := (G.mem_order.mp hZ).2
  obtain ⟨x, hx⟩ := G.nonempty_of_lev_pos (G.mem_order.mp hZ).1
  -- a seam near the disk belongs to the disk
  have h₁ : (t.seams exc ξ).seamLayout.Near (nearDisk A v) Z →
      t.IsUpper exc ξ Z ∨ t.IsLower exc ξ Z ∨ A.IsCurve exc Z → (A.dsk v).rho x ≤ 3 * A.r := fun hN hs => by
    obtain ⟨v', -, -, h₁, h₂⟩ := exists_vtx_of_mem_seams (mem_seams.mpr ⟨hZ, hs⟩)
    have h₃ := rho_le_of_mem (h₁ hx)
    have e : v = v' := by
      rcases hN with hN | hN
      · obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp hN
        have h₄ := h₂ y hy
        have h₅ := mem_nearDisk.mp hy'
        exact vtx_unique (x := y) (by omega) (by omega)
      · have h₅ := mem_nearDisk.mp (hN hx)
        exact vtx_unique (x := x) (by omega) (by omega)
    subst e
    omega
  have h₂ : Z ⊆ (A.dsk v).disk → (t.seams exc ξ).seamLayout.Near (nearDisk A v) Z ∧
      (A.dsk v).rho x ≤ 3 * A.r := fun h => ⟨.inr fun y hy => mem_nearDisk.mpr (rho_le_of_mem (h hy)), by
    have := rho_le_of_mem (h hx); omega⟩
  refine ⟨⟨fun ⟨hN, h⟩ => ((kinds_of_near hd hv hx (h₁ hN (.inl h))).2.1).mp h, fun ⟨l, h⟩ => ?_⟩,
    ⟨fun ⟨hN, h⟩ => ((kinds_of_near hd hv hx (h₁ hN (.inr (.inl h)))).2.2.1).mp h, fun ⟨l, h⟩ => ?_⟩,
    ⟨fun ⟨hN, h⟩ => ((kinds_of_near (ξ := ξ) (t := t) hd hv hx (h₁ hN (.inr (.inr h)))).2.2.2).mp h,
      fun h => ?_⟩⟩
  · exact ⟨(h₂ (h.1.trans (cbox_subset v))).1, v, hv, l, h⟩
  · exact ⟨(h₂ (h.1.trans (cbox_subset v))).1, v, hv, l, h⟩
  · exact ⟨(h₂ (subset_disk_of_straddles hd h)).1, v, hv, h⟩

/-- **The seams near an opened disk depend on the openings of this disk only.** -/
theorem sameIn_seams (t : SeamScales A) (hv : v ∉ exc) (hv' : v ∉ exc') (he : ξ' v = ξ v) :
    (t.seams exc ξ).SameIn (t.seams exc' ξ') (G.stepRule (q := q) rapid_A) (G.tiltRule (q := q))
      (nearDisk A v) where
  old Z hZ h := by
    have h₀ := A.toDiskLengths.scales
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · -- the empty set is no new atom
      have key : ∀ (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q), (t.seams exc ξ).Old ∅ :=
        fun exc ξ => ⟨fun h₁ => by
          obtain ⟨v, -, h₂, -⟩ := (mem_extra.mp h₁).exists_subset
          exact not_nonempty_empty h₂, fun h₁ => by
          obtain ⟨v, -, h₂, -⟩ := exists_vtx_of_mem_seams h₁
          exact not_nonempty_empty h₂⟩
      exact iff_of_true (key _ _) (key _ _)
    -- the anchor of `Z` is close to the disk
    have h₁ : ∃ x ∈ Z, (A.dsk v).rho x ≤ 3 * A.r := by
      rcases h with ⟨h₁, h₂⟩ | h₂
      · have h₃ : ¬ Disjoint (thicken {Scales.anchor Z} (780 * G.side 0)) (nearDisk A v) ∨
            Z ⊆ nearDisk A v := by
          rcases h₂ with (h₂ | h₂) | (h₂ | h₂)
          · exact .inl fun h₃ => h₂ (disjoint_of_subset_left (G.region_subset_patch h₁) h₃)
          · exact .inr h₂
          · refine .inl fun h₃ => h₂ ?_
            rw [G.tiltRule_region h₁]
            exact h₃
          · exact .inr h₂
        rcases h₃ with h₃ | h₃
        · obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp h₃
          have h₄ := mem_nearDisk.mp hy'
          have h₅ := Scales.mem_ball.mp hy
          have h₆ := (A.dsk v).toRingData.rho_le_add' y (Scales.anchor Z)
          have h₇ := supDist_le_dist y (Scales.anchor Z)
          exact ⟨_, Scales.anchor_mem hne, by omega⟩
        · obtain ⟨y, hy⟩ := hne
          have := mem_nearDisk.mp (h₃ hy)
          exact ⟨y, hy, by omega⟩
      · obtain ⟨y, hy⟩ := hne
        have := mem_nearDisk.mp (h₂ hy)
        exact ⟨y, hy, by omega⟩
    obtain ⟨x, hx, hxv⟩ := h₁
    by_cases hd : DiamLE Z ρ₀
    · obtain ⟨a₁, a₂, a₃, a₄⟩ := kinds_of_near (t := t) (ξ := ξ) hd hv hx hxv
      obtain ⟨b₁, b₂, b₃, b₄⟩ := kinds_of_near (t := t) (ξ := ξ') hd hv' hx hxv
      rw [he] at b₁ b₂ b₃
      simp only [Seams.Old, mem_extra, mem_seams, a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄]
    · -- only fields have a large diameter
      have key : ∀ (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q), v ∉ exc →
          ((t.seams exc ξ).Old Z ↔ ¬ ∃ a, Z = (A.dsk v).fld (ξ v).σ a) := fun exc ξ hv => by
        have h₂ : (∃ v' ∉ exc, ∃ a, Z = (A.dsk v').fld (ξ v').σ a) ↔ ∃ a, Z = (A.dsk v).fld (ξ v).σ a :=
          exists_iff_of_near (fun v' ⟨a, h⟩ => h ▸ ((A.dsk v').fld_subset_cbox _ a).trans (cbox_subset v'))
            hv hx hxv
        rw [← h₂, Seams.Old, mem_extra, mem_seams]
        constructor
        · rintro ⟨h₃, -⟩ ⟨v', hv', a, h₄⟩
          exact h₃ ⟨v', hv', .inl ⟨a, h₄⟩⟩
        · refine fun h₃ => ⟨?_, fun h₄ => hd (G.mem_order.mp h₄.1).2⟩
          rintro ⟨v', hv', ⟨a, h₄⟩ | h₄⟩
          · exact h₃ ⟨v', hv', a, h₄⟩
          · exact hd h₄.1
      rw [key exc ξ hv, key exc' ξ' hv', he]
  extra Z hZ := by
    have h₀ := A.toDiskLengths.scales
    rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have key : ∀ (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q), ∅ ∉ (t.seams exc ξ).extra :=
        fun exc ξ h₁ => by
          obtain ⟨v, -, h₂, -⟩ := (mem_extra.mp h₁).exists_subset
          exact not_nonempty_empty h₂
      exact iff_of_false (key _ _) (key _ _)
    have hxv : (A.dsk v).rho x ≤ 3 * A.r := by have := mem_nearDisk.mp (hZ hx); omega
    have key : ∀ (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q), v ∉ exc → (A.Extra exc ξ Z ↔
        (∃ a, Z = (A.dsk v).fld (ξ v).σ a) ∨ (A.dsk v).Inner (ξ v).σ Z) := fun exc ξ hv =>
      exists_iff_of_near (fun v' h' => by
        rcases h' with ⟨a, rfl⟩ | h'
        · exact ((A.dsk v').fld_subset_cbox _ a).trans (cbox_subset v')
        · exact h'.2.1.trans (cbox_subset v')) hv hx hxv
    rw [mem_extra, mem_extra, key exc ξ hv, key exc' ξ' hv', he]
  seams := by
    change (t.upper exc' ξ' ++ (t.lower exc' ξ' ++ A.curve exc')).filter _ =
      (t.upper exc ξ ++ (t.lower exc ξ ++ A.curve exc)).filter _
    rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append]
    simp only [upper, lower, curve, List.filter_filter]
    refine congrArg₂ _ (List.filter_congr fun Z hZ => ?_) (congrArg₂ _ (List.filter_congr fun Z hZ => ?_)
      (List.filter_congr fun Z hZ => ?_)) <;>
      rw [← Bool.decide_and, ← Bool.decide_and, decide_eq_decide]
    · rw [(seams_near hv hZ).1, (seams_near hv' hZ).1, he]
    · rw [(seams_near hv hZ).2.1, (seams_near hv' hZ).2.1, he]
    · rw [(seams_near hv hZ).2.2, (seams_near hv' hZ).2.2]
  region Z hZ hN := by
    obtain ⟨h₁, h₂⟩ := mem_seams.mp hZ
    have hd := (G.mem_order.mp h₁).2
    have h₃ := (seams_near (t := t) (ξ := ξ) hv h₁).2.1
    have h₄ := (seams_near (t := t) (ξ := ξ') hv' h₁).2.1
    change t.region exc' ξ' Z = t.region exc ξ Z
    by_cases h₅ : t.IsLower exc ξ Z
    · obtain ⟨l, h₆⟩ := h₃.mp ⟨hN, h₅⟩
      have h₇ : (A.dsk v).Lower (ξ' v).σ t.h₀ l Z := by rw [he]; exact h₆
      rw [region_of_lower hd hv h₆, region_of_lower hd hv' h₇]
      change (A.dsk v).lineEnd (ξ' v).σ _ _ _ = (A.dsk v).lineEnd (ξ v).σ _ _ _
      rw [he]
    · -- the region is a ball in both cases
      have h₆ : ¬ t.IsLower exc' ξ' Z := fun ⟨v', hv₂, l, h₆⟩ => by
        -- `Z` lies in the disk at `v`
        obtain ⟨v'', hv₃, hne, h₇, h₈⟩ := exists_vtx_of_mem_seams hZ
        have h₀ := A.toDiskLengths.scales
        have e : v = v'' := by
          rcases hN with hN | hN
          · obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp hN
            have h₉ := h₈ y hy
            have h₁₀ := mem_nearDisk.mp hy'
            exact vtx_unique (x := y) (by omega) (by omega)
          · obtain ⟨y, hy⟩ := hne
            have h₁₀ := mem_nearDisk.mp (hN hy)
            have h₁₁ := rho_le_of_mem (h₇ hy)
            exact vtx_unique (x := y) (by omega) (by omega)
        subst e
        have e : v = v' := vtx_of_subset_disk hne h₇ (h₆.1.trans (cbox_subset v'))
        subst e
        rw [he] at h₆
        exact h₅ ⟨v, hv, l, h₆⟩
      rw [region_of_not_lower h₅, region_of_not_lower h₆]

/-- The operators near an opened disk depend on the configuration of this disk only. -/
theorem kop_of_near (hv : v ∉ exc) (hv' : v ∉ exc') (he : ξ' v = ξ v) (hZ : Z ⊆ nearDisk A v) :
    A.kop H exc' ξ' Z = A.kop H exc ξ Z := by
  have h₀ := A.toDiskLengths.scales
  by_cases hd : DiamLE Z ρ₀
  · -- an ordinary term
    have key : A.Kept exc' ξ' Z ↔ A.Kept exc ξ Z := by
      rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact iff_of_true (kept_of_disjoint fun v => disjoint_empty_left _)
          (kept_of_disjoint fun v => disjoint_empty_left _)
      · have hxv := mem_nearDisk.mp (hZ hx)
        rw [kept_of_near hd hv hx (by omega), kept_of_near hd hv' hx (by omega), he]
    by_cases h : A.Kept exc ξ Z
    · rw [kop_of_kept hd h, kop_of_kept hd (key.mpr h)]
    · rw [kop_of_not_kept hd h, kop_of_not_kept hd fun h' => h (key.mp h')]
  · -- a field
    have h₁ : ∀ (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q), v ∉ exc →
        (¬ ∃ a, Z = (A.dsk v).fld (ξ v).σ a) → A.kop H exc ξ Z = 0 := fun exc ξ hv h => by
      by_contra hne
      rcases kop_cases hne with ⟨v', hv', a, rfl, -⟩ | ⟨h₂, -⟩
      · obtain ⟨x, hx⟩ := (A.dsk v').fld_nonempty (ξ v').σ a
        have h₃ := mem_nearDisk.mp (hZ hx)
        have h₄ := rho_le_of_mem (((A.dsk v').fld_subset_cbox _ a).trans (cbox_subset v') hx)
        have e : v = v' := vtx_unique (x := x) (by omega) (by omega)
        subst e
        exact h ⟨a, rfl⟩
      · exact hd h₂
    by_cases h : ∃ a, Z = (A.dsk v).fld (ξ v).σ a
    · obtain ⟨a, rfl⟩ := h
      have e : (A.dsk v).fld (ξ v).σ a = (A.dsk v).fld (ξ' v).σ a := by rw [he]
      rw [kop_fld hv a, e, kop_fld hv' a, he]
    · rw [h₁ exc ξ hv h, h₁ exc' ξ' hv' (by rwa [he])]

end Local

end SeamScales

/-! ### The amplitude with opened disks -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshAmplitude

section Defs
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} (t : SeamScales A) {b : ℝ}
  (H : Interaction L q ρ₀ b)

/-- The part of the replaced amplitude that is formed by the atoms with `B`. -/
def part (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q) (B : Finset (Site L) → Prop) [DecidablePred B] :
    Op (Site L) q :=
  (t.leftRule exc ξ).amp (t.rightRule exc ξ) ((t.ops exc ξ H).keep B)

/-- **The amplitude of an opened disk.** It depends only on the junction `v` and on the configuration `c`. It
is defined as a factor of the replaced amplitude in which only this disk is opened. By `part_disk` it is the
factor in this disk for every replaced amplitude with the configuration `c` at `v`. -/
def M (v : Vtx A.n) (c : Cfg (A.dsk v) q) : Op (Site L) q :=
  t.part H {v}ᶜ (Function.update default v c) fun Z => Z.Nonempty ∧ Z ⊆ (A.dsk v).disk

end Defs

section Facts
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc exc' : Finset (Vtx A.n)} {ξ ξ' : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {v v' : Vtx A.n}
  {Z : Finset (Site L)} {p x : Site L} {l l' : Fin 4 × Fin 6}

theorem zw_le_u (t : SeamScales A) : G.zw ≤ A.u := by
  have h₀ := A.toDiskLengths.scales
  have := t.zw_le
  omega

theorem leftRule_isUnitary (t : SeamScales A) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q) :
    (t.leftRule exc ξ).IsUnitary := Seams.left_isUnitary (stepRule_isUnitary G q)

/-- Two configurations that agree at `v` give the same factor in the disk at `v`. -/
theorem part_disk_congr (t : SeamScales A) (H : Interaction L q ρ₀ b) (hv : v ∉ exc) (hv' : v ∉ exc')
    (he : ξ' v = ξ v) : t.part H exc' ξ' (fun Z => Z.Nonempty ∧ Z ⊆ (A.dsk v).disk) =
      t.part H exc ξ fun Z => Z.Nonempty ∧ Z ⊆ (A.dsk v).disk := by
  have h₀ := A.toDiskLengths.scales
  have hd : (A.dsk v).disk ⊆ nearDisk A v := fun x hx => mem_nearDisk.mpr (rho_le_of_mem hx)
  refine (sameIn_seams t hv hv' he).amp_keep_eq (fun Z _ hZ => kop_of_near hv hv' he hZ)
    (fun Z _ _ => Iff.rfl) (fun Z _ h => h.2.trans hd) (fun Z hZ h => ?_) fun Z _ h => h.2.trans hd
  -- the regions of the anchors in the disk
  have h₁ : G.patch Z ⊆ nearDisk A v := fun x hx => by
    have h₂ := Scales.mem_ball.mp hx
    have h₃ := rho_le_of_mem (h.2 (Scales.anchor_mem h.1))
    have h₃ : (A.dsk v).rho (Scales.anchor Z) ≤ A.r + A.D + 2 * G.side 0 + 2 :=
      rho_le_of_mem_disk (h.2 (Scales.anchor_mem h.1))
    have h₄ := (A.dsk v).toRingData.rho_le_add x (Scales.anchor Z)
    have h₅ := supDist_le_dist x (Scales.anchor Z)
    exact mem_nearDisk.mpr (by omega)
  by_cases hs : Z ∈ (t.seams exc ξ).seams
  · have h₂ : t.region exc ξ Z ⊆ nearDisk A v := fun x hx => by
      obtain ⟨v', -, hne, h₂, h₃⟩ := exists_vtx_of_mem_seams hs
      have e : v' = v := vtx_of_subset_disk hne h₂ h.2
      subst e
      have := h₃ x hx
      exact mem_nearDisk.mpr (by omega)
    constructor
    · change (if Z ∈ (t.seams exc ξ).seams then t.region exc ξ Z else _) ⊆ _
      rw [if_pos hs]; exact h₂
    · change (if Z ∈ (t.seams exc ξ).seams then t.region exc ξ Z else _) ⊆ _
      rw [if_pos hs]; exact h₂
  · have hZ' := (Seams.mem_order_of_notMem hZ hs).1
    constructor
    · change (if Z ∈ (t.seams exc ξ).seams then _ else G.region 0 Z) ⊆ _
      rw [if_neg hs]; exact (G.region_subset_patch hZ').trans h₁
    · change (if Z ∈ (t.seams exc ξ).seams then _ else (G.tiltRule (q := q)).Ω Z) ⊆ _
      rw [if_neg hs, G.tiltRule_region hZ']; exact h₁

/-- **The factor in an opened disk** is `M v (ξ v)`. -/
theorem part_disk (t : SeamScales A) (H : Interaction L q ρ₀ b) (hv : v ∉ exc) (ξ : ∀ v, Cfg (A.dsk v) q) :
    t.part H exc ξ (fun Z => Z.Nonempty ∧ Z ⊆ (A.dsk v).disk) = t.M H v (ξ v) :=
  part_disk_congr t H (by simp) hv (by rw [Function.update_self])

/-- An atom of the base outside of the opened disks has its original operator. -/
theorem base_eq_term (hZ : DiamLE Z ρ₀) (hd : ∀ v ∉ exc, Disjoint Z (A.dsk v).cbox)
    (hk : A.Kept exc ξ Z) : (t.seams exc ξ).base (t.ops exc ξ H) Z = H.term Z := by
  by_cases h : A.kop H exc ξ Z = 0
  · have h₁ : (t.seams exc ξ).base (t.ops exc ξ H) Z = 0 := by
      by_cases ho : (t.seams exc ξ).Old Z
      · rw [Seams.base_of_old ho]; exact h
      · exact Seams.base_of_new ho
    rw [h₁, ← kop_of_kept hZ hk, h]
  · rw [Seams.base_of_old ((old_iff h).mpr ⟨hZ, hd⟩)]
    exact kop_of_kept hZ hk

/-- The cuts at the opened disks miss the seams, for the left and for the right gates. -/
theorem miss_dcut (v : Vtx A.n) {R : GateRule G.schedule q} (hR : R.zone (A.dcut v) ⊆ A.rim v G.zw) :
    ∀ Z ∈ (t.seams exc ξ).seams, ¬ (t.seams exc ξ).seamLayout.Affected (A.dcut v) Z ∧
      Disjoint ((t.seams exc ξ).Ω Z) (R.zone (A.dcut v)) :=
  Seams.miss_of_disjoint (fun Z hZ _ => ⟨G.mem_order.mpr ⟨lev_pos_of_mem_dcut hZ, (mem_dcut.mp hZ).1⟩,
    G.nonempty_of_lev_pos (lev_pos_of_mem_dcut hZ)⟩) fun Z hZ => disjoint_left.mpr fun x hx hx' => by
      have h₀ := A.toDiskLengths.scales
      have h₁ := t.zw_le
      obtain ⟨v', -, -, -, h₂⟩ := exists_vtx_of_mem_seams hZ
      have h₃ := h₂ x hx
      have h₄ := mem_rim.mp (hR hx')
      have e : v = v' := vtx_unique (x := x) (by omega) (by omega)
      subst e
      omega

/-- The terms near the boundary of an opened disk have their original operators. -/
theorem base_of_subset_rim (hv : v ∉ exc) (hZ : Z ∈ G.schedule.atoms) (h : Z ⊆ A.rim v G.zw) :
    (t.seams exc ξ).base (t.ops exc ξ H) Z = H.term Z := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.zw_le
  -- the term meets no box, and it does not cross other disks
  have key : ∀ v' x, x ∈ Z → (A.dsk v').rho x ≤ 3 * A.r → v' = v := fun v' x hx h₂ => by
    have h₃ := mem_rim.mp (h hx)
    exact vtx_unique (x := x) h₂ (by omega)
  have hd : ∀ v', Disjoint Z (A.dsk v').cbox := fun v' => disjoint_left.mpr fun x hx hx' => by
    have h₂ : (A.dsk v').rho x ≤ A.r + A.D / 2 + 2 * G.side 0 + 2 := rho_le_of_mem_cbox hx'
    have e := key v' x hx (by omega)
    subst e
    have h₃ := mem_rim.mp (h hx)
    omega
  have hk : A.Kept exc ξ Z := ⟨fun v' _ => .inl (hd v'), fun v' hv' h' => by
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h'.1
    have h₂ := rho_le_of_mem hx'
    exact hv (key v' x hx (by omega) ▸ hv')⟩
  by_cases hdiam : DiamLE Z ρ₀
  · exact base_eq_term hdiam (fun v' _ => hd v') hk
  · -- there is no term
    have h₂ : H.term Z = 0 := by
      by_contra h₂
      exact hdiam (H.range Z h₂)
    have h₃ : A.kop H exc ξ Z = 0 := by
      by_contra h₃
      rcases kop_cases h₃ with ⟨v', -, a, rfl, -⟩ | ⟨h₄, -⟩
      · obtain ⟨x, hx⟩ := (A.dsk v').fld_nonempty (ξ v').σ a
        exact disjoint_left.mp (hd v') hx ((A.dsk v').fld_subset_cbox _ a hx)
      · exact hdiam h₄
    rw [h₂]
    by_cases ho : (t.seams exc ξ).Old Z
    · rw [Seams.base_of_old ho]; exact h₃
    · exact Seams.base_of_new ho

/-- A new atom lies in an opened disk. -/
theorem exists_vtx_of_new (h : Z ∈ (t.seams exc ξ).extra ∨ Z ∈ (t.seams exc ξ).seams) :
    ∃ v ∉ exc, Z.Nonempty ∧ Z ⊆ (A.dsk v).disk := by
  rcases h with h | h
  · obtain ⟨v, hv, hne, h⟩ := (mem_extra.mp h).exists_subset
    exact ⟨v, hv, hne, h.trans (cbox_subset v)⟩
  · obtain ⟨v, hv, hne, h, -⟩ := exists_vtx_of_mem_seams h
    exact ⟨v, hv, hne, h⟩

/-- **The outside factor** of the replaced amplitude is that of the original amplitude. -/
theorem part_outside (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) : t.part H exc ξ (fun Z => ∀ v, Disjoint Z (A.dsk v).disk) = A.dRO H := by
  rw [dRO, Scales.tiltAmp_only]
  refine Seams.amp_keep_eq_base (fun Z hZ h => ?_) fun Z hZ => ?_
  · obtain ⟨v, -, ⟨x, hx⟩, h₁⟩ := exists_vtx_of_new hZ
    exact absurd (h₁ hx) (disjoint_left.mp (h v) hx)
  · change (if ∀ v, Disjoint Z (A.dsk v).disk then _ else _) = if ∀ v, Disjoint Z (A.dsk v).disk then _ else _
    by_cases h : ∀ v, Disjoint Z (A.dsk v).disk
    · rw [if_pos h, if_pos h]
      by_cases hd : DiamLE Z ρ₀
      · exact base_eq_term hd (fun v _ => disjoint_of_subset_right (cbox_subset v) (h v)) (kept_of_disjoint h)
      · have h₂ : H.term Z = 0 := by
          by_contra h₂
          exact hd (H.range Z h₂)
        have h₃ : A.kop H exc ξ Z = 0 := by
          by_contra h₃
          rcases kop_cases h₃ with ⟨v', -, a, rfl, -⟩ | ⟨h₄, -⟩
          · obtain ⟨x, hx⟩ := (A.dsk v').fld_nonempty (ξ v').σ a
            exact disjoint_left.mp (h v') hx (cbox_subset v' ((A.dsk v').fld_subset_cbox _ a hx))
          · exact hd h₄
        change (if (t.seams exc ξ).Old Z then A.kop H exc ξ Z else 0) = H.term Z
        rw [h₂, h₃, ite_self]
    · rw [if_neg h, if_neg h]

/-- **The factor in a disk that is not opened** is that of the original amplitude. -/
theorem part_disk_exc (t : SeamScales A) (H : Interaction L q ρ₀ b) (hv : v ∈ exc)
    (ξ : ∀ v, Cfg (A.dsk v) q) :
    t.part H exc ξ (fun Z => Z.Nonempty ∧ Z ⊆ (A.dsk v).disk) = A.dRin H v := by
  rw [dRin, Scales.tiltAmp_only]
  refine Seams.amp_keep_eq_base (fun Z hZ h => ?_) fun Z hZ => ?_
  · obtain ⟨v', hv', hne, h₁⟩ := exists_vtx_of_new hZ
    exact absurd (vtx_of_subset_disk hne h₁ h.2 ▸ hv) hv'
  · change (if Z.Nonempty ∧ Z ⊆ (A.dsk v).disk then _ else _) =
      if Z.Nonempty ∧ Z ⊆ (A.dsk v).disk then _ else _
    by_cases h : Z.Nonempty ∧ Z ⊆ (A.dsk v).disk
    · rw [if_pos h, if_pos h]
      have hd' : ∀ v' ∉ exc, Disjoint Z (A.dsk v').cbox := fun v' hv' =>
        disjoint_of_subset_right (cbox_subset v') (disjoint_of_subset_disk (fun e => hv' (e ▸ hv)) h.2)
      by_cases hd : DiamLE Z ρ₀
      · exact base_eq_term hd hd' (kept_of_subset_exc hv h.2)
      · have h₂ : H.term Z = 0 := by
          by_contra h₂
          exact hd (H.range Z h₂)
        have h₃ : A.kop H exc ξ Z = 0 := by
          by_contra h₃
          rcases kop_cases h₃ with ⟨v', hv', a, rfl, -⟩ | ⟨h₄, -⟩
          · obtain ⟨x, hx⟩ := (A.dsk v').fld_nonempty (ξ v').σ a
            exact disjoint_left.mp (hd' v' hv') hx ((A.dsk v').fld_subset_cbox _ a hx)
          · exact hd h₄
        change (if (t.seams exc ξ).Old Z then A.kop H exc ξ Z else 0) = H.term Z
        rw [h₂, h₃, ite_self]
    · rw [if_neg h, if_neg h]

/-- The regions of all anchors are nonempty. -/
theorem region_nonempty {R : GateRule (t.seams exc ξ).full q} :
    ∀ Z ∈ (t.seams exc ξ).full.order, (R.Ω Z).Nonempty := fun Z hZ => by
  have h₁ : Z ∈ G.order := by
    rcases Seams.mem_full_order.mp hZ with h | h
    · exact h.1
    · exact (mem_seams.mp h).1
  exact (G.nonempty_of_lev_pos (G.mem_order.mp h₁).1).mono (R.toLayout.subset hZ)

/-- **The replaced amplitude is the amplitude with opened disks**, `L' = (∏ u_v)† (R_O ∏ R_v) ∏ M_v ∏ g_v`.
The ratios `u_v`, `g_v` at the opened disks are those of the original amplitude. This is `DiskPass.opened`. -/
theorem opened_eq (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) :
    (cprod excᶜ (A.du H))ᴴ * (A.dRO H * cprod exc (A.dRin H)) * cprod excᶜ (fun v => t.M H v (ξ v)) *
      cprod excᶜ (A.dg H) = t.mamp exc ξ H := by
  have h₀ := A.toDiskLengths.scales
  have hzw := t.zw_le
  have hz := fun v => zone_dcut (A := A) (q := q) (v := v) rapid_A
  have hm := fun v => miss_dcut (t := t) (exc := exc) (ξ := ξ) v (hz v).1
  have hm' := fun v => miss_dcut (t := t) (exc := exc) (ξ := ξ) v (hz v).2
  have hzL : ∀ v, (t.leftRule exc ξ).zone (A.dcut v) ⊆ A.rim v G.zw := fun v =>
    (Seams.glue_of_miss (hm v)).2.2.trans (hz v).1
  have hzR : ∀ v, (t.rightRule exc ξ).zone (A.dcut v) ⊆ A.rim v G.zw := fun v =>
    (Seams.glue_of_miss (hm' v)).2.2.trans (hz v).2
  have key := exact_cuts_pieces (leftRule_isUnitary t exc ξ) (t.rightRule exc ξ) (t.ops exc ξ H)
    (s := excᶜ) (Cs := A.dcut)
    (X₀ := (univ.biUnion fun v => (A.dsk v).disk)ᶜ) (X := fun v => (A.dsk v).disk)
    (A₀ := fun Z => ∀ v, Disjoint Z (A.dsk v).disk) (A := fun v Z => Z.Nonempty ∧ Z ⊆ (A.dsk v).disk)
    (fun v _ v' _ h => Layout.notMem_reach_of_disjoint region_nonempty
      ((disjoint_rim h (by omega)).mono (hzL v) (hzL v')))
    (fun v _ v' _ h => Layout.notMem_reach_of_disjoint region_nonempty
      ((disjoint_rim h (by omega)).mono (hzR v) (hzR v')))
    (fun v _ => disjoint_root (fun Z hZ => G.mem_order.mpr ⟨lev_pos_of_mem_dcut hZ, (mem_dcut.mp hZ).1⟩)
      fun Z hZ h => by
        obtain ⟨v', -, hne, h₁⟩ := h.exists_subset
        have h₂ := h₁.trans (cbox_subset v')
        by_cases e : v' = v
        · subst e; exact (mem_dcut.mp hZ).2.2 h₂
        · exact (mem_dcut.mp hZ).2.1 (disjoint_of_subset_disk e h₂))
    (fun v v' h => disjoint_disk h)
    (fun v => disjoint_left.mpr fun x hx hx' => mem_compl.mp hx (mem_biUnion.mpr ⟨v, mem_univ v, hx'⟩))
    (fun Z _ hne hn => by
      by_contra hcon
      simp only [not_or, not_forall, not_exists] at hcon
      obtain ⟨⟨v, h₁⟩, h₂⟩ := hcon
      obtain ⟨x, hx, -⟩ := not_disjoint_iff.mp h₁
      have h₃ : ¬ Z ⊆ (A.dsk v).disk := fun h => h₂ v ⟨⟨x, hx⟩, h⟩
      rcases kop_cases hne with ⟨v', -, a, rfl, -⟩ | ⟨hd, hk, -, -⟩
      · exact h₂ v' ⟨(A.dsk v').fld_nonempty _ a, ((A.dsk v').fld_subset_cbox _ a).trans (cbox_subset v')⟩
      · by_cases hv : v ∈ exc
        · exact hk.2 v hv ⟨h₁, h₃⟩
        · exact hn v (mem_compl.mpr hv) (mem_dcut.mpr ⟨hd, h₁, h₃⟩))
    (fun Z _ _ h => ⟨fun x hx => mem_compl.mpr fun h' => by
        obtain ⟨v, -, h'⟩ := mem_biUnion.mp h'
        exact disjoint_left.mp (h v) hx h',
      fun v _ h' => (mem_dcut.mp h').2.1 (h v),
      fun v ⟨⟨x, hx⟩, h'⟩ => disjoint_left.mp (h v) hx (h' hx)⟩)
    fun Z _ _ v h => ⟨h.2, fun v' _ h' => by
        by_cases e : v = v'
        · subst e; exact (mem_dcut.mp h').2.2 h.2
        · exact (mem_dcut.mp h').2.1 (disjoint_of_subset_disk e h.2),
      fun v' h' => vtx_of_subset_disk h.1 h'.2 h.2⟩
  obtain ⟨e₁, -, h₂⟩ := key
  -- the ratios are those of the original amplitude
  have r₁ : ∀ v ∈ excᶜ,
      (t.leftRule exc ξ).ratio ((t.ops exc ξ H).cut (A.dcut v)) (t.ops exc ξ H) = A.du H v :=
    fun v hv => Seams.ratio_eq_base (hm v) fun Z hZ h =>
      base_of_subset_rim (mem_compl.mp hv) hZ (h.trans (hz v).1)
  have r₂ : ∀ v ∈ excᶜ,
      (t.rightRule exc ξ).ratio ((t.ops exc ξ H).cut (A.dcut v)) (t.ops exc ξ H) = A.dg H v :=
    fun v hv => Seams.ratio_eq_base (hm' v) fun Z hZ h =>
      base_of_subset_rim (mem_compl.mp hv) hZ (h.trans (hz v).2)
  rw [cprod_congr r₁, cprod_congr r₂] at e₁
  -- the factors
  have hc := commute_of_supp (fun v v' h => disjoint_disk (A := A) h) h₂ h₂
  rw [cprod_univ_eq exc hc, (commute_cprod_cprod fun i hi j hj => hc i j fun e =>
      mem_compl.mp hi (e ▸ hj)).eq] at e₁
  have e₁ : cprod excᶜ (A.du H) * t.mamp exc ξ H = A.dRO H * (cprod exc (A.dRin H) *
      cprod excᶜ fun v => t.M H v (ξ v)) * cprod excᶜ (A.dg H) := by
    rw [← part_outside t H exc ξ, ← cprod_congr fun v hv => part_disk_exc t H hv ξ,
      ← cprod_congr fun v hv => part_disk t H (mem_compl.mp hv) ξ]
    exact e₁
  have hu : (cprod excᶜ (A.du H))ᴴ * cprod excᶜ (A.du H) = 1 :=
    Unitary.star_mul_self_of_mem (cprod_mem fun v _ => (disk_ratios H v).2.1)
  calc _ = (cprod excᶜ (A.du H))ᴴ * (A.dRO H * (cprod exc (A.dRin H) *
        cprod excᶜ fun v => t.M H v (ξ v)) * cprod excᶜ (A.dg H)) := by simp only [Matrix.mul_assoc]
    _ = (cprod excᶜ (A.du H))ᴴ * (cprod excᶜ (A.du H) * t.mamp exc ξ H) := by rw [e₁]
    _ = _ := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]

end Facts

end SeamScales

/-! ### Supports and Hamiltonians of the factors -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshAmplitude

section Parts
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {v v' : Vtx A.n}
  {Z X : Finset (Site L)} {p x : Site L} {l l' : Fin 4 × Fin 6} {B B' : Finset (Site L) → Prop}
  [DecidablePred B] [DecidablePred B']

/-- **The support of a part** contains the supports of all its nonzero atoms. -/
theorem supportedOn_part (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (h : ∀ Z, A.kop H exc ξ Z ≠ 0 → B Z → Z ⊆ X) :
    SupportedOn X (t.part H exc ξ B) := GateRule.supportedOn_amp fun Z _ hne =>
  h Z (keep_ne_zero hne).2 (keep_ne_zero hne).1

/-- A part of the amplitude after a cut is a part of the amplitude. -/
theorem part_of_cut (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (C : Finset (Finset (Site L))) (B : Finset (Site L) → Prop) [DecidablePred B] :
    (t.leftRule exc ξ).amp (t.rightRule exc ξ) (((t.ops exc ξ H).cut C).keep B) =
      t.part H exc ξ fun Z => Z ∉ C ∧ B Z := by
  rw [part, Ops.cut, Ops.keep_keep]

/-- Only the conditions at the nonzero atoms matter. -/
theorem part_congr (h : ∀ Z, A.kop H exc ξ Z ≠ 0 → (B Z ↔ B' Z)) :
    t.part H exc ξ B = t.part H exc ξ B' := by
  rw [part, part, keep_congr_of_ne (k := t.ops exc ξ H) h]

theorem isUnit_part (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (B : Finset (Site L) → Prop) [DecidablePred B] :
    IsUnit (t.part H exc ξ B) := isUnit_amp (leftRule_isUnitary t exc ξ) _ _

theorem isUnit_mamp (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) : IsUnit (t.mamp exc ξ H) := isUnit_amp (leftRule_isUnitary t exc ξ) _ _

/-- **The Hamiltonian of a part**: the kept terms in this part minus the fields in this part. -/
def partHam (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)
    (B : Finset (Site L) → Prop) [DecidablePred B] : Op (Site L) q :=
  ∑ Z with B Z ∧ A.Kept exc ξ Z, H.term Z -
    ∑ v ∈ excᶜ, ∑ a with B ((A.dsk v).fld (ξ v).σ a), (ξ v).P a

theorem keep_K_eq (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (B : Finset (Site L) → Prop) [DecidablePred B] :
    ((t.ops exc ξ H).keep B).K = partHam H exc ξ B := by
  classical
  have h₁ : ((t.ops exc ξ H).keep B).K = ∑ Z with B Z, A.kop H exc ξ Z := by
    rw [keep_K]
    refine sum_subset (filter_subset_filter _ (subset_univ _)) fun Z hZ hZ' => ?_
    by_contra hne
    exact hZ' (mem_filter.mpr ⟨mem_atoms_of_ne hne, (mem_filter.mp hZ).2⟩)
  have h₂ : ∑ Z with B Z, A.fieldAt exc ξ Z =
      ∑ v ∈ excᶜ, ∑ a with B ((A.dsk v).fld (ξ v).σ a), (ξ v).P a := by
    simp only [fieldAt]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_ite_eq' (univ.filter B) ((A.dsk v).fld (ξ v).σ a) fun _ => (ξ v).P a]
    simp only [mem_filter_univ]
  rw [h₁, partHam, ← h₂]
  simp only [kop]
  rw [sum_sub_distrib, ← sum_filter, filter_filter]

/-- **Every part is a regular amplitude**, Eq. (249). The errors are those of `Patchwork.full_regular`, and
the bounds are given by `Patchwork.norm_full_errors_le`. If all nonzero atoms of the part lie in `X`, the
errors act in `X` as well. -/
theorem part_regular (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (h : ∀ Z, A.kop H exc ξ Z ≠ 0 → B Z → Z ⊆ X) :
    t.part H exc ξ B = (G.work H).fullZ (t.seams exc ξ) ((t.ops exc ξ H).keep B) *
        gibbsRoot (partHam H exc ξ B) *
          (G.work H).fullE (t.seams exc ξ) G.tiltRule ((t.ops exc ξ H).keep B) ∧
      SupportedOn X ((G.work H).fullZ (t.seams exc ξ) ((t.ops exc ξ H).keep B)) ∧
      SupportedOn X ((G.work H).fullE (t.seams exc ξ) G.tiltRule ((t.ops exc ξ H).keep B)) ∧
      SupportedOn X ((G.work H).fullEinv (t.seams exc ξ) G.tiltRule ((t.ops exc ξ H).keep B)) := by
  obtain ⟨h₁, -, h₂, h₃, h₄⟩ := Patchwork.full_regular_piece (P := G.work H) (T := t.seams exc ξ)
    (R₀ := G.tiltRule) (k := t.ops exc ξ H) (fits t exc ξ H) (A := B) (X := X)
    fun Z _ hB hne => h Z hne hB
  rw [← keep_K_eq t H exc ξ B]
  exact ⟨h₁, h₂, h₃, h₄⟩

/-! #### The first pass -/

/-- **The opened disk uses only the sites in `used`.** -/
theorem supportedOn_M (t : SeamScales A) (H : Interaction L q ρ₀ b) (v : Vtx A.n) (c : Cfg (A.dsk v) q) :
    SupportedOn (A.dsk v).used (t.M H v c) := by
  refine supportedOn_part t H _ _ fun Z hne hB => ?_
  have hv : v ∉ ({v}ᶜ : Finset (Vtx A.n)) := by simp
  rcases kop_cases hne with ⟨v', -, a, rfl, -⟩ | ⟨hd, hk, -, -⟩
  · have e : v' = v := vtx_of_subset_disk hB.1
      (((A.dsk v').fld_subset_cbox _ a).trans (cbox_subset v')) hB.2
    subst e
    exact (A.dsk v').fld_subset_used _ a
  · exact outer_subset_used hd ((kept_iff_isOuter hv hB.1 hB.2).mp hk) hB.2

/-- The nonzero atoms in a disk, for every replaced amplitude. -/
theorem subset_used_of_ne (hv : v ∉ exc) (hne : A.kop H exc ξ Z ≠ 0) (hZ : Z.Nonempty)
    (hd : Z ⊆ (A.dsk v).disk) : Z ⊆ (A.dsk v).used := by
  rcases kop_cases hne with ⟨v', -, a, rfl, -⟩ | ⟨hdiam, hk, -, -⟩
  · have e : v' = v := vtx_of_subset_disk hZ (((A.dsk v').fld_subset_cbox _ a).trans (cbox_subset v')) hd
    subst e
    exact (A.dsk v').fld_subset_used _ a
  · exact outer_subset_used hdiam ((kept_iff_isOuter hv hZ hd).mp hk) hd

/-- **The Hamiltonian of an opened disk**: the ordinary terms of the disk that satisfy the condition of the
opened Hamiltonian, minus the fields. -/
theorem partHam_disk (hv : v ∉ exc) (H : Interaction L q ρ₀ b) (ξ : ∀ v, Cfg (A.dsk v) q) :
    partHam H exc ξ (fun Z => Z.Nonempty ∧ Z ⊆ (A.dsk v).disk) =
      ∑ Z with Z ⊆ (A.dsk v).disk ∧ (A.dsk v).IsOuter (ξ v).σ Z, H.term Z - ∑ a, (ξ v).P a := by
  have h₁ : ∀ a, (A.dsk v).fld (ξ v).σ a ⊆ (A.dsk v).disk := fun a =>
    ((A.dsk v).fld_subset_cbox _ a).trans (cbox_subset v)
  rw [partHam]
  congr 1
  · refine sum_congr (filter_congr fun Z _ => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨⟨h₂, h₃⟩, h₄⟩
      exact ⟨h₃, (kept_iff_isOuter hv h₂ h₃).mp h₄⟩
    · rintro ⟨h₃, h₄⟩
      exact ⟨⟨h₄.nonempty, h₃⟩, (kept_iff_isOuter hv h₄.nonempty h₃).mpr h₄⟩
  · rw [sum_eq_single_of_mem v (mem_compl.mpr hv)]
    · rw [filter_true_of_mem fun a _ => ⟨(A.dsk v).fld_nonempty _ a, h₁ a⟩]
    · intro v' _ hne
      rw [filter_false_of_mem, sum_empty]
      rintro a - ⟨h₂, h₃⟩
      exact hne (vtx_of_subset_disk h₂ (((A.dsk v').fld_subset_cbox _ a).trans (cbox_subset v')) h₃)

/-- **The regular form of an opened disk.** The matrices `Z` and `E` act on the used sites. -/
theorem M_regular (t : SeamScales A) (H : Interaction L q ρ₀ b) (v : Vtx A.n) (c : Cfg (A.dsk v) q) :
    ∃ (T : G.schedule.Seams) (k : T.full.Ops q), t.M H v c = (G.work H).fullZ T k *
        gibbsRoot (∑ Z with Z ⊆ (A.dsk v).disk ∧ (A.dsk v).IsOuter c.σ Z, H.term Z - ∑ a, c.P a) *
          (G.work H).fullE T G.tiltRule k ∧
      SupportedOn (A.dsk v).used ((G.work H).fullZ T k) ∧
      SupportedOn (A.dsk v).used ((G.work H).fullE T G.tiltRule k) ∧
      SupportedOn (A.dsk v).used ((G.work H).fullEinv T G.tiltRule k) := by
  have hv : v ∉ ({v}ᶜ : Finset (Vtx A.n)) := by simp
  have h := part_regular t H {v}ᶜ (Function.update default v c)
    (B := fun Z => Z.Nonempty ∧ Z ⊆ (A.dsk v).disk) (X := (A.dsk v).used)
    fun Z hne hB => subset_used_of_ne hv hne hB.1 hB.2
  rw [partHam_disk hv, Function.update_self] at h
  exact ⟨_, _, h⟩

end Parts

end SeamScales

namespace MeshData
open RingData DiskData RingGeometry MeshAmplitude

section Original
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ}

/-- **The Hamiltonians of the original factors.** The amplitude of a part of the original terms has the
regular form `Z e^{-K/2} E`, where `K` is the sum of these terms, by `Scales.tiltAmp_eq_errors`. -/
theorem only_energy (H : Interaction L q ρ₀ b) (B : Finset (Site L) → Prop) [DecidablePred B] :
    (H.only B).energy = ∑ Z with B Z, H.term Z := by
  rw [Interaction.energy, sum_filter]
  refine sum_congr rfl fun Z _ => ?_
  split_ifs with h
  exacts [Interaction.only_term_of_pos h, Interaction.only_term_of_neg h]

theorem isUnit_dRO (H : Interaction L q ρ₀ b) : IsUnit (A.dRO H) := isUnit_amp (stepRule_isUnitary G q) _ _

theorem isUnit_dRin (H : Interaction L q ρ₀ b) (v : Vtx A.n) : IsUnit (A.dRin H v) :=
  isUnit_amp (stepRule_isUnitary G q) _ _

end Original

end MeshData

/-! ### Terms that cross the lines of an edge -/

namespace MeshData
open RingData DiskData RingGeometry MeshAmplitude

section Lines
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {e e' : Edg A.n} {v : Vtx A.n}
  {Z : Finset (Site L)} {p x : Site L} {j : Fin 6} {k k' m : Fin A.K} {w : ℕ}

variable (A) in
open Classical in
/-- **The kept terms that cross the line of the mark `k`** along the edge `e`. -/
def mcut (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q) (e : Edg A.n) (k : Fin A.K) :
    Finset (Finset (Site L)) := {Z | DiamLE Z ρ₀ ∧ A.Kept exc ξ Z ∧ A.CrossesMark e k Z}

variable (A) in
/-- **The cut along the designated line `j` of the edge `e`**: the kept terms that cross this line. -/
abbrev lcut (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q) (e : Edg A.n) (j : Fin 6) :
    Finset (Finset (Site L)) := A.mcut exc ξ e (A.labAt j)

theorem mem_mcut : Z ∈ A.mcut exc ξ e k ↔ DiamLE Z ρ₀ ∧ A.Kept exc ξ Z ∧ A.CrossesMark e k Z := by
  classical exact mem_filter_univ Z

theorem mem_order_of_mem_mcut (h : Z ∈ A.mcut exc ξ e k) : Z ∈ G.order :=
  G.mem_order.mpr ⟨lev_pos_of_crossesMark (mem_mcut.mp h).2.2, (mem_mcut.mp h).1⟩

theorem nonempty_of_mem_mcut (h : Z ∈ A.mcut exc ξ e k) : Z.Nonempty :=
  G.nonempty_of_lev_pos (G.mem_order.mp (mem_order_of_mem_mcut h)).1

/-- **Position of the crossing terms.** A kept term outside of the disks in `exc` that crosses the line of a
central mark lies within `ρ₀` of the line and has no removed sites. -/
theorem subset_nearMark (hk : A.Central k) (hZ : DiamLE Z ρ₀) (hK : A.Kept exc ξ Z)
    (hd : ∀ v ∈ exc, ¬ Z ⊆ (A.dsk v).disk) (h : A.CrossesMark e k Z) :
    Disjoint Z A.removed ∧ Z ⊆ A.nearMark e k ρ₀ := by
  have hr : Disjoint Z A.removed := (hK.disjoint_removed_or hZ).resolve_right
    fun ⟨v, hv, h'⟩ => hd v hv h'
  refine ⟨hr, fun x hx => ?_⟩
  obtain ⟨h₁, h₂⟩ := of_crossesMark hk hZ hr h hx
  exact mem_nearMark.mpr ⟨h₁, h₂, fun v => hK.le_rho hZ hd hx v⟩

/-- The same for an edge without an end in `exc`. -/
theorem subset_nearMark_of_mem (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (hk : A.Central k)
    (h : Z ∈ A.mcut exc ξ e k) : Disjoint Z A.removed ∧ Z ⊆ A.nearMark e k ρ₀ := by
  obtain ⟨hZ, hK, hc⟩ := mem_mcut.mp h
  refine subset_nearMark hk hZ hK (fun v hv hd => ?_) hc
  obtain ⟨x, hx⟩ := nonempty_of_mem_mcut h
  rcases vtx_of_crossesMark hk hZ hc hx (rho_le_of_mem (hd hx)) with rfl | rfl
  exacts [h₁ hv, h₂ hv]

/-- **The terms that cross designated lines are no root atoms.** -/
theorem not_extra_of_mem_lcut (h : Z ∈ A.lcut exc ξ e j) : ¬ A.Extra exc ξ Z := by
  obtain ⟨hZ, -, h⟩ := mem_mcut.mp h
  rintro ⟨v, -, ⟨a, rfl⟩ | h'⟩
  · exact (A.dsk v).not_diamLE_fld _ a hZ
  · obtain ⟨-, h₁, h₂, h₃⟩ := h'
    have hd := h₁.trans (cbox_subset v)
    have hr := disjoint_removed_of_subset_used (outer_subset_used hZ h₂ hd)
    obtain ⟨x, hx⟩ := h₂.nonempty
    -- the edge belongs to a face of the disk
    obtain ⟨f, hf⟩ : ∃ f, edgeAt v f = e := by
      rcases vtx_of_crossesMark (central_labAt A j) hZ h hx (rho_le_of_mem (hd hx)) with rfl | rfl
      exacts [⟨_, edgeAt_fst e⟩, ⟨_, edgeAt_tip e⟩]
    rw [← hf, crossesMark_edgeAt_iff (central_labAt A j) hZ hr hd] at h
    exact h₃ (f, j) h

/-! #### Slabs -/

/-- **A crossing term lies on both sides of its line.** -/
theorem straddles_slab (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (hk : A.Central k) (hk' : A.Central k')
    (hkk : k < k') (hm : m = k ∨ m = k') (h : Z ∈ A.mcut exc ξ e m) : Straddles (A.slab e k k') Z := by
  have h₀ := A.toDiskLengths.scales
  have hcm : A.Central m := by rcases hm with rfl | rfl <;> assumption
  obtain ⟨hr, hn⟩ := subset_nearMark_of_mem h₁ h₂ hcm h
  obtain ⟨⟨p, hp, -, hp'⟩, q, hq, -, hq'⟩ := (mem_mcut.mp h).2.2
  obtain ⟨p₁, p₂, -⟩ := mem_nearMark.mp (hn hp)
  obtain ⟨q₁, q₂, -⟩ := mem_nearMark.mp (hn hq)
  have h₃ := markPos_lt e hkk
  rcases hm with rfl | rfl
  · refine ⟨not_disjoint_iff.mpr ⟨q, hq, mem_slab.mpr ⟨q₁, by omega, disjoint_left.mp hr hq⟩⟩, fun h => ?_⟩
    have := (mem_slab.mp (h hp)).2.1
    omega
  · refine ⟨not_disjoint_iff.mpr ⟨p, hp, mem_slab.mpr ⟨p₁, by omega, disjoint_left.mp hr hp⟩⟩, fun h => ?_⟩
    have := (mem_slab.mp (h hq)).2.1
    omega

/-- **Fields do not cross mark lines.** The support of a field lies between the lines of two central marks, or
it meets no site between them. -/
theorem fld_slab_or_disjoint (v : Vtx A.n) (σ : (A.dsk v).Choice) (a : (A.dsk v).Arc) (e : Edg A.n)
    (hk : A.Central k) (hk' : A.Central k') :
    (A.dsk v).fld σ a ⊆ A.slab e k k' ∨ Disjoint ((A.dsk v).fld σ a) (A.slab e k k') := by
  have h₀ := A.toDiskLengths.scales
  have hu := (A.dsk v).fld_subset_used σ a
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := not_or.mp hcon
  obtain ⟨p, hp, hpe⟩ := not_disjoint_iff.mp h₂
  obtain ⟨f, rfl⟩ : ∃ f, edgeAt v f = e := by
    rcases vtx_of_mem_slab hk hk' hpe (mem_used.mp (hu hp)).1 with rfl | rfl
    exacts [⟨_, edgeAt_fst e⟩, ⟨_, edgeAt_tip e⟩]
  -- the arc of the field is an arc of the face `f`
  obtain ⟨p₁, p₂, p₃⟩ := mem_slab.mp hpe
  have h₃ := tr_le_of_mem_slab hk hk' hpe
  have h₄ := le_nrm_of_notMem p₁ (by omega) p₃
  obtain ⟨t₁, t₂, -⟩ := edgeAt_coords v f p
  rw [← t₁, ← t₂, ← t₂] at p₂
  have hpA : (A.dsk v).r < (A.dsk v).nrm f p + 10 * (A.dsk v).u := by
    change (A.r : ℤ) < (A.dsk v).nrm f p + 10 * A.u; omega
  have hs := (sec_of_mem_fld hp).symm.trans (RingData.sec_eq hpA)
  have c₁ := (pos_le_iff (R := (A.dsk v).toRingData) (f := f) (t := (A.dsk v).tan f p) k).mp p₂.1
  have c₂ := mt (pos_le_iff (R := (A.dsk v).toRingData) (f := f) (t := (A.dsk v).tan f p) k').mpr
    (not_le.mpr p₂.2)
  set c := (A.dsk v).cnt f ((A.dsk v).tan f p) with hc
  have c₃ : c < (A.dsk v).K := lt_of_le_of_lt (not_lt.mp c₂) k'.isLt
  rw [arcOf_of_lt (by omega) c₃] at hs
  -- all sites of the arc lie between the same marks
  refine h₁ fun q hq => ?_
  obtain ⟨r₁, r₂⟩ := rho_of_mem_fld hq
  have r₁ : A.r ≤ (A.dsk v).rho q + 3 * (A.N * A.g) := r₁
  have hqA : (A.dsk v).r < (A.dsk v).rho q + 10 * (A.dsk v).u := by
    change A.r < (A.dsk v).rho q + 10 * A.u; omega
  obtain ⟨q₁, q₂, q₃⟩ := (sec_eq_inl_iff hqA).mp ((sec_of_mem_fld hq).trans hs)
  have m₁ : (A.dsk v).pos f k ≤ (A.dsk v).pos f ((A.dsk v).lo ⟨c - 1, by omega⟩) :=
    pos_mono (R := (A.dsk v).toRingData) f (Fin.le_def.mpr (by simp only [lo]; omega))
  have m₂ : (A.dsk v).pos f ((A.dsk v).hi ⟨c - 1, by omega⟩) ≤ (A.dsk v).pos f k' :=
    pos_mono (R := (A.dsk v).toRingData) f (Fin.le_def.mpr (by simp only [RingData.hi]; omega))
  obtain ⟨s₁, s₂, -⟩ := edgeAt_coords v f q
  refine mem_slab.mpr ⟨?_, ?_, notMem_removed_of_mem_used (hu hq)⟩
  · rcases sq_of_nrm_pos (f := f) (mem_used.mp (hu hq)).1 (by omega) with h | h
    · exact (sq_eq_side1_iff.mp h).1
    · exact (sq_eq_side2_iff.mp h).1
  · rw [← s₁, ← s₂, ← s₂]
    exact ⟨m₁.trans q₂, q₃.trans_le m₂⟩

/-- **Every atom that does not cross two lines lies between them or outside.** For an edge without an end in
`exc`, a nonzero atom that crosses neither of the lines of the central marks `k` and `k'` lies between these
lines, or it meets no site between them. The corridor is the case `labAt 1`, `labAt 4`. -/
theorem slab_or_disjoint (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (hk : A.Central k) (hk' : A.Central k')
    (hne : A.kop H exc ξ Z ≠ 0) (hi : Z ∉ A.mcut exc ξ e k) (hj : Z ∉ A.mcut exc ξ e k') :
    Z ⊆ A.slab e k k' ∨ Disjoint Z (A.slab e k k') := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  rcases kop_cases hne with ⟨v, -, a, rfl, -⟩ | ⟨hZ, hK, -, -⟩
  · exact fld_slab_or_disjoint v _ a e hk hk'
  by_contra hcon
  obtain ⟨h₃, h₄⟩ := not_or.mp hcon
  obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.mp h₄
  obtain ⟨x, hx, hx'⟩ := not_subset.mp h₃
  -- the term has no removed sites
  have hr : Disjoint Z A.removed := (hK.disjoint_removed_or hZ).resolve_right fun ⟨v, hv, hd⟩ => by
    rcases vtx_of_mem_slab hk hk' hp' (hd hp) with rfl | rfl
    exacts [h₁ hv, h₂ hv]
  obtain ⟨p₁, p₂, p₃⟩ := mem_slab.mp hp'
  have h₅ := tr_le_of_mem_slab hk hk' hp'
  obtain ⟨h₆, h₇⟩ := col_of_near hZ hr hp p₁ (by omega) hx
  -- both sites lie in the squares at the edge
  have hs : ∀ y, A.col (lon e.2 y) = lon e.2 e.1 → cyc (tra e.2 y - A.start (tra e.2 e.1)) < A.m →
      A.sq y = side1 e ∨ A.sq y = side2 e := fun y hy hy' => by
    rcases col_of_cyc_lt (A := A) (a := tra e.2 y) (i := tra e.2 e.1) hy' with h₈ | h₈
    · exact .inl (sq_eq_side1_iff.mpr ⟨hy, h₈⟩)
    · exact .inr (sq_eq_side2_iff.mpr ⟨hy, h₈⟩)
  have t₁ : cyc (tra e.2 p - A.start (tra e.2 e.1)) = (A.tr e p).natAbs := rfl
  have hsp := hs p p₁ (by omega)
  have hsx := hs x h₆ (by omega)
  by_cases h₈ : A.markPos e k ≤ A.tr e x
  · by_cases h₉ : A.tr e x < A.markPos e k'
    · exact hx' (mem_slab.mpr ⟨h₆, ⟨h₈, h₉⟩, disjoint_left.mp hr hx⟩)
    · exact hj (mem_mcut.mpr ⟨hZ, hK, ⟨p, hp, hsp, p₂.2⟩, x, hx, hsx, not_lt.mp h₉⟩)
  · exact hi (mem_mcut.mpr ⟨hZ, hK, ⟨x, hx, hsx, not_le.mp h₈⟩, p, hp, hsp, p₂.1⟩)

end Lines

end MeshData

/-! ### The zones of the lines -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshAmplitude

section Zones
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {e e' : Edg A.n} {v : Vtx A.n}
  {Z : Finset (Site L)} {p x : Site L} {l : Fin 4 × Fin 6} {i j j' : Fin 6} {k : Fin A.K} {w : ℕ}

variable (t) (ξ) in
/-- **The zone of a designated line**: the sites near the line, and the end regions at the two ends of the
line. -/
def lineZone (e : Edg A.n) (j : Fin 6) : Finset (Site L) :=
  A.nearMark e (A.labAt j) G.zw ∪ (t.lineEnd ξ e.1 (out e.2, j) ∪ t.lineEnd ξ (tip e) (inn e.2, j))

/-- The number of walls at a central mark is large enough. -/
theorem kw_lt_wallCap (t : SeamScales A) (hk : A.Central k) (v : Vtx A.n) (f : Fin 4) :
    t.kw < (A.dsk v).wallCap (f, k) := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := hk.le_wallCap v f
  have h₂ : 3 * A.u * (t.kw + 1) ≤ 3 * A.u * (A.dsk v).wallCap (f, k) := by
    have h₃ : 3 * A.u * (t.kw + 1) ≤ 100 * A.u * (t.kw + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    have h₄ := t.kw_le
    omega
  exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_left h₂ (by omega))

/-- **The position of an end region.** It lies in the part of the disk that is used, on the face of its mark,
and within `D₁ / 50` of its line. -/
theorem markEnd_spec (hk : A.Central k) {f : Fin 4} (h : x ∈ t.markEnd ξ v (f, k)) : x ∈ (A.dsk v).used ∧
    (A.dsk v).rho x ≤ A.r + 3 * (A.N * A.g) ∧ (A.dsk v).nrm f x = (A.dsk v).rho x ∧
      50 * (A.dsk v).off (f, k) x ≤ A.D₁ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := lineEnd_spec t.h₀_le (t.kw_lt_wallCap hk v f) h
  refine ⟨h₁, h₂, h₃, ?_⟩
  calc 50 * (A.dsk v).off (f, k) x ≤ 50 * (2 * A.u * (t.kw + 1)) := Nat.mul_le_mul_left _ h₄
    _ = 100 * A.u * (t.kw + 1) := by ring
    _ ≤ _ := t.kw_le

/-- **An end region lies in a strip about its line**, of width `D₁ / 50`. -/
theorem markEnd_subset_markStrip (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (hk : A.Central k)
    (v : Vtx A.n) (f : Fin 4) :
    t.markEnd ξ v (f, k) ⊆ A.markStrip (edgeAt v f) k (A.D₁ / 50) := fun x hx => by
  obtain ⟨h₁, -, h₂, h₃⟩ := markEnd_spec hk hx
  exact mem_markStrip_of_face h₁ h₂ (by omega)

theorem lineEnd_subset_strip (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (v : Vtx A.n)
    (l : Fin 4 × Fin 6) : t.lineEnd ξ v l ⊆ A.strip (edgeAt v l.1) l.2 (A.D₁ / 50) :=
  t.markEnd_subset_markStrip ξ (central_labAt A l.2) v l.1

/-- **The zone of a line lies in a narrow strip about the line.** -/
theorem lineZone_subset_strip (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (e : Edg A.n) (j : Fin 6) :
    t.lineZone ξ e j ⊆ A.strip e j (A.D₁ / 50) := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.zw_le
  refine union_subset ((nearMark_subset_markStrip (by omega)).trans (markStrip_mono (by omega)))
    (union_subset ?_ ?_)
  · have h := t.lineEnd_subset_strip ξ e.1 (out e.2, j)
    rwa [edgeAt_fst] at h
  · have h := t.lineEnd_subset_strip ξ (tip e) (inn e.2, j)
    rwa [edgeAt_tip] at h

/-- The zones of different lines are disjoint. -/
theorem disjoint_lineZone (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (h : (e, j) ≠ (e', j')) :
    Disjoint (t.lineZone ξ e j) (t.lineZone ξ e' j') :=
  (strip_disjoint (by omega) (by omega) h).mono (t.lineZone_subset_strip ξ e j)
    (t.lineZone_subset_strip ξ e' j')

/-- A term of an opened disk that crosses the line of a central mark lies near the line of the edge. -/
theorem nearMark_of_crosses (hk : A.Central k) (hZ : DiamLE Z ρ₀) (hv : v ∉ exc) (hd : Z ⊆ (A.dsk v).disk)
    (ho : (A.dsk v).IsOuter (ξ v).σ Z) {f : Fin 4} (hl : (A.dsk v).Crosses (f, k) Z) :
    Z ⊆ A.nearMark (edgeAt v f) k ρ₀ := by
  have hr := disjoint_removed_of_subset_used (outer_subset_used hZ ho hd)
  refine (subset_nearMark (exc := exc) (ξ := ξ) hk hZ ((kept_iff_isOuter hv ho.nonempty hd).mpr ho)
    (fun v' hv' h' => hv (vtx_of_subset_disk ho.nonempty hd h' ▸ hv')) ?_).2
  exact (crossesMark_edgeAt_iff hk hZ hr hd).mpr hl

theorem thicken_nearMark (hk : A.Central k) (hw : w ≤ t.lb) (hZ : Z ⊆ A.nearMark e k ρ₀) :
    thicken Z w ⊆ A.nearMark e k (ρ₀ + t.lb) := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.scales
  rw [thicken_eq_nbhd]
  exact (nbhd_mono hZ hw).trans (nbhd_nearMark hk (by omega))

/-- The region of a seam at a curve lies in the zone of the tile of level `1` of its anchor. -/
theorem region_subset_zone (hZ : Z ∈ A.curve exc) : t.region exc ξ Z ⊆ G.zone 1 (G.block 1 Z).2 := by
  have h₁ := t.scales
  obtain ⟨h₂, h₃⟩ := mem_curve.mp hZ
  have hd := (G.mem_order.mp h₂).2
  have hne := G.nonempty_of_lev_pos (G.mem_order.mp h₂).1
  rw [region_of_not_lower (not_lower_of_curve hd h₃)]
  intro x hx
  obtain ⟨p, hp, h₄⟩ := mem_thicken.mp hx
  have h₅ := hd p hp _ (Scales.anchor_mem hne)
  have h₆ := Site.dist_triangle x p (Scales.anchor Z)
  exact mem_thicken.mpr ⟨Scales.anchor Z, mem_tile_self _ _, by omega⟩

/-- **The reached seams.** From a set near a line only the seams near this line and near its two ends are
reached. -/
theorem suppUnion_reachSeams_subset {C : Finset (Finset (Site L))} {W : Finset (Site L)}
    (hC : ∀ Z ∈ C, Z.Nonempty ∧ Z ⊆ A.nearMark e (A.labAt j) ρ₀)
    (hW : W ⊆ A.nearMark e (A.labAt j) (ρ₀ + 769 * G.M ^ 2 * G.s)) :
    suppUnion (t.seams exc ξ).seamLayout.Ω ((t.seams exc ξ).reachSeams (t.seams exc ξ).seamLayout C W) ⊆
      t.lineZone ξ e j := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.scales
  have hp : 1 ≤ G.p := by have := A.im_lt; omega
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = ρ₀ + 769 * G.M ^ 2 * G.s := ⟨_, rfl⟩
  have e₁ : w₁ = ρ₀ + 769 * (G.M ^ 2 * G.s) := by rw [hw₁]; ring
  have e₂ : G.zw = 1600 * (G.M ^ 2 * G.s) := by rw [Scales.zw]; ring
  rw [← hw₁] at hW
  set Ω := t.region exc ξ with hΩ
  set D : Finset (Site L) → Prop := (t.seams exc ξ).seamLayout.Affected C with hD
  set E := t.lineEnd ξ e.1 (out e.2, j) ∪ t.lineEnd ξ (tip e) (inn e.2, j) with hE
  -- the affected seams meet the neighborhood of the line
  have haff : ∀ Z, D Z → ¬ Disjoint (Ω Z) (A.nearMark e (A.labAt j) w₁) := fun Z ⟨c, hc, hcZ⟩ => by
    obtain ⟨⟨y, hy⟩, h₂⟩ := hC c hc
    have h₃ : c ⊆ Ω Z := (mem_filter.mp hcZ).2
    exact not_disjoint_iff.mpr ⟨y, h₃ hy, nearMark_mono (by omega) (h₂ hy)⟩
  -- strips that contain the sets
  have hE' : E ⊆ A.strip e j (A.D₁ / 50) := subset_union_right.trans (t.lineZone_subset_strip ξ e j)
  have hN : A.nearMark e (A.labAt j) w₁ ⊆ A.strip e j (A.D₁ / 50) :=
    (nearMark_subset_markStrip (by omega)).trans (markStrip_mono (by omega))
  have hU : A.nearMark e (A.labAt j) w₁ ∪ E ⊆ A.strip e j (A.D₁ / 50) := union_subset hN hE'
  -- the seams at the designated lines
  have hline : ∀ Z ∈ t.upper exc ξ ++ t.lower exc ξ,
      D Z ∨ ¬ Disjoint (Ω Z) (A.nearMark e (A.labAt j) w₁ ∪ E) →
        Ω Z ⊆ A.nearMark e (A.labAt j) w₁ ∪ E := fun Z hZ h => by
    have h : ¬ Disjoint (Ω Z) (A.nearMark e (A.labAt j) w₁ ∪ E) := h.elim
      (fun h h' => haff Z h (disjoint_union_right.mp h').1) id
    obtain ⟨x, hx, hxU⟩ := not_disjoint_iff.mp h
    have hxs := hU hxU
    rcases List.mem_append.mp hZ with hZ | hZ
    · obtain ⟨h₂, hu⟩ := mem_upper.mp hZ
      have hd := (G.mem_order.mp h₂).2
      have h₃ := region_of_not_lower (not_lower_of_upper hd hu)
      obtain ⟨v, hv, l, h₄⟩ := hu
      have h₅ := thicken_nearMark (t := t) (central_labAt A l.2) le_rfl
        (nearMark_of_crosses (central_labAt A l.2) hd hv (h₄.1.trans (cbox_subset v)) h₄.2.1 h₄.2.2.1)
      rw [hΩ, h₃] at hx ⊢
      -- the line of the seam is the line `j` of the edge `e`
      have h₆ : (edgeAt v l.1, l.2) = (e, j) := by
        by_contra hne
        exact disjoint_left.mp (strip_disjoint (by omega) (by omega) hne)
          (nearMark_subset_markStrip (by omega) (h₅ hx)) hxs
      obtain ⟨h₇, h₈⟩ := Prod.mk.injEq _ _ _ _ ▸ h₆
      rw [h₇, h₈] at h₅
      exact (h₅.trans (nearMark_mono (by omega))).trans subset_union_left
    · obtain ⟨h₂, v, hv, l, h₄⟩ := mem_lower.mp hZ
      have hd := (G.mem_order.mp h₂).2
      rw [hΩ, region_of_lower hd hv h₄] at hx ⊢
      have h₆ : (edgeAt v l.1, l.2) = (e, j) := by
        by_contra hne
        exact disjoint_left.mp (strip_disjoint (by omega) (by omega) hne)
          (t.lineEnd_subset_strip ξ v l hx) hxs
      obtain ⟨h₇, h₈⟩ := Prod.mk.injEq _ _ _ _ ▸ h₆
      obtain ⟨f, m⟩ := l
      dsimp only at h₇ h₈
      subst h₈
      rcases edgeAt_eq_iff.mp h₇ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact subset_union_left.trans subset_union_right
      · exact subset_union_right.trans subset_union_right
  -- the seams at the curves do not meet the end regions
  have hcurve : ∀ Z ∈ A.curve exc, Disjoint (Ω Z) E := fun Z hZ => by
    obtain ⟨h₂, hc⟩ := mem_curve.mp hZ
    have hd := (G.mem_order.mp h₂).2
    rw [hΩ, region_of_not_lower (not_lower_of_curve hd hc)]
    obtain ⟨v, hv, hc⟩ := hc
    refine disjoint_left.mpr fun x hx hxE => ?_
    obtain ⟨y, hy, h₃⟩ := mem_thicken.mp hx
    have h₄ : A.r + A.D / 2 ≤ (A.dsk v).rho y + A.u ∧ (A.dsk v).rho y ≤ A.r + A.D / 2 + A.u :=
      rho_of_cross_cbox hd hc.1 hc.2 hy
    have h₅ := (A.dsk v).toRingData.rho_le_add x y
    have h₆ := (A.dsk v).toRingData.rho_le_add' x y
    have h₇ := supDist_le_dist x y
    have key : ∀ v' l, x ∈ t.lineEnd ξ v' l → False := fun v' l h => by
      have h₈ := (markEnd_spec (central_labAt A l.2) h).2.1
      have e : v = v' := vtx_unique (x := x) (by omega) (by omega)
      subst e
      omega
    rcases mem_union.mp hxE with h | h
    exacts [key _ _ h, key _ _ h]
  -- the first two lists
  have s₁ : suppUnion Ω (reached Ω D (t.upper exc ξ ++ t.lower exc ξ) W) ⊆ A.nearMark e (A.labAt j) w₁ ∪ E :=
    suppUnion_reached_subset_of_closed _ (hW.trans subset_union_left) hline
  -- the third list
  have s₂ : suppUnion Ω (reached Ω D (A.curve exc)
      (W ∪ suppUnion Ω (reached Ω D (t.upper exc ξ ++ t.lower exc ξ) W))) ⊆
        A.nearMark e (A.labAt j) G.zw := by
    refine (suppUnion_reached_subset_of_meet _ fun Z hZ h => ?_).trans
      ((suppUnion_reached_subset_thicken G hp (l := A.curve exc) List.filter_sublist
        (fun Z hZ => region_subset_zone hZ) (A.nearMark e (A.labAt j) w₁)).trans ?_)
    · rcases h with h | h
      · exact haff Z h
      · refine fun h' => h (disjoint_of_subset_right (union_subset (hW.trans subset_union_left) s₁) ?_)
        exact disjoint_union_right.mpr ⟨h', hcurve Z hZ⟩
    · rw [thicken_eq_nbhd]
      exact (nbhd_nearMark (central_labAt A j) (by omega)).trans (nearMark_mono (by omega))
  change suppUnion Ω (reached Ω D (t.upper exc ξ ++ (t.lower exc ξ ++ A.curve exc)) W) ⊆ _
  rw [← List.append_assoc, reached_append, suppUnion_append]
  exact union_subset (s₁.trans (union_subset_union (nearMark_mono (by omega)) Subset.rfl))
    (s₂.trans subset_union_left)

/-- **The zone of the cut along a line**, for the left and for the right gates of the replaced amplitude. It
lies near the line and in the end regions at its two ends. -/
theorem zone_lcut (t : SeamScales A) (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (j : Fin 6) :
    (t.leftRule exc ξ).zone (A.lcut exc ξ e j) ⊆ t.lineZone ξ e j ∧
      (t.rightRule exc ξ).zone (A.lcut exc ξ e j) ⊆ t.lineZone ξ e j := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := t.scales
  have hC : ∀ Z ∈ A.lcut exc ξ e j, Z.Nonempty ∧ Z ⊆ A.nearMark e (A.labAt j) ρ₀ := fun Z hZ =>
    ⟨nonempty_of_mem_mcut hZ, (subset_nearMark_of_mem h₁ h₂ (central_labAt A j) hZ).2⟩
  have e₁ : 769 * G.M ^ 2 * G.s = 769 * (G.M ^ 2 * G.s) := by ring
  have e₂ : G.zw = 1600 * (G.M ^ 2 * G.s) := by rw [Scales.zw]; ring
  have hN : nbhd ((A.lcut exc ξ e j).biUnion id) (769 * G.M ^ 2 * G.s) ⊆
      A.nearMark e (A.labAt j) (ρ₀ + 769 * G.M ^ 2 * G.s) :=
    (nbhd_mono (biUnion_subset.mpr fun Z hZ => (hC Z hZ).2) le_rfl).trans
      (nbhd_nearMark (central_labAt A j) (by omega))
  have hN' : A.nearMark e (A.labAt j) (ρ₀ + 769 * G.M ^ 2 * G.s) ⊆ t.lineZone ξ e j :=
    (nearMark_mono (by omega)).trans subset_union_left
  obtain ⟨h₃, h₄⟩ := G.zone_subset (q := q) (C := A.lcut exc ξ e j)
    (fun Z hZ => (G.mem_order.mp (mem_order_of_mem_mcut hZ)).1) rapid_A
  exact ⟨(Seams.zone_glue_subset _).trans (union_subset ((h₃.trans hN).trans hN')
      (suppUnion_reachSeams_subset hC (h₃.trans hN))),
    (Seams.zone_glue_subset _).trans (union_subset ((h₄.trans hN).trans hN')
      (suppUnion_reachSeams_subset hC (h₄.trans hN)))⟩

/-- **Cuts along different lines reach different anchors**, for the left and for the right gates. -/
theorem notMem_reach_lcut (t : SeamScales A) (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (h₁' : e'.1 ∉ exc)
    (h₂' : tip e' ∉ exc) (h : (e, j) ≠ (e', j')) :
    (∀ Z ∈ (t.leftRule exc ξ).reach (A.lcut exc ξ e j), Z ∉ (t.leftRule exc ξ).reach (A.lcut exc ξ e' j')) ∧
      ∀ Z ∈ (t.rightRule exc ξ).reach (A.lcut exc ξ e j),
        Z ∉ (t.rightRule exc ξ).reach (A.lcut exc ξ e' j') := by
  obtain ⟨a₁, a₂⟩ := t.zone_lcut (ξ := ξ) h₁ h₂ j
  obtain ⟨b₁, b₂⟩ := t.zone_lcut (ξ := ξ) h₁' h₂' j'
  exact ⟨Layout.notMem_reach_of_disjoint region_nonempty ((t.disjoint_lineZone ξ h).mono a₁ b₁),
    Layout.notMem_reach_of_disjoint region_nonempty ((t.disjoint_lineZone ξ h).mono a₂ b₂)⟩

/-- The terms that cross designated lines can be cut. -/
theorem disjoint_lcut_root (t : SeamScales A) (e : Edg A.n) (j : Fin 6) :
    Disjoint (A.lcut exc ξ e j) (t.seams exc ξ).full.root :=
  disjoint_root (fun _ hZ => mem_order_of_mem_mcut hZ) fun _ hZ => not_extra_of_mem_lcut hZ

/-- They are anchors of the full schedule. -/
theorem mem_full_order_of_mem_lcut (h : Z ∈ A.lcut exc ξ e j) : Z ∈ (t.seams exc ξ).full.order := by
  rw [Seams.mem_full_order]
  by_cases hs : Z ∈ (t.seams exc ξ).seams
  · exact .inr hs
  · exact .inl ⟨mem_order_of_mem_mcut h, fun h' => not_extra_of_mem_lcut h (mem_extra.mp h'), hs⟩

end Zones

end SeamScales

/-! ### The second pass -/

namespace MeshData
open RingData DiskData RingGeometry MeshAmplitude

section Cuts
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] (A : MeshData G) (exc : Finset (Vtx A.n))
  (ξ : ∀ v, Cfg (A.dsk v) q)

/-- **The cut at a corridor**: the kept terms that cross one of the two cut lines of the edge `e`. -/
def ecut (e : Edg A.n) : Finset (Finset (Site L)) := A.lcut exc ξ e 1 ∪ A.lcut exc ξ e 4

/-- The kept terms that cross the outer edges of the wide bands outside of the corridor. -/
def pcutOut (e : Edg A.n) : Finset (Finset (Site L)) := A.lcut exc ξ e 0 ∪ A.lcut exc ξ e 5

/-- The kept terms that cross the outer edges of the wide bands inside the corridor. -/
def pcutIn (e : Edg A.n) : Finset (Finset (Site L)) := A.lcut exc ξ e 2 ∪ A.lcut exc ξ e 3

/-- The number of marks between a cut line and the edges of the narrow band about it. -/
def edgeSteps : ℕ := A.D₁ / (8 * A.u)

/-- The mark at which the narrow band about the designated line `j` begins. -/
def loMark (j : Fin 6) : Fin A.K :=
  ⟨A.labAt j - A.edgeSteps, lt_of_le_of_lt (Nat.sub_le _ _) (A.labAt j).isLt⟩

/-- The mark at which the narrow band about the designated line `j` ends. -/
def hiMark (j : Fin 6) : Fin A.K :=
  ⟨min (A.labAt j + A.edgeSteps) (A.K - 1), by have := (A.labAt j).isLt; omega⟩

/-- **The narrow bands** about the two cut lines. Their edges are lines of marks at distance about `D₁ / 8`,
up to a factor two. -/
def corrP₀ (e : Edg A.n) : Finset (Site L) :=
  A.slab e (A.loMark 1) (A.hiMark 1) ∪ A.slab e (A.loMark 4) (A.hiMark 4)

/-- **The wide bands** about the two cut lines, between the lines `0`, `2` and `3`, `5`. -/
def corrP (e : Edg A.n) : Finset (Site L) := A.lane e 0 2 ∪ A.lane e 3 5

/-- The kept terms that cross the edges of the narrow bands. They are not deleted. -/
def xcut (e : Edg A.n) : Finset (Finset (Site L)) :=
  (A.mcut exc ξ e (A.loMark 1) ∪ A.mcut exc ξ e (A.hiMark 1)) ∪
    (A.mcut exc ξ e (A.loMark 4) ∪ A.mcut exc ξ e (A.hiMark 4))

end Cuts

section Facts
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {e e' : Edg A.n} {v : Vtx A.n}
  {Z : Finset (Site L)} {p x : Site L} {j : Fin 6} {k k' : Fin A.K} {w : ℕ}

/-- **The edges of the narrow band** about a designated line are at distance between `D₁ / 9` and `D₁ / 4`
from the line. -/
theorem edge_marks (e : Edg A.n) (j : Fin 6) :
    (4 * A.linePos e j ≤ 4 * A.markPos e (A.loMark j) + A.D₁ ∧
      9 * A.markPos e (A.loMark j) + A.D₁ ≤ 9 * A.linePos e j) ∧
    9 * A.linePos e j + A.D₁ ≤ 9 * A.markPos e (A.hiMark j) ∧
      4 * A.markPos e (A.hiMark j) ≤ 4 * A.linePos e j + A.D₁ := by
  have h₀ := A.toDiskLengths.scales
  have hu : 0 < 8 * A.u := by omega
  -- the number of steps
  have h₁ : A.edgeSteps * (8 * A.u) ≤ A.D₁ := Nat.div_mul_le_self _ _
  have h₂ : A.D₁ < A.edgeSteps * (8 * A.u) + 8 * A.u := Nat.lt_div_mul_add hu
  have h₃ : A.edgeSteps ≤ (A.dsk 0).wallCap (0, A.labAt j) := by
    have h₃ := (central_labAt A j).le_wallCap 0 0
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ h₃) (show 0 < 3 * A.u by omega)
    calc 3 * A.u * A.edgeSteps ≤ A.edgeSteps * (8 * A.u) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ A.r := by omega
  have h₃ : A.edgeSteps ≤ min (A.labAt j : ℕ) (A.K - 1 - A.labAt j) := h₃
  have hK := (A.labAt j).isLt
  have e₁ : ((A.loMark j : Fin A.K) : ℕ) = A.labAt j - A.edgeSteps := rfl
  have e₂ : ((A.hiMark j : Fin A.K) : ℕ) = min (A.labAt j + A.edgeSteps) (A.K - 1) := rfl
  have h₄ := markPos_add_le e (k := A.loMark j) (k' := A.labAt j) (Fin.le_def.mpr (by omega))
  have h₅ := markPos_add_le e (k := A.labAt j) (k' := A.hiMark j) (Fin.le_def.mpr (by omega))
  rw [show ((A.labAt j : ℕ) - (A.loMark j : Fin A.K) : ℕ) = A.edgeSteps by omega] at h₄
  rw [show (((A.hiMark j : Fin A.K) : ℕ) - A.labAt j : ℕ) = A.edgeSteps by omega] at h₅
  have h₆ : (A.u : ℤ) * A.edgeSteps * 8 ≤ A.D₁ := by
    have : A.u * A.edgeSteps * 8 ≤ A.D₁ := le_trans (le_of_eq (by ring)) h₁
    exact_mod_cast this
  have h₇ : (A.D₁ : ℤ) < A.u * A.edgeSteps * 8 + 8 * A.u := by
    have : A.D₁ < A.u * A.edgeSteps * 8 + 8 * A.u := lt_of_lt_of_eq h₂ (by ring)
    exact_mod_cast this
  rw [linePos_eq]
  refine ⟨⟨by linarith [h₄.2], ?_⟩, ?_, by linarith [h₅.2]⟩
  · have := h₄.1; omega
  · have := h₅.1; omega

theorem central_loMark (A : MeshData G) (j : Fin 6) : A.Central (A.loMark j) := fun e => by
  have h₀ := A.toDiskLengths.scales
  have h₁ := (edge_marks e j).1
  have h₂ := natAbs_linePos_le e j
  omega

theorem central_hiMark (A : MeshData G) (j : Fin 6) : A.Central (A.hiMark j) := fun e => by
  have h₀ := A.toDiskLengths.scales
  have h₁ := (edge_marks e j).2
  have h₂ := natAbs_linePos_le e j
  omega

/-- **The order of the lines along an edge.** The designated lines and the edges of the narrow bands follow
each other with gaps larger than `D₁ / 25`. -/
theorem line_chain (e : Edg A.n) {w : ℤ} (hw : 50 * w ≤ A.D₁) :
    (A.linePos e 0 + 2 * w < A.markPos e (A.loMark 1) ∧ A.markPos e (A.loMark 1) + 2 * w < A.linePos e 1 ∧
      A.linePos e 1 + 2 * w < A.markPos e (A.hiMark 1) ∧ A.markPos e (A.hiMark 1) + 2 * w < A.linePos e 2) ∧
    A.linePos e 2 + 2 * w < A.linePos e 3 ∧
    A.linePos e 3 + 2 * w < A.markPos e (A.loMark 4) ∧ A.markPos e (A.loMark 4) + 2 * w < A.linePos e 4 ∧
      A.linePos e 4 + 2 * w < A.markPos e (A.hiMark 4) ∧
      A.markPos e (A.hiMark 4) + 2 * w < A.linePos e 5 := by
  have hu : (10000 : ℤ) * A.u ≤ A.D₁ ∧ (1 : ℤ) ≤ A.u := by have := A.toDiskLengths.scales; omega
  obtain ⟨hu, hu'⟩ := hu
  obtain ⟨⟨a₁, a₂⟩, a₃, a₄⟩ := edge_marks e 1
  obtain ⟨⟨b₁, b₂⟩, b₃, b₄⟩ := edge_marks e 4
  obtain ⟨⟨⟨l₁, -⟩, -, l₂⟩, ⟨⟨l₃, -⟩, -, l₄⟩, l₅⟩ := linePos_bounds e
  obtain ⟨⟨-, -⟩, l₆, -⟩ := (linePos_bounds e).1
  obtain ⟨⟨-, l₇⟩, -, -⟩ := (linePos_bounds e).2.1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The narrow bands lie in the wide bands, and these lie in the bands of the edge. -/
theorem corrP₀_subset (e : Edg A.n) : A.corrP₀ e ⊆ A.corrP e ∧ A.corrP e ⊆ A.band e := by
  constructor
  · obtain ⟨⟨c₁, -, -, c₂⟩, -, c₃, -, -, c₄⟩ := line_chain e (w := 0) (by positivity)
    refine union_subset_union (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨h₁, ⟨h₂, h₂'⟩, h₃⟩ := mem_slab.mp hp
      exact mem_slab.mpr ⟨h₁, ⟨by rw [← linePos_eq]; linarith, by rw [← linePos_eq]; linarith⟩, h₃⟩
    · obtain ⟨h₁, ⟨h₂, h₂'⟩, h₃⟩ := mem_slab.mp hp
      exact mem_slab.mpr ⟨h₁, ⟨by rw [← linePos_eq]; linarith, by rw [← linePos_eq]; linarith⟩, h₃⟩
  · have hu : 10000 * A.u ≤ A.D₁ := A.scale_D₁
    obtain ⟨⟨⟨-, l₁⟩, l₂, -⟩, ⟨⟨-, l₃⟩, l₄, -⟩, -⟩ := linePos_bounds e
    refine union_subset (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨h₁, h₂, h₃⟩ := mem_slab.mp hp
      rw [← linePos_eq, ← linePos_eq] at h₂
      exact mem_band.mpr ⟨h₁, .inl (by omega), h₃⟩
    · obtain ⟨h₁, h₂, h₃⟩ := mem_slab.mp hp
      rw [← linePos_eq, ← linePos_eq] at h₂
      exact mem_band.mpr ⟨h₁, .inr (by omega), h₃⟩

/-- Different corridors are disjoint. -/
theorem disjoint_corr (h : e ≠ e') : Disjoint (A.corr e ∪ A.band e) (A.corr e' ∪ A.band e') :=
  disjoint_left.mpr fun p hp hp' => by
    have h₀ := A.toDiskLengths.scales
    have h₁ := dist_corr_corr h hp hp'
    rw [Site.dist_self] at h₁
    omega

/-- The corridors and their bands have no removed sites. -/
theorem disjoint_corr_removed (e : Edg A.n) : Disjoint (A.corr e ∪ A.band e) A.removed :=
  disjoint_left.mpr fun _ hp => (tr_le_of_mem hp).2.2

/-- The corridors and their bands do not meet the rims and the disks at the other junctions. -/
theorem disjoint_corr_rim (h₁ : v ≠ e.1) (h₂ : v ≠ tip e) (hw : w ≤ A.D) :
    Disjoint (A.corr e ∪ A.band e) (A.rim v w ∪ (A.dsk v).disk) := disjoint_left.mpr fun p hp hp' => by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨h₃, h₄, -⟩ := tr_le_of_mem hp
  have h₅ : (A.dsk v).rho p ≤ 3 * A.r := by
    rcases mem_union.mp hp' with h | h
    · have := (mem_rim.mp h).2; omega
    · have := rho_le_of_mem h; omega
  exact (vtx_of_near_axis h₃ (by omega) h₅).elim h₁ h₂

/-- **The nonzero atoms do not use the free sites of the opened disks.** -/
theorem disjoint_unused (hv : v ∉ exc) (hne : A.kop H exc ξ Z ≠ 0) : Disjoint Z (A.unused v) := by
  have h₀ := A.toDiskLengths.scales
  refine disjoint_left.mpr fun x hx hx' => ?_
  have h₁ := mem_unused.mp hx'
  rcases kop_cases hne with ⟨v', -, a, rfl, -⟩ | ⟨hZ, hk, -, -⟩
  · exact notMem_removed_of_mem_used ((A.dsk v').fld_subset_used _ a hx) (mem_removed.mpr ⟨v, h₁⟩)
  · have h₂ := hk.le_rho hZ (fun v' hv' hd => ?_) hx v
    · omega
    · have h₃ := rho_le_of_mem (hd hx)
      have e : v' = v := vtx_unique (x := x) (by omega) (by omega)
      exact hv (e ▸ hv')

/-- **The regions of the atoms that are not cut**, in the form of Proposition 10. Let the edge `e` have no end
in `exc`. A nonzero atom that is not cut at the corridor lies inside of it or does not meet it. If it does not
cross the outer edges of the wide bands either, it lies in the wide bands or does not meet them. If in
addition it does not cross the edges of the narrow bands, it lies in the narrow bands or does not meet them.
-/
theorem corridor_regions (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (hne : A.kop H exc ξ Z ≠ 0) :
    (Z ∉ A.ecut exc ξ e → Z ⊆ A.corr e ∨ Disjoint Z (A.corr e)) ∧
      (Z ∉ A.pcutOut exc ξ e → Z ∉ A.pcutIn exc ξ e → Z ⊆ A.corrP e ∨ Disjoint Z (A.corrP e)) ∧
      (Z ∉ A.xcut exc ξ e → Z ⊆ A.corrP₀ e ∨ Disjoint Z (A.corrP₀ e)) := by
  have key : ∀ {X Y : Finset (Site L)}, (Z ⊆ X ∨ Disjoint Z X) → (Z ⊆ Y ∨ Disjoint Z Y) →
      Z ⊆ X ∪ Y ∨ Disjoint Z (X ∪ Y) := fun {X Y} h h' => by
    rcases h with h | h
    · exact .inl (h.trans subset_union_left)
    rcases h' with h' | h'
    · exact .inl (h'.trans subset_union_right)
    · exact .inr (disjoint_union_right.mpr ⟨h, h'⟩)
  have hc := central_labAt A
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · rw [ecut, mem_union, not_or] at h
    exact slab_or_disjoint h₁ h₂ (hc 1) (hc 4) hne h.1 h.2
  · rw [pcutOut, mem_union, not_or] at h
    rw [pcutIn, mem_union, not_or] at h'
    exact key (slab_or_disjoint h₁ h₂ (hc 0) (hc 2) hne h.1 h'.1)
      (slab_or_disjoint h₁ h₂ (hc 3) (hc 5) hne h'.2 h.2)
  · rw [xcut, mem_union, mem_union, mem_union, not_or, not_or, not_or] at h
    exact key (slab_or_disjoint h₁ h₂ (central_loMark A 1) (central_hiMark A 1) hne h.1.1 h.1.2)
      (slab_or_disjoint h₁ h₂ (central_loMark A 4) (central_hiMark A 4) hne h.2.1 h.2.2)

/-- The terms that cross the outer edges of the wide bands lie on one side of the corridor. -/
theorem subset_of_mem_pcut (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) :
    (∀ Z ∈ A.pcutOut exc ξ e, Disjoint Z (A.corr e)) ∧ ∀ Z ∈ A.pcutIn exc ξ e, Z ⊆ A.corr e := by
  have h₀ := A.toDiskLengths.scales
  have key : ∀ {Z j}, Z ∈ A.lcut exc ξ e j → Z ⊆ A.strip e j ρ₀ := fun {Z j} hZ =>
    (subset_nearMark_of_mem h₁ h₂ (central_labAt A j) hZ).2.trans (nearMark_subset_markStrip (by omega))
  constructor
  · intro Z hZ
    rcases mem_union.mp hZ with hZ | hZ
    · exact (disjoint_strip_lane (by omega) (.inl (by decide))).mono_left (key hZ)
    · exact (disjoint_strip_lane (by omega) (.inr (by decide))).mono_left (key hZ)
  · intro Z hZ
    rcases mem_union.mp hZ with hZ | hZ
    · exact (key hZ).trans (strip_subset_lane (by omega) (by decide) (by decide))
    · exact (key hZ).trans (strip_subset_lane (by omega) (by decide) (by decide))

end Facts

end MeshData

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshAmplitude

section Defs
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} (t : SeamScales A) {b : ℝ}
  (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)

/-- The left ratio of the replaced amplitude for the cut at the corridor of `e`. -/
def cu (e : Edg A.n) : Op (Site L) q :=
  (t.leftRule exc ξ).ratio ((t.ops exc ξ H).cut (A.ecut exc ξ e)) (t.ops exc ξ H)

/-- The right ratio of the replaced amplitude for the cut at the corridor of `e`. -/
def cg (e : Edg A.n) : Op (Site L) q :=
  (t.rightRule exc ξ).ratio ((t.ops exc ξ H).cut (A.ecut exc ξ e)) (t.ops exc ξ H)

/-- **The outside factor of the second pass**: the atoms that meet no tested corridor. -/
def cRO : Op (Site L) q := t.part H exc ξ fun Z => ∀ e : Tested exc, Disjoint Z (A.corr e.1)

/-- **The inside factors of the second pass**: the atoms in one corridor. -/
def cRin (e : Edg A.n) : Op (Site L) q := t.part H exc ξ fun Z => Z.Nonempty ∧ Z ⊆ A.corr e

end Defs

section Facts
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {e e' : Edg A.n} {v : Vtx A.n}
  {Z : Finset (Site L)} {p x : Site L} {w : ℕ}

/-- **The zones of the cuts at a corridor**, for the left and for the right gates of the replaced amplitude.
The zone of the cut at the corridor lies in the narrow bands. The zones for the outer edges of the bands lie
in the bands `A.band e`, on one side of the corridor and away from the narrow bands. -/
theorem zone_ecut (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) :
    ∀ R ∈ [(t.leftRule exc ξ).toLayout, (t.rightRule exc ξ).toLayout],
      R.zone (A.ecut exc ξ e) ⊆ t.lineZone ξ e 1 ∪ t.lineZone ξ e 4 ∧
      R.zone (A.pcutOut exc ξ e) ⊆ t.lineZone ξ e 0 ∪ t.lineZone ξ e 5 ∧
      R.zone (A.pcutIn exc ξ e) ⊆ t.lineZone ξ e 2 ∪ t.lineZone ξ e 3 := by
  have key : ∀ R ∈ [(t.leftRule exc ξ).toLayout, (t.rightRule exc ξ).toLayout], ∀ j,
      R.zone (A.lcut exc ξ e j) ⊆ t.lineZone ξ e j := fun R hR j => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    exacts [(t.zone_lcut h₁ h₂ j).1, (t.zone_lcut h₁ h₂ j).2]
  intro R hR
  rw [ecut, pcutOut, pcutIn, Layout.zone_union, Layout.zone_union, Layout.zone_union]
  exact ⟨union_subset_union (key R hR 1) (key R hR 4), union_subset_union (key R hR 0) (key R hR 5),
    union_subset_union (key R hR 2) (key R hR 3)⟩

/-- **The zones in terms of the bands.** The zone of the cut at the corridor lies in the narrow bands. The
zones of the outer edges of the wide bands lie in the bands of the edge, on one side of the corridor and off
the narrow bands. -/
theorem lineZone_union_subset (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (e : Edg A.n) :
    t.lineZone ξ e 1 ∪ t.lineZone ξ e 4 ⊆ A.corrP₀ e ∧
      t.lineZone ξ e 0 ∪ t.lineZone ξ e 5 ⊆ A.band e \ (A.corrP₀ e ∪ A.corr e) ∧
      t.lineZone ξ e 2 ∪ t.lineZone ξ e 3 ⊆ (A.band e ∩ A.corr e) \ A.corrP₀ e := by
  have key := t.lineZone_subset_strip ξ e
  have hw : 2 * (A.D₁ / 50) ≤ A.D₁ := by omega
  have hb : ∀ j, A.strip e j (A.D₁ / 50) ⊆ A.band e := fun j => strip_subset_band hw
  obtain ⟨⟨c₀, c₁, c₂, c₃⟩, c₄, c₅, c₆, c₇, c₈⟩ := line_chain e (w := (A.D₁ / 50 : ℕ)) (by omega)
  have hw₀ : (0 : ℤ) ≤ (A.D₁ / 50 : ℕ) := Int.natCast_nonneg _
  -- the other designated lines are far from the narrow bands
  have d₀ : Disjoint (A.strip e 0 (A.D₁ / 50)) (A.corrP₀ e) := disjoint_union_right.mpr
    ⟨disjoint_strip_slab (.inl (by linarith)), disjoint_strip_slab (.inl (by linarith))⟩
  have d₂ : Disjoint (A.strip e 2 (A.D₁ / 50)) (A.corrP₀ e) := disjoint_union_right.mpr
    ⟨disjoint_strip_slab (.inr (by linarith)), disjoint_strip_slab (.inl (by linarith))⟩
  have d₃ : Disjoint (A.strip e 3 (A.D₁ / 50)) (A.corrP₀ e) := disjoint_union_right.mpr
    ⟨disjoint_strip_slab (.inr (by linarith)), disjoint_strip_slab (.inl (by linarith))⟩
  have d₅ : Disjoint (A.strip e 5 (A.D₁ / 50)) (A.corrP₀ e) := disjoint_union_right.mpr
    ⟨disjoint_strip_slab (.inr (by linarith)), disjoint_strip_slab (.inr (by linarith))⟩
  refine ⟨union_subset_union ((key 1).trans (strip_subset_slab (by linarith) (by linarith)))
    ((key 4).trans (strip_subset_slab (by linarith) (by linarith))), union_subset ?_ ?_, union_subset ?_ ?_⟩
  · exact (key 0).trans (subset_sdiff.mpr ⟨hb 0, disjoint_union_right.mpr ⟨d₀,
      disjoint_strip_lane hw (.inl (by decide))⟩⟩)
  · exact (key 5).trans (subset_sdiff.mpr ⟨hb 5, disjoint_union_right.mpr ⟨d₅,
      disjoint_strip_lane hw (.inr (by decide))⟩⟩)
  · exact (key 2).trans (subset_sdiff.mpr ⟨subset_inter (hb 2)
      (strip_subset_lane hw (by decide) (by decide)), d₂⟩)
  · exact (key 3).trans (subset_sdiff.mpr ⟨subset_inter (hb 3)
      (strip_subset_lane hw (by decide) (by decide)), d₃⟩)

/-- The zones of the two cut lines lie in the bands of the edge. -/
theorem lineZone_subset_band (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (e : Edg A.n) :
    t.lineZone ξ e 1 ∪ t.lineZone ξ e 4 ⊆ A.band e :=
  union_subset ((t.lineZone_subset_strip ξ e 1).trans (strip_subset_band (by omega)))
    ((t.lineZone_subset_strip ξ e 4).trans (strip_subset_band (by omega)))

/-- The zones at different edges and at different pairs of lines are disjoint. -/
theorem disjoint_lineZone_union (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) {i j i' j' : Fin 6}
    (h : e ≠ e' ∨ (i ≠ i' ∧ i ≠ j' ∧ j ≠ i' ∧ j ≠ j')) :
    Disjoint (t.lineZone ξ e i ∪ t.lineZone ξ e j) (t.lineZone ξ e' i' ∪ t.lineZone ξ e' j') := by
  have key : ∀ {i j : Fin 6}, e ≠ e' ∨ i ≠ j → Disjoint (t.lineZone ξ e i) (t.lineZone ξ e' j) := fun h =>
    t.disjoint_lineZone ξ fun h' =>
      h.elim (fun h => h (Prod.ext_iff.mp h').1) fun h => h (Prod.ext_iff.mp h').2
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨key (h.imp_right fun h => h.1),
      key (h.imp_right fun h => h.2.1)⟩,
    disjoint_union_right.mpr ⟨key (h.imp_right fun h => h.2.2.1), key (h.imp_right fun h => h.2.2.2)⟩⟩

/-- **The anchors reached from the cuts at different corridors are different**, and so are those reached from
the three kinds of cuts at one corridor. -/
theorem notMem_reach_ecut (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc)
    (h₁' : e'.1 ∉ exc) (h₂' : tip e' ∉ exc) :
    ∀ R ∈ [(t.leftRule exc ξ).toLayout, (t.rightRule exc ξ).toLayout],
      (e ≠ e' → ∀ Z ∈ R.reach (A.ecut exc ξ e), Z ∉ R.reach (A.ecut exc ξ e')) ∧
      (∀ Z ∈ R.reach (A.pcutOut exc ξ e), Z ∉ R.reach (A.pcutIn exc ξ e)) ∧
      (∀ Z ∈ R.reach (A.ecut exc ξ e), Z ∉ R.reach (A.pcutOut exc ξ e) ∧ Z ∉ R.reach (A.pcutIn exc ξ e)) := by
  intro R hR
  have hne : ∀ Z ∈ (t.seams exc ξ).full.order, (R.Ω Z).Nonempty := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl <;> exact region_nonempty
  obtain ⟨a₁, a₂, a₃⟩ := t.zone_ecut ξ h₁ h₂ R hR
  obtain ⟨b₁, -, -⟩ := t.zone_ecut ξ h₁' h₂' R hR
  refine ⟨fun h => Layout.notMem_reach_of_disjoint hne
      ((t.disjoint_lineZone_union ξ (.inl h)).mono a₁ b₁),
    Layout.notMem_reach_of_disjoint hne ((t.disjoint_lineZone_union ξ (.inr (by decide))).mono a₂ a₃),
    fun Z hZ => ⟨Layout.notMem_reach_of_disjoint hne
        ((t.disjoint_lineZone_union ξ (.inr (by decide))).mono a₁ a₂) Z hZ,
      Layout.notMem_reach_of_disjoint hne
        ((t.disjoint_lineZone_union ξ (.inr (by decide))).mono a₁ a₃) Z hZ⟩⟩

/-- The cuts at the corridors keep the root atoms. -/
theorem disjoint_ecut_root (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (e : Edg A.n) :
    Disjoint (A.ecut exc ξ e ∪ (A.pcutOut exc ξ e ∪ A.pcutIn exc ξ e)) (t.seams exc ξ).full.root := by
  simp only [ecut, pcutOut, pcutIn, disjoint_union_left, disjoint_lcut_root, and_self]

/-- **The ratios of the second pass.** They act in the zones of the two cut lines, and the left ratio is
unitary. -/
theorem corridor_ratios (t : SeamScales A) (H : Interaction L q ρ₀ b) (ξ : ∀ v, Cfg (A.dsk v) q)
    (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) :
    SupportedOn (t.lineZone ξ e 1 ∪ t.lineZone ξ e 4) (t.cu H exc ξ e) ∧
      t.cu H exc ξ e ∈ unitary (Op (Site L) q) ∧
      SupportedOn (t.lineZone ξ e 1 ∪ t.lineZone ξ e 4) (t.cg H exc ξ e) ∧ IsUnit (t.cg H exc ξ e) :=
  ⟨((t.leftRule exc ξ).supportedOn_ratio_cut _ _).1.mono (t.zone_ecut ξ h₁ h₂ _ (by simp)).1,
    (leftRule_isUnitary t exc ξ).ratio_mem _ _,
    ((t.rightRule exc ξ).supportedOn_ratio_cut _ _).1.mono (t.zone_ecut ξ h₁ h₂ _ (by simp)).1,
    isUnit_ratio _ _ _⟩

/-- The inverse of the right ratio acts in the zones of the two cut lines as well. -/
theorem cg_mul_inv (t : SeamScales A) (H : Interaction L q ρ₀ b) (ξ : ∀ v, Cfg (A.dsk v) q)
    (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) : t.cg H exc ξ e * (t.rightRule exc ξ).ratio (t.ops exc ξ H)
        ((t.ops exc ξ H).cut (A.ecut exc ξ e)) = 1 ∧
      SupportedOn (t.lineZone ξ e 1 ∪ t.lineZone ξ e 4) ((t.rightRule exc ξ).ratio (t.ops exc ξ H)
        ((t.ops exc ξ H).cut (A.ecut exc ξ e))) :=
  ⟨(t.rightRule exc ξ).ratio_mul_symm _ _,
    ((t.rightRule exc ξ).supportedOn_ratio_cut _ _).2.mono (t.zone_ecut ξ h₁ h₂ _ (by simp)).1⟩

/-- **Eq. (251) for the second pass**, `(∏ u_e) L' = (R_O ∏ R_e) ∏ g_e` with one factor for every tested
corridor. The outside factor acts off the tested corridors and off the free sites of the opened disks. -/
theorem corridor_cut (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) :
    cprod univ (fun e : Tested exc => t.cu H exc ξ e.1) * t.mamp exc ξ H =
        t.cRO H exc ξ * cprod univ (fun e : Tested exc => t.cRin H exc ξ e.1) *
          cprod univ (fun e : Tested exc => t.cg H exc ξ e.1) ∧
      SupportedOn (univ.biUnion (fun e : Tested exc => A.corr e.1) ∪ excᶜ.biUnion A.unused)ᶜ
        (t.cRO H exc ξ) ∧
      ∀ e : Tested exc, SupportedOn (A.corr e.1) (t.cRin H exc ξ e.1) := by
  have hst : ∀ (e : Tested exc) (Z : Finset (Site L)), Z ∈ A.ecut exc ξ e.1 → Straddles (A.corr e.1) Z :=
    fun e Z hZ => by
      have h₁ := central_labAt A 1
      have h₄ := central_labAt A 4
      have h : A.labAt 1 < A.labAt 4 := labAt_strictMono (by decide)
      rcases mem_union.mp hZ with hZ | hZ
      exacts [straddles_slab e.2.1 e.2.2 h₁ h₄ h (.inl rfl) hZ,
        straddles_slab e.2.1 e.2.2 h₁ h₄ h (.inr rfl) hZ]
  have hdc : ∀ e e' : Tested exc, e ≠ e' → Disjoint (A.corr e.1) (A.corr e'.1) := fun e e' h =>
    (disjoint_corr fun h' => h (Subtype.ext h')).mono subset_union_left subset_union_left
  refine exact_cuts_pieces (leftRule_isUnitary t exc ξ) (t.rightRule exc ξ) (t.ops exc ξ H) (s := univ)
    (Cs := fun e : Tested exc => A.ecut exc ξ e.1) (X := fun e : Tested exc => A.corr e.1)
    (A₀ := fun Z => ∀ e : Tested exc, Disjoint Z (A.corr e.1))
    (A := fun e Z => Z.Nonempty ∧ Z ⊆ A.corr e.1)
    (fun e _ e' _ h => (t.notMem_reach_ecut ξ e.2.1 e.2.2 e'.2.1 e'.2.2 _ (by simp)).1
      fun h' => h (Subtype.ext h'))
    (fun e _ e' _ h => (t.notMem_reach_ecut ξ e.2.1 e.2.2 e'.2.1 e'.2.2 _ (by simp)).1
      fun h' => h (Subtype.ext h'))
    (fun e _ => (disjoint_union_left.mp (t.disjoint_ecut_root ξ e.1)).1) hdc
    (fun e => disjoint_left.mpr fun x hx hx' => mem_compl.mp hx
      (mem_union_left _ (mem_biUnion.mpr ⟨e, mem_univ e, hx'⟩)))
    (fun Z _ hne hn => ?_) (fun Z _ hne h => ⟨fun x hx => ?_, fun e _ h' => (hst e Z h').1 (h e), ?_⟩)
    fun Z _ _ e h => ⟨h.2, fun e' _ h' => ?_, fun e' h' => ?_⟩
  · -- an atom that is not cut
    by_contra hcon
    simp only [not_or, not_forall, not_exists] at hcon
    obtain ⟨⟨e, h₁⟩, h₂⟩ := hcon
    obtain ⟨x, hx, -⟩ := not_disjoint_iff.mp h₁
    rcases (corridor_regions e.2.1 e.2.2 hne).1 (hn e (mem_univ e)) with h | h
    · exact h₂ e ⟨⟨x, hx⟩, h⟩
    · exact h₁ h
  · rw [mem_compl, mem_union, not_or]
    constructor
    · rw [mem_biUnion]
      rintro ⟨e, -, h'⟩
      exact disjoint_left.mp (h e) hx h'
    · rw [mem_biUnion]
      rintro ⟨v, hv, h'⟩
      exact disjoint_left.mp (disjoint_unused (mem_compl.mp hv) hne) hx h'
  · rintro e ⟨⟨x, hx⟩, h'⟩
    exact disjoint_left.mp (h e) hx (h' hx)
  · by_cases he : e = e'
    · subst he; exact (hst e Z h').2 h.2
    · exact (hst e' Z h').1 (disjoint_of_subset_left h.2 (hdc e e' he))
  · by_contra he
    obtain ⟨⟨x, hx⟩, h₁⟩ := h
    exact disjoint_left.mp (hdc e' e he) (h'.2 hx) (h₁ hx)

end Facts

end SeamScales

/-! ### Components -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshAmplitude

section Components
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {e e' : Edg A.n} {v : Vtx A.n}
  {Z : Finset (Site L)} {p x : Site L} {w : ℕ} {B : Finset (Site L) → Prop} [DecidablePred B]

/-- A part splits over labels of its atoms. -/
theorem part_eq_cprod (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) {J : Type*} [Fintype J] [DecidableEq J] {X : J → Finset (Site L)}
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) {β : Finset (Site L) → J}
    (h : ∀ Z, A.kop H exc ξ Z ≠ 0 → B Z → Z ⊆ X (β Z)) :
    t.part H exc ξ B = cprod univ (fun j => t.part H exc ξ fun Z => B Z ∧ β Z = j) ∧
      ∀ j, SupportedOn (X j) (t.part H exc ξ fun Z => B Z ∧ β Z = j) := by
  constructor
  · refine (amp_eq_cprod (k := (t.ops exc ξ H).keep B) (t.leftRule exc ξ) (t.rightRule exc ξ) hX (β := β)
      fun Z _ hne => h Z (keep_ne_zero hne).2 (keep_ne_zero hne).1).trans (cprod_congr fun j _ => ?_)
    rw [part, Ops.keep_keep]
  · exact fun j => supportedOn_part t H exc ξ fun Z hne ⟨h₁, h₂⟩ => h₂ ▸ h Z hne h₁

/-- The two squares at an edge lie around both ends of the edge. -/
theorem side_mem_around (e : Edg A.n) : (side1 e ∈ around e.1 ∧ side2 e ∈ around e.1) ∧
    side1 e ∈ around (tip e) ∧ side2 e ∈ around (tip e) := by
  refine ⟨⟨side1_mem_around e, side2_mem_around e⟩, ?_⟩
  obtain ⟨v, b⟩ := e
  cases b <;> simp [side1, side2, tip, around, Prod.ext_iff]

/-- **The atoms lie in components.** Let the labelling `lab` of the squares be constant around the junctions
in `exc` and across the edge of every tested corridor that contains `Z`. Then the nonzero atom `Z` lies in
squares with one label. -/
theorem lab_eq {lab : Vtx A.n → Vtx A.n} (hlab : ∀ v ∈ exc, ∀ Q ∈ around v, lab Q = lab v)
    (hlab' : ∀ e : Tested exc, Z ⊆ A.corr e.1 → lab (side1 e.1) = lab (side2 e.1))
    (hne : A.kop H exc ξ Z ≠ 0) (hp : p ∈ Z) (hx : x ∈ Z) : lab (A.sq p) = lab (A.sq x) := by
  -- atoms in a corridor
  have hcorr : ∀ e, Z ⊆ A.corr e → lab (A.sq p) = lab (A.sq x) := fun e h => by
    have hs : lab (side1 e) = lab (side2 e) := by
      obtain ⟨⟨a₁, a₂⟩, a₃, a₄⟩ := side_mem_around e
      by_cases h₁ : e.1 ∈ exc
      · rw [hlab _ h₁ _ a₁, hlab _ h₁ _ a₂]
      by_cases h₂ : tip e ∈ exc
      · rw [hlab _ h₂ _ a₃, hlab _ h₂ _ a₄]
      · exact hlab' ⟨e, h₁, h₂⟩ h
    rcases sq_of_mem_corr (mem_union_left _ (h hp)) with h₁ | h₁ <;>
      rcases sq_of_mem_corr (mem_union_left _ (h hx)) with h₂ | h₂ <;> rw [h₁, h₂]
    exacts [hs, hs.symm]
  rcases kop_cases hne with ⟨v, -, a, rfl, -⟩ | ⟨hZ, hk, -, -⟩
  · rcases fld_corridor_or_square v (ξ v).σ a with ⟨e, h⟩ | ⟨-, Q, h⟩
    · exact hcorr e h
    · rw [h p hp, h x hx]
  · rcases hk.disjoint_removed_or hZ with h | ⟨v, hv, h⟩
    · rcases square_or_corridor hZ h with ⟨Q, h⟩ | ⟨e, h⟩
      · rw [h p hp, h x hx]
      · exact hcorr e h
    · rw [hlab v hv _ (sq_mem_around (h hp)), hlab v hv _ (sq_mem_around (h hx))]

/-- **The outside amplitude splits over the components.** Let the corridors in `good` be cut out, and let
`lab` be a labelling of the squares that is constant around the junctions in `exc` and across the other tested
edges. Then the outside amplitude, together with the insides of the other corridors, is a product over the
labels. This is `CorridorPass.components`. -/
theorem components (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (good : Finset (Tested exc)) (lab : Vtx A.n → Vtx A.n)
    (hlab : ∀ v ∈ exc, ∀ Q ∈ around v, lab Q = lab v)
    (hlab' : ∀ e ∉ good, lab (side1 e.1) = lab (side2 e.1)) :
    ∃ B : Vtx A.n → Op (Site L) q,
      (∀ Q, SupportedOn (univ.filter (fun x => lab (A.sq x) = Q) \
        (good.biUnion (fun e => A.corr e.1) ∪ excᶜ.biUnion A.unused)) (B Q)) ∧
      t.cRO H exc ξ * cprod goodᶜ (fun e => t.cRin H exc ξ e.1) = cprod univ B := by
  classical
  -- the atoms outside of the good corridors
  let C : Finset (Site L) → Prop := fun Z => ∀ e : Tested exc,
    Disjoint Z (A.corr e.1) ∨ e ∉ good ∧ Z ⊆ A.corr e.1
  have hdc : ∀ e e' : Tested exc, e ≠ e' → Disjoint (A.corr e.1) (A.corr e'.1) := fun e e' h =>
    (disjoint_corr fun h' => h (Subtype.ext h')).mono subset_union_left subset_union_left
  have hs := (corridor_cut t H exc ξ).2.2
  -- first factorization
  have h₁ : t.part H exc ξ C = t.cRO H exc ξ * cprod goodᶜ fun e => t.cRin H exc ξ e.1 := by
    rw [← cprod_subtype goodᶜ (commute_of_supp hdc hs hs)]
    refine (amp_eq_pieces (leftRule_isUnitary t exc ξ) (t.rightRule exc ξ) ((t.ops exc ξ H).keep C)
      (J := {e : Tested exc // e ∈ goodᶜ}) (X₀ := (univ.biUnion fun e : Tested exc => A.corr e.1)ᶜ)
      (X := fun e => A.corr e.1.1) (A₀ := fun Z => ∀ e : Tested exc, Disjoint Z (A.corr e.1))
      (A := fun e Z => Z.Nonempty ∧ Z ⊆ A.corr e.1.1) (fun e e' h => hdc _ _ fun h' => h (Subtype.ext h'))
      (fun e => disjoint_left.mpr fun x hx hx' => mem_compl.mp hx (mem_biUnion.mpr ⟨e.1, mem_univ _, hx'⟩))
      (fun Z _ hne => ?_) (fun Z _ _ h => ⟨fun x hx => mem_compl.mpr fun h' => ?_, fun e h' => ?_⟩)
      fun Z _ _ e h => ⟨h.2, fun e' h' => ?_⟩).trans ?_
    · by_contra hcon
      simp only [not_or, not_forall, not_exists] at hcon
      obtain ⟨⟨e, h₂⟩, h₃⟩ := hcon
      obtain ⟨x, hx, -⟩ := not_disjoint_iff.mp h₂
      obtain ⟨h₄, h₅⟩ := ((keep_ne_zero hne).1 e).resolve_left h₂
      exact h₃ ⟨e, mem_compl.mpr h₄⟩ ⟨⟨x, hx⟩, h₅⟩
    · obtain ⟨e, -, h'⟩ := mem_biUnion.mp h'
      exact disjoint_left.mp (h e) hx h'
    · obtain ⟨⟨x, hx⟩, h'⟩ := h'
      exact disjoint_left.mp (h e.1) hx (h' hx)
    · by_contra he
      obtain ⟨⟨x, hx⟩, h₂⟩ := h
      exact disjoint_left.mp (hdc _ _ fun h₃ => he (Subtype.ext h₃)) (h'.2 hx) (h₂ hx)
    · -- the conditions of the parts imply `C`
      simp only [Ops.keep_keep]
      refine congrArg₂ _ (part_congr fun Z _ => ⟨fun h => h.2, fun h => ⟨fun e => .inl (h e), h⟩⟩)
        (cprod_congr fun e _ => part_congr fun Z _ => ⟨fun h => h.2, fun h => ⟨fun e' => ?_, h⟩⟩)
      by_cases he : e' = e.1
      · subst he; exact .inr ⟨mem_compl.mp e.2, h.2⟩
      · exact .inl (disjoint_of_subset_left h.2 (hdc _ _ fun h' => he h'.symm))
  -- second factorization
  have h₂ := part_eq_cprod t H exc ξ (B := C) (X := fun Q => univ.filter (fun x => lab (A.sq x) = Q) \
      (good.biUnion (fun e => A.corr e.1) ∪ excᶜ.biUnion A.unused))
    (β := fun Z => lab (A.sq (Scales.anchor Z)))
    (fun Q Q' h => disjoint_left.mpr fun x hx hx' => h
      ((mem_filter_univ x).mp (mem_sdiff.mp hx).1 ▸ (mem_filter_univ x).mp (mem_sdiff.mp hx').1))
    fun Z hne hC x hx => ?_
  · exact ⟨_, h₂.2, h₁.symm.trans h₂.1⟩
  · refine mem_sdiff.mpr ⟨(mem_filter_univ x).mpr ?_, fun h => ?_⟩
    · refine lab_eq hlab (fun e h => ?_) hne hx (Scales.anchor_mem ⟨x, hx⟩)
      refine hlab' e fun he => ?_
      rcases hC e with h₃ | h₃
      · exact disjoint_left.mp h₃ hx (h hx)
      · exact h₃.1 he
    · rcases mem_union.mp h with h | h
      · obtain ⟨e, he, h⟩ := mem_biUnion.mp h
        rcases hC e with h₃ | h₃
        · exact disjoint_left.mp h₃ hx h
        · exact h₃.1 he
      · obtain ⟨v, hv, h⟩ := mem_biUnion.mp h
        exact disjoint_left.mp (disjoint_unused (mem_compl.mp hv) hne) hx h

end Components

end SeamScales

/-! ### The end regions as cut regions -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshAmplitude

section Ends
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {v v' : Vtx A.n}
  {Z : Finset (Site L)} {p x y : Site L} {μ : (A.dsk v).Mark}

variable (t) in
open Classical in
/-- **The level function at the end of a line**: the number of walls in the disk, and `kw + 1` outside. -/
def level (v : Vtx A.n) (μ : (A.dsk v).Mark) (x : Site L) : ℕ :=
  if x ∈ (A.dsk v).disk then (A.dsk v).wall μ x else t.kw + 1

theorem level_of_mem (h : x ∈ (A.dsk v).disk) : t.level v μ x = (A.dsk v).wall μ x := if_pos h

theorem level_of_notMem (h : x ∉ (A.dsk v).disk) : t.level v μ x = t.kw + 1 := if_neg h

variable (t ρ₀) in
/-- The number of sites of one wall near the end of a line. -/
def wallSize : ℕ := 2 * ((2 * ρ₀ + 1) * (2 * (3 * t.h₀) + ρ₀))

variable {B : Type*} [Fintype B] {P : CoreHam L q ρ₀ b B}

/-- The sites near the end of a line and in the disk are close to the ring. -/
theorem of_mem_near (hcore : ∀ i, ∃ v', ∃ a, P.core i ⊆ (A.dsk v').fld (ξ v').σ a)
    (hx : x ∈ P.near (t.markStart ξ v μ) (3 * t.h₀)) (hd : x ∈ (A.dsk v).disk) :
    x ∈ thicken (t.markStart ξ v μ) (3 * t.h₀) ∪ thicken ((A.dsk v).flds (ξ v).σ) (3 * t.h₀) ∧
      (A.dsk v).rho x ≤ A.r + 3 * (A.N * A.g) := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.scales
  rcases mem_union.mp hx with h | h
  · refine ⟨mem_union_left _ h, ?_⟩
    obtain ⟨y, hy, h₂⟩ := mem_thicken.mp h
    have h₃ : (A.dsk v).rho y ≤ A.r + 2 * t.h₀ := (lineStart_spec hy).2.2
    have h₄ := (A.dsk v).toRingData.rho_le_add x y
    have h₅ := supDist_le_dist x y
    omega
  · obtain ⟨y, hy, h₂⟩ := mem_thicken.mp h
    obtain ⟨i, -, hy⟩ := mem_biUnion.mp hy
    obtain ⟨v', a, hc⟩ := hcore i
    have hy := hc hy
    have h₃ : (A.dsk v').rho y ≤ A.r + 30 * A.hmax := (rho_of_mem_fld hy).2
    have h₄ := (A.dsk v').toRingData.rho_le_add x y
    have h₅ := supDist_le_dist x y
    have h₆ := rho_le_of_mem hd
    have e : v = v' := vtx_unique (x := x) (by omega) (by omega)
    subst e
    exact ⟨mem_union_right _ (mem_thicken.mpr ⟨y, mem_flds.mpr ⟨a, hy⟩, h₂⟩), by omega⟩

/-- **The end region of a line has the form of `CoreHam.IsCut`.** The ordinary terms are kept terms, and the
cores lie in the supports of fields. The start is `markStart`, the radius is `3 h₀`, and the walls are the
lines of the marks between the line and a site. Each of them has strength at most `b wallSize`. -/
theorem walls_markEnd (t : SeamScales A) (hv : v ∉ exc) (μ : (A.dsk v).Mark)
    (hF : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → A.Kept exc ξ Z)
    (hcore : ∀ i, ∃ v', ∃ a, P.core i ⊆ (A.dsk v').fld (ξ v').σ a) :
    P.Walls (t.markStart ξ v μ) (t.markEnd ξ v μ) (3 * t.h₀) (t.level v μ) t.kw (t.wallSize ρ₀ * b) := by
  classical
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.scales
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg P.H
  -- a term near the end that meets the disk lies in the disk
  have hdisk : ∀ Z ∈ P.F, Z ⊆ P.near (t.markStart ξ v μ) (3 * t.h₀) → P.H.term Z ≠ 0 →
      ∀ x ∈ Z, x ∈ (A.dsk v).disk → Z ⊆ (A.dsk v).disk ∧ (A.dsk v).IsOuter (ξ v).σ Z :=
    fun Z hZ hn h0 x hx hd => by
      have hdiam := P.H.range Z h0
      have h₂ := (of_mem_near hcore (hn hx) hd).2
      have h₃ : Z ⊆ (A.dsk v).disk := fun y hy => mem_disk_of_rho_lt (by
        have h₄ := (A.dsk v).toRingData.rho_le_add' x y
        have h₅ := (supDist_le_dist x y).trans (hdiam x hx y hy)
        change (A.dsk v).rho y < A.r + A.D
        omega)
      exact ⟨h₃, (kept_iff_isOuter hv ⟨x, hx⟩ h₃).mp (hF Z hZ h0)⟩
  refine ⟨by positivity, fun x hx => ?_, fun i x hx y hy => ?_, fun Z hZ hn h0 x hx y hy => ?_,
    fun j hj => ?_, fun x hx hk => ?_⟩
  · -- the start
    obtain ⟨h₂, h₃, -, -⟩ := mem_lineStart.mp hx
    obtain ⟨h₄, h₅, -⟩ := lineStart_spec hx
    have h₅ : A.r ≤ (A.dsk v).rho x + A.N * A.g := h₅
    rw [level_of_mem h₂]
    exact wall_eq_zero_of_off (μ := μ) h₄
      (by change A.r ≤ (A.dsk v).rho x + 4 * (A.N * A.g); omega)
      (by change (A.dsk v).off μ x < A.u; omega)
  · -- the cores
    obtain ⟨v', a, hc⟩ := hcore i
    have hx := hc hx
    have hy := hc hy
    have h₂ : (A.dsk v').fld (ξ v').σ a ⊆ (A.dsk v').disk :=
      ((A.dsk v').fld_subset_cbox _ a).trans (cbox_subset v')
    by_cases e : v' = v
    · subst e
      rw [level_of_mem (h₂ hx), level_of_mem (h₂ hy), wall_of_mem_fld hx, wall_of_mem_fld hy]
    · rw [level_of_notMem fun h => e (vtx_of_mem_disk (h₂ hx) h),
        level_of_notMem fun h => e (vtx_of_mem_disk (h₂ hy) h)]
  · -- the ordinary terms
    by_cases hxd : x ∈ (A.dsk v).disk
    · obtain ⟨h₂, h₃⟩ := hdisk Z hZ hn h0 x hx hxd
      rw [level_of_mem (h₂ hx), level_of_mem (h₂ hy)]
      exact wall_le_disk (P.H.range Z h0) h₃ h₂ hx hy
    · have hyd : y ∉ (A.dsk v).disk := fun h => hxd ((hdisk Z hZ hn h0 y hy h).1 hx)
      rw [level_of_notMem hxd, level_of_notMem hyd]
      exact Nat.le_succ _
  · -- one wall
    set W := (A.dsk v).wallBox (ξ v).σ μ j (3 * t.h₀) with hW
    have hsub : ∀ Z ∈ P.F, (Z ⊆ P.near (t.markStart ξ v μ) (3 * t.h₀) ∧ (∃ x ∈ Z, t.level v μ x = j) ∧
        ∃ y ∈ Z, t.level v μ y = j + 1) → P.H.term Z ≠ 0 → Z.Nonempty ∧ Z ⊆ W := by
      rintro Z hZ ⟨hn, ⟨x, hx, hxj⟩, y, hy, hyj⟩ h0
      have hxd : x ∈ (A.dsk v).disk := by
        by_contra h
        rw [level_of_notMem h] at hxj
        omega
      obtain ⟨h₂, h₃⟩ := hdisk Z hZ hn h0 x hx hxd
      rw [level_of_mem (h₂ hx)] at hxj
      rw [level_of_mem (h₂ hy)] at hyj
      refine ⟨⟨x, hx⟩, subset_wallBox_disk (S₀ := t.markStart ξ v μ) (P.H.range Z h0) h₃ h₂ (fun z hz => ?_)
        (fun z hz => (of_mem_near hcore (hn hz) (h₂ hz)).1) hx hy hxj hyj⟩
      obtain ⟨h₄, h₅, -, -⟩ := mem_lineStart.mp hz
      exact ⟨rho_le_of_mem h₄, by change (A.dsk v).off μ z + 3 * t.h₀ + ρ₀ < A.u; omega⟩
    calc ∑ Z ∈ P.F with Z ⊆ P.near (t.markStart ξ v μ) (3 * t.h₀) ∧ (∃ x ∈ Z, t.level v μ x = j) ∧
          ∃ y ∈ Z, t.level v μ y = j + 1, ‖P.H.term Z‖
        ≤ ∑ Z ∈ (univ.filter fun Z : Finset (Site L) => Z.Nonempty) with Scales.anchor Z ∈ W,
            ‖P.H.term Z‖ := by
          rw [← sum_filter_ne_zero]
          refine sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun _ _ _ => norm_nonneg _
          obtain ⟨hZ, h0⟩ := mem_filter.mp hZ
          obtain ⟨hZ, hZ'⟩ := mem_filter.mp hZ
          obtain ⟨h₂, h₃⟩ := hsub Z hZ hZ' (norm_ne_zero_iff.mp h0)
          exact mem_filter.mpr ⟨(mem_filter_univ Z).mpr h₂, h₃ (Scales.anchor_mem h₂)⟩
      _ ≤ #W * b := Scales.sum_anchor_le P.H (fun Z hZ => (mem_filter_univ Z).mp hZ) W
      _ ≤ t.wallSize ρ₀ * b := by
          refine mul_le_mul_of_nonneg_right ?_ hb
          exact_mod_cast card_wallBox_le (R := (A.dsk v).toRingData) (ξ v).σ μ j (3 * t.h₀)
  · -- the low levels lie in the end region
    have hd : x ∈ (A.dsk v).disk := by
      by_contra h
      rw [level_of_notMem h] at hk
      omega
    rw [level_of_mem hd] at hk
    exact mem_lineEnd.mpr ⟨hd, (of_mem_near hcore hx hd).1, hk⟩

/-- The end region of a line is cut at its walls, if there are enough of them. -/
theorem isCut_markEnd (t : SeamScales A) (hv : v ∉ exc) (μ : (A.dsk v).Mark)
    (hF : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → A.Kept exc ξ Z)
    (hcore : ∀ i, ∃ v', ∃ a, P.core i ⊆ (A.dsk v').fld (ξ v').σ a) {C₀ T : ℝ}
    (hT : C₀ * (1 + t.wallSize ρ₀ * b) * T * (3 * t.h₀ : ℕ) ≤ t.kw) :
    P.IsCut C₀ T (t.markStart ξ v μ) (3 * t.h₀) (t.markEnd ξ v μ) :=
  ⟨_, _, _, t.walls_markEnd hv μ hF hcore, hT⟩

/-- The end region lies near the start of the line and near the cores, if all fields of the disk belong to the
cores. -/
theorem markEnd_subset_near (t : SeamScales A) (μ : (A.dsk v).Mark)
    (h : ∀ a, (A.dsk v).fld (ξ v).σ a ⊆ P.cores) :
    t.markEnd ξ v μ ⊆ P.near (t.markStart ξ v μ) (3 * t.h₀) := fun x hx => by
  rcases mem_union.mp (mem_lineEnd.mp hx).2.1 with h₁ | h₁
  · exact mem_union_left _ h₁
  · refine mem_union_right _ (thicken_mono (fun y hy => ?_) le_rfl h₁)
    obtain ⟨a, hy⟩ := mem_flds.mp hy
    exact h a hy

end Ends

end SeamScales

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshAmplitude

/-! ### Distances between seams, fields and end regions -/

section Distances
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {v v' : Vtx A.n}
  {e e' : Edg A.n} {j : Fin 6} {k : Fin A.K} {Z : Finset (Site L)} {p x y : Site L} {l l' : Fin 4 × Fin 6}

/-- **The seams outside of the end blocks are far from all fields.** -/
theorem dist_fld_of_mem_seams (hZ : Z ∈ (t.seams exc ξ).seams) (hl : ¬ t.IsLower exc ξ Z) (hx : x ∈ Z)
    {a : (A.dsk v').Arc} (hy : y ∈ (A.dsk v').fld (ξ v').σ a) : 3 * t.lb < Site.dist x y := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  have h₁ := t.scales
  obtain ⟨hZ, h⟩ := mem_seams.mp hZ
  have hd := (G.mem_order.mp hZ).2
  have hy' : y ∈ (A.dsk v').disk := cbox_subset v' ((A.dsk v').fld_subset_cbox _ a hy)
  rcases h with ⟨v, hv, l, h⟩ | h | ⟨v, hv, h⟩
  · have hxd := h.1.trans (cbox_subset v)
    by_cases e : v = v'
    · subst e
      have h₂ := (elev_bounds_disk hd h.2.1 hxd h.2.2.1 hx).1 a y hy
      have h₃ := h.2.2.2 x hx
      omega
    · have := dist_disk_disk e (hxd hx) hy'
      omega
  · exact absurd h hl
  · have hxd := subset_disk_of_straddles hd h
    by_cases e : v = v'
    · subst e
      have h₂ : A.D ≤ 4 * Site.dist y x := dist_fld_cbox (fld_subset _ a hy) hd h.1 h.2 hx
      rw [Site.dist_comm] at h₂
      omega
    · have := dist_disk_disk e (hxd hx) hy'
      omega

/-- **The two kinds of crossing terms.** Let the edge `e` have no end in `exc`. A kept term that crosses the
line of a central mark `k` lies in the start of this line in one of the two disks at the edge, or it is far
from all fields. This applies to the terms across the edges of the narrow bands. -/
theorem start_or_far (t : SeamScales A) (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (hk : A.Central k)
    (hZ : Z ∈ A.mcut exc ξ e k) :
    (∃ v ∉ exc, ∃ f, edgeAt v f = e ∧ Z ⊆ t.markStart ξ v (f, k)) ∨
      ∀ x ∈ Z, ∀ v' (a : (A.dsk v').Arc), ∀ y ∈ (A.dsk v').fld (ξ v').σ a, 3 * t.lb < Site.dist x y := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  have h₃ := t.scales
  obtain ⟨hd, hK, hc⟩ := mem_mcut.mp hZ
  have hr := (subset_nearMark_of_mem h₁ h₂ hk hZ).1
  by_cases hbox : ∃ v, ¬ Disjoint Z (A.dsk v).cbox
  · obtain ⟨v, hv⟩ := hbox
    obtain ⟨x, hx, hxv⟩ := not_disjoint_iff.mp hv
    have hZd : Z ⊆ (A.dsk v).disk := by
      by_cases h : Z ⊆ (A.dsk v).cbox
      · exact h.trans (cbox_subset v)
      · exact subset_disk_of_straddles hd ⟨hv, h⟩
    -- the disk is one of the two disks at the edge
    obtain ⟨hve, f, hf⟩ : v ∉ exc ∧ ∃ f, edgeAt v f = e := by
      rcases vtx_of_crossesMark hk hd hc hx (rho_le_of_mem (hZd hx)) with rfl | rfl
      exacts [⟨h₁, _, edgeAt_fst e⟩, ⟨h₂, _, edgeAt_tip e⟩]
    have ho := hK.isOuter hve hv
    have hcr : (A.dsk v).Crosses (f, k) Z := by
      rw [← hf] at hc
      exact (crossesMark_edgeAt_iff hk hd hr hZd).mp hc
    by_cases hlow : ∃ y ∈ Z, (A.dsk v).elev (ξ v).σ (f, k) y ≤ t.h₀
    · obtain ⟨y, hy, hlow⟩ := hlow
      exact .inl ⟨v, hve, f, hf, DiskData.subset_lineStart t.w_le hd ho hZd hcr hy hlow⟩
    · right
      intro x hx v' a y hy
      by_cases e₁ : v = v'
      · subst e₁
        have h₄ := (elev_bounds_disk hd ho hZd hcr hx).1 a y hy
        have h₅ : (t.h₀ : ℤ) < (A.dsk v).elev (ξ v).σ (f, k) x := by
          by_contra h
          exact hlow ⟨x, hx, not_lt.mp h⟩
        omega
      · have := dist_disk_disk e₁ (hZd hx) (cbox_subset v' ((A.dsk v').fld_subset_cbox _ a hy))
        omega
  · right
    push Not at hbox
    intro x hx v' a y hy
    have h₄ : A.D ≤ 4 * Site.dist y x :=
      dist_fld_of_notMem_cbox (fld_subset _ a hy) (disjoint_left.mp (hbox v') hx)
    rw [Site.dist_comm] at h₄
    omega

/-- **Balls far from the fields have the form of `CoreHam.IsCut`.** -/
theorem isCut_of_far {B : Type*} [Fintype B] {P : CoreHam L q ρ₀ b B} (t : SeamScales A)
    (h : ∀ x ∈ Z, ∀ v' (a : (A.dsk v').Arc), ∀ y ∈ (A.dsk v').fld (ξ v').σ a, 3 * t.lb < Site.dist x y)
    (hcore : ∀ i, ∃ v', ∃ a, P.core i ⊆ (A.dsk v').fld (ξ v').σ a) (C₀ T : ℝ) :
    P.IsCut C₀ T Z t.lb (thicken Z t.lb) := by
  have h₁ := t.scales
  refine P.isCut_thicken C₀ T (by omega) fun x hx y hy => ?_
  obtain ⟨i, -, hy⟩ := mem_biUnion.mp hy
  obtain ⟨v', a, hc⟩ := hcore i
  exact h x hx v' a y (hc hy)

/-- **The regions of the seams outside of the end blocks have the form of `CoreHam.IsCut`.** For the seams in
the end blocks this is `isCut_markEnd`. -/
theorem isCut_ball {B : Type*} [Fintype B] {P : CoreHam L q ρ₀ b B} (hZ : Z ∈ (t.seams exc ξ).seams)
    (hl : ¬ t.IsLower exc ξ Z) (hcore : ∀ i, ∃ v', ∃ a, P.core i ⊆ (A.dsk v').fld (ξ v').σ a) (C₀ T : ℝ) :
    P.IsCut C₀ T Z t.lb (t.region exc ξ Z) := by
  rw [region_of_not_lower hl]
  exact t.isCut_of_far (fun x hx v' a y hy => dist_fld_of_mem_seams hZ hl hx hy) hcore C₀ T

/-- The balls about the terms that cross a central line lie in the strip of width `D₁ / 50` about the line. -/
theorem ball_subset_markStrip (t : SeamScales A) (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (hk : A.Central k)
    (hZ : Z ∈ A.mcut exc ξ e k) : thicken Z t.lb ⊆ A.markStrip e k (A.D₁ / 50) := by
  have h₀ := A.toDiskLengths.scales
  have h₃ := t.scales
  exact ((thicken_nearMark hk le_rfl (subset_nearMark_of_mem h₁ h₂ hk hZ).2).trans
    (nearMark_subset_markStrip (by omega))).trans (markStrip_mono (by omega))

/-- **The edges of the narrow bands are far from all zones.** The strips of width `D₁ / 50` about the edges of
the narrow bands contain the end regions and the balls for the terms across these edges, by
`markEnd_subset_markStrip` and `ball_subset_markStrip`. They do not meet the zones of the designated lines. -/
theorem disjoint_edge_lineZone (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q)
    (hk : k = A.loMark 1 ∨ k = A.hiMark 1 ∨ k = A.loMark 4 ∨ k = A.hiMark 4) (e e' : Edg A.n) (j : Fin 6) :
    Disjoint (A.markStrip e k (A.D₁ / 50)) (t.lineZone ξ e' j) := by
  refine disjoint_of_subset_right (t.lineZone_subset_strip ξ e' j) (disjoint_left.mpr fun p hp hp' => ?_)
  obtain ⟨p₁, p₂, p₃⟩ := mem_markStrip.mp hp
  by_cases he : e = e'
  · subst he
    have p₄ := (mem_markStrip.mp hp').2.1
    rw [← linePos_eq] at p₄
    -- the two lines are close to each other
    have h₁ : A.markPos e k ≤ A.linePos e j + 2 * (A.D₁ / 50 : ℕ) ∧
        A.linePos e j ≤ A.markPos e k + 2 * (A.D₁ / 50 : ℕ) := by omega
    clear p₂ p₄
    obtain ⟨⟨c₀, c₁, c₂, c₃⟩, c₄, c₅, c₆, c₇, c₈⟩ := line_chain e (w := (A.D₁ / 50 : ℕ)) (by omega)
    have hw₀ : (0 : ℤ) ≤ (A.D₁ / 50 : ℕ) := Int.natCast_nonneg _
    generalize ((A.D₁ / 50 : ℕ) : ℤ) = w at *
    have h₃ : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
    rcases hk with rfl | rfl | rfl | rfl <;> rcases h₃ j with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  · have h₁ : p ∈ A.band e := by
      have a₁ := edge_marks e 1
      have a₄ := edge_marks e 4
      refine mem_band.mpr ⟨p₁, ?_, p₃⟩
      rcases hk with rfl | rfl | rfl | rfl
      · clear a₄; exact .inl (by omega)
      · clear a₄; exact .inl (by omega)
      · clear a₁; exact .inr (by omega)
      · clear a₁; exact .inr (by omega)
    exact disjoint_left.mp (disjoint_corr he) (mem_union_right _ h₁)
      (mem_union_right _ (strip_subset_band (by omega) hp'))

/-- **Different end regions are far apart.** -/
theorem dist_lineEnd (h : (v, l) ≠ (v', l')) (hx : x ∈ t.lineEnd ξ v l) (hy : y ∈ t.lineEnd ξ v' l') :
    A.D₁ ≤ 2 * Site.dist x y := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  obtain ⟨x₁, x₂, x₃, x₄⟩ := markEnd_spec (central_labAt A l.2) hx
  obtain ⟨y₁, y₂, y₃, y₄⟩ := markEnd_spec (central_labAt A l'.2) hy
  by_cases e : v = v'
  · subst e
    have hne : l ≠ l' := fun e => h (by rw [e])
    have x₅ : A.r ≤ (A.dsk v).rho x + 4 * (A.N * A.g) := (mem_used.mp x₁).2
    have y₅ : A.r ≤ (A.dsk v).rho y + 4 * (A.N * A.g) := (mem_used.mp y₁).2
    have x₂ : (A.dsk v).rho x ≤ A.r + 3 * (A.N * A.g) := x₂
    have y₂ : (A.dsk v).rho y ≤ A.r + 3 * (A.N * A.g) := y₂
    have hd := supDist_le_dist x y
    have x₄ : 50 * ((A.dsk v).tan l.1 x - (A.dsk v).pos l.1 ((A.dsk v).lab l.1 l.2)).natAbs ≤ A.D₁ := x₄
    have y₄ : 50 * ((A.dsk v).tan l'.1 y - (A.dsk v).pos l'.1 ((A.dsk v).lab l'.1 l'.2)).natAbs ≤ A.D₁ := y₄
    obtain ⟨f, j⟩ := l
    obtain ⟨f', j'⟩ := l'
    dsimp only at *
    rw [(A.dsk v).toRingData.supDist_eq_face f (by omega)] at hd
    by_cases hf : f = f'
    · subst hf
      have hj : j ≠ j' := fun e => hne (by rw [e])
      rcases lt_or_gt_of_ne hj with hj | hj
      · have h₂ : (A.dsk v).pos f ((A.dsk v).lab f j) + A.D₁ ≤
            (A.dsk v).pos f ((A.dsk v).lab f j') + 8 * A.u :=
          (A.dsk v).lab_add_le f hj
        omega
      · have h₂ : (A.dsk v).pos f ((A.dsk v).lab f j') + A.D₁ ≤
            (A.dsk v).pos f ((A.dsk v).lab f j) + 8 * A.u :=
          (A.dsk v).lab_add_le f hj
        omega
    · have h₂ := (A.dsk v).toRingData.nrm_le_of_ne hf y
      have h₃ : ((A.dsk v).pos f' ((A.dsk v).lab f' j')).natAbs ≤ A.r / 10 + A.D₁ + 4 * A.u :=
        (A.dsk v).natAbs_pos_lab_le f' j'
      omega
  · have := dist_disk_disk e (mem_used.mp x₁).1 (mem_used.mp y₁).1
    omega

/-- The balls about the anchors of the order lie in the enlarged tiles of level `1`. -/
theorem ball_subset_zone (t : SeamScales A) (hZ : Z ∈ G.order) :
    thicken Z t.lb ⊆ G.zone 1 (G.block 1 Z).2 := fun x hx => by
  have h₁ := t.scales
  obtain ⟨p, hp, h₄⟩ := mem_thicken.mp hx
  have h₅ := (G.mem_order.mp hZ).2 p hp _
    (Scales.anchor_mem (G.nonempty_of_lev_pos (G.mem_order.mp hZ).1))
  have h₆ := Site.dist_triangle x p (Scales.anchor Z)
  exact mem_thicken.mpr ⟨Scales.anchor Z, mem_tile_self _ _, by omega⟩

/-- **The radius of the cones along the seams outside of the end blocks**, for every part of the list. -/
theorem reach_ball_subset (t : SeamScales A) {l : List (Finset (Site L))} (hl : l.Sublist G.order)
    (hr : ∀ Z ∈ l, ¬ t.IsLower exc ξ Z) (W : Finset (Site L)) :
    W ∪ suppUnion (t.region exc ξ) (reached (t.region exc ξ) (fun _ => False) l W) ⊆
      thicken W (768 * G.side 1) :=
  union_subset (subset_thicken _ _) (suppUnion_reached_subset_thicken G (by have := A.im_lt; omega) hl
    (fun Z hZ => by rw [region_of_not_lower (hr Z hZ)]; exact t.ball_subset_zone (hl.subset hZ)) W)

end Distances

/-! ### The Hamiltonian of a corridor -/

section Corridor
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {exc : Finset (Vtx A.n)}
  {ξ : ∀ v, Cfg (A.dsk v) q} {e : Edg A.n} {v : Vtx A.n} {Z : Finset (Site L)}

theorem tip_ne (e : Edg A.n) : tip e ≠ e.1 := fun h => by
  have h₁ := A.sizes.1
  haveI : Fact (1 < A.n) := ⟨by omega⟩
  obtain ⟨v, b⟩ := e
  cases b
  · exact one_ne_zero (add_eq_left.mp (Prod.ext_iff.mp h).1)
  · exact one_ne_zero (add_eq_left.mp (Prod.ext_iff.mp h).2)

/-- A corridor meets no disk except for those at its ends. -/
theorem disjoint_disk_of_corr (hZ : Z ⊆ A.corr e) (hv : v ≠ e.1) (hv' : v ≠ tip e) :
    Disjoint Z (A.dsk v).disk := disjoint_left.mpr fun _ hx hx' =>
  (vtx_of_mem_slab (central_labAt A 1) (central_labAt A 4) (hZ hx) hx').elim hv hv'

/-- **The kept terms in a corridor** satisfy the condition of the opened Hamiltonian at both ends. -/
theorem kept_corr_iff (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (hZ : Z ⊆ A.corr e) : A.Kept exc ξ Z ↔
    (Disjoint Z (A.dsk e.1).cbox ∨ (A.dsk e.1).IsOuter (ξ e.1).σ Z) ∧
      (Disjoint Z (A.dsk (tip e)).cbox ∨ (A.dsk (tip e)).IsOuter (ξ (tip e)).σ Z) := by
  refine ⟨fun h => ⟨h.1 _ h₁, h.1 _ h₂⟩, fun h => ⟨fun v _ => ?_, fun v hv h' => h'.1 ?_⟩⟩
  · by_cases e₁ : v = e.1
    · subst e₁; exact h.1
    by_cases e₂ : v = tip e
    · subst e₂; exact h.2
    · exact .inl (disjoint_of_subset_right (cbox_subset v) (disjoint_disk_of_corr hZ e₁ e₂))
  · exact disjoint_disk_of_corr hZ (fun e => h₁ (e ▸ hv)) fun e => h₂ (e ▸ hv)

/-- **The Hamiltonian of a corridor**: the ordinary terms in the corridor that satisfy the condition of the
opened Hamiltonian at both ends, minus the fields of the two disks in the corridor. -/
theorem partHam_corr (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (H : Interaction L q ρ₀ b)
    (ξ : ∀ v, Cfg (A.dsk v) q) :
    partHam H exc ξ (fun Z => Z.Nonempty ∧ Z ⊆ A.corr e) =
      ∑ Z with (Z.Nonempty ∧ Z ⊆ A.corr e) ∧
          (Disjoint Z (A.dsk e.1).cbox ∨ (A.dsk e.1).IsOuter (ξ e.1).σ Z) ∧
          (Disjoint Z (A.dsk (tip e)).cbox ∨ (A.dsk (tip e)).IsOuter (ξ (tip e)).σ Z), H.term Z -
        ∑ a with (A.dsk e.1).fld (ξ e.1).σ a ⊆ A.corr e, (ξ e.1).P a -
        ∑ a with (A.dsk (tip e)).fld (ξ (tip e)).σ a ⊆ A.corr e, (ξ (tip e)).P a := by
  classical
  rw [partHam, sub_sub]
  congr 1
  · exact sum_congr (filter_congr fun Z _ => and_congr_right fun hZ => kept_corr_iff h₁ h₂ hZ.2)
      fun _ _ => rfl
  · have h₃ : ({e.1, tip e} : Finset (Vtx A.n)) ⊆ excᶜ := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_compl.mpr h₁
      · rw [mem_singleton.mp hv]; exact mem_compl.mpr h₂
    have h₄ : ∀ v a, (A.dsk v).fld (ξ v).σ a ⊆ (A.dsk v).disk := fun v a =>
      ((A.dsk v).fld_subset_cbox _ a).trans (cbox_subset v)
    rw [← sum_subset h₃ fun v _ hv => ?_, sum_pair (tip_ne e).symm]
    · refine congrArg₂ _ ?_ ?_ <;>
        exact sum_congr (filter_congr fun a _ => and_iff_right ((A.dsk _).fld_nonempty _ a)) fun _ _ => rfl
    · -- the other disks have no field in the corridor
      rw [mem_insert, mem_singleton, not_or] at hv
      refine sum_eq_zero fun a ha => ?_
      obtain ⟨⟨x, hx⟩, h₅⟩ := (mem_filter_univ a).mp ha
      exact absurd (h₄ v a hx) (disjoint_left.mp (disjoint_disk_of_corr h₅ hv.1 hv.2) hx)

/-- **The factor in a corridor in terms of `CorridorHam`.** These are the data of the corridor `e` in a
replaced amplitude: the configurations of the disks at both ends, and the kept terms in the corridor. -/
def corridorHam (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (H : Interaction L q ρ₀ b)
    (ξ : ∀ v, Cfg (A.dsk v) q) : CorridorHam A e H where
  σ₁ := (ξ e.1).σ
  σ₂ := (ξ (tip e)).σ
  P₁ := (ξ e.1).P
  P₂ := (ξ (tip e)).P
  F := {Z | (Z.Nonempty ∧ Z ⊆ A.corr e) ∧ A.Kept exc ξ Z}
  herm₁ := (ξ e.1).herm
  herm₂ := (ξ (tip e)).herm
  supp₁ := (ξ e.1).supp
  supp₂ := (ξ (tip e)).supp
  inside _ hZ _ := (mem_filter.mp hZ).2.1.2
  opened₁ _ hZ _ := (mem_filter.mp hZ).2.2.1 _ h₁
  opened₂ _ hZ _ := (mem_filter.mp hZ).2.2.1 _ h₂

/-- **The Hamiltonian of the factor `cRin e`** is `CorridorHam.K`. -/
theorem corridorHam_K (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (H : Interaction L q ρ₀ b)
    (ξ : ∀ v, Cfg (A.dsk v) q) : (corridorHam h₁ h₂ H ξ).K =
      partHam H exc ξ fun Z => Z.Nonempty ∧ Z ⊆ A.corr e := by
  rw [partHam_corr h₁ h₂, CorridorHam.K]
  refine congrArg₂ _ (congrArg₂ _ (sum_congr (filter_congr fun Z _ => and_congr_right fun hZ => ?_)
    fun _ _ => rfl) rfl) rfl
  exact kept_corr_iff h₁ h₂ hZ.2

end Corridor

/-! ### The parameters for the lengths of `MeshScales.lean` -/

section Lengths
variable {L ρ₀ : ℕ} {G : Scales L ρ₀}

/-- **The parameters exist for the chosen lengths.** Let the disks have the lengths
`LengthConsts.diskLengths`, and let the cells be large. Then the balls can have the radius `c₁ side 0` with `1
≤ c₁ ≤ 1000`, the end blocks the height `c₂` times this radius with any constant `c₂ ≥ 8`, and there are `s ^
5` walls. -/
theorem exists_of_lengths (K : LengthConsts) {y : ℝ} (h : K.Good y G.s ρ₀) (hM : G.M = 10000)
    (hL : 100 * K.ringRadius y G.s ≤ L) {A : MeshData G}
    (hA : A.toDiskLengths = K.diskLengths y G h hM hL) {c₁ c₂ : ℕ} (h₁ : 1 ≤ c₁) (h₁' : c₁ ≤ 1000)
    (h₂ : 8 ≤ c₂) (hs : 2000000 ≤ G.s) (hs' : c₁ * c₂ ≤ G.s) :
    ∃ t : SeamScales A, t.lb = c₁ * G.side 0 ∧ t.h₀ = c₂ * (c₁ * G.side 0) ∧ t.kw = G.s ^ 5 := by
  have hp : 0 + 1 ≤ G.p := by have := A.im_lt; omega
  have e₁ : A.w = K.width y G.s := by rw [hA]; rfl
  have e₂ : A.N * A.g = K.cand y G.s * (10 ^ 5 * (K.Ch * G.s)) := by rw [hA]; rfl
  have e₃ : A.D₁ = A.u * G.s ^ 6 := by rw [hA]; rfl
  -- there are many candidates
  have hc : G.s ≤ K.cand y G.s := by
    have a₁ := h.le_cand
    have a₂ := h.one_le_log
    have a₃ := trialCost_nonneg K.a
    have a₄ : (1 : ℝ) ≤ (4 * K.a + 4) * Real.log G.s := by
      have : (0 : ℝ) ≤ K.a := Nat.cast_nonneg _
      nlinarith
    have a₅ : Real.log G.s ≤ (trialCost K.a + 1) * K.trialPrice y G.s := by
      have := h.log_le_price
      nlinarith
    have a₆ : (G.s : ℝ) ≤ Real.exp ((trialCost K.a + 1) * K.trialPrice y G.s) := by
      rw [← Real.exp_log (show (0 : ℝ) < G.s by exact_mod_cast G.s_pos)]
      exact Real.exp_le_exp.mpr a₅
    have a₇ : (G.s : ℝ) ≤ K.cand y G.s := a₆.trans ((le_mul_of_one_le_left (Real.exp_pos _).le a₄).trans a₁)
    exact_mod_cast a₇
  have hN : K.cand y G.s * (10 ^ 5 * G.s) ≤ A.N * A.g := by
    rw [e₂]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ K.one_le_Ch))
  have hside : G.side 0 ≤ 10000 * G.s := by
    have := G.side_lt (Nat.zero_le G.p)
    rw [G.len_zero, hM] at this
    omega
  have hside₁ : 10000 * G.side 0 ≤ G.side 1 := by
    have := G.mul_side_le hp
    rwa [hM] at this
  have hρ := G.hs.trans (G.s_le_side 0)
  refine ⟨⟨c₁ * G.side 0, c₂ * (c₁ * G.side 0), G.s ^ 5, ?_, ?_, Nat.mul_le_mul_right _ h₂, ?_, ?_, ?_, ?_⟩,
    rfl, rfl, rfl⟩
  · exact Nat.le_mul_of_pos_left _ h₁
  · have := Nat.mul_le_mul_right (G.side 0) h₁'
    omega
  · rw [e₁]
    have a₁ : G.side 0 ≤ c₁ * G.side 0 := Nat.le_mul_of_pos_left _ h₁
    have a₂ : c₁ * G.side 0 ≤ c₂ * (c₁ * G.side 0) := Nat.le_mul_of_pos_left _ (by omega)
    exact (h.width_le_s.trans (G.s_le_side 0)).trans (a₁.trans a₂)
  · refine le_trans ?_ hN
    calc 3 * (c₂ * (c₁ * G.side 0)) = c₁ * c₂ * (3 * G.side 0) := by ring
      _ ≤ K.cand y G.s * (10 ^ 5 * G.s) := Nat.mul_le_mul (hs'.trans hc) (by omega)
  · refine le_trans ?_ hN
    calc G.zw = 1600 * 10000 ^ 2 * G.s := by rw [Scales.zw, hM]
      _ = 1600000 * (10 ^ 5 * G.s) := by ring
      _ ≤ K.cand y G.s * (10 ^ 5 * G.s) := Nat.mul_le_mul_right _ (by omega)
  · rw [e₃]
    have a₁ : 1 ≤ G.s ^ 5 := Nat.one_le_pow _ _ G.s_pos
    calc 100 * A.u * (G.s ^ 5 + 1) ≤ 100 * A.u * (2 * G.s ^ 5) := Nat.mul_le_mul_left _ (by omega)
      _ = A.u * (200 * G.s ^ 5) := by ring
      _ ≤ A.u * (G.s * G.s ^ 5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = A.u * G.s ^ 6 := by ring

end Lengths

end SeamScales

end GibbsDepth
