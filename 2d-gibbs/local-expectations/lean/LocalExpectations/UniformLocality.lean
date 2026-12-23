import GibbsDepth.CorridorLinked
import GibbsDepth.DiskLinked

/-!
# The matrices of the two passes depend only on the data near a cut

The two passes of the thermal decomposition cut the amplitude at the disks and at the corridors of the mesh.
The second pass applies to the amplitude with opened disks. This amplitude depends on the set `exc` of the
disks that are not opened, and on the replacements `ξ` of all other disks. This file shows that everything
near a cut depends only on the terms of the Hamiltonian near the cut. At the corridor of an edge `e` it also
depends on the replacements at the two ends of `e`, but not on the other replacements. So the matrices of the
passes can be chosen as functions of these local data.

**The linked operations.** The gates `T` and `κ` of Proposition 10 of the thermal decomposition are defined by
the data near the cut. The amplitude of the exterior of the bands does not enter.
* `linked_of_factor`: hence `T R κ = R G` holds with the same gates for every other exterior.
* `disk_linked`: the gates for the Hamiltonian `H` satisfy the relation at a disk for every Hamiltonian with
  the same terms near the disk.
* `corridor_linked`: the same at a corridor, for all replacements that agree at the two ends of its edge.

**Locality in the Hamiltonian.** `M_terms`, `dRin_terms` and `du_dg_terms` are the amplitudes and the ratios
at a disk.

**Locality in the replacements.** `nearEnds A S` consists of the sites at distance more than `2 r` from all
junctions outside of `S`. For the two ends of an edge it contains the corridor and the bands of the edge,
together with the regions of all atoms there. `Agree S exc exc' ξ ξ'` says that two choices agree at the
junctions in `S`, which are opened in both of them.
* `sameIn_ends`: the seams near the region are the same for both choices.
* `kept_iff`, `kop_eq`: so are the kept terms and the operators of all atoms in the region.
* `cuts_eq`, `cu_cg_eq`, `edge_ratio_eq`: the cuts at the corridor and their ratios.
* `part_eq`, `cRin_eq`, `band_eq`: the amplitudes of the atoms in the corridor and in its bands.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations.UniformLocality
open GibbsDepth.LinkedCutAux

/-! ### The linked operations and the exterior of a cut -/

section Data
variable {o ι : Type*} [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι] (X : LinkedData o ι)
  (Lo : Matrix o o ℂ) (Lx : Matrix (o × ι) (o × ι) ℂ)

theorem rootQ_update : ({ X with Lo := Lo, Lx := Lx } : LinkedData o ι).rootQ = X.rootQ := rfl

theorem Y₀_update : ({ X with Lo := Lo, Lx := Lx } : LinkedData o ι).Y₀ = X.Y₀ := by
  unfold LinkedData.Y₀ LinkedData.S₀ LinkedData.K₀; rfl

theorem W₀_update : ({ X with Lo := Lo, Lx := Lx } : LinkedData o ι).W₀ = X.W₀ := by
  unfold LinkedData.W₀; rw [rootQ_update]

theorem T₀_update : ({ X with Lo := Lo, Lx := Lx } : LinkedData o ι).T₀ = X.T₀ := by
  unfold LinkedData.T₀; rw [rootQ_update, Y₀_update, W₀_update]

theorem W_update (t : ℝ) : ({ X with Lo := Lo, Lx := Lx } : LinkedData o ι).W t = X.W t := by
  unfold LinkedData.W LinkedData.K LinkedData.K₀; rfl

theorem That_update : ({ X with Lo := Lo, Lx := Lx } : LinkedData o ι).That = X.That := by
  unfold LinkedData.That LinkedData.Θ; simp only [T₀_update, W_update]

theorem T_update : ({ X with Lo := Lo, Lx := Lx } : LinkedData o ι).T = X.T := by
  unfold LinkedData.T; rw [That_update]; rfl

theorem D_update : ({ X with Lo := Lo, Lx := Lx } : LinkedData o ι).D = X.D := by
  unfold LinkedData.D; rw [That_update, rootQ_update]; rfl

end Data

section Exterior
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

section
variable (C : LinkedCut V q) {Lo : Op V q} {Lx : TwoSided C.N C.Pᶜ q} (hLo : SupportedOn C.Nᶜ Lo)
  (hf : Lo * C.M = C.U.prod * gibbsRoot (C.Kn.sum + C.Kz.sum + C.X.sum) * Lx.prod * C.E.gate.op *
      C.Gs.gate.op)

theorem data_withExterior : (C.withExterior Lo Lx hLo hf).data =
    { C.data with Lo := ((√C.τ : ℝ) : ℂ) • restrict C.Nᶜ Lo, Lx := toCut C.N Lx.prod } := rfl

theorem opT_withExterior : (C.withExterior Lo Lx hLo hf).opT = C.opT := by
  unfold LinkedCut.opT; rw [data_withExterior]; exact congrArg _ (T_update _ _ _)

theorem opD_withExterior : (C.withExterior Lo Lx hLo hf).opD = C.opD := by
  unfold LinkedCut.opD; rw [data_withExterior]; exact congrArg _ (D_update _ _ _)

theorem rootQ_withExterior : (C.withExterior Lo Lx hLo hf).rootQ = C.rootQ := rfl

end

variable [NeZero q]

/-- **The exact relation of Eq. (291)** holds for all data of a cut, without any estimates. -/
theorem exact_relation (C : LinkedCut V q) : C.opT * C.R * C.rootQ = C.R * C.G.op * C.opD := by
  have sLx : SupportedOn C.Pᶜ C.Lx.prod := C.Lx.supportedOn_prod
  have e1 := C.regular.exact_relation C.data_factor
    (by rw [C.data_K]; exact toCut_commute.mpr (sLx.commute C.supportedOn_K disjoint_compl_left))
    (by rw [C.data_K₀]; exact toCut_commute.mpr (sLx.commute C.supportedOn_K₀ disjoint_compl_left))
    (C.commute_polar (sLx.mono (compl_subset_compl.mpr C.narrow_subset))).2.2
  rwa [← C.toCut_opT, ← C.toCut_opD, C.data_R, C.data_rootQ, C.data_G, ← map_mul, ← map_mul, ← map_mul,
    ← map_mul, toCut_inj] at e1

/-- **The linked operations do not depend on the exterior of the cut.** The operations `T` and `κ` for one
amplitude satisfy the relation `T R κ = R G` for every other amplitude with the same data at the band. -/
theorem linked_of_factor {C : LinkedCut V q} {T D κ : Gate V q} {η Λ : ℝ} (h : C.Linked T D κ η Λ)
    {Lo : Op V q} (Lx : TwoSided C.N C.Pᶜ q) (hLo : SupportedOn C.Nᶜ Lo)
    (hf : Lo * C.M = C.U.prod * gibbsRoot (C.Kn.sum + C.Kz.sum + C.X.sum) * Lx.prod * C.E.gate.op *
      C.Gs.gate.op) : T.op * (Lo * C.M) * κ.op = Lo * C.M * C.G.op := by
  have h₁ := exact_relation (C.withExterior Lo Lx hLo hf)
  rw [opT_withExterior, opD_withExterior, rootQ_withExterior, LinkedCut.withExterior_G,
    LinkedCut.withExterior_R] at h₁
  rw [h.op_T, h.op_κ, ← Matrix.mul_assoc, h₁, ← h.op_D, Matrix.mul_assoc, D.op_inv, Matrix.mul_one]

end Exterior

open OrientedBase Schedule Assembly MeshData DiskData SeamScales RingData RingGeometry MeshAmplitude

/-! ### Locality in the Hamiltonian -/

section Rules
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι] {σ : Schedule V ι}
  {L R : GateRule σ q} {k m : σ.Ops q} {C : Finset ι} {X : Finset V}

/-- The ratio for a cut depends only on the operators in the zone of the cut. -/
theorem ratio_congr_zone (hz : R.zone C ⊆ X) (h : ∀ c ∈ σ.atoms, σ.S c ⊆ X → m c = k c) :
    R.ratio (m.cut C) m = R.ratio (k.cut C) k :=
  GateRule.ratio_cut_congr fun a ha c hc => by
    have h₁ := Layout.mem_order_of_mem_reach ha
    exact h c (R.data_atoms a h₁ c hc)
      ((R.data_subset a h₁ c hc).trans ((Layout.region_subset_zone ha).trans hz))

/-- The amplitude of a part of the atoms depends only on the operators of these atoms. -/
theorem amp_congr_part {Q : ι → Prop} [DecidablePred Q] (h : ∀ c ∈ σ.atoms, σ.S c ⊆ X → m c = k c)
    (hk : ∀ c ∈ σ.atoms, Q c → k c ≠ 0 → σ.S c ⊆ X) (hm : ∀ c ∈ σ.atoms, Q c → m c ≠ 0 → σ.S c ⊆ X) :
    L.amp R (m.keep Q) = L.amp R (k.keep Q) :=
  GateRule.amp_congr_ops fun c hc => by
    by_cases hQ : Q c
    · rw [Ops.keep_of_pos hQ, Ops.keep_of_pos hQ]
      by_cases hX : σ.S c ⊆ X
      · exact h c hc hX
      · rw [not_not.mp fun h₀ => hX (hk c hc hQ h₀), not_not.mp fun h₀ => hX (hm c hc hQ h₀)]
    · rw [Ops.keep_of_neg hQ, Ops.keep_of_neg hQ]

end Rules

section Terms
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H H' : Interaction L q ρ₀ b}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {v : Vtx A.n}

omit [NeZero L] in
theorem interaction_ext {L q R : ℕ} [NeZero L] {b : ℝ} {H H' : Interaction L q R b}
    (h : ∀ Z, H.term Z = H'.term Z) : H = H' := by
  cases H; cases H'
  congr
  funext Z
  exact h Z

/-- The terms in a set determine the restriction of the Hamiltonian to this set. -/
theorem only_congr {Q : Finset (Site L) → Prop} [DecidablePred Q] (h : ∀ Z, Q Z → H'.term Z = H.term Z) :
    H'.only Q = H.only Q := interaction_ext fun Z => by
  by_cases hQ : Q Z
  · rw [Interaction.only_term_of_pos hQ, Interaction.only_term_of_pos hQ, h Z hQ]
  · rw [Interaction.only_term_of_neg hQ, Interaction.only_term_of_neg hQ]

/-- The operators of the replaced amplitude for two Hamiltonians. -/
theorem kop_terms {Z : Finset (Site L)} (h : H'.term Z = H.term Z) :
    A.kop H' exc ξ Z = A.kop H exc ξ Z := by
  rw [kop, kop, h]

/-- The amplitude of a part of the atoms depends only on the terms in this part. -/
theorem part_terms (t : SeamScales A) {B : Finset (Site L) → Prop} [DecidablePred B]
    (h : ∀ Z, B Z → H'.term Z = H.term Z) : t.part H' exc ξ B = t.part H exc ξ B :=
  GateRule.amp_congr_ops fun Z _ => by
    by_cases hB : B Z
    · rw [Ops.keep_of_pos hB, Ops.keep_of_pos hB]
      exact kop_terms (h Z hB)
    · rw [Ops.keep_of_neg hB, Ops.keep_of_neg hB]

/-! #### The cuts at the disks -/

section Disk
variable (h : ∀ Z ⊆ A.bandW v ∪ (A.dsk v).disk, H'.term Z = H.term Z)
include h

/-- The amplitude of an opened disk depends only on the terms in the disk. -/
theorem M_terms (t : SeamScales A) (c : Cfg (A.dsk v) q) : t.M H' v c = t.M H v c :=
  part_terms t fun _ hZ => h _ (hZ.2.trans subset_union_right)

/-- The inside factor of a disk depends only on the terms in the disk. -/
theorem dRin_terms : A.dRin H' v = A.dRin H v := by
  rw [dRin, dRin, only_congr fun Z hZ => h Z (hZ.2.trans subset_union_right)]

variable (hD : 32 * (769 * G.M ^ 2 * G.s) ≤ A.D)
include hD

/-- The ratios at a disk depend only on the terms near its boundary. -/
theorem du_dg_terms : A.du H' v = A.du H v ∧ A.dg H' v = A.dg H v := by
  have F := (A.diskCuts hD H).cut v
  have hk : ∀ Z ∈ G.schedule.atoms, G.schedule.S Z ⊆ A.bandW v → G.ops H' Z = G.ops H Z := fun Z _ hZ =>
    h Z (hZ.trans subset_union_left)
  exact ⟨ratio_congr_zone ((A.diskCuts hD H).cut v).zone_left hk,
    ratio_congr_zone ((A.diskCuts hD H).zone_right v) hk⟩

/-- **The linked operations at a disk depend only on the terms near the disk.** The gates `T` and `κ` of
Proposition 10 for the Hamiltonian `H` satisfy the relation `T R κ = R g` for every other Hamiltonian with the
same terms near the disk. -/
theorem disk_linked [NeZero q] {T D κ : Gate (Site L) q} {η Λ : ℝ}
    (hT : (A.diskCut hD H v).Linked T D κ η Λ) :
    T.op * (A.dRO H' * cprod univ (A.dRin H')) * κ.op =
      A.dRO H' * cprod univ (A.dRin H') * A.dg H' v := by
  set F := A.diskCuts hD H with hF
  set F' := A.diskCuts hD H' with hF'
  have hL := MeshAmplitude.stepRule_isUnitary G q
  have hW : (F.cut v).W ⊆ A.bandW v ∪ (A.dsk v).disk := subset_union_left
  have hN : (F.cut v).N ⊆ A.bandW v ∪ (A.dsk v).disk := subset_union_right
  have hP : (F.cut v).P ⊆ A.bandW v ∪ (A.dsk v).disk := (F.cut v).band_subset.trans hW
  -- the amplitude after the cuts
  have h₁ := (F'.deleted v).amp_cut.1
  rw [F'.inner_deleted, F'.cut_cut] at h₁
  have hM : F'.Rin v = (A.diskCut hD H v).M := by
    have h₂ : F'.Rin v = A.dRin H' v := congrFun (diskCuts_Rin hD H') v
    have h₃ : F.Rin v = A.dRin H v := congrFun (diskCuts_Rin hD H) v
    exact (h₂.trans (dRin_terms h)).trans h₃.symm
  rw [hM] at h₁
  -- the operators near the disk
  have hk : ∀ {X : Finset (Site L)}, X ⊆ A.bandW v ∪ (A.dsk v).disk → ∀ Z ∈ G.schedule.atoms,
      G.schedule.S Z ⊆ X → G.ops H' Z = G.ops H Z := fun hX Z _ hZ => h Z (hZ.trans hX)
  have hk' : ∀ {X : Finset (Site L)}, X ⊆ A.bandW v ∪ (A.dsk v).disk → ∀ Z ∈ G.schedule.atoms,
      G.schedule.S Z ⊆ X → (G.ops H').cut (A.dcut v) Z = (G.ops H).cut (A.dcut v) Z := fun hX Z hZ' hZ =>
    Ops.cut_apply_congr (hk hX Z hZ' hZ) _
  -- the edges of the band
  have h₄ := F'.exact_edges hL v
  have u₁ : (F'.cut v).edgeU.prod = (F.cut v).edgeU.prod := congrArg₂ (· * ·)
    (ratio_congr_zone ((F.cut v).zone_left_out.trans sdiff_subset) (hk' hW))
    (ratio_congr_zone ((F.cut v).zone_left_inn.trans (sdiff_subset.trans inter_subset_left)) (hk' hW))
  have g₁ : (F'.cut v).edgeG.gate.op = (F.cut v).edgeG.gate.op := congrArg₂ (· * ·)
    (((F'.cut v).gprod_gatesOut.trans (ratio_congr_zone ((F.cut v).zone_right_out.trans sdiff_subset)
      (hk' hW))).trans (F.cut v).gprod_gatesOut.symm)
    (((F'.cut v).gprod_gatesInn.trans (ratio_congr_zone ((F.cut v).zone_right_inn.trans
      (sdiff_subset.trans inter_subset_left)) (hk' hW))).trans (F.cut v).gprod_gatesInn.symm)
  have b₁ : (G.stepRule (q := q) rapid_A).amp G.tiltRule (F'.cut v).bandOut =
      (G.stepRule (q := q) rapid_A).amp G.tiltRule (F.cut v).bandOut :=
    amp_congr_part (hk hP)
      (fun Z hZ hQ h0 => ((F.cut v).band Z hZ hQ.1.1 hQ.1.2.1 hQ.1.2.2 h0).resolve_right hQ.2.1)
      (fun Z hZ hQ h0 => ((F'.cut v).band Z hZ hQ.1.1 hQ.1.2.1 hQ.1.2.2 h0).resolve_right hQ.2.1)
  have b₂ : (G.stepRule (q := q) rapid_A).amp G.tiltRule (F'.cut v).bandInn =
      (G.stepRule (q := q) rapid_A).amp G.tiltRule (F.cut v).bandInn :=
    amp_congr_part (hk hP)
      (fun Z hZ hQ h0 => ((F.cut v).band Z hZ hQ.1.1 hQ.1.2.1 hQ.1.2.2 h0).resolve_right hQ.2.1)
      (fun Z hZ hQ h0 => ((F'.cut v).band Z hZ hQ.1.1 hQ.1.2.1 hQ.1.2.2 h0).resolve_right hQ.2.1)
  rw [b₁, b₂, u₁, g₁] at h₄
  have h₅ := linked_of_factor hT (F'.deleted v).far (F'.deleted v).amp_cut.2.1
    (h₁.symm.trans ((F.cut v).factor_of_edges hL h₄))
  have h₆ : A.dRO H' * cprod univ (A.dRin H') = F'.RO * cprod univ F'.Rin := by
    rw [hF', diskCuts_RO, diskCuts_Rin]
  rw [h₆, ← F'.amp_cut, h₁, (du_dg_terms h hD).2, ← diskCut_G hD H v]
  exact h₅

end Disk
end Terms

/-! ### The region near the ends of an edge -/

variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {S : Finset (Vtx A.n)} {exc exc' : Finset (Vtx A.n)} {ξ ξ' : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A}
  {v v' : Vtx A.n} {Z : Finset (Site L)} {p x : Site L}

/-- The sites that are not near a disk at a junction outside of `S`. -/
def nearEnds (A : MeshData G) (S : Finset (Vtx A.n)) : Finset (Site L) :=
  {x | ∀ v ∉ S, 2 * A.r < (A.dsk v).rho x}

theorem mem_nearEnds : x ∈ nearEnds A S ↔ ∀ v ∉ S, 2 * A.r < (A.dsk v).rho x := mem_filter_univ x

/-- **Two choices of the replacements agree at the junctions in `S`**, and all these junctions are opened. -/
structure Agree (S exc exc' : Finset (Vtx A.n)) (ξ ξ' : ∀ v, Cfg (A.dsk v) q) : Prop where
  left : ∀ v ∈ S, v ∉ exc
  right : ∀ v ∈ S, v ∉ exc'
  eq : ∀ v ∈ S, ξ' v = ξ v

theorem Agree.symm (h : Agree S exc exc' ξ ξ') : Agree S exc' exc ξ' ξ :=
  ⟨h.right, h.left, fun v hv => (h.eq v hv).symm⟩

theorem disk_subset_nearEnds (hv : v ∈ S) : (A.dsk v).disk ⊆ nearEnds A S := fun x hx => by
  have h₀ := A.toDiskLengths.scales
  refine mem_nearEnds.mpr fun v' hv' => ?_
  by_contra h
  have h₁ := rho_le_of_mem hx
  exact hv' (vtx_unique (x := x) (v := v) (v' := v') (by omega) (by omega) ▸ hv)

/-- An atom that is close to the region belongs to a disk at a junction in `S`. -/
theorem mem_ends_of_close (hp : p ∈ Z) (hx : x ∈ nearEnds A S) (hd : Site.dist x p ≤ 780 * G.side 0)
    (h : Z ⊆ (A.dsk v).disk) : v ∈ S := by
  have h₀ := A.toDiskLengths.scales
  by_contra hv
  have h₁ := mem_nearEnds.mp hx v hv
  have h₂ : (A.dsk v).rho p ≤ A.r + A.D + 2 * G.side 0 + 2 := rho_le_of_mem_disk (h hp)
  have h₃ := (A.dsk v).toRingData.rho_le_add x p
  have h₄ := supDist_le_dist x p
  omega

theorem mem_ends (hne : Z.Nonempty) (hZ : Z ⊆ nearEnds A S) (h : Z ⊆ (A.dsk v).disk) : v ∈ S := by
  obtain ⟨x, hx⟩ := hne
  refine mem_ends_of_close hx (hZ hx) ?_ h
  rw [Site.dist_self]; exact Nat.zero_le _

theorem exists_iff_ends (h : Agree S exc exc' ξ ξ') {Pr Pr' : Vtx A.n → Prop} (hP : ∀ v, Pr v → v ∈ S)
    (hP' : ∀ v, Pr' v → v ∈ S) (he : ∀ v ∈ S, (Pr' v ↔ Pr v)) : (∃ v ∉ exc', Pr' v) ↔ ∃ v ∉ exc, Pr v := by
  constructor
  · rintro ⟨v, -, h₁⟩
    exact ⟨v, h.left v (hP' v h₁), (he v (hP' v h₁)).mp h₁⟩
  · rintro ⟨v, -, h₁⟩
    exact ⟨v, h.right v (hP v h₁), (he v (hP v h₁)).mpr h₁⟩

/-- The new root atoms close to the region. -/
theorem extra_iff (h : Agree S exc exc' ξ ξ') (hc : ∀ v, Z ⊆ (A.dsk v).disk → v ∈ S) :
    A.Extra exc' ξ' Z ↔ A.Extra exc ξ Z := by
  have key : ∀ (ξ : ∀ v, Cfg (A.dsk v) q) v,
      ((∃ a, Z = (A.dsk v).fld (ξ v).σ a) ∨ (A.dsk v).Inner (ξ v).σ Z) → v ∈ S := fun ξ v h' => by
    rcases h' with ⟨a, h'⟩ | h'
    · exact hc v (h' ▸ ((A.dsk v).fld_subset_cbox _ a).trans (cbox_subset v))
    · exact hc v (h'.2.1.trans (cbox_subset v))
  exact exists_iff_ends h (key ξ) (key ξ') fun v hv => by rw [h.eq v hv]

/-- The kinds of the terms close to the region. -/
theorem kinds_iff (h : Agree S exc exc' ξ ξ') (hZ : DiamLE Z ρ₀) (hc : ∀ v, Z ⊆ (A.dsk v).disk → v ∈ S) :
    (t.IsUpper exc' ξ' Z ↔ t.IsUpper exc ξ Z) ∧ (t.IsLower exc' ξ' Z ↔ t.IsLower exc ξ Z) ∧
      (A.IsCurve exc' Z ↔ A.IsCurve exc Z) := by
  refine ⟨exists_iff_ends h (fun v ⟨l, h'⟩ => hc v (h'.1.trans (cbox_subset v)))
      (fun v ⟨l, h'⟩ => hc v (h'.1.trans (cbox_subset v))) fun v hv => by rw [h.eq v hv],
    exists_iff_ends h (fun v ⟨l, h'⟩ => hc v (h'.1.trans (cbox_subset v)))
      (fun v ⟨l, h'⟩ => hc v (h'.1.trans (cbox_subset v))) fun v hv => by rw [h.eq v hv],
    exists_iff_ends h (fun v h' => hc v (subset_disk_of_straddles hZ h'))
      (fun v h' => hc v (subset_disk_of_straddles hZ h')) fun v _ => Iff.rfl⟩

/-- A seam near the region lies in the region. -/
theorem subset_of_near (h : Z ∈ (t.seams exc ξ).seams)
    (hN : (t.seams exc ξ).seamLayout.Near (nearEnds A S) Z) : Z ⊆ nearEnds A S := by
  have h₀ := A.toDiskLengths.scales
  rcases hN with hN | hN
  · obtain ⟨v, -, -, h₁, h₂⟩ := exists_vtx_of_mem_seams h
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hN
    refine h₁.trans (disk_subset_nearEnds (by_contra fun hv => ?_))
    have h₃ := h₂ x hx
    have h₄ := mem_nearEnds.mp hx' v hv
    omega
  · exact hN

theorem near_iff (h : Z ∈ (t.seams exc ξ).seams) :
    (t.seams exc ξ).seamLayout.Near (nearEnds A S) Z ↔ Z ⊆ nearEnds A S := ⟨subset_of_near h, Or.inr⟩

/-- **The seams near the region depend on the replacements at the junctions in `S` only.** -/
theorem sameIn_ends (t : SeamScales A) (h : Agree S exc exc' ξ ξ') :
    (t.seams exc ξ).SameIn (t.seams exc' ξ') (G.stepRule (q := q) rapid_A) (G.tiltRule (q := q))
      (nearEnds A S) where
  old Z hZ h' := by
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · -- the empty set is no new atom
      have key : ∀ (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q), (t.seams exc ξ).Old ∅ :=
        fun exc ξ => ⟨fun h₁ => by
          obtain ⟨v, -, h₂, -⟩ := (mem_extra.mp h₁).exists_subset
          exact not_nonempty_empty h₂, fun h₁ => by
          obtain ⟨v, -, h₂, -⟩ := exists_vtx_of_mem_seams h₁
          exact not_nonempty_empty h₂⟩
      exact iff_of_true (key _ _) (key _ _)
    have hc : ∀ v, Z ⊆ (A.dsk v).disk → v ∈ S := by
      rcases h' with ⟨h₁, h₂⟩ | h₂
      · have h₃ : ¬ Disjoint (thicken {Scales.anchor Z} (780 * G.side 0)) (nearEnds A S) ∨
            Z ⊆ nearEnds A S := by
          rcases h₂ with (h₂ | h₂) | (h₂ | h₂)
          · exact .inl fun h₃ => h₂ (disjoint_of_subset_left (G.region_subset_patch h₁) h₃)
          · exact .inr h₂
          · refine .inl fun h₃ => h₂ ?_
            rw [G.tiltRule_region h₁]
            exact h₃
          · exact .inr h₂
        rcases h₃ with h₃ | h₃
        · obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp h₃
          exact fun v hv => mem_ends_of_close (Scales.anchor_mem hne) hy' (Scales.mem_ball.mp hy) hv
        · exact fun v hv => mem_ends hne h₃ hv
      · exact fun v hv => mem_ends hne h₂ hv
    refine and_congr (not_congr ?_) (not_congr ?_)
    · rw [mem_extra, mem_extra, extra_iff h hc]
    · rw [mem_seams, mem_seams]
      refine and_congr_right fun h₁ => ?_
      obtain ⟨k₁, k₂, k₃⟩ := kinds_iff (t := t) h (G.mem_order.mp h₁).2 hc
      rw [k₁, k₂, k₃]
  extra Z hZ := by
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · have key : ∀ (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q), ∅ ∉ (t.seams exc ξ).extra :=
        fun exc ξ h₁ => by
          obtain ⟨v, -, h₂, -⟩ := (mem_extra.mp h₁).exists_subset
          exact not_nonempty_empty h₂
      exact iff_of_false (key _ _) (key _ _)
    · rw [mem_extra, mem_extra, extra_iff h fun v hv => mem_ends hne hZ hv]
  seams := by
    have key : ∀ (Pr Pr' : Finset (Site L) → Prop) [DecidablePred Pr] [DecidablePred Pr'],
        (∀ Z ∈ G.order, Pr Z → Z ∈ (t.seams exc ξ).seams) →
        (∀ Z ∈ G.order, Pr' Z → Z ∈ (t.seams exc' ξ').seams) →
        (∀ Z ∈ G.order, Z ⊆ nearEnds A S → (Pr' Z ↔ Pr Z)) →
        ((G.order.filter fun Z => Pr' Z).filter fun Z => (t.seams exc' ξ').seamLayout.Near (nearEnds A S) Z) =
          (G.order.filter fun Z => Pr Z).filter
            fun Z => (t.seams exc ξ).seamLayout.Near (nearEnds A S) Z := by
      intro Pr Pr' _ _ h₁ h₂ h₃
      rw [List.filter_filter, List.filter_filter]
      refine List.filter_congr fun Z hZ => ?_
      rw [← Bool.decide_and, ← Bool.decide_and, decide_eq_decide]
      constructor
      · rintro ⟨h₄, h₅⟩
        have h₆ := (near_iff (h₂ Z hZ h₅)).mp h₄
        exact ⟨.inr h₆, (h₃ Z hZ h₆).mp h₅⟩
      · rintro ⟨h₄, h₅⟩
        have h₆ := (near_iff (h₁ Z hZ h₅)).mp h₄
        exact ⟨.inr h₆, (h₃ Z hZ h₆).mpr h₅⟩
    have hk : ∀ Z ∈ G.order, Z ⊆ nearEnds A S → _ := fun Z hZ hZ' =>
      kinds_iff (t := t) h (G.mem_order.mp hZ).2 fun v hv =>
        mem_ends (G.nonempty_of_lev_pos (G.mem_order.mp hZ).1) hZ' hv
    change (t.upper exc' ξ' ++ (t.lower exc' ξ' ++ A.curve exc')).filter _ =
      (t.upper exc ξ ++ (t.lower exc ξ ++ A.curve exc)).filter _
    rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append]
    refine congrArg₂ _ (key _ _ ?_ ?_ fun Z hZ hZ' => (hk Z hZ hZ').1)
      (congrArg₂ _ (key _ _ ?_ ?_ fun Z hZ hZ' => (hk Z hZ hZ').2.1)
        (key _ _ ?_ ?_ fun Z hZ hZ' => (hk Z hZ hZ').2.2))
    exacts [fun Z hZ h => mem_seams.mpr ⟨hZ, .inl h⟩, fun Z hZ h => mem_seams.mpr ⟨hZ, .inl h⟩,
      fun Z hZ h => mem_seams.mpr ⟨hZ, .inr (.inl h)⟩, fun Z hZ h => mem_seams.mpr ⟨hZ, .inr (.inl h)⟩,
      fun Z hZ h => mem_seams.mpr ⟨hZ, .inr (.inr h)⟩, fun Z hZ h => mem_seams.mpr ⟨hZ, .inr (.inr h)⟩]
  region Z hZ hN := by
    have h₁ := (mem_seams.mp hZ).1
    have hd := (G.mem_order.mp h₁).2
    have hne := G.nonempty_of_lev_pos (G.mem_order.mp h₁).1
    have hW := subset_of_near hZ hN
    have hc : ∀ v, Z ⊆ (A.dsk v).disk → v ∈ S := fun v hv => mem_ends hne hW hv
    obtain ⟨-, k₂, -⟩ := kinds_iff (t := t) h hd hc
    change t.region exc' ξ' Z = t.region exc ξ Z
    by_cases h₅ : t.IsLower exc ξ Z
    · obtain ⟨v, hv, l, h₆⟩ := h₅
      have hvS := hc v (h₆.1.trans (cbox_subset v))
      have h₇ : (A.dsk v).Lower (ξ' v).σ t.h₀ l Z := by rw [h.eq v hvS]; exact h₆
      rw [region_of_lower hd hv h₆, region_of_lower hd (h.right v hvS) h₇]
      change (A.dsk v).lineEnd (ξ' v).σ _ _ _ = (A.dsk v).lineEnd (ξ v).σ _ _ _
      rw [h.eq v hvS]
    · rw [region_of_not_lower h₅, region_of_not_lower fun h₆ => h₅ (k₂.mp h₆)]

/-! ### The operators near the ends -/

theorem disjoint_nearEnds_disk (hv : v ∉ S) : Disjoint (nearEnds A S) (A.dsk v).disk :=
  disjoint_left.mpr fun x hx hx' => by
    have h₁ := mem_nearEnds.mp hx v hv
    have h₂ := rho_le_of_mem hx'
    omega

/-- The kept terms in the region depend on the replacements at the junctions in `S` only. -/
theorem kept_iff (h : Agree S exc exc' ξ ξ') (hZ : Z ⊆ nearEnds A S) :
    A.Kept exc' ξ' Z ↔ A.Kept exc ξ Z := by
  have key : ∀ {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q}, (∀ v ∈ S, v ∉ exc) →
      (A.Kept exc ξ Z ↔ ∀ v ∈ S, Disjoint Z (A.dsk v).cbox ∨ (A.dsk v).IsOuter (ξ v).σ Z) := by
    intro exc ξ hS
    refine ⟨fun h' v hv => h'.1 v (hS v hv), fun h' => ⟨fun v _ => ?_, fun v hv h'' => ?_⟩⟩
    · by_cases hv : v ∈ S
      · exact h' v hv
      · exact .inl ((disjoint_nearEnds_disk hv).mono hZ (cbox_subset v))
    · exact h''.1 ((disjoint_nearEnds_disk fun h₁ => hS v h₁ hv).mono_left hZ)
  rw [key h.left, key h.right]
  exact forall₂_congr fun v hv => by rw [h.eq v hv]

/-- The operators in the region depend on the replacements at the junctions in `S` only. -/
theorem kop_eq (h : Agree S exc exc' ξ ξ') (hZ : Z ⊆ nearEnds A S) :
    A.kop H exc' ξ' Z = A.kop H exc ξ Z := by
  have key : ∀ {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q}, (∀ v ∈ S, v ∉ exc) →
      A.fieldAt exc ξ Z = ∑ v ∈ S, ∑ a, if Z = (A.dsk v).fld (ξ v).σ a then (ξ v).P a else 0 := by
    intro exc ξ hS
    refine (sum_subset (fun v hv => mem_compl.mpr (hS v hv)) fun v _ hv => sum_eq_zero fun a _ => ?_).symm
    refine if_neg fun h' => ?_
    obtain ⟨x, hx⟩ := (A.dsk v).fld_nonempty (ξ v).σ a
    exact disjoint_left.mp (disjoint_nearEnds_disk hv) (hZ (h' ▸ hx))
      (cbox_subset v ((A.dsk v).fld_subset_cbox _ a hx))
  rw [kop, kop, key h.left, key h.right, sum_congr rfl fun v hv => by rw [h.eq v hv]]
  congr 1
  exact if_congr (kept_iff h hZ) rfl rfl

/-! ### The data at the corridor of an edge -/

section Edge
variable {e : Edg A.n} {j : Fin 6}

/-- The region near the two ends of an edge contains the corridor and the bands of the edge, with the regions
of all their atoms. -/
theorem corr_subset_nearEnds (A : MeshData G) (e : Edg A.n) :
    A.corr e ∪ A.band e ⊆ nearEnds A {e.1, tip e} := fun p hp => by
  obtain ⟨h₁, h₂, -⟩ := tr_le_of_mem hp
  refine mem_nearEnds.mpr fun v hv => ?_
  by_contra h
  have := vtx_of_near_axis h₁ (by omega) (v := v) (by omega)
  exact hv (by simpa using this)

theorem region_subset_nearEnds (hZ' : Z ∈ (t.seams exc ξ).full.order) (hZ : Z ⊆ A.corr e ∪ A.band e) :
    (t.leftRule exc ξ).Ω Z ⊆ nearEnds A {e.1, tip e} ∧
      (t.rightRule exc ξ).Ω Z ⊆ nearEnds A {e.1, tip e} := by
  have h₀ := A.toDiskLengths.scales
  by_cases hs : Z ∈ (t.seams exc ξ).seams
  · have h₂ : t.region exc ξ Z ⊆ nearEnds A {e.1, tip e} := fun x hx => by
      obtain ⟨v, -, hne, h₂, h₃⟩ := exists_vtx_of_mem_seams hs
      have hv := mem_ends hne (hZ.trans (corr_subset_nearEnds A e)) h₂
      refine mem_nearEnds.mpr fun v' hv' => ?_
      by_contra h
      have := h₃ x hx
      exact hv' (vtx_unique (x := x) (v := v) (v' := v') (by omega) (by omega) ▸ hv)
    constructor
    · change (if Z ∈ (t.seams exc ξ).seams then t.region exc ξ Z else _) ⊆ _
      rw [if_pos hs]; exact h₂
    · change (if Z ∈ (t.seams exc ξ).seams then t.region exc ξ Z else _) ⊆ _
      rw [if_pos hs]; exact h₂
  · have hZ₀ := (Seams.mem_order_of_notMem hZ' hs).1
    have hne := G.nonempty_of_lev_pos (G.mem_order.mp hZ₀).1
    have h₁ : G.patch Z ⊆ nearEnds A {e.1, tip e} := fun x hx => by
      obtain ⟨a₁, a₂, -⟩ := tr_le_of_mem (hZ (Scales.anchor_mem hne))
      refine mem_nearEnds.mpr fun v hv => ?_
      by_contra h
      have h₂ := Scales.mem_ball.mp hx
      have h₄ := (A.dsk v).toRingData.rho_le_add' x (Scales.anchor Z)
      have h₅ := supDist_le_dist x (Scales.anchor Z)
      have := vtx_of_near_axis a₁ (by omega) (v := v) (by omega)
      exact hv (by simpa using this)
    constructor
    · change (if Z ∈ (t.seams exc ξ).seams then _ else G.region 0 Z) ⊆ _
      rw [if_neg hs]; exact (G.region_subset_patch hZ₀).trans h₁
    · change (if Z ∈ (t.seams exc ξ).seams then _ else (G.tiltRule (q := q)).Ω Z) ⊆ _
      rw [if_neg hs, G.tiltRule_region hZ₀]; exact h₁

/-- The terms across a designated line lie in the bands of the edge. -/
theorem subset_band_of_mem_lcut (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (hZ : Z ∈ A.lcut exc ξ e j) :
    Z ⊆ A.band e := by
  have h₀ := A.toDiskLengths.scales
  exact ((subset_nearMark_of_mem h₁ h₂ (central_labAt A j) hZ).2.trans
    (nearMark_subset_markStrip (by omega))).trans (strip_subset_band (by omega))

variable (h : Agree {e.1, tip e} exc exc' ξ ξ')
include h

theorem Agree.notMem : (e.1 ∉ exc ∧ tip e ∉ exc) ∧ e.1 ∉ exc' ∧ tip e ∉ exc' :=
  ⟨⟨h.left _ (by simp), h.left _ (by simp)⟩, h.right _ (by simp), h.right _ (by simp)⟩

/-- The cut along a designated line. -/
theorem lcut_eq (j : Fin 6) : A.lcut exc' ξ' e j = A.lcut exc ξ e j := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h.notMem
  have hW := subset_union_right.trans (corr_subset_nearEnds A e)
  ext Z
  constructor
  · intro hZ
    have h₅ := (subset_band_of_mem_lcut h₃ h₄ hZ).trans hW
    obtain ⟨a₁, a₂, a₃⟩ := mem_mcut.mp hZ
    exact mem_mcut.mpr ⟨a₁, (kept_iff h h₅).mp a₂, a₃⟩
  · intro hZ
    have h₅ := (subset_band_of_mem_lcut h₁ h₂ hZ).trans hW
    obtain ⟨a₁, a₂, a₃⟩ := mem_mcut.mp hZ
    exact mem_mcut.mpr ⟨a₁, (kept_iff h h₅).mpr a₂, a₃⟩

/-- The cuts at the corridor and at the edges of the bands. -/
theorem cuts_eq : A.ecut exc' ξ' e = A.ecut exc ξ e ∧ A.pcutOut exc' ξ' e = A.pcutOut exc ξ e ∧
    A.pcutIn exc' ξ' e = A.pcutIn exc ξ e := by
  simp only [ecut, pcutOut, pcutIn, lcut_eq h, and_self]

/-- **The ratios at the corridor depend only on the replacements at the two ends of the edge.** -/
theorem ratio_eq (t : SeamScales A) (H : Interaction L q ρ₀ b) (C₀ : Finset (Finset (Site L))) {i j : Fin 6} :
    (t.leftRule exc' ξ').ratio (((t.ops exc' ξ' H).cut C₀).cut (A.lcut exc' ξ' e i ∪ A.lcut exc' ξ' e j))
        ((t.ops exc' ξ' H).cut C₀) =
      (t.leftRule exc ξ).ratio (((t.ops exc ξ H).cut C₀).cut (A.lcut exc ξ e i ∪ A.lcut exc ξ e j))
        ((t.ops exc ξ H).cut C₀) ∧
    (t.rightRule exc' ξ').ratio (((t.ops exc' ξ' H).cut C₀).cut (A.lcut exc' ξ' e i ∪ A.lcut exc' ξ' e j))
        ((t.ops exc' ξ' H).cut C₀) =
      (t.rightRule exc ξ).ratio (((t.ops exc ξ H).cut C₀).cut (A.lcut exc ξ e i ∪ A.lcut exc ξ e j))
        ((t.ops exc ξ H).cut C₀) := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h.notMem
  have hW := subset_union_right.trans (corr_subset_nearEnds A e)
  have hz : ∀ j, t.lineZone ξ e j ⊆ nearEnds A {e.1, tip e} := fun j =>
    ((t.lineZone_subset_strip ξ e j).trans (strip_subset_band (by omega))).trans hW
  rw [lcut_eq h i, lcut_eq h j]
  refine (sameIn_ends t h).ratio_eq (k := (t.ops exc ξ H).cut C₀) (k' := (t.ops exc' ξ' H).cut C₀)
    (C := A.lcut exc ξ e i ∪ A.lcut exc ξ e j)
    (fun Z _ hZ => Ops.cut_apply_congr (kop_eq h hZ) C₀) ?_ ?_ fun Z hZ _ => ?_
  · exact Layout.zone_union.trans_subset
      (union_subset ((t.zone_lcut h₁ h₂ i).1.trans (hz i)) ((t.zone_lcut h₁ h₂ j).1.trans (hz j)))
  · exact Layout.zone_union.trans_subset
      (union_subset ((t.zone_lcut h₁ h₂ i).2.trans (hz i)) ((t.zone_lcut h₁ h₂ j).2.trans (hz j)))
  · rcases mem_union.mp hZ with hZ | hZ
    · exact ⟨nonempty_of_mem_mcut hZ, (subset_band_of_mem_lcut h₁ h₂ hZ).trans hW⟩
    · exact ⟨nonempty_of_mem_mcut hZ, (subset_band_of_mem_lcut h₁ h₂ hZ).trans hW⟩

/-- **The amplitudes of the atoms near the corridor** depend only on the replacements at the two ends. -/
theorem part_eq (t : SeamScales A) (H : Interaction L q ρ₀ b) {B : Finset (Site L) → Prop} [DecidablePred B]
    (hB : ∀ Z, B Z → Z ⊆ A.corr e ∪ A.band e) : t.part H exc' ξ' B = t.part H exc ξ B := by
  have hW := corr_subset_nearEnds A e
  exact (sameIn_ends t h).amp_keep_eq (fun Z _ hZ => kop_eq h hZ) (fun Z _ _ => Iff.rfl)
    (fun Z _ h' => (hB Z h').trans hW) (fun Z hZ h' => region_subset_nearEnds hZ (hB Z h'))
    fun Z _ h' => (hB Z h').trans hW

/-! #### Two Hamiltonians with the same terms near the corridor -/

variable {H' : Interaction L q ρ₀ b} (hH : ∀ Z ⊆ A.band e ∪ A.corr e, H'.term Z = H.term Z)
include hH

/-- The factor in the corridor. -/
theorem cRin_eq (t : SeamScales A) : t.cRin H' exc' ξ' e = t.cRin H exc ξ e :=
  (part_terms t fun Z hZ => hH Z (hZ.2.trans subset_union_right)).trans
    (part_eq h t H fun _ hZ => hZ.2.trans subset_union_left)

/-- The ratios for the terms across two designated lines, after a cut `C₀`. -/
theorem ratio_eq' (t : SeamScales A) (C₀ : Finset (Finset (Site L))) (i j : Fin 6) :
    (t.leftRule exc' ξ').ratio (((t.ops exc' ξ' H').cut C₀).cut (A.lcut exc' ξ' e i ∪ A.lcut exc' ξ' e j))
        ((t.ops exc' ξ' H').cut C₀) =
      (t.leftRule exc ξ).ratio (((t.ops exc ξ H).cut C₀).cut (A.lcut exc ξ e i ∪ A.lcut exc ξ e j))
        ((t.ops exc ξ H).cut C₀) ∧
    (t.rightRule exc' ξ').ratio (((t.ops exc' ξ' H').cut C₀).cut (A.lcut exc' ξ' e i ∪ A.lcut exc' ξ' e j))
        ((t.ops exc' ξ' H').cut C₀) =
      (t.rightRule exc ξ).ratio (((t.ops exc ξ H).cut C₀).cut (A.lcut exc ξ e i ∪ A.lcut exc ξ e j))
        ((t.ops exc ξ H).cut C₀) := by
  obtain ⟨-, h₃, h₄⟩ := h.notMem
  have hz : ∀ j, t.lineZone ξ' e j ⊆ A.band e := fun j =>
    (t.lineZone_subset_strip ξ' e j).trans (strip_subset_band (by omega))
  have hk : ∀ Z ∈ (t.seams exc' ξ').full.atoms, Z ⊆ A.band e →
      (t.ops exc' ξ' H').cut C₀ Z = (t.ops exc' ξ' H).cut C₀ Z := fun Z _ hZ =>
    Ops.cut_apply_congr (kop_terms (hH Z (hZ.trans subset_union_left))) C₀
  obtain ⟨r₁, r₂⟩ := ratio_eq h t H C₀ (i := i) (j := j)
  refine ⟨Eq.trans (ratio_congr_zone ?_ hk) r₁, Eq.trans (ratio_congr_zone ?_ hk) r₂⟩
  · exact Layout.zone_union.trans_subset
      (union_subset ((t.zone_lcut h₃ h₄ i).1.trans (hz i)) ((t.zone_lcut h₃ h₄ j).1.trans (hz j)))
  · exact Layout.zone_union.trans_subset
      (union_subset ((t.zone_lcut h₃ h₄ i).2.trans (hz i)) ((t.zone_lcut h₃ h₄ j).2.trans (hz j)))

/-- The two ratios at the corridor. -/
theorem cu_cg_eq (t : SeamScales A) : t.cu H' exc' ξ' e = t.cu H exc ξ e ∧
    t.cg H' exc' ξ' e = t.cg H exc ξ e := by
  have h₁ := ratio_eq' h hH t ∅ 1 4
  have h₂ : ∀ {ι : Type _} [DecidableEq ι] {σ : Schedule (Site L) ι} (k : σ.Ops q), k.cut ∅ = k := by
    intro ι _ σ k
    refine Ops.ext fun c => ?_
    exact Ops.cut_of_notMem (notMem_empty c)
  rwa [h₂, h₂] at h₁

/-- The ratios at the edges of the bands, after the cut at the corridor. -/
theorem edge_ratio_eq (t : SeamScales A) (i j : Fin 6) :
    (t.leftRule exc' ξ').ratio (((t.ops exc' ξ' H').cut (A.ecut exc' ξ' e)).cut
        (A.lcut exc' ξ' e i ∪ A.lcut exc' ξ' e j)) ((t.ops exc' ξ' H').cut (A.ecut exc' ξ' e)) =
      (t.leftRule exc ξ).ratio (((t.ops exc ξ H).cut (A.ecut exc ξ e)).cut
        (A.lcut exc ξ e i ∪ A.lcut exc ξ e j)) ((t.ops exc ξ H).cut (A.ecut exc ξ e)) ∧
    (t.rightRule exc' ξ').ratio (((t.ops exc' ξ' H').cut (A.ecut exc' ξ' e)).cut
        (A.lcut exc' ξ' e i ∪ A.lcut exc' ξ' e j)) ((t.ops exc' ξ' H').cut (A.ecut exc' ξ' e)) =
      (t.rightRule exc ξ).ratio (((t.ops exc ξ H).cut (A.ecut exc ξ e)).cut
        (A.lcut exc ξ e i ∪ A.lcut exc ξ e j)) ((t.ops exc ξ H).cut (A.ecut exc ξ e)) := by
  rw [(cuts_eq h).1]
  exact ratio_eq' h hH t _ i j

/-- The amplitudes of the isolated bands. -/
theorem band_eq (t : SeamScales A) (he : e.1 ∉ exc ∧ tip e ∉ exc)
    (he' : e.1 ∉ exc' ∧ tip e ∉ exc') :
    (t.leftRule exc' ξ').amp (t.rightRule exc' ξ') ((t.corridorCuts H' exc' ξ').cut ⟨e, he'⟩).bandOut =
        (t.leftRule exc ξ).amp (t.rightRule exc ξ) ((t.corridorCuts H exc ξ).cut ⟨e, he⟩).bandOut ∧
      (t.leftRule exc' ξ').amp (t.rightRule exc' ξ') ((t.corridorCuts H' exc' ξ').cut ⟨e, he'⟩).bandInn =
        (t.leftRule exc ξ).amp (t.rightRule exc ξ) ((t.corridorCuts H exc ξ).cut ⟨e, he⟩).bandInn := by
  classical
  obtain ⟨c₁, c₂, c₃⟩ := cuts_eq h
  -- the atoms of the band
  have key : ∀ (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)
      (he : e.1 ∉ exc ∧ tip e ∉ exc),
      (t.leftRule exc ξ).amp (t.rightRule exc ξ) ((t.corridorCuts H exc ξ).cut ⟨e, he⟩).bandOut =
          t.part H exc ξ (fun Z => Z ⊆ A.corrP e ∧ ((Z ∉ A.ecut exc ξ e ∧ Z ∉ A.pcutOut exc ξ e ∧
            Z ∉ A.pcutIn exc ξ e) ∧ ¬ Disjoint Z (A.corrP e) ∧ Disjoint Z (A.corr e))) ∧
        (t.leftRule exc ξ).amp (t.rightRule exc ξ) ((t.corridorCuts H exc ξ).cut ⟨e, he⟩).bandInn =
          t.part H exc ξ (fun Z => Z ⊆ A.corrP e ∧ ((Z ∉ A.ecut exc ξ e ∧ Z ∉ A.pcutOut exc ξ e ∧
            Z ∉ A.pcutIn exc ξ e) ∧ ¬ Disjoint Z (A.corrP e) ∧ ¬ Disjoint Z (A.corr e))) := by
    intro H exc ξ he
    have hb : ∀ Z, A.kop H exc ξ Z ≠ 0 → (Z ∉ A.ecut exc ξ e ∧ Z ∉ A.pcutOut exc ξ e ∧
        Z ∉ A.pcutIn exc ξ e) → ¬ Disjoint Z (A.corrP e) → Z ⊆ A.corrP e := fun Z h0 h₁ h₂ =>
      ((corridor_regions he.1 he.2 h0).2.1 h₁.2.1 h₁.2.2).resolve_right h₂
    exact ⟨part_congr fun Z h0 => ⟨fun h' => ⟨hb Z h0 h'.1 h'.2.1, h'⟩, fun h' => h'.2⟩,
      part_congr fun Z h0 => ⟨fun h' => ⟨hb Z h0 h'.1 h'.2.1, h'⟩, fun h' => h'.2⟩⟩
  have hP : A.corrP e ⊆ A.corr e ∪ A.band e := (A.corrP₀_subset e).2.trans subset_union_right
  have hP' : A.corrP e ⊆ A.band e ∪ A.corr e := (A.corrP₀_subset e).2.trans subset_union_left
  obtain ⟨k₁, k₂⟩ := key H exc ξ he
  obtain ⟨k₃, k₄⟩ := key H' exc' ξ' he'
  rw [k₁, k₂, k₃, k₄, c₁, c₂, c₃]
  exact ⟨(part_terms t fun Z hZ => hH Z (hZ.1.trans hP')).trans
      (part_eq h t H fun Z hZ => hZ.1.trans hP),
    (part_terms t fun Z hZ => hH Z (hZ.1.trans hP')).trans (part_eq h t H fun Z hZ => hZ.1.trans hP)⟩

/-- **The linked operations at a corridor depend only on the replacements at its two ends and on the terms
near the corridor.** The gates `T` and `κ` of Proposition 10 for one Hamiltonian and one choice of the
replacements satisfy the relation `T R κ = R g` for all others that agree with them at the corridor. -/
theorem corridor_linked [NeZero q] (t : SeamScales A)
    (he : e.1 ∉ exc ∧ tip e ∉ exc) (he' : e.1 ∉ exc' ∧ tip e ∉ exc') {T D κ : Gate (Site L) q} {η Λ : ℝ}
    (hT : (t.corridorCut H exc ξ ⟨e, he⟩).Linked T D κ η Λ) :
    T.op * (t.cRO H' exc' ξ' * cprod univ fun e : Tested exc' => t.cRin H' exc' ξ' e.1) * κ.op =
      (t.cRO H' exc' ξ' * cprod univ fun e : Tested exc' => t.cRin H' exc' ξ' e.1) * t.cg H' exc' ξ' e := by
  set F := t.corridorCuts H exc ξ with hF
  set F' := t.corridorCuts H' exc' ξ' with hF'
  have hL := t.leftRule_isUnitary exc ξ
  have hL' := t.leftRule_isUnitary exc' ξ'
  -- the amplitude after the cuts
  have h₁ := (F'.deleted ⟨e, he'⟩).amp_cut.1
  rw [F'.inner_deleted, F'.cut_cut] at h₁
  have hM : F'.Rin ⟨e, he'⟩ = (t.corridorCut H exc ξ ⟨e, he⟩).M := by
    have h₂ : F'.Rin ⟨e, he'⟩ = t.cRin H' exc' ξ' e := congrFun (t.corridorCuts_Rin H' exc' ξ') _
    have h₃ : F.Rin ⟨e, he⟩ = t.cRin H exc ξ e := congrFun (t.corridorCuts_Rin H exc ξ) _
    exact (h₂.trans (cRin_eq h hH t)).trans h₃.symm
  rw [hM] at h₁
  -- the edges of the band
  have h₄ := F'.exact_edges hL' ⟨e, he'⟩
  obtain ⟨b₁, b₂⟩ := band_eq h hH t he he'
  have u₁ : (F'.cut ⟨e, he'⟩).edgeU.prod = (F.cut ⟨e, he⟩).edgeU.prod :=
    congrArg₂ (· * ·) (edge_ratio_eq h hH t 0 5).1 (edge_ratio_eq h hH t 2 3).1
  have g₁ : (F'.cut ⟨e, he'⟩).edgeG.gate.op = (F.cut ⟨e, he⟩).edgeG.gate.op :=
    congrArg₂ (· * ·)
      (((F'.cut ⟨e, he'⟩).gprod_gatesOut.trans (edge_ratio_eq h hH t 0 5).2).trans
        (F.cut ⟨e, he⟩).gprod_gatesOut.symm)
      (((F'.cut ⟨e, he'⟩).gprod_gatesInn.trans (edge_ratio_eq h hH t 2 3).2).trans
        (F.cut ⟨e, he⟩).gprod_gatesInn.symm)
  rw [b₁, b₂, u₁, g₁] at h₄
  have h₅ := linked_of_factor hT (F'.deleted ⟨e, he'⟩).far (F'.deleted ⟨e, he'⟩).amp_cut.2.1
    (h₁.symm.trans ((F.cut ⟨e, he⟩).factor_of_edges hL h₄))
  have h₆ : t.cRO H' exc' ξ' * cprod univ (fun e : Tested exc' => t.cRin H' exc' ξ' e.1) =
      F'.RO * cprod univ F'.Rin := by
    rw [hF', t.corridorCuts_RO, t.corridorCuts_Rin]
  rw [h₆, ← F'.amp_cut, h₁, (cu_cg_eq h hH t).2, ← t.corridorCut_G H exc ξ ⟨e, he⟩]
  exact h₅

end Edge

end LocalExpectations.UniformLocality
