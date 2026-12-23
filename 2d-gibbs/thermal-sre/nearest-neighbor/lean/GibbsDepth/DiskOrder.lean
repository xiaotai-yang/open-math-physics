import GibbsDepth.DiskOrderAux
import GibbsDepth.DiskGeometry

/-!
# The relative order at a disk of the mesh (Section 16.3)

The first pass of the assembly cuts the amplitude along the boundaries of the disks. For one disk, `DiskData`,
this file compares the original disk with its opened replacements. The result is Eq. (222): a positive
combination of the outside weights of the replacements agrees with the outside weight of the original disk in
relative order.

**The setting.**
* `DiskData.diskHam`: the ordinary Hamiltonian `K₀` of the disk, the sum of all terms inside.
  `DiskData.diskAmp` is the oriented amplitude of these terms.
* `DiskData.openedHam`: the Hamiltonian `K` of an opened disk, with the terms in the exterior of the ring and
  one field on every arc. `DiskData.AdmFields` are the conditions on the fields, and `DiskData.Repl` is the
  type of all replacements with fields of norm at most `cap`.
* `Scales.cutGate G H C`: the gate at the cut, for a set `C` of terms across the boundary,
  `DiskData.IsBoundaryCut`. It acts within `D / 1000` of the boundary.
* `DiskData.deep`: the sites of the disk at distance at least `D / 8` from the boundary. The pressure
  corrections of Proposition 9 act on the other sites of the disk, which are far outside of the ring.

**Results.** The constants depend only on `ρ₀` and on the ratio `M` of the lengths, and in the last item also
on the relative error `δ`. The conditions are `C₀ (1 + b) ≤ log s`, `10^6 M^2 s ≤ D` and `4 log r ≤ s`. The
last item assumes `log r ≤ s^{1/8}`, which is stronger, see `DiskOrder.four_log_le`.
* `exists_tameList_disk`: the gate at the boundary is a tame list of local gates, and its cost is
  `O((1 + b) r)`.
* `exists_quietCut_disk`: the hypotheses of Proposition 9 at the boundary, with the error `e^{-D}`.
* `exists_quiet_opened`: the estimate (q1) of `OrderOnSpins.lean`. The change `K - K₀` consists of terms near
  the ring and of fields, so its evolution does not reach the boundary.
* `exists_cutRegular_disk`: the original amplitude is regular at the boundary, Eq. (249).
* `exists_density_disk`: the entropy of the original disk, Lemma 15 and Eq. (239).
* `exists_order_disk`: **the relative order**. The regularity of the amplitudes of the replacements and the
  comparison of pressures, Proposition 13, are hypotheses. `exists_order_disk_family` is the same for any
  family of replacements. The fields `order_le` and `le_order` of `DiskPass` follow with `RelOrder.comp` or
  with `CutFamily.order`.

**The length `D`.** The gate at the cut acts within `769 M^2 s` of the crossing terms. The structure
`DiskData` does not relate the cell size `s = G.s` and the length `S.s` of the ring, and its inequalities only
give `D ≥ 10^10 s`. So the condition `10^6 M^2 s ≤ D` is an additional hypothesis. For `M = 10^4` it holds if
`G.s ≤ S.s`, see `DiskData.le_D_of_s_le`, as for the lengths in `MeshScales.lean`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth
open OrientedBase Schedule LineLists

/-! ### Hamiltonians, amplitudes and replacements -/

namespace DiskData
open RingData RingGeometry

section Defs
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] (S : DiskData G) {q : ℕ} {b : ℝ}

/-- The sites of the disk at distance at least `D / 8` from its boundary. The gate at the boundary does not
act on them. -/
def deep : Finset (Site L) := {x ∈ S.disk | S.rho x + S.D / 8 ≤ S.r + S.D}

/-- **The ordinary Hamiltonian of the disk**: the sum of all terms inside the disk. -/
def diskHam (H : Interaction L q ρ₀ b) : Op (Site L) q := ∑ Z with Z.Nonempty ∧ Z ⊆ S.disk, H.term Z

/-- **The Hamiltonian of an opened disk** with the openings `σ` and the fields `P`: the terms of the disk in
the exterior of the ring, minus the fields. -/
def openedHam (H : Interaction L q ρ₀ b) (σ : S.Choice) (P : S.Arc → Op (Site L) q) : Op (Site L) q :=
  ∑ Z with Z ⊆ S.disk ∧ S.IsOuter σ Z, H.term Z - ∑ a, P a

/-- **The original amplitude of the disk**: the oriented amplitude of the terms inside the disk. -/
def diskAmp (H : Interaction L q ρ₀ b) : Op (Site L) q :=
  G.tiltAmp (H.only fun Z => Z.Nonempty ∧ Z ⊆ S.disk)

/-- **Admissible fields** for the openings `σ`: the field on an arc `a` is Hermitian, acts on `S.fld σ a`, and
has norm at most `cap`. -/
def AdmFields (cap : ℝ) (σ : S.Choice) (P : S.Arc → Op (Site L) q) : Prop :=
  ∀ a, (P a).IsHermitian ∧ SupportedOn (S.fld σ a) (P a) ∧ ‖P a‖ ≤ cap

/-- **The replacements of the disk**: the openings, and admissible fields with norms at most `cap`. -/
abbrev Repl (q : ℕ) (cap : ℝ) : Type :=
  {ξ : S.Choice × (S.Arc → Op (Site L) q) // S.AdmFields cap ξ.1 ξ.2}

/-- The terms in `C` cross the boundary of the disk. -/
def IsBoundaryCut (C : Finset (Finset (Site L))) : Prop :=
  ∀ Z ∈ C, DiamLE Z ρ₀ ∧ ¬ Disjoint Z S.disk ∧ ¬ Z ⊆ S.disk

end Defs

section Basic
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {S : DiskData G} {q : ℕ} {b : ℝ} {H : Interaction L q ρ₀ b}
  {σ : S.Choice} {P : S.Arc → Op (Site L) q} {cap : ℝ} {x : Site L}

theorem mem_deep : x ∈ S.deep ↔ x ∈ S.disk ∧ S.rho x + S.D / 8 ≤ S.r + S.D := mem_filter

theorem deep_subset (S : DiskData G) : S.deep ⊆ S.disk := filter_subset _ _

theorem mem_disk_sdiff_deep : x ∈ S.disk \ S.deep ↔ x ∈ S.disk ∧ S.r + S.D < S.rho x + S.D / 8 := by
  rw [mem_sdiff, mem_deep]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, not_le.mp fun h => h₂ ⟨h₁, h⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, fun h => absurd h.2 (not_le.mpr h₂)⟩

/-- **The pressure corrections act far outside of the ring**, at distance at least `3 D / 4`. -/
theorem le_rho_of_mem_sdiff_deep (h : x ∈ S.disk \ S.deep) : S.r + 3 * S.D / 4 ≤ S.rho x := by
  have := (mem_disk_sdiff_deep.mp h).2
  omega

theorem diskHam_eq (S : DiskData G) (H : Interaction L q ρ₀ b) :
    (H.only fun Z => Z.Nonempty ∧ Z ⊆ S.disk).energy = S.diskHam H := DiskOrder.only_energy H _

/-- **Other index sets.** The Hamiltonians can be written as sums over any set `F` of nonempty sets in the
disk that contains the supports of all nonzero terms, for instance over those of diameter at most `ρ₀`. -/
theorem ham_eq_sum (S : DiskData G) (H : Interaction L q ρ₀ b) {F : Finset (Finset (Site L))}
    (h₁ : ∀ Z ∈ F, Z.Nonempty ∧ Z ⊆ S.disk)
    (h₂ : ∀ Z : Finset (Site L), Z.Nonempty → Z ⊆ S.disk → H.term Z ≠ 0 → Z ∈ F) :
    S.diskHam H = ∑ Z ∈ F, H.term Z ∧ ∀ (σ : S.Choice) (P : S.Arc → Op (Site L) q),
      S.openedHam H σ P = ∑ Z ∈ F with S.IsOuter σ Z, H.term Z - ∑ a, P a := by
  constructor
  · refine (sum_subset (fun Z hZ => (mem_filter_univ Z).mpr (h₁ Z hZ)) fun Z hZ h => ?_).symm
    obtain ⟨h₃, h₄⟩ := (mem_filter_univ Z).mp hZ
    exact not_not.mp fun h₅ => h (h₂ Z h₃ h₄ h₅)
  · intro σ P
    rw [openedHam]
    congr 1
    refine (sum_subset (fun Z hZ => ?_) fun Z hZ h => ?_).symm
    · obtain ⟨h₃, h₄⟩ := mem_filter.mp hZ
      exact (mem_filter_univ Z).mpr ⟨(h₁ Z h₃).2, h₄⟩
    · obtain ⟨h₃, h₄⟩ := (mem_filter_univ Z).mp hZ
      obtain ⟨p, hp, -⟩ := h₄.2
      exact not_not.mp fun h₅ => h (mem_filter.mpr ⟨h₂ Z ⟨p, hp⟩ h₃ h₅, h₄⟩)

theorem diskHam_isHermitian (S : DiskData G) (H : Interaction L q ρ₀ b) : (S.diskHam H).IsHermitian :=
  EvoAux.isHermitian_sum fun Z _ => H.hermitian Z

theorem supportedOn_diskHam (S : DiskData G) (H : Interaction L q ρ₀ b) : SupportedOn S.disk (S.diskHam H) :=
  SupportedOn.sum fun Z hZ => (H.support Z).mono (mem_filter.mp hZ).2.2

theorem openedHam_isHermitian (hP : S.AdmFields cap σ P) : (S.openedHam H σ P).IsHermitian :=
  (EvoAux.isHermitian_sum fun Z _ => H.hermitian Z).sub (EvoAux.isHermitian_sum fun a _ => (hP a).1)

/-- The Hamiltonian of an opened disk acts on the used sites. -/
theorem supportedOn_openedHam (hP : S.AdmFields cap σ P) : SupportedOn S.used (S.openedHam H σ P) := by
  refine (SupportedOn.sum fun Z hZ => ?_).sub (SupportedOn.sum fun a _ =>
    (hP a).2.1.mono (S.fld_subset_used σ a))
  obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hZ
  by_cases h₀ : H.term Z = 0
  · rw [h₀]; exact supportedOn_zero _
  · exact (H.support Z).mono (outer_subset_used (H.range Z h₀) h₂ h₁)

omit [NeZero L] in
/-- **The length `D` of a disk whose ring is built with cells of size `G.s`.** This gives the condition on `D`
in the results of this file. -/
theorem le_D_of_s_le (S : DiskData G) (hM : G.M = 10000) (h : G.s ≤ S.s) : 10 ^ 6 * G.M ^ 2 * G.s ≤ S.D := by
  have h₀ := S.lengths
  rw [hM]
  omega

end Basic

end DiskData

/-! ### Positions and numbers -/

namespace DiskOrder
open DiskData RingData RingGeometry

section Positions
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {S : DiskData G} {q : ℕ} {b : ℝ} {σ : S.Choice}
  {x y : Site L} {Z : Finset (Site L)} {C : Finset (Finset (Site L))}

/-- The terms across the boundary are not contained in cells. -/
theorem lev_pos_of_cut (hC : S.IsBoundaryCut C) : ∀ Z ∈ C, 0 < G.lev Z := by
  intro Z hZ
  obtain ⟨-, h₁, h₂⟩ := hC Z hZ
  obtain ⟨p, hp, hpX⟩ := not_disjoint_iff.mp h₁
  obtain ⟨q, hq, hqX⟩ := not_subset.mp h₂
  refine Nat.pos_of_ne_zero fun h₀ => hqX ?_
  exact (mem_disk_congr (G.lev_le_iff.mp h₀.le p hp q hq)).mp hpX

/-- **The cut lies near the boundary**: positions of the sites within `n` of the crossing terms. -/
theorem rho_of_mem_nbhd (hC : S.IsBoundaryCut C) {n : ℕ} (hx : x ∈ nbhd (C.biUnion id) n) :
    S.r + S.D ≤ S.rho x + ρ₀ + n ∧ S.rho x ≤ S.r + S.D + 2 * G.side 0 + 2 + ρ₀ + n := by
  obtain ⟨p, hp, h₁⟩ := mem_nbhd.mp hx
  obtain ⟨Z, hZ, hp⟩ := mem_biUnion.mp hp
  obtain ⟨hd, h₂, h₃⟩ := hC Z hZ
  have h₄ := rho_of_cross_rect (S := S) S.dl_ge S.dl_le hd h₂ h₃ hp
  have h₅ := S.toRingData.rho_le_add p x
  have h₆ := S.toRingData.rho_le_add' p x
  have h₇ := supDist_le_dist p x
  omega

/-- **The gate at the boundary acts within `D / 1000` of it.** -/
theorem rho_of_mem_zone (hC : S.IsBoundaryCut C) (hD : 10 ^ 6 * G.M ^ 2 * G.s ≤ S.D)
    (hx : x ∈ nbhd (C.biUnion id) (769 * G.M ^ 2 * G.s)) :
    1000 * (S.r + S.D) ≤ 1000 * S.rho x + S.D ∧ 1000 * S.rho x ≤ 1000 * (S.r + S.D) + S.D := by
  have h₀ := S.lengths
  have h₁ := rho_of_mem_nbhd hC hx
  have h₂ : 10 ^ 6 * G.M ^ 2 * G.s = 10 ^ 6 * (G.M ^ 2 * G.s) := by ring
  have h₃ : 769 * G.M ^ 2 * G.s = 769 * (G.M ^ 2 * G.s) := by ring
  omega

/-- Sites at distance about `D / 8` from the boundary are farther than `D / 16` from the gate. -/
theorem dist_zone (hC : S.IsBoundaryCut C) (hD : 10 ^ 6 * G.M ^ 2 * G.s ≤ S.D)
    (hx : S.rho x + S.D / 8 ≤ S.r + S.D + ρ₀) (hy : y ∈ nbhd (C.biUnion id) (769 * G.M ^ 2 * G.s)) :
    S.D / 16 < Site.dist x y := by
  have h₀ := S.lengths
  have h₁ := (rho_of_mem_zone hC hD hy).1
  have h₂ := S.le_dist_of_rho (p := x) (q := y) (n := S.D / 16 + 1) (by omega)
  omega

theorem diamLE_zone (hC : S.IsBoundaryCut C) (hD : 10 ^ 6 * G.M ^ 2 * G.s ≤ S.D) :
    DiamLE (nbhd (C.biUnion id) (769 * G.M ^ 2 * G.s)) (5 * S.r) := fun x hx y hy => by
  have h₀ := S.lengths
  have h₁ := (rho_of_mem_zone hC hD hx).2
  have h₂ := (rho_of_mem_zone hC hD hy).2
  have h₃ := dist_le_two_mul_supDist x y
  have h₄ := SeparatedSigns.supDist_triangle x S.c y
  rw [SeparatedSigns.supDist_comm S.c y] at h₄
  change supDist x y ≤ S.rho x + S.rho y at h₄
  omega

/-- **The boundary of the disk meets few cells.** The sites near the cut are close to one of the four lines at
distance `r + D` from the center. -/
theorem fewCells_boundary (hC : S.IsBoundaryCut C) :
    G.FewCells (nbhd (C.biUnion id) (769 * G.M ^ 2 * G.s)) (4 * (3 * (2 * (770 * G.M ^ 2) + 3))) := by
  have h₀ := S.lengths
  have hM := G.hM
  have hs := G.hs
  have hside := G.side_zero_succ_le
  set n := S.r + S.D with hn
  have hv : ∀ c : ZMod L, (c + ((n : ℤ) : ZMod L) - c).valMinAbs = n := fun c =>
    valMinAbs_add_sub (by omega)
  have hv' : ∀ c : ZMod L, (c - ((n : ℤ) : ZMod L) - c).valMinAbs = -n := fun c =>
    valMinAbs_sub_sub (by omega)
  refine (G.fewCells_lines {S.c.1 + ((n : ℤ) : ZMod L), S.c.1 - ((n : ℤ) : ZMod L)}
    {S.c.2 + ((n : ℤ) : ZMod L), S.c.2 - ((n : ℤ) : ZMod L)} (770 * G.M ^ 2)).mono (fun x hx => ?_)
    (Nat.mul_le_mul_right _ (Nat.add_le_add card_le_two card_le_two))
  -- the distance from the center is close to `r + D`
  have h₁ := rho_of_mem_nbhd hC hx
  have h₂ : ((n : ℤ) - S.rho x).natAbs ≤ 770 * G.M ^ 2 * G.s := by
    have h₃ : 2 * (G.M * G.s) + G.s ≤ G.M ^ 2 * G.s := by
      have h₄ : 2 * G.M + 1 ≤ G.M ^ 2 := by
        rw [sq]
        exact (by omega : 2 * G.M + 1 ≤ 3 * G.M).trans (Nat.mul_le_mul_right _ (by omega))
      calc _ = (2 * G.M + 1) * G.s := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h₄
    have h₅ : 770 * G.M ^ 2 * G.s = 769 * G.M ^ 2 * G.s + G.M ^ 2 * G.s := by ring
    omega
  rw [mem_filter_univ]
  simp only [mem_insert, mem_singleton]
  have hf := S.toRingData.nrm_face x
  obtain h | h | h | h := fin4 (S.face x) <;> rw [h] at hf
  · refine .inl ⟨_, .inl rfl, (cyc_sub_le_displ _ _ S.c.1).trans ?_⟩
    change S.X x = S.rho x at hf
    rw [hv]
    change ((n : ℤ) - S.X x).natAbs ≤ _
    rwa [hf]
  · refine .inr ⟨_, .inl rfl, (cyc_sub_le_displ _ _ S.c.2).trans ?_⟩
    change S.Y x = S.rho x at hf
    rw [hv]
    change ((n : ℤ) - S.Y x).natAbs ≤ _
    rwa [hf]
  · refine .inl ⟨_, .inr rfl, (cyc_sub_le_displ _ _ S.c.1).trans ?_⟩
    change -S.X x = S.rho x at hf
    rw [hv']
    change (-(n : ℤ) - S.X x).natAbs ≤ _
    omega
  · refine .inr ⟨_, .inr rfl, (cyc_sub_le_displ _ _ S.c.2).trans ?_⟩
    change -S.Y x = S.rho x at hf
    rw [hv']
    change (-(n : ℤ) - S.Y x).natAbs ≤ _
    omega

/-- A term that meets the deep part of the disk is far from the boundary. -/
theorem rho_le_of_meets_deep (hZ : DiamLE Z ρ₀) (h : ¬ Disjoint Z S.deep) (hx : x ∈ Z) :
    S.rho x + S.D / 8 ≤ S.r + S.D + ρ₀ := by
  obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.mp h
  have h₁ := (mem_deep.mp hp').2
  have h₂ := S.toRingData.rho_le_add x p
  have h₃ := (supDist_le_dist x p).trans (hZ x hx p hp)
  omega

omit [NeZero L] in
/-- **The deleted terms are near the ring or inside.** A term with a site farther than `2 hmax + ρ₀` outside
of the ring is a term of the opened disk. -/
theorem rho_le_of_not_outer (hZ : DiamLE Z ρ₀) (h : ¬ S.IsOuter σ Z) (hx : x ∈ Z) :
    S.rho x ≤ S.r + 2 * S.hmax + ρ₀ := by
  by_contra hcon
  have h₁ : ∀ y ∈ Z, S.Occ σ y ∧ S.lev σ y ≤ -2 := fun y hy => by
    have h₂ := S.toRingData.rho_le_add x y
    have h₃ := (supDist_le_dist x y).trans (hZ x hx y hy)
    exact S.toRingData.lev_le_of_depth (by norm_num)
      (by exact_mod_cast (by omega : S.r + 2 * S.hmax ≤ S.rho y))
  exact h ⟨fun y hy => (h₁ y hy).1, x, hx, by linarith [(h₁ x hx).2]⟩

omit [NeZero L] in
/-- The number of marks on a face. -/
theorem K_le (S : DiskData G) : S.K ≤ 3 * S.r := by
  have h₀ := S.lengths
  have hK := S.one_le_K
  have key : ∀ k (hk : k < S.K), S.pos 0 ⟨0, hK⟩ + k ≤ S.pos 0 ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have h₁ := ih (by omega)
      have h₂ := S.gap 0 ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Fin.lt_def.mpr (Nat.lt_succ_self k))
      push_cast
      omega
  have h₁ := key (S.K - 1) (by omega)
  have h₂ := S.pos_le 0 ⟨0, hK⟩
  have h₃ := S.pos_le 0 ⟨S.K - 1, by omega⟩
  omega

omit [NeZero L] in
/-- The cell size is small compared with `D`. -/
theorem s_le_D (hD : 10 ^ 6 * G.M ^ 2 * G.s ≤ S.D) : 10 ^ 6 * G.s ≤ S.D := by
  have h₁ : 10 ^ 6 * G.s ≤ 10 ^ 6 * G.M ^ 2 * G.s := by
    have h₂ : 0 < G.M ^ 2 := pow_pos G.M_pos 2
    calc 10 ^ 6 * G.s = 10 ^ 6 * 1 * G.s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂)
  exact h₁.trans hD

/-- The numbers of sites and of fields are at most `e^s`. -/
theorem sizes (S : DiskData G) (hr : 4 * Real.log S.r ≤ G.s) : (#S.disk + 2 : ℝ) ≤ Real.exp G.s ∧
    Real.log (#S.disk + 2) ≤ G.s ∧ (Fintype.card S.Arc : ℝ) ≤ Real.exp G.s := by
  have h₀ := S.lengths
  have h₁ : 1000 ≤ S.r := by omega
  have h₁' : (1000 : ℝ) ≤ S.r := by exact_mod_cast h₁
  have h₂ : (S.r : ℝ) ^ 4 ≤ Real.exp G.s := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (S.r : ℝ) ^ 4), Real.log_pow]
    exact Real.exp_le_exp.mpr (by exact_mod_cast hr)
  have h₃ : (#S.disk + 2 : ℝ) ≤ (S.r : ℝ) ^ 4 := by
    have h₄ : (#S.disk : ℝ) ≤ 100 * (S.r : ℝ) ^ 2 := by exact_mod_cast S.card_disk_le
    have h₅ : (1000 : ℝ) ^ 2 ≤ (S.r : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h₁' 2
    nlinarith
  refine ⟨h₃.trans h₂, (Real.log_le_iff_le_exp (by positivity)).mpr (h₃.trans h₂), le_trans ?_ h₂⟩
  have h₄ : (Fintype.card S.Arc : ℝ) ≤ 12 * S.r := by
    have h₅ := K_le S
    rw [S.toRingData.card_arc]
    exact_mod_cast (by omega : 4 * S.K ≤ 12 * S.r)
  have h₅ : (1000 : ℝ) ^ 3 ≤ (S.r : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h₁' 3
  nlinarith

theorem log_card_disk_le (S : DiskData G) (hr : 4 * Real.log S.r ≤ G.s) : Real.log #S.disk ≤ G.s := by
  rcases Nat.eq_zero_or_pos #S.disk with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]; exact Nat.cast_nonneg _
  · exact (Real.log_le_log (by exact_mod_cast h) (by linarith)).trans (sizes S hr).2.1

omit [NeZero L] in
/-- The bound for the size of the ring in the main theorem implies the one in the other results. -/
theorem four_log_le (S : DiskData G) (hr : Real.log S.r ≤ (G.s : ℝ) ^ (1 / 8 : ℝ)) :
    4 * Real.log S.r ≤ G.s := by
  have hs : (1000 : ℝ) ≤ G.s := by exact_mod_cast (by have := G.hs; omega : 1000 ≤ G.s)
  set z : ℝ := (G.s : ℝ) ^ (1 / 8 : ℝ) with hz
  have hz0 : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hzs : z ^ 8 = G.s := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hz2 : 2 ≤ z := by
    by_contra h
    have h₁ : z ^ 8 ≤ 2 ^ 8 := pow_le_pow_left₀ hz0 (not_le.mp h).le 8
    rw [hzs] at h₁
    linarith
  have h₁ : (2 : ℝ) ^ 7 ≤ z ^ 7 := pow_le_pow_left₀ (by norm_num) hz2 7
  calc 4 * Real.log S.r ≤ 4 * z := by linarith
    _ ≤ z ^ 7 * z := mul_le_mul_of_nonneg_right (by linarith) hz0
    _ = G.s := by rw [← hzs]; ring

/-- The norms of the terms in the disk have a sum of at most `e^D`. -/
theorem sum_norm_term_le (S : DiskData G) (H : Interaction L q ρ₀ b) (hs : 1 + b ≤ Real.log G.s)
    (hD : 10 ^ 6 * G.M ^ 2 * G.s ≤ S.D) (hr : 4 * Real.log S.r ≤ G.s) {E : Finset (Finset (Site L))}
    (hE : ∀ Z ∈ E, Z.Nonempty ∧ Z ⊆ S.disk) : ∑ Z ∈ E, ‖H.term Z‖ ≤ Real.exp S.D := by
  have hb := WeightedEvolution.strength_nonneg H
  have h₁ : ∑ Z ∈ E, ‖H.term Z‖ ≤ #S.disk * b := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun _ _ _ => norm_nonneg _)
      (EvoAux.sum_touching_le (J := univ) (w := fun Z => ‖H.term Z‖) (S := id) (X := S.disk) (b := b)
        (fun Z _ => norm_nonneg _) fun x _ => H.strength x)
    obtain ⟨⟨p, hp⟩, h⟩ := hE Z hZ
    exact (mem_filter_univ Z).mpr ⟨p, mem_inter.mpr ⟨hp, h hp⟩⟩
  have h₂ : b ≤ Real.exp G.s := by
    have h₃ : Real.log G.s ≤ G.s := Real.log_le_self (Nat.cast_nonneg _)
    linarith [Real.add_one_le_exp (G.s : ℝ)]
  have h₃ : (10 : ℝ) ^ 6 * G.s ≤ S.D := by exact_mod_cast s_le_D hD
  have h₄ : (0 : ℝ) ≤ G.s := Nat.cast_nonneg _
  calc _ ≤ (#S.disk : ℝ) * b := h₁
    _ ≤ Real.exp G.s * Real.exp G.s :=
        mul_le_mul (by linarith [(sizes S hr).1]) h₂ hb (Real.exp_pos _).le
    _ = Real.exp (G.s + G.s) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- **The change of the Hamiltonian**: the terms of the disk that are not in the exterior of the ring, and the
fields. -/
theorem openedHam_sub_diskHam (S : DiskData G) (H : Interaction L q ρ₀ b) (σ : S.Choice)
    (P : S.Arc → Op (Site L) q) : S.openedHam H σ P - S.diskHam H =
      ∑ i ∈ ({Z ∈ ({Z | Z.Nonempty ∧ Z ⊆ S.disk} : Finset (Finset (Site L))) | ¬ S.IsOuter σ Z}).disjSum univ,
        Sum.elim (fun Z => -H.term Z) (fun a => -P a) i := by
  have h₁ := sum_filter_add_sum_filter_not ({Z | Z.Nonempty ∧ Z ⊆ S.disk} : Finset (Finset (Site L)))
    (fun Z => S.IsOuter σ Z) H.term
  rw [(S.ham_eq_sum H (fun Z hZ => (mem_filter_univ Z).mp hZ) fun Z h₁ h₂ _ =>
    (mem_filter_univ Z).mpr ⟨h₁, h₂⟩).2 σ P, diskHam, ← h₁, sum_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, sum_neg_distrib]
  abel

end Positions

end DiskOrder

open DiskOrder DiskData

/-! ### The gate at the boundary -/

/-- **The gate at the boundary of the disk.** It is a tame list of local gates with costs `O((1 + b) s)` for
every cell along the boundary. The boundary has length `O(r)`, so the logarithmic cost of the gate is
`O((1 + b) r)`. The gate does not act on the deep sites, and inside of the disk it acts on used sites. -/
theorem exists_tameList_disk (ρ₀ M : ℕ) : ∃ (C₀ κ : ℝ), 1 ≤ C₀ ∧ 0 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} (S : DiskData G), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → 10 ^ 6 * M ^ 2 * G.s ≤ S.D →
        ∀ {C : Finset (Finset (Site L))}, S.IsBoundaryCut C →
          (gprod (G.cutList H C) = (G.cutGate H C).op ∧ ginv (G.cutList H C) = (G.cutGate H C).inv) ∧
          (∀ T : ℕ, TameList (nbhd (C.biUnion id) (769 * M ^ 2 * G.s)) (noEnds L) T G.s (G.cutList H C)
            (1536 * M ^ 2 * G.s) (κ * (1 + b))) ∧
          AlongLines (G.cutList H C) univ (κ * (1 + b)) G.s ∧
          (G.cutGate H C).CostLE (κ * (1 + b) * S.r) ∧
          Disjoint (G.cutGate H C).supp S.deep ∧ (G.cutGate H C).supp ∩ S.disk ⊆ S.used := by
  obtain ⟨C₁, κ, hC₁, hκ, h₁⟩ := exists_tameList_cut ρ₀ M (4 * (3 * (2 * (770 * M ^ 2) + 3)))
  refine ⟨C₁, 6 * κ, hC₁, by positivity, ?_⟩
  intro L q _ b H G S hM hs hD C hC
  have hb := WeightedEvolution.strength_nonneg H
  subst hM
  have h₀ := S.lengths
  have hsD := s_le_D hD
  obtain ⟨h₂, h₃, h₄⟩ := h₁ H G rfl hs (lev_pos_of_cut hC) (fewCells_boundary hC)
  have hκ' : κ * (1 + b) ≤ 6 * κ * (1 + b) := by nlinarith
  have hzone : ∀ x ∈ (G.cutGate H C).supp, 1000 * (S.r + S.D) ≤ 1000 * S.rho x + S.D := fun x hx =>
    (rho_of_mem_zone hC hD (G.cutGate_supp_subset H (lev_pos_of_cut hC) hx)).1
  refine ⟨G.gprod_cutList H C, fun T => (h₂ T).mono_const hκ', h₃.mono_const (Nat.cast_nonneg _) hκ',
    (h₄ _ (diamLE_zone hC hD)).mono ?_, disjoint_left.mpr fun x hx hx' => ?_, fun x hx => ?_⟩
  · have h₅ : (((5 * S.r : ℕ) : ℝ) + G.s) ≤ 6 * S.r := by exact_mod_cast (by omega : 5 * S.r + G.s ≤ 6 * S.r)
    calc κ * (1 + b) * (((5 * S.r : ℕ) : ℝ) + G.s) ≤ κ * (1 + b) * (6 * S.r) :=
          mul_le_mul_of_nonneg_left h₅ (mul_nonneg hκ (by linarith))
      _ = _ := by ring
  · have h₅ := hzone x hx
    have h₆ := (mem_deep.mp hx').2
    omega
  · obtain ⟨hx₁, hx₂⟩ := mem_inter.mp hx
    have h₅ := hzone x hx₁
    exact mem_filter.mpr ⟨hx₂, by omega⟩

/-! ### Quiet evolutions -/

/-- **Evolutions inside of the disk**, for one operator. The operator `X` acts on a set `S₀` of diameter at
most `D / 16`, whose sites are at distance about `D / 8` or more from the boundary of the disk. Then the
similarity by the gate at the boundary changes the evolution of `X` under the ordinary Hamiltonian of the disk
by at most `2 ‖X‖ e^{-4 D}`. -/
theorem exists_quiet_disk (ρ₀ M : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} (S : DiskData G), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → 10 ^ 6 * M ^ 2 * G.s ≤ S.D → 4 * Real.log S.r ≤ G.s →
        ∀ {C : Finset (Finset (Site L))}, S.IsBoundaryCut C →
          ∀ {T : ℝ}, 1 ≤ T → (C₀ * (1 + b) * T) ^ 2 ≤ S.D →
            ∀ {S₀ : Finset (Site L)}, DiamLE S₀ (S.D / 16) →
              (∀ x ∈ S₀, S.rho x + S.D / 8 ≤ S.r + S.D + ρ₀) →
                ∀ {X : Op (Site L) q}, SupportedOn S₀ X → ∀ {t : ℝ}, |t| ≤ T →
                  ‖(G.cutGate H C).inv * evo (S.diskHam H) t X * (G.cutGate H C).op -
                    evo (S.diskHam H) t X‖ ≤ 2 * ‖X‖ * Real.exp (-(4 * S.D)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_quiet_cut ρ₀ M (4 * (3 * (2 * (770 * M ^ 2) + 3))) 80
  refine ⟨5 * C₁, by linarith, ?_⟩
  intro L q _ b H G S hM hs hD hr C hC T hT hT' S₀ hS₀ hin X hX t ht
  have hb := WeightedEvolution.strength_nonneg H
  subst hM
  have h₀ := S.lengths
  have hsD := s_le_D hD
  have hs0 := G.hs
  obtain ⟨-, hv, -⟩ := sizes S hr
  have hl : (S.D : ℝ) ≤ 25 * (S.D / 16 : ℕ) := by exact_mod_cast (by omega : S.D ≤ 25 * (S.D / 16))
  have hDl : (4 : ℝ) * S.D ≤ 80 * (S.D / 16 : ℕ) := by exact_mod_cast (by omega : 4 * S.D ≤ 80 * (S.D / 16))
  have hsl : (G.s : ℝ) ≤ (S.D / 16 : ℕ) := by exact_mod_cast (by omega : G.s ≤ S.D / 16)
  have hT₁ : (C₁ * (1 + b) * T) ^ 2 ≤ (S.D / 16 : ℕ) := by
    have h₂ : (5 * C₁ * (1 + b) * T) ^ 2 = 25 * (C₁ * (1 + b) * T) ^ 2 := by ring
    rw [h₂] at hT'
    linarith
  have key := h₁ H G rfl (le_trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hs)
    (lev_pos_of_cut hC) (fewCells_boundary hC) {Z | Z.Nonempty ∧ Z ⊆ S.disk} (W := S.disk)
    (fun Z hZ _ => (mem_filter.mp hZ).2.2) (l₀ := S.D / 16) (T := T) (by omega) (by omega) hT hT₁
    (hv.trans hsl) hS₀ (fun x hx y hy => dist_zone hC hD (hin x hx) hy) hX ht
  exact key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))

/-- **The estimate (q1)** of `OrderOnSpins.lean` for the disk. Up to the time `T` the similarity by the gate
at the boundary moves the evolution of the change `K - K₀` of the Hamiltonian by at most `e^{-D}`. Here `K₀`
is the ordinary Hamiltonian of the disk, and `K` is the Hamiltonian of a replacement. The norms of the fields
can be as large as `e^D`. -/
theorem exists_quiet_opened (ρ₀ M : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} (S : DiskData G), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → 10 ^ 6 * M ^ 2 * G.s ≤ S.D → 4 * Real.log S.r ≤ G.s →
        ∀ {C : Finset (Finset (Site L))}, S.IsBoundaryCut C →
          ∀ {T : ℝ}, 1 ≤ T → (C₀ * (1 + b) * T) ^ 2 ≤ S.D → ∀ {cap : ℝ}, cap ≤ Real.exp S.D →
            ∀ {σ : S.Choice} {P : S.Arc → Op (Site L) q}, S.AdmFields cap σ P → ∀ {t : ℝ}, |t| ≤ T →
              ‖(G.cutGate H C).inv * evo (S.diskHam H) t (S.openedHam H σ P - S.diskHam H) *
                  (G.cutGate H C).op - evo (S.diskHam H) t (S.openedHam H σ P - S.diskHam H)‖ ≤
                Real.exp (-S.D) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_quiet_disk ρ₀ M
  refine ⟨C₁, hC₁, ?_⟩
  intro L q _ b H G S hM hs hD hr C hC T hT hT' cap hcap σ P hP t ht
  have hb := WeightedEvolution.strength_nonneg H
  have h₀ := S.lengths
  have hsD := s_le_D (hM ▸ hD)
  have hs0 := G.hs
  have hsD' : (10 : ℝ) ^ 6 * G.s ≤ S.D := by exact_mod_cast hsD
  have hs1 : (1000 : ℝ) ≤ G.s := by exact_mod_cast (by omega : 1000 ≤ G.s)
  rw [openedHam_sub_diskHam]
  set E : Finset (Finset (Site L)) :=
    {Z ∈ ({Z | Z.Nonempty ∧ Z ⊆ S.disk} : Finset (Finset (Site L))) | ¬ S.IsOuter σ Z} with hE
  refine QuietCut.sum_of_terms (T := T)
    (ε := fun i => 2 * ‖Sum.elim (fun Z => -H.term Z) (fun a => -P a) i‖ * Real.exp (-(4 * S.D))) ?_ ?_ t ht
  · -- the sum of the errors
    rw [← sum_mul, ← mul_sum, sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, norm_neg]
    have e₁ := sum_norm_term_le S H ((le_mul_of_one_le_left (by linarith) hC₁).trans hs) (hM ▸ hD) hr
      (E := E) fun Z hZ => (mem_filter_univ Z).mp (mem_filter.mp hZ).1
    have e₂ : ∑ a, ‖P a‖ ≤ Real.exp (2 * S.D) := by
      calc ∑ a, ‖P a‖ ≤ ∑ _a : S.Arc, Real.exp S.D := sum_le_sum fun a _ => (hP a).2.2.trans hcap
        _ = Fintype.card S.Arc * Real.exp S.D := by rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ Real.exp G.s * Real.exp S.D := mul_le_mul_of_nonneg_right (sizes S hr).2.2 (Real.exp_pos _).le
        _ = Real.exp (G.s + S.D) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have e₃ : Real.exp S.D ≤ Real.exp (2 * S.D) := Real.exp_le_exp.mpr (by linarith)
    have e₄ : (4 : ℝ) ≤ Real.exp S.D := by linarith [Real.add_one_le_exp (S.D : ℝ)]
    calc 2 * (∑ Z ∈ E, ‖H.term Z‖ + ∑ a, ‖P a‖) * Real.exp (-(4 * S.D))
        ≤ 2 * (Real.exp (2 * S.D) + Real.exp (2 * S.D)) * Real.exp (-(4 * S.D)) := by gcongr; linarith
      _ = 4 * (Real.exp (2 * S.D) * Real.exp (-(4 * S.D))) := by ring
      _ ≤ Real.exp S.D * (Real.exp (2 * S.D) * Real.exp (-(4 * S.D))) := by gcongr
      _ = Real.exp (-S.D) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · -- the single terms and fields
    intro i hi s hsT
    rcases i with Z | a
    · have hZ := (mem_filter.mp (inl_mem_disjSum.mp hi)).2
      by_cases h₂ : H.term Z = 0
      · simp only [Sum.elim_inl, h₂, neg_zero, evo_map_zero, sub_zero, norm_zero, mul_zero, zero_mul, le_refl]
      · have h₃ := H.range Z h₂
        exact h₁ H S hM hs hD hr hC hT hT' (h₃.mono (by omega)) (fun x hx => by
          have := rho_le_of_not_outer h₃ hZ hx
          omega) (H.support Z).neg hsT
    · refine h₁ H S hM hs hD hr hC hT hT' ((RingData.fld_diamLE σ a).mono (by omega)) (fun x hx => ?_)
        (hP a).2.1.neg hsT
      have := (RingData.rho_of_mem_fld hx).2
      omega

/-- **The hypotheses of Proposition 9 at the boundary of the disk.** The gate at the boundary has the
logarithmic cost `Λ = κ (1 + b) r`. A unitary on the deep sites changes the ordinary Hamiltonian `K₀` of the
disk only by terms that are far from the boundary. The similarity by the gate moves the evolution of this
change by at most `e^{-D}` up to the time `T`. The time can be any `T ≥ 1` with `(C₀ (1 + b) T)² ≤ D` and
`4 Λ ≤ cosh T`. If `log r ≤ s^{1/8}`, then `T = s^{1/4}` is possible, see `DiskOrder.exists_time`. -/
theorem exists_quietCut_disk (ρ₀ M : ℕ) : ∃ (C₀ κ : ℝ), 1 ≤ C₀ ∧ 0 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} (S : DiskData G), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → 10 ^ 6 * M ^ 2 * G.s ≤ S.D → 4 * Real.log S.r ≤ G.s →
        ∀ {C : Finset (Finset (Site L))}, S.IsBoundaryCut C →
          ∀ {T : ℝ}, 1 ≤ T → (C₀ * (1 + b) * T) ^ 2 ≤ S.D → 4 * (κ * (1 + b) * S.r) ≤ Real.cosh T →
            QuietCut S.disk S.deep (G.cutGate H C) (S.diskHam H) (κ * (1 + b) * S.r) (Real.exp (-S.D)) T := by
  obtain ⟨C₁, κ, hC₁, hκ, h₁⟩ := exists_tameList_disk ρ₀ M
  obtain ⟨C₂, hC₂, h₂⟩ := exists_quiet_disk ρ₀ M
  refine ⟨max C₁ C₂, κ, hC₁.trans (le_max_left _ _), hκ, ?_⟩
  intro L q _ b H G S hM hs hD hr C hC T hT hT' hT''
  have hb := WeightedEvolution.strength_nonneg H
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hs
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hs
  have h₀ := S.lengths
  have hsD := s_le_D (hM ▸ hD)
  have hs0 := G.hs
  obtain ⟨-, -, -, hcost, hdeep, -⟩ := h₁ H S hM hs₁ hD hC
  have hT₂ : (C₂ * (1 + b) * T) ^ 2 ≤ S.D := by
    refine le_trans (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)) ?_ 2) hT'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
      (by linarith)
  have hsD' : (10 : ℝ) ^ 6 * G.s ≤ S.D := by exact_mod_cast hsD
  have hs1 : (1000 : ℝ) ≤ G.s := by exact_mod_cast (by omega : 1000 ≤ G.s)
  refine ⟨S.deep_subset, hdeep, S.diskHam_isHermitian H, S.supportedOn_diskHam H, hcost, hT, hT'', ?_, ?_⟩
  · -- the time is at most `D`
    have h₃ : T ≤ S.D := by
      have h₄ : 1 ≤ C₂ * (1 + b) := one_le_mul_of_one_le_of_one_le hC₂ (by linarith)
      have h₅ : T ≤ C₂ * (1 + b) * T := le_mul_of_one_le_left (by linarith) h₄
      exact (h₅.trans (le_self_pow₀ (hT.trans h₅) two_ne_zero)).trans hT₂
    have h₄ := two_mul_le_exp (Nat.cast_nonneg (α := ℝ) S.D)
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith
  · -- the estimate for single terms
    refine QuietCut.quiet_of_local (E := {Z | Z.Nonempty ∧ Z ⊆ S.disk}) (h := H.term) (Sp := id) rfl
      (fun Z _ => H.support Z) (ε := fun Z => 4 * Real.exp (-(4 * S.D)) * ‖H.term Z‖) ?_ ?_
    · rw [← mul_sum]
      have h₃ := sum_norm_term_le S H ((le_mul_of_one_le_left (by linarith) hC₂).trans hs₂) (hM ▸ hD) hr
        (E := {Z ∈ ({Z | Z.Nonempty ∧ Z ⊆ S.disk} : Finset (Finset (Site L))) | ¬ Disjoint (id Z) S.deep})
        fun Z hZ => (mem_filter.mp (mem_filter.mp hZ).1).2
      have h₄ : (4 : ℝ) ≤ Real.exp S.D := by linarith [Real.add_one_le_exp (S.D : ℝ)]
      calc _ ≤ 4 * Real.exp (-(4 * S.D)) * Real.exp S.D := by gcongr
        _ ≤ Real.exp S.D * Real.exp (-(4 * S.D)) * Real.exp S.D := by gcongr
        _ = Real.exp (S.D + -(4 * S.D) + S.D) := by rw [Real.exp_add, Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    · intro Z hZ hd X hX hXn s hsT
      by_cases h₃ : H.term Z = 0
      · rw [h₃, norm_zero, mul_zero] at hXn
        rw [norm_le_zero_iff.mp hXn, evo_map_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero, norm_zero]
        positivity
      · have h₄ := H.range Z h₃
        refine (h₂ H S hM hs₂ hD hr hC hT hT₂ (h₄.mono (by omega))
          (fun x hx => rho_le_of_meets_deep h₄ hd hx) hX hsT).trans ?_
        calc 2 * ‖X‖ * Real.exp (-(4 * S.D)) ≤ 2 * (2 * ‖H.term Z‖) * Real.exp (-(4 * S.D)) := by gcongr
          _ = _ := by ring

/-! ### The original amplitude -/

/-- **The original amplitude of the disk is regular** for the ordinary Hamiltonian and the gate at the
boundary, Eq. (249), with the error `e^{-c s log s}`. -/
theorem exists_cutRegular_disk (ρ₀ M : ℕ) : ∃ (C₀ c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} (S : DiskData G), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → 4 * Real.log S.r ≤ G.s →
        ∀ {C : Finset (Finset (Site L))}, S.IsBoundaryCut C →
          CutRegular S.disk (G.cutGate H C) (S.diskHam H) (Real.exp (-(c * (G.s * Real.log G.s))))
            (S.diskAmp H) := by
  obtain ⟨C₀, c, hC₀, hc, h₁⟩ := exists_cutRegular ρ₀ M (4 * (3 * (2 * (770 * M ^ 2) + 3)))
  refine ⟨C₀, c, hC₀, hc, ?_⟩
  intro L q _ b H G S hM hs hr C hC
  have hfew := fewCells_boundary hC
  rw [hM] at hfew
  rw [← S.diskHam_eq H]
  exact h₁ H G hM hs (lev_pos_of_cut hC) hfew _ (fun Z h _ => h.2) (log_card_disk_le S hr)

/-- **The entropy of the original disk**, Lemma 15 and Eq. (239). The normalized density of the original
amplitude of the disk has norm at most `3 exp (-3 n exp (-8 (1 + b)))`, where `n ≥ r²` is the number of sites
that the opened disks do not use. -/
theorem exists_density_disk (ρ₀ M : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} (S : DiskData G), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → 4 * Real.log S.r ≤ G.s → 2 ≤ q →
        S.r ^ 2 ≤ #(S.disk \ S.used) ∧
        ∃ (t : ℝ) (m : Op (Site L) q), 0 < t ∧ S.diskAmp H * (S.diskAmp H)ᴴ = (t : ℂ) • m ∧ m.PosSemidef ∧
          SupportedOn S.disk m ∧ Transport.ptrace S.disk m = 1 ∧
            ‖m‖ ≤ 3 * Real.exp (-(3 * #(S.disk \ S.used) * Real.exp (-8 * (1 + b)))) := by
  obtain ⟨C₀, hC₀, h₁⟩ := exists_density_tiltAmp ρ₀ M
  refine ⟨C₀, hC₀, fun H _ S hM hs hr hq => ⟨S.le_card_unused, ?_⟩⟩
  exact h₁ H _ hM hs hq (fun Z => Z.Nonempty ∧ Z ⊆ S.disk) (fun Z h _ => h.2) (log_card_disk_le S hr)
    sdiff_subset

/-! ### The relative order -/

/-- **The relative order at a disk for a family of replacements**, Section 16.3 and Eq. (222) for the first
cuts. The member `ξ` of the family is an opened disk with the openings `σ ξ` and the fields `P ξ`. Its
amplitude `Mo ξ` is regular for the Hamiltonian of the opened disk and acts on the used sites. Suppose that
the comparison of pressures passes from the family to the original disk with the loss `c₀`, for operators on
the sites `S.disk \ S.deep` near the boundary with norms at most `2 κ (1 + b) r`. Then a positive combination
of the weights of finitely many members agrees with the weight of the original disk in relative order `δ`. The
constant `κ` depends only on `ρ₀` and `M`, and `C₀` depends also on `δ`. -/
theorem exists_order_disk_family (ρ₀ M : ℕ) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} (S : DiskData G),
      G.M = M → C₀ * (1 + b) ≤ Real.log G.s → 10 ^ 6 * M ^ 2 * G.s ≤ S.D →
        Real.log S.r ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) → ∀ {C : Finset (Finset (Site L))}, S.IsBoundaryCut C →
          ∀ {cap ε c₀ : ℝ}, cap ≤ Real.exp S.D → ε ≤ δ / 10 ^ 4 → c₀ ≤ δ / 10 ^ 4 →
            ∀ {Ξ : Type*} {σ : Ξ → S.Choice} {P : Ξ → S.Arc → Op (Site L) q} {Mo : Ξ → Op (Site L) q},
              (∀ ξ, S.AdmFields cap (σ ξ) (P ξ)) →
              (∀ ξ, CutRegular S.disk (G.cutGate H C) (S.openedHam H (σ ξ) (P ξ)) ε (Mo ξ)) →
              (∀ ξ, SupportedOn S.used (Mo ξ)) →
              PressureComparison (S.disk \ S.deep) (S.diskHam H) (fun ξ => S.openedHam H (σ ξ) (P ξ))
                (2 * (κ * (1 + b) * S.r)) c₀ →
              ∃ (n : ℕ) (a : Fin n → ℝ) (ξ : Fin n → Ξ), (∀ j, 0 ≤ a j) ∧
                RelOrder δ (∑ j, (a j : ℂ) • Transport.ptrace S.used
                  ((Mo (ξ j))ᴴ * Mo (ξ j) * ((G.cutGate H C).op * (G.cutGate H C).opᴴ)))
                  (cutWeight S.disk (G.cutGate H C) (S.diskAmp H)) := by
  obtain ⟨C₁, κ, hC₁, hκ, h₁⟩ := exists_quietCut_disk ρ₀ M
  obtain ⟨C₂, hC₂, h₂⟩ := exists_quiet_opened ρ₀ M
  obtain ⟨C₃, c, hC₃, hc, h₃⟩ := exists_cutRegular_disk ρ₀ M
  obtain ⟨C₄, κ', hC₄, -, h₄⟩ := exists_tameList_disk ρ₀ M
  refine ⟨κ, hκ, fun {δ} hδ hδ1 => ?_⟩
  set Cm := max (max C₁ C₂) (max C₃ C₄) with hCm
  have m₁ : C₁ ≤ Cm := (le_max_left _ _).trans (le_max_left _ _)
  have m₂ : C₂ ≤ Cm := (le_max_right _ _).trans (le_max_left _ _)
  have m₃ : C₃ ≤ Cm := (le_max_left _ _).trans (le_max_right _ _)
  have m₄ : C₄ ≤ Cm := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C₀, hC₀, h₅⟩ := exists_time (η := δ / 10 ^ 4) (C₁ := Cm) hκ (by positivity) (hC₁.trans m₁) hc
  refine ⟨C₀, (hC₁.trans m₁).trans hC₀, ?_⟩
  intro L q _ _ b H G S hM hs hD hr C hC cap ε c₀ hcap hε hc₀ Ξ σ P Mo hP hMo hMo' hcomp
  have hb := WeightedEvolution.strength_nonneg H
  have h₀ := S.lengths
  have hsD := s_le_D (hM ▸ hD)
  have hr' := four_log_le S hr
  -- the choice of the time
  obtain ⟨hreg, T, hT, hTD, hΛ, herr⟩ := h₅ (y := 1 + b) (s := G.s) (r := S.r) (D := S.D) (by linarith) hs
    (by omega) (by omega) hr
  have hs' : ∀ {C'}, C' ≤ Cm → C' * (1 + b) ≤ Real.log G.s := fun h =>
    (mul_le_mul_of_nonneg_right (h.trans hC₀) (by linarith)).trans hs
  have hT' : ∀ {C'}, 1 ≤ C' → C' ≤ Cm → (C' * (1 + b) * T) ^ 2 ≤ S.D := fun h₆ h₇ =>
    (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₇ (by linarith)) (by linarith)) 2).trans hTD
  have hreg' : max ε (Real.exp (-(c * (G.s * Real.log G.s)))) ≤ δ / 10 ^ 4 := max_le hε hreg
  refine order_disk_used (ε := max ε (Real.exp (-(c * (G.s * Real.log G.s)))))
    (h₁ H S hM (hs' m₁) hD hr' hC hT (hT' hC₁ m₁) hΛ) (fun ξ => openedHam_isHermitian (hP ξ))
    (fun ξ => (supportedOn_openedHam (hP ξ)).mono (filter_subset _ _))
    (fun ξ t ht => h₂ H S hM (hs' m₂) hD hr' hC hT (hT' hC₂ m₂) hcap (hP ξ) ht)
    ((h₃ H S hM (hs' m₃) hr' hC).mono (le_max_right _ _)) (fun ξ => (hMo ξ).mono (le_max_left _ _)) hcomp
    ?_ hδ1 (filter_subset _ _) (h₄ H S hM (hs' m₄) hD hC).2.2.2.2.2 hMo'
  rw [cutOrderErr]
  linarith

/-- **The relative order at a disk**, `exists_order_disk_family` for all replacements with fields of norm at
most `cap`. The cut consists of the terms `C` across the boundary of the disk. The hypotheses on the
replacements `ξ` are the regularity and the support of their amplitudes `Mo ξ`, and the comparison of
pressures with the loss `c₀`. The combination has the form of the field `S_eq` of `DiskPass`. -/
theorem exists_order_disk (ρ₀ M : ℕ) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} (S : DiskData G),
      G.M = M → C₀ * (1 + b) ≤ Real.log G.s → 10 ^ 6 * M ^ 2 * G.s ≤ S.D →
        Real.log S.r ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) → ∀ {C : Finset (Finset (Site L))}, S.IsBoundaryCut C →
          ∀ {cap ε c₀ : ℝ}, cap ≤ Real.exp S.D → ε ≤ δ / 10 ^ 4 → c₀ ≤ δ / 10 ^ 4 →
            ∀ {Mo : S.Repl q cap → Op (Site L) q},
              (∀ ξ, CutRegular S.disk (G.cutGate H C) (S.openedHam H ξ.1.1 ξ.1.2) ε (Mo ξ)) →
              (∀ ξ, SupportedOn S.used (Mo ξ)) →
              PressureComparison (S.disk \ S.deep) (S.diskHam H)
                (fun ξ : S.Repl q cap => S.openedHam H ξ.1.1 ξ.1.2) (2 * (κ * (1 + b) * S.r)) c₀ →
              ∃ (n : ℕ) (a : Fin n → ℝ) (ξ : Fin n → S.Repl q cap), (∀ j, 0 ≤ a j) ∧
                RelOrder δ (∑ j, (a j : ℂ) • Transport.ptrace S.used
                  ((Mo (ξ j))ᴴ * Mo (ξ j) * ((G.cutGate H C).op * (G.cutGate H C).opᴴ)))
                  (cutWeight S.disk (G.cutGate H C) (S.diskAmp H)) := by
  obtain ⟨κ, hκ, h₁⟩ := exists_order_disk_family ρ₀ M
  refine ⟨κ, hκ, fun {δ} hδ hδ1 => ?_⟩
  obtain ⟨C₀, hC₀, h₂⟩ := h₁ hδ hδ1
  exact ⟨C₀, hC₀, fun {L q} _ _ {b} H {G} S hM hs hD hr {C} hC {cap ε c₀} hcap hε hc₀ {Mo} hMo hMo' hcomp =>
    h₂ H S hM hs hD hr hC hcap hε hc₀ (fun ξ => ξ.2) hMo hMo' hcomp⟩

end GibbsDepth
