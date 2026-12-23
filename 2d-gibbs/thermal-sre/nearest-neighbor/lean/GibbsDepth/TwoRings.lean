import GibbsDepth.RingPressure

/-!
# Two rings: a main ring with first squares at its marks (Section 15.4)

At every mark of a large ring a list of first squares is tried, from the inside to the outside. Each of them
has a small ring of its own with openings on all faces, `FirstRing.lean`. The first success is kept. This
file contains the lengths and all definitions. The geometry of the chambers is in `MainRing.lean`.

**The virtual disk.** `TwoRings.S` is a disk of the mesh, `DiskData`. Its candidates are the openings in the
middle of the outward faces of the first squares: the candidate `T.cand i n` of `S` is the candidate `n` in
the middle of the outward face for the trial `i`. After the trials the Hamiltonian of the two rings can be
written as the Hamiltonian `S.openedHam` of the opened disk `S` with separate fields. So nothing changes for
the mesh.

**The lengths** are ordered as `S.w ≤ h₁ ≪ g ≤ N₁ g ≪ u₁ ≪ r₁ ≪ V ≤ Nt V ≪ S.u`, where `g = S.g`.
* A first square has radius `r₁ = (k₁ + 20) u₁` and on every face `K₁ = 2 k₁ + 1` marks at the positions
  `(j - k₁) u₁`. Each mark has `N₁` candidates of spacing `g`, and the openings have radius `S.w`.
* A main mark has `Nt` trials of spacing `V = V₀ g`. The trial `Nt - 1` is the outermost one.
* The half height of `S` is `N₁ g`, the total displacement of the openings of a first square.

**The geometry.** All functions below depend only on the indices `j μ` of the successful trials.
* `T.first μ i`: the first ring for the trial `i` at the main mark `μ`.
* `T.centerLine`: a ring with the marks of `S`. Its candidates are the centers of the first squares. Its
  inward coordinate `v` is constant along the lines through the lateral openings.
* `T.ch j p`: the chamber of a site. The chambers are the strips between the lines `v = (i - k₁) u₁`,
  numbered from the outside to the inside. The sectors are the arcs of `S`.
* `T.lev j p`: the level of the chamber, from `-50` outside to `50` inside.

**The Hamiltonians.** A success assignment `τ : T.Success q cap` contains, for every main mark, the index of
the successful trial and the openings and fields of its first ring.
* `T.ham τ H B`: the Hamiltonian after the trials. It has the terms `T.Kept τ` of the interaction, the
  operators `B μ i` for the unsuccessful trials, and the fields of the first rings.
* `T.outHam τ H`: the terms of `T.ham` that meet levels below `-1`.
* `T.mainFld j a`: the sites for the separate field of the main ring on the arc `a`.

**Sites on the lines.** On the faces right and top of the main ring the tangential coordinate of the lateral
faces of a first square is `-v`, on the other two faces it is `v`. A site on a mark line belongs to the arc
with the larger tangential coordinate. So on the faces right and top a site with `v = (i - k₁) u₁` must
belong to the chamber outside of this line, and on the other faces to the one inside. This is the purpose of
`T.tie`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### The lengths -/

/-- **A main ring with first squares at its marks.** The virtual disk `S` has the marks and the closed curves
of the main ring, and its openings are those in the middle of the outward faces of the first squares. -/
structure TwoRings {L ρ₀ : ℕ} (G : Scales L ρ₀) where
  /-- The virtual disk. -/
  S : DiskData G
  /-- A face of a first square has `2 k₁ + 1` marks. -/
  k₁ : ℕ
  /-- The spacing of the marks of a first square. -/
  u₁ : ℕ
  /-- The number of candidates at a mark of a first square. -/
  N₁ : ℕ
  /-- The largest half height of a first ring. -/
  h₁ : ℕ
  /-- The number of trials at a main mark. -/
  Nt : ℕ
  /-- The spacing of the trials at a main mark in units of `S.g`. -/
  V₀ : ℕ
  one_le_N₁ : 1 ≤ N₁
  ten_le_Nt : 10 ≤ Nt
  le_k₁ : 1000 ≤ k₁
  /-- The half height of `S` is the total displacement of the openings of a first square. -/
  hmax_eq : S.hmax = N₁ * S.g
  N_eq : S.N = (Nt - 1) * V₀ + N₁
  w_le_h₁ : S.w ≤ h₁
  scale_g₁ : 10000 * (S.w + h₁ + S.r₀ + S.s) ≤ S.g
  scale_u₁ : 10 ^ 5 * (N₁ * S.g) ≤ u₁
  scale_V : 10 ^ 5 * ((k₁ + 20) * u₁) ≤ V₀ * S.g
  scale_Nt : 10 ^ 4 * (Nt * (V₀ * S.g)) ≤ S.u
  /-- The marks of `S` are not close to the corners. -/
  pos_le' : ∀ f k, (S.pos f k).natAbs + 11 * S.u ≤ S.r

namespace TwoRings
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} (T : TwoRings G)

/-- The number of marks on a face of a first square. -/
def K₁ : ℕ := 2 * T.k₁ + 1

/-- The radius of the first squares. -/
def r₁ : ℕ := (T.k₁ + 20) * T.u₁

/-- The region of a trial is a square of radius `r₁ + D₂`. -/
def D₂ : ℕ := T.r₁ / 10 ^ 4

/-- The spacing of the trials at a main mark. -/
def V : ℕ := T.V₀ * T.S.g

/-- The number of chambers in a sector. -/
def numCh : ℕ := T.K₁ + 1

/-- The positions of the marks of the first squares, on every face. -/
def pos₁ (j : Fin T.K₁) : ℤ := ((j : ℤ) - T.k₁) * T.u₁

/-- The mark in the middle of a face of a first square. -/
def mid : Fin T.K₁ := ⟨T.k₁, by unfold K₁; omega⟩

theorem pos₁_mid : T.pos₁ T.mid = 0 := by simp [pos₁, mid]

/-- **All lengths in one statement.** It does not contain the bound for the spacing `g` in `RingData.scales`.
-/
theorem lengths : 1 ≤ T.S.w ∧ T.S.w ≤ T.h₁ ∧ 10000 * (T.S.w + T.h₁ + T.S.r₀ + T.S.s) ≤ T.S.g ∧
    T.S.g ≤ T.N₁ * T.S.g ∧ 10 ^ 5 * (T.N₁ * T.S.g) ≤ T.u₁ ∧ 1000 * T.u₁ ≤ T.r₁ ∧
    T.r₁ = T.k₁ * T.u₁ + 20 * T.u₁ ∧ 10 ^ 5 * T.r₁ ≤ T.V ∧ 10 * T.V ≤ T.Nt * T.V ∧
    10 ^ 4 * (T.Nt * T.V) ≤ T.S.u ∧ 1000 * T.S.u ≤ T.S.r ∧ 16 * T.S.r ≤ L ∧
    T.S.N * T.S.g + T.V = T.Nt * T.V + T.N₁ * T.S.g ∧ 10 ^ 4 * T.D₂ ≤ T.r₁ := by
  have h₁ : T.S.g ≤ T.N₁ * T.S.g := Nat.le_mul_of_pos_left _ T.one_le_N₁
  have h₂ : T.r₁ = T.k₁ * T.u₁ + 20 * T.u₁ := add_mul _ _ _
  have h₃ : 1000 * T.u₁ ≤ T.k₁ * T.u₁ := Nat.mul_le_mul_right _ T.le_k₁
  have h₄ : 10 * T.V ≤ T.Nt * T.V := Nat.mul_le_mul_right _ T.ten_le_Nt
  have h₅ : T.S.N * T.S.g + T.V = T.Nt * T.V + T.N₁ * T.S.g := by
    obtain ⟨n, hn⟩ : ∃ n, T.Nt = n + 1 := ⟨T.Nt - 1, by have := T.ten_le_Nt; omega⟩
    rw [T.N_eq, hn, Nat.add_sub_cancel, V]
    ring
  have h₆ : 10 ^ 4 * T.D₂ ≤ T.r₁ := Nat.mul_div_le _ _
  exact ⟨T.S.one_le_w, T.w_le_h₁, T.scale_g₁, h₁, T.scale_u₁, by omega, h₂, T.scale_V, h₄, T.scale_Nt,
    T.S.scale_r, T.S.scale_L, h₅, h₆⟩

/-! ### The center line and the first rings -/

/-- **The center line of the main ring.** A ring with the center and the marks of `S`. Its candidates at a
mark are the centers of the first squares, and its openings have the size of the regions of the trials. -/
def centerLine : RingData L where
  c := T.S.c
  r := T.S.r - T.r₁
  K := T.S.K
  N := T.Nt
  g := T.V
  w := T.r₁ + T.D₂
  hmax := T.r₁ + T.D₂
  u := T.S.u
  r₀ := T.S.r₀
  s := T.S.s
  pos := T.S.pos
  one_le_K := T.S.one_le_K
  one_le_N := by have := T.ten_le_Nt; omega
  one_le_w := by have := T.lengths; omega
  w_le := le_rfl
  scale_g := by have := T.lengths; omega
  scale_u := by have := T.lengths; omega
  scale_r := by have := T.lengths; have := T.S.scale_D_r; have := T.S.scale_D; have := T.S.scale_D₁; omega
  scale_L := by have := T.lengths; omega
  pos_le f k := by have := T.lengths; have := T.pos_le' f k; omega
  gap := T.S.gap
  gap_le := T.S.gap_le
  fst_le f k h := by have := T.lengths; have := T.S.fst_le f k h; omega
  le_lst f k h := by have := T.lengths; have := T.S.le_lst f k h; omega

/-- **The first ring** for the trial `i` at the main mark `μ`. The center of its square lies at the depth
`(Nt - 1 - i) V + r₁` below the mark, so its outward face has the depth `(Nt - 1 - i) V`. -/
def first (μ : T.S.Mark) (i : Fin T.Nt) : RingData L where
  c := T.centerLine.ctr μ i
  r := T.r₁
  K := T.K₁
  N := T.N₁
  g := T.S.g
  w := T.S.w
  hmax := T.h₁
  u := T.u₁
  r₀ := T.S.r₀
  s := T.S.s
  pos _ j := T.pos₁ j
  one_le_K := Nat.succ_le_succ (Nat.zero_le _)
  one_le_N := T.one_le_N₁
  one_le_w := T.S.one_le_w
  w_le := T.w_le_h₁
  scale_g := by have := T.lengths; omega
  scale_u := by have := T.lengths; omega
  scale_r := by have := T.lengths; omega
  scale_L := by have := T.lengths; omega
  pos_le _ j := by
    have h₀ := T.lengths
    have h₁ : ((j : ℤ) - T.k₁).natAbs ≤ T.k₁ := by have := j.isLt; unfold K₁ at this; omega
    have h₂ : (T.pos₁ j).natAbs ≤ T.k₁ * T.u₁ := by
      rw [pos₁, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ h₁
    omega
  gap _ i j h := by
    have h₁ : (i : ℤ) + 1 ≤ j := by exact_mod_cast h
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg T.u₁)
    simp only [pos₁, sub_mul, add_mul, one_mul] at h₂ ⊢
    omega
  gap_le _ i j h := by
    simp only [pos₁, h, sub_mul]
    push_cast
    rw [add_mul, one_mul]
    omega
  fst_le _ i h := by
    have h₀ := T.lengths
    simp only [pos₁, h, sub_mul]
    push_cast
    omega
  le_lst _ i h := by
    have h₀ := T.lengths
    have h₁ : (i : ℕ) = 2 * T.k₁ := by unfold K₁ at h; omega
    simp only [pos₁, h₁, sub_mul]
    push_cast
    rw [mul_assoc]
    omega

/-- **The center of a first square** in the coordinates of `S`. -/
theorem first_center (μ : T.S.Mark) (i : Fin T.Nt) : (T.first μ i).c =
    T.S.site μ.1 ((T.S.r : ℤ) - ((T.Nt - 1 - i) * T.V : ℕ) - T.r₁) (T.S.pos μ.1 μ.2) := by
  have h₀ := T.lengths
  have h₁ : ((T.S.r - T.r₁ : ℕ) : ℤ) - ((T.Nt - 1 - i) * T.V : ℕ) =
      (T.S.r : ℤ) - ((T.Nt - 1 - i) * T.V : ℕ) - T.r₁ := by omega
  rw [← h₁]
  rfl

/-- **The candidate of `S` for a trial and a candidate of the first ring**: the opening in the middle of the
outward face of the first square for the trial `i`, with the candidate `n`. -/
def cand (i : Fin T.Nt) (n : Fin T.N₁) : Fin T.S.N :=
  ⟨T.S.N - 1 - ((T.Nt - 1 - i) * T.V₀ + (T.N₁ - 1 - n)), by have := T.S.one_le_N; omega⟩

/-- **The depth of the candidate** is the depth of the first square plus the depth of the opening in its
outward face. -/
theorem dep_cand (μ : T.S.Mark) (i : Fin T.Nt) (n : Fin T.N₁) :
    T.S.dep (T.cand i n) = (T.Nt - 1 - i) * T.V + (T.first μ i).dep n := by
  have h₁ : (T.Nt - 1 - i) * T.V₀ ≤ (T.Nt - 1) * T.V₀ := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h₂ : T.S.N - 1 - (T.S.N - 1 - ((T.Nt - 1 - i) * T.V₀ + (T.N₁ - 1 - n))) =
      (T.Nt - 1 - i) * T.V₀ + (T.N₁ - 1 - n) := by
    have := T.N_eq
    have := T.one_le_N₁
    omega
  change (T.S.N - 1 - (T.S.N - 1 - ((T.Nt - 1 - i) * T.V₀ + (T.N₁ - 1 - n)))) * T.S.g =
    (T.Nt - 1 - i) * (T.V₀ * T.S.g) + (T.N₁ - 1 - n) * T.S.g
  rw [h₂]
  ring

/-! ### Chambers and levels -/

section Chambers
variable (j : T.centerLine.Choice)

/-- The shift for the sites on the lines. It is `1/2` on the faces right and top of the main ring, and zero
on the other two faces. -/
def tie (p : Site L) : ℝ := if 0 < T.S.X p + T.S.Y p then 1 / 2 else 0

/-- **The chamber of a site**: the number of lines `v = (i - k₁) u₁` on its outer side. The chamber `0`
contains the outside of the main ring, and the chamber `K₁` contains its interior. -/
def ch (p : Site L) : ℕ := #{i : Fin T.K₁ | (T.pos₁ i : ℝ) + T.tie p ≤ T.centerLine.v j p}

/-- **The level of a site**, `100 ((c + 1/2) / n - 1/2)` for the chamber `c` of `n` chambers. -/
def lev (p : Site L) : ℝ := 100 * (((T.ch j p : ℝ) + 1 / 2) / T.numCh - 1 / 2)

end Chambers

section Sites
variable [NeZero L] (j : T.centerLine.Choice)

/-- The region of the trial `i` at the main mark `μ`. Its terms are deleted if the trial fails. -/
def trialDisk (μ : T.S.Mark) (i : Fin T.Nt) : Finset (Site L) := {p | (T.first μ i).rho p ≤ T.r₁ + T.D₂}

/-- The sites on which the operator of an unsuccessful trial acts. -/
def collar (μ : T.S.Mark) (i : Fin T.Nt) : Finset (Site L) :=
  {p | T.r₁ + T.D₂ < (T.first μ i).rho p ∧ (T.first μ i).rho p ≤ 2 * T.r₁}

/-- **The sites in use**: the disk without the insides of the successful first squares. -/
def dom : Finset (Site L) := {p ∈ T.S.disk | ∀ μ, T.r₁ ≤ (T.first μ (j μ)).rho p + 4 * (T.N₁ * T.S.g)}

/-- **The sites of the separate field of the main ring** on the arc `a`: the sites in use of this arc with
levels in `[-10, 10]`, and the room of the arc for the copies. -/
def mainFld (a : T.S.Arc) : Finset (Site L) :=
  {p ∈ T.dom j | T.S.sec p = a ∧ |T.lev j p| ≤ 10} ∪ T.S.room a

/-- The set `Z` meets the levels below `-1`. -/
def Out (Z : Finset (Site L)) : Prop := ∃ p ∈ Z, T.lev j p < -1

instance : DecidablePred (T.Out j) := fun _ => Classical.propDecidable _

end Sites

/-! ### The Hamiltonian after the trials -/

section Ham
variable [NeZero L] {q : ℕ} {cap : ℝ} {b : ℝ}

/-- **The successes at all main marks**: the index of the first successful trial, and the openings and the
fields of its first ring. -/
abbrev Success (q : ℕ) (cap : ℝ) : Type := ∀ μ : T.S.Mark, (i : Fin T.Nt) × (T.first μ i).Opening q cap

variable {T} (τ : T.Success q cap)

/-- The indices of the successful trials. -/
def Success.idx : T.centerLine.Choice := fun μ => (τ μ).1

/-- The ring of the successful first square at a main mark. -/
def Success.hole (μ : T.S.Mark) : RingData L := T.first μ (τ μ).1

/-- The openings of the successful first square at a main mark. -/
def Success.opn (μ : T.S.Mark) : (τ.hole μ).Choice := (τ μ).2.1.1

/-- The fields of the successful first square at a main mark. -/
def Success.field (μ : T.S.Mark) : (τ.hole μ).Arc → Op (Site L) q := (τ μ).2.1.2

/-- **The openings of the virtual disk**: at every main mark the opening in the middle of the outward face of
the successful first square. -/
def Success.choice : T.S.Choice := fun μ => T.cand (τ.idx μ) (τ.opn μ (μ.1, T.mid))

variable (T)

/-- **The terms that are kept.** They lie in the disk, they are terms of all successful first squares, and
they do not meet the region of an unsuccessful trial. -/
def Kept (Z : Finset (Site L)) : Prop := Z ⊆ T.S.disk ∧ (∀ μ, (τ.hole μ).IsOuter (τ.opn μ) Z) ∧
  ∀ μ, ∀ i < τ.idx μ, Disjoint Z (T.trialDisk μ i)

instance : DecidablePred (T.Kept τ) := fun _ => Classical.propDecidable _

/-- **The Hamiltonian after the trials**: the terms that are kept, the operators `B μ i` for the unsuccessful
trials, and the fields of the successful first squares. -/
def ham (H : Interaction L q ρ₀ b) (B : T.S.Mark → Fin T.Nt → Op (Site L) q) : Op (Site L) q :=
  ∑ Z with T.Kept τ Z, H.term Z + ∑ μ, ∑ i with i < τ.idx μ, B μ i - ∑ μ, ∑ a, τ.field μ a

/-- **The outside part of the Hamiltonian after the trials**: the terms and the fields that meet the levels
below `-1`. -/
def outHam (H : Interaction L q ρ₀ b) : Op (Site L) q :=
  ∑ Z with T.Kept τ Z ∧ T.Out τ.idx Z, H.term Z -
    ∑ μ, ∑ a with T.Out τ.idx ((τ.hole μ).fld (τ.opn μ) a), τ.field μ a

/-- **The operators of the unsuccessful trials**: Hermitian, on the collars of the trials, with norms at most
`β`. -/
def FailureTerms (β : ℝ) (B : T.S.Mark → Fin T.Nt → Op (Site L) q) : Prop :=
  ∀ μ i, (B μ i).IsHermitian ∧ SupportedOn (T.collar μ i) (B μ i) ∧ ‖B μ i‖ ≤ β

/-- **The separate fields of the main ring**: one Hermitian operator with norm at most `cap'` for every arc.
-/
abbrev MainFields (j : T.centerLine.Choice) (q : ℕ) (cap' : ℝ) : Type :=
  {F : T.S.Arc → Op (Site L) q // ∀ a, (F a).IsHermitian ∧ SupportedOn (T.mainFld j a) (F a) ∧ ‖F a‖ ≤ cap'}

end Ham

end TwoRings

/-! ### Construction from the lengths -/

/-- **The lengths of the two rings**, without the positions: the lengths of the virtual disk, and those of
the first squares. -/
structure TwoRingLengths {L ρ₀ : ℕ} (G : Scales L ρ₀) extends DiskLengths G where
  k₁ : ℕ
  u₁ : ℕ
  N₁ : ℕ
  h₁ : ℕ
  Nt : ℕ
  V₀ : ℕ
  one_le_N₁ : 1 ≤ N₁
  ten_le_Nt : 10 ≤ Nt
  le_k₁ : 1000 ≤ k₁
  hmax_eq : hmax = N₁ * g
  N_eq : N = (Nt - 1) * V₀ + N₁
  w_le_h₁ : w ≤ h₁
  scale_g₁ : 10000 * (w + h₁ + ρ₀ + s) ≤ g
  scale_u₁ : 10 ^ 5 * (N₁ * g) ≤ u₁
  scale_V : 10 ^ 5 * ((k₁ + 20) * u₁) ≤ V₀ * g
  scale_Nt : 10 ^ 4 * (Nt * (V₀ * g)) ≤ u

namespace TwoRingLengths
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] (ℓ : TwoRingLengths G)

/-- The marks of a disk are at distance at least `11 u` from the corners. -/
theorem natAbs_posAt_le (a : ZMod L) (k : Fin ℓ.K) : (ℓ.posAt a k).natAbs + 11 * ℓ.u ≤ ℓ.r := by
  have h₀ := ℓ.toDiskLengths.scales
  have h₁ := (ℓ.posAt_spec a k).2
  have h₂ := ℓ.mul_step_le k.isLt
  have h₃ : ℓ.ideal k = -((ℓ.r - 20 * ℓ.u : ℕ) : ℤ) + (k * ℓ.step : ℕ) := rfl
  omega

/-- **The two rings with given lengths about a corner of a cell.** The virtual disk is the disk of
`DiskLengths.disk`. -/
def rings (c : Site L) (h₁ : G.IsEdge c.1) (h₂ : G.IsEdge c.2) : TwoRings G where
  S := ℓ.toDiskLengths.disk c h₁ h₂
  k₁ := ℓ.k₁
  u₁ := ℓ.u₁
  N₁ := ℓ.N₁
  h₁ := ℓ.h₁
  Nt := ℓ.Nt
  V₀ := ℓ.V₀
  one_le_N₁ := ℓ.one_le_N₁
  ten_le_Nt := ℓ.ten_le_Nt
  le_k₁ := ℓ.le_k₁
  hmax_eq := ℓ.hmax_eq
  N_eq := ℓ.N_eq
  w_le_h₁ := ℓ.w_le_h₁
  scale_g₁ := ℓ.scale_g₁
  scale_u₁ := ℓ.scale_u₁
  scale_V := ℓ.scale_V
  scale_Nt := ℓ.scale_Nt
  pos_le' _ k := ℓ.natAbs_posAt_le _ k

end TwoRingLengths

end GibbsDepth
