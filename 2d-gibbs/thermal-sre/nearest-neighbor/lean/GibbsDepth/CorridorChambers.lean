import GibbsDepth.CorridorPressure
import GibbsDepth.MeshGeometry
import GibbsDepth.OrderOnSpins

/-!
# The corridors of the mesh as systems of chambers (Section 16.4)

A corridor `A.corr e` of the mesh joins two opened disks. The marks of the two faces at the edge `e` have
the same transverse positions, so their lines run along the whole corridor. They divide it into chambers.
This file verifies the hypotheses of the abstract comparison `corridor_pressure_le` for these chambers, and
it states the result in the form that `order_corridor` needs.

**Chambers.** There are `A.numCh` chambers, and `A.chamber e x` is the number of the chamber of the site `x`.
The first one lies at the cut line `linePos e 1`, and the last one at the cut line `linePos e 4`.
* `chamber_eq_iff`, `chPos_add`: the chambers are given by lines at distances between `u` and `2 u`.
* `numCh_bounds`, `le_numCh_of_le`: there are between `r / (11 u)` and `r / u` chambers.
* `mul_le_dist_of_chamber`: two sites with `k` chambers between them have distance at least `k u`.
* `IsEnd.chamber_eq`: every field of an opened disk lies in one chamber.
* `IsEnd.subset_lineBox`: the ordinary terms that cross a line within the distance `l < u` of a field lie
  in a set of `O((ρ₀ + 1) (l + ρ₀))` sites above the opening at the end of the line.
* `exists_store`: there is enough room for the copies in the middle of the corridor.

**The Hamiltonian.** `CorridorHam A e H` consists of openings and fields for the disks at both ends of `e`,
and of a set `F` of supports of ordinary terms. Its Hamiltonian `T.K` is the sum of the terms in `F` minus the
fields in the corridor. The set `F` is arbitrary, up to two conditions: the terms lie in the corridor, and
inside the closed curve of an opened disk they are terms of this opened disk.
* `CorridorHam.corridorTerms`: the hypotheses `CorridorTerms`, with the clearance constant `8 ρ₀ + 4`.

**The comparison.** `A.terminals e k` consists of the first `k` and the last `k` chambers. For a pair `θ` of
separate fields, `T.withFields θ` consists of the terms of `T.K` that meet the levels below `-1`, minus one
field on each arm.
* `CorridorHam.pressureComparison`, `exists_corridor_comparison`: Eq. (398) as a `PressureComparison` from
  the family `T.withFields` to `T.K`, with the error `M⁻ᵃ`.
* `CorridorHam.onTwoArms`, `CorridorHam.onTwoArms_swap`: the Hamiltonians `T.withFields θ` act on two arms.
* `CorridorHam.withFields_sub_K`, `CorridorHam.supportedOn_withFields_sub_K`: the difference of
  `T.withFields θ` and `T.K` acts on `A.middle e`. By `middle_spec` these sites are at distance at least
  `r / 100` from both cut lines, and they do not lie in the outer eighths of the chambers.
* `CorridorHam.sum_norm_op_le`, `card_corr_le`: bounds for the sizes.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Levels of chambers -/

namespace CorridorChambers

/-- The levels as conditions on the transverse coordinate. -/
theorem le_chamberLevel_iff {n c : ℕ} (hn : 0 < n) (s : ℝ) : s ≤ chamberLevel n c ↔
    (s / 200 + 1 / 4) * n ≤ (c : ℝ) + 1 / 2 ∧ (c : ℝ) + 1 / 2 ≤ (3 / 4 - s / 200) * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : s ≤ chamberLevel n c ↔
      s / 200 + 1 / 4 ≤ min (((c : ℝ) + 1 / 2) / n) (1 - ((c : ℝ) + 1 / 2) / n) := by
    rw [chamberLevel]
    constructor <;> intro h <;> linarith
  have h₂ : s / 200 + 1 / 4 ≤ 1 - ((c : ℝ) + 1 / 2) / n ↔ ((c : ℝ) + 1 / 2) / n ≤ 3 / 4 - s / 200 := by
    constructor <;> intro h <;> linarith
  rw [h₁, le_min_iff, h₂, le_div_iff₀ hn', div_le_iff₀ hn']

theorem lt_chamberLevel_iff {n c : ℕ} (hn : 0 < n) (s : ℝ) : s < chamberLevel n c ↔
    (s / 200 + 1 / 4) * n < (c : ℝ) + 1 / 2 ∧ (c : ℝ) + 1 / 2 < (3 / 4 - s / 200) * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : s < chamberLevel n c ↔
      s / 200 + 1 / 4 < min (((c : ℝ) + 1 / 2) / n) (1 - ((c : ℝ) + 1 / 2) / n) := by
    rw [chamberLevel]
    constructor <;> intro h <;> linarith
  have h₂ : s / 200 + 1 / 4 < 1 - ((c : ℝ) + 1 / 2) / n ↔ ((c : ℝ) + 1 / 2) / n < 3 / 4 - s / 200 := by
    constructor <;> intro h <;> linarith
  rw [h₁, lt_min_iff, h₂, lt_div_iff₀ hn', div_lt_iff₀ hn']

/-- The outer chambers have low levels. -/
theorem chamberLevel_lt_of_outer {n c k : ℕ} (hk : 8 * k ≤ n) (h : c < k ∨ n ≤ c + k) (hc : c < n) :
    chamberLevel n c < -10 := by
  by_contra h₁
  obtain ⟨h₂, h₃⟩ := (le_chamberLevel_iff (by omega) _).mp (not_lt.mp h₁)
  have h₄ : (8 : ℝ) * k ≤ n := by exact_mod_cast hk
  rcases h with h | h
  · have h₅ : (c : ℝ) + 1 ≤ k := by exact_mod_cast h
    have h₆ : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    linarith
  · have h₅ : (n : ℝ) ≤ c + k := by exact_mod_cast h
    have h₆ : (c : ℝ) + 1 ≤ n := by exact_mod_cast hc
    linarith

/-- The arms of the outer chambers. -/
theorem chamberArm_of_outer {n c k : ℕ} (hk : 8 * k ≤ n) :
    (c < k → chamberArm n c = false) ∧ (n ≤ c + k → chamberArm n c = true) := by
  constructor <;> intro h
  · exact decide_eq_false (by omega)
  · exact decide_eq_true (by omega)

/-- There are at least twice as many chambers with levels above `10` as chambers with levels in `[-6, 6]`. -/
theorem card_levels {n : ℕ} (hn : 100 ≤ n) : 2 * #{c ∈ range n | |chamberLevel n c| ≤ 6} ≤
    #{c ∈ range n | 10 < chamberLevel n c} := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : ({c ∈ range n | |chamberLevel n c| ≤ 6} : Finset ℕ) ⊆
      Icc ((22 * n - 50) / 100) ((28 * n - 50) / 100) ∪ Icc ((72 * n - 50) / 100) ((78 * n - 50) / 100) := by
    intro c hc
    obtain ⟨h₂, h₃⟩ := abs_le.mp (mem_filter.mp hc).2
    obtain ⟨h₄, h₅⟩ := (le_chamberLevel_iff (by omega) _).mp h₂
    have h₆ : 22 * n ≤ 100 * c + 50 := by
      have : (22 : ℝ) * n ≤ 100 * c + 50 := by linarith
      exact_mod_cast this
    have h₇ : 100 * c + 50 ≤ 78 * n := by
      have : (100 : ℝ) * c + 50 ≤ 78 * n := by linarith
      exact_mod_cast this
    have h₈ : 100 * c + 50 ≤ 28 * n ∨ 72 * n ≤ 100 * c + 50 := by
      by_contra h₉
      rw [not_or, not_le, not_le] at h₉
      have h₁₀ : (28 : ℝ) * n < 100 * c + 50 := by exact_mod_cast h₉.1
      have h₁₁ : (100 : ℝ) * c + 50 < 72 * n := by exact_mod_cast h₉.2
      exact absurd ((lt_chamberLevel_iff (by omega) _).mpr ⟨by linarith, by linarith⟩) (not_lt.mpr h₃)
    rw [mem_union, mem_Icc, mem_Icc]
    omega
  have h₂ : Icc (31 * n / 100) (68 * n / 100) ⊆ ({c ∈ range n | 10 < chamberLevel n c} : Finset ℕ) := by
    intro c hc
    obtain ⟨h₃, h₄⟩ := mem_Icc.mp hc
    have h₅ : 31 * n < 100 * c + 100 := by omega
    have h₆ : 100 * c ≤ 68 * n := by omega
    have h₇ : (31 : ℝ) * n < 100 * c + 100 := by exact_mod_cast h₅
    have h₈ : (100 : ℝ) * c ≤ 68 * n := by exact_mod_cast h₆
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (lt_chamberLevel_iff (by omega) _).mpr ⟨by linarith, by linarith⟩⟩
  have h₃ := (card_le_card h₁).trans (card_union_le _ _)
  have h₄ := card_le_card h₂
  rw [Nat.card_Icc, Nat.card_Icc] at h₃
  rw [Nat.card_Icc] at h₄
  omega

/-- The two arms can be exchanged. -/
theorem onTwoArms_symm {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {N Z₁ Z₂ : Finset V} {K : Op V q}
    (h : OnTwoArms N Z₁ Z₂ K) : OnTwoArms N Z₂ Z₁ K := by
  obtain ⟨A₁, A₂, K₁, K₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  exact ⟨A₂, A₁, K₂, K₁, h₂, h₁, h₃.symm, h₅, h₄, h₇, h₆, h₈.trans (add_comm _ _)⟩

end CorridorChambers

/-! ### The chambers of a corridor -/

namespace MeshData
open RingData DiskData RingGeometry Assembly CorridorChambers

section Defs
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} (A : MeshData G)

/-- **The number of chambers of a corridor**, the number of steps from the mark of the first cut line to the
mark of the second one. It is the same for all edges. -/
def numCh : ℕ := (A.labAt 4 : ℕ) - A.labAt 1

/-- The mark between the chambers `c - 1` and `c`. The marks `0` and `numCh` are those of the cut lines. -/
def chMark (c : ℕ) : Fin A.K := ⟨min (A.labAt 1 + c) (A.K - 1), by have := (A.labAt 1).isLt; omega⟩

variable [NeZero L]

/-- The position of the line between the chambers `c - 1` and `c`. -/
def chPos (e : Edg A.n) (c : ℕ) : ℤ := A.posAt (A.start (tra e.2 e.1)) (A.chMark c)

/-- **The chamber of a site**, the number of mark lines between the first cut line and the site. -/
def chamber (e : Edg A.n) (x : Site L) : ℕ :=
  #{k : Fin A.K | A.labAt 1 < k ∧ A.posAt (A.start (tra e.2 e.1)) k ≤ A.tr e x}

/-- The face `f` of the disk at `v` belongs to the edge `e`. The marks and the tangential coordinate of this
face are those of the edge, and the sites of the corridor have normal coordinates at least `r - 4 N g`. -/
structure IsEnd (e : Edg A.n) (v : Vtx A.n) (f : Fin 4) : Prop where
  pos_eq : (A.dsk v).pos f = A.posAt (A.start (tra e.2 e.1))
  tan_eq : ∀ p, (A.dsk v).tan f p = A.tr e p
  le_nrm : ∀ p ∈ A.corr e, (A.r : ℤ) ≤ (A.dsk v).nrm f p + 4 * (A.N * A.g : ℕ)

/-- The mark of a disk at one of the ends at which the line between the chambers `c - 1` and `c` starts. -/
def endMark (v : Vtx A.n) (f : Fin 4) (c : ℕ) : (A.dsk v).Mark := (f, A.chMark c)

end Defs

section Chambers
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {e : Edg A.n} {v : Vtx A.n} {f : Fin 4}
  {x y : Site L} {c k : ℕ}

theorem isEnd_fst (e : Edg A.n) : A.IsEnd e e.1 (out e.2) where
  pos_eq := pos_fst e
  tan_eq p := (coords_fst e p).2
  le_nrm p hp := by
    obtain ⟨h₁, h₂, h₃⟩ := tr_le_of_mem (mem_union_left _ hp)
    rw [(coords_fst e p).1]
    exact (lg_of_notMem h₁ (by omega) h₃).1

theorem isEnd_tip (e : Edg A.n) : A.IsEnd e (tip e) (inn e.2) where
  pos_eq := pos_tip e
  tan_eq p := (coords_tip e p).2
  le_nrm p hp := by
    obtain ⟨h₁, h₂, h₃⟩ := tr_le_of_mem (mem_union_left _ hp)
    rw [(coords_tip e p).1]
    exact (lg_of_notMem h₁ (by omega) h₃).2

theorem labAt_lt (A : MeshData G) : (A.labAt 1 : ℕ) < A.labAt 4 :=
  Fin.lt_def.mp ((A.dsk 0).lab_strictMono 0 (by decide : (1 : Fin 6) < 4))

theorem chMark_val (hc : c ≤ A.numCh) : (A.chMark c : ℕ) = A.labAt 1 + c := by
  have h₁ := (A.labAt 4).isLt
  have h₂ := A.labAt_lt
  rw [numCh] at hc
  exact min_eq_left (by omega)

theorem chPos_zero (e : Edg A.n) : A.chPos e 0 = A.linePos e 1 :=
  congrArg (A.posAt _) (Fin.ext (chMark_val (Nat.zero_le _)))

theorem chPos_numCh (e : Edg A.n) : A.chPos e A.numCh = A.linePos e 4 := by
  refine congrArg (A.posAt _) (Fin.ext ((chMark_val le_rfl).trans ?_))
  have := A.labAt_lt
  rw [numCh]
  omega

/-- The widths of the chambers lie between `u` and `2 u`. -/
theorem chPos_add (e : Edg A.n) (h : c + k ≤ A.numCh) :
    A.chPos e c + A.u * k ≤ A.chPos e (c + k) ∧ A.chPos e (c + k) ≤ A.chPos e c + 2 * A.u * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    have e₁ := chMark_val (A := A) (c := c + k) (by omega)
    have e₂ := chMark_val (A := A) (c := c + (k + 1)) h
    have h₃ : A.chPos e (c + k) + A.u ≤ A.chPos e (c + (k + 1)) :=
      A.posAt_gap _ (Fin.lt_def.mpr (by omega))
    have h₄ : A.chPos e (c + (k + 1)) ≤ A.chPos e (c + k) + 2 * A.u := A.posAt_gap_le _ (by omega)
    push_cast
    constructor <;> linarith

/-- **The number of chambers** lies between `r / (11 u)` and `r / u`. In particular it is large. -/
theorem numCh_bounds (A : MeshData G) :
    A.r ≤ 11 * (A.u * A.numCh) ∧ A.u * A.numCh ≤ A.r ∧ 10 ^ 10 ≤ A.numCh := by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨h₁, h₂⟩ := chPos_add (A := A) (0, false) (c := 0) (k := A.numCh) (by omega)
  rw [Nat.zero_add, chPos_zero, chPos_numCh] at h₁ h₂
  have l₁ := linePos_near (A := A) (0, false) 1
  have l₄ := linePos_near (A := A) (0, false) 4
  simp only [lineTarget, Matrix.cons_val] at l₁ l₄
  have h₃ : (2 * A.u * A.numCh : ℤ) = 2 * (A.u * A.numCh : ℕ) := by push_cast; ring
  have h₃' : (A.u * A.numCh : ℤ) = (A.u * A.numCh : ℕ) := by push_cast; ring
  rw [h₃] at h₂
  rw [h₃'] at h₁
  have h₄ : A.r ≤ 11 * (A.u * A.numCh) := by omega
  refine ⟨h₄, by omega, ?_⟩
  by_contra h₅
  have h₆ : A.u * A.numCh ≤ A.u * 10 ^ 10 := Nat.mul_le_mul_left _ (by omega)
  omega

/-- A lower bound for the number of chambers in terms of the lengths. -/
theorem le_numCh_of_le (A : MeshData G) {t : ℝ} (h : 11 * t * A.u ≤ A.r) : t ≤ A.numCh := by
  have h₀ := A.toDiskLengths.scales
  have h₁ : (A.r : ℝ) ≤ 11 * (A.u * A.numCh) := by exact_mod_cast A.numCh_bounds.1
  have h₂ : (0 : ℝ) < A.u := by exact_mod_cast (by omega : 0 < A.u)
  exact le_of_mul_le_mul_right (by linarith : t * A.u ≤ A.numCh * A.u) h₂

/-- The number of marks before a site beyond the first cut line. -/
theorem IsEnd.cnt_eq (h : A.IsEnd e v f) (hx : A.linePos e 1 ≤ A.tr e x) :
    (A.dsk v).cnt f (A.tr e x) = A.labAt 1 + A.chamber e x + 1 := by
  have hx : A.posAt (A.start (tra e.2 e.1)) (A.labAt 1) ≤ A.tr e x := hx
  have h₁ : ({k | A.posAt (A.start (tra e.2 e.1)) k ≤ A.tr e x} : Finset (Fin A.K)) = Iic (A.labAt 1) ∪
      ({k | A.labAt 1 < k ∧ A.posAt (A.start (tra e.2 e.1)) k ≤ A.tr e x} : Finset (Fin A.K)) := by
    ext k
    rw [mem_filter_univ, mem_union, mem_Iic, mem_filter_univ]
    constructor
    · intro h₂
      rcases le_or_gt k (A.labAt 1) with h₃ | h₃
      exacts [.inl h₃, .inr ⟨h₃, h₂⟩]
    · rintro (h₂ | h₂)
      · rcases h₂.eq_or_lt with rfl | h₃
        · exact hx
        · have h₄ := A.posAt_gap (A.start (tra e.2 e.1)) h₃
          omega
      · exact h₂.2
  have h₂ : (A.dsk v).cnt f (A.tr e x) =
      #({k | A.posAt (A.start (tra e.2 e.1)) k ≤ A.tr e x} : Finset (Fin A.K)) := by
    rw [cnt, h.pos_eq]
    rfl
  rw [h₂, h₁, card_union_of_disjoint (disjoint_left.mpr fun k h₂ h₃ =>
    absurd (mem_Iic.mp h₂) (not_le.mpr ((mem_filter_univ k).mp h₃).1)), Fin.card_Iic, chamber]
  omega

theorem le_chamber_iff (hx : A.linePos e 1 ≤ A.tr e x) (hc : c ≤ A.numCh) :
    c ≤ A.chamber e x ↔ A.chPos e c ≤ A.tr e x := by
  have h := isEnd_fst (A := A) e
  have h₁ := pos_le_iff (R := (A.dsk e.1).toRingData) (f := out e.2) (t := A.tr e x) (A.chMark c)
  rw [h.cnt_eq hx, h.pos_eq, chMark_val hc] at h₁
  rw [chPos, h₁]
  omega

/-- **The chamber of a site of the corridor** is given by the mark lines on both sides of it. -/
theorem chamber_spec (hx : x ∈ A.corr e) : A.chamber e x < A.numCh ∧
    A.chPos e (A.chamber e x) ≤ A.tr e x ∧ A.tr e x < A.chPos e (A.chamber e x + 1) := by
  obtain ⟨-, ⟨h₁, h₂⟩, -⟩ := mem_corr.mp hx
  have h₃ : A.chamber e x < A.numCh := by
    by_contra h
    have := (le_chamber_iff h₁ le_rfl).mp (not_lt.mp h)
    rw [chPos_numCh] at this
    omega
  exact ⟨h₃, (le_chamber_iff h₁ h₃.le).mp le_rfl, not_le.mp fun h =>
    absurd ((le_chamber_iff h₁ h₃).mpr h) (by omega)⟩

theorem chamber_eq_iff (hx : x ∈ A.corr e) (hc : c < A.numCh) :
    A.chamber e x = c ↔ A.chPos e c ≤ A.tr e x ∧ A.tr e x < A.chPos e (c + 1) := by
  obtain ⟨-, ⟨h₁, h₂⟩, -⟩ := mem_corr.mp hx
  have h₃ := le_chamber_iff h₁ hc.le
  have h₄ := le_chamber_iff h₁ (Nat.succ_le_of_lt hc)
  rw [← h₃, ← not_le, ← h₄]
  omega

/-- **Chambers and distances.** If there are `k` chambers between two sites, their distance is at least
`k u`. -/
theorem mul_le_dist_of_chamber (hx : x ∈ A.corr e) (hy : y ∈ A.corr e)
    (h : A.chamber e x + k + 1 ≤ A.chamber e y ∨ A.chamber e y + k + 1 ≤ A.chamber e x) :
    A.u * k ≤ Site.dist x y := by
  have key : ∀ {x y}, x ∈ A.corr e → y ∈ A.corr e → A.chamber e x + k + 1 ≤ A.chamber e y →
      A.u * k ≤ Site.dist x y := fun {x y} hx hy h => by
    have h₀ := A.toDiskLengths.scales
    obtain ⟨-, t₁, -⟩ := tr_le_of_mem (mem_union_left _ hx)
    obtain ⟨-, t₂, -⟩ := tr_le_of_mem (mem_union_left _ hy)
    obtain ⟨-, -, h₁⟩ := chamber_spec hx
    obtain ⟨h₂, h₃, -⟩ := chamber_spec hy
    have h₄ := (chPos_add e (c := A.chamber e x + 1) (k := A.chamber e y - (A.chamber e x + 1)) (by omega)).1
    rw [Nat.add_sub_of_le (by omega)] at h₄
    have h₅ : A.u * k ≤ A.u * (A.chamber e y - (A.chamber e x + 1)) := Nat.mul_le_mul_left _ (by omega)
    have h₆ : ((A.u * k : ℕ) : ℤ) ≤ (A.u : ℤ) * (A.chamber e y - (A.chamber e x + 1) : ℕ) := by
      exact_mod_cast h₅
    have h₇ : cyc (tra e.2 x - tra e.2 y) = (A.tr e x - A.tr e y).natAbs :=
      cyc_sub_eq_displ (c := A.start (tra e.2 e.1))
        (by change 2 * (A.tr e x - A.tr e y).natAbs < L; omega)
    rw [dist_eq e.2]
    omega
  rcases h with h | h
  · exact key hx hy h
  · rw [Site.dist_comm]
    exact key hy hx h

end Chambers

/-! ### The disks at the ends of a corridor -/

section Ends
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {e : Edg A.n} {v : Vtx A.n} {f : Fin 4}
  {σ : (A.dsk v).Choice} {a : (A.dsk v).Arc} {p q x y : Site L} {j l : ℕ} {Z : Finset (Site L)}

/-- The arc of a site of the corridor in a disk at one of the ends. -/
theorem IsEnd.sec_eq (h : A.IsEnd e v f) (hx : x ∈ A.corr e) :
    (A.dsk v).sec x = (A.dsk v).arcOf f (A.labAt 1 + A.chamber e x + 1) := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := h.le_nrm x hx
  have h₂ := RingData.sec_eq (R := (A.dsk v).toRingData) (f := f) (p := x)
    (by change (A.r : ℤ) < (A.dsk v).nrm f x + 10 * A.u; omega)
  rw [h₂, h.tan_eq, h.cnt_eq (mem_corr.mp hx).2.1.1]

/-- **Every field lies in one chamber.** -/
theorem IsEnd.chamber_eq (h : A.IsEnd e v f) (hx : x ∈ A.corr e) (hy : y ∈ A.corr e)
    (hxa : x ∈ (A.dsk v).fld σ a) (hya : y ∈ (A.dsk v).fld σ a) : A.chamber e x = A.chamber e y := by
  have h₁ := (sec_of_mem_fld hxa).trans (sec_of_mem_fld hya).symm
  have h₂ := (chamber_spec hx).1
  have h₃ := (chamber_spec hy).1
  have h₄ : (A.labAt 4 : ℕ) < (A.dsk v).K := (A.labAt 4).isLt
  rw [numCh] at h₂ h₃
  rw [h.sec_eq hx, h.sec_eq hy, arcOf_of_lt (by omega) (by omega), arcOf_of_lt (by omega) (by omega),
    Sum.inl.injEq, Prod.mk.injEq] at h₁
  have h₅ := congrArg Fin.val h₁.2
  dsimp only at h₅
  omega

/-- A set that meets the chambers `j` and `j + 1` crosses the line of the mark between them. -/
theorem IsEnd.crosses (h : A.IsEnd e v f) (hZ : Z ⊆ A.corr e) (hp : p ∈ Z) (hq : q ∈ Z)
    (h₁ : A.chamber e p = j) (h₂ : A.chamber e q = j + 1) :
    (A.dsk v).Crosses (A.endMark v f (j + 1)) Z := by
  have h₀ := A.toDiskLengths.scales
  have h₃ : (A.dsk v).pos f (A.chMark (j + 1)) = A.chPos e (j + 1) := by rw [h.pos_eq]; rfl
  have h₄ : ∀ z ∈ Z, 0 < (A.dsk v).nrm f z := fun z hz => by have := h.le_nrm z (hZ hz); omega
  refine ⟨⟨p, hp, h₄ p hp, ?_⟩, q, hq, h₄ q hq, ?_⟩
  · change (A.dsk v).tan f p < (A.dsk v).pos f (A.chMark (j + 1))
    rw [h₃, h.tan_eq, ← h₁]
    exact (chamber_spec (hZ hp)).2.2
  · change (A.dsk v).pos f (A.chMark (j + 1)) ≤ (A.dsk v).tan f q
    rw [h₃, h.tan_eq, ← h₂]
    exact (chamber_spec (hZ hq)).2.1

/-- **Crossing terms near the fields.** Let `Z` be the support of an ordinary term in the corridor. In the
disk at one end it is disjoint from the box `cbox`, or it is a term of the opened disk. If `Z` meets the
chambers `j` and `j + 1` and comes within `l < u` of a field of this disk, then it lies above the opening of
the mark between the two chambers, at a height of at most `2 l + ρ₀`. -/
theorem IsEnd.subset_lineBox (h : A.IsEnd e v f) (hZ : DiamLE Z ρ₀) (hZc : Z ⊆ A.corr e)
    (ho : Disjoint Z (A.dsk v).cbox ∨ (A.dsk v).IsOuter σ Z) (hp : p ∈ Z) (hq : q ∈ Z)
    (h₁ : A.chamber e p = j) (h₂ : A.chamber e q = j + 1) (hx : x ∈ Z) (hy : y ∈ (A.dsk v).fld σ a)
    (hl : l < A.u) (hxy : Site.dist x y ≤ l) : Z ⊆ (A.dsk v).lineBox σ (A.endMark v f (j + 1)) l := by
  have h₀ := (A.dsk v).lengths
  have hu : (A.dsk v).u = A.u := rfl
  have hr : (A.dsk v).r₀ = ρ₀ := rfl
  -- the sites outside the curve `c` are far from the fields
  have hxc : x ∈ (A.dsk v).cbox := by
    by_contra hxc
    have h₃ := dist_fld_of_notMem_cbox (fld_subset σ a hy) hxc
    rw [Site.dist_comm] at h₃
    omega
  have ho := ho.resolve_left (not_disjoint_iff.mpr ⟨x, hx, hxc⟩)
  have hd : Z ⊆ (A.dsk v).disk := fun z hz => by
    have h₃ := rho_le_of_mem_cbox hxc
    have h₄ := (A.dsk v).toRingData.rho_le_add' x z
    have h₅ := (supDist_le_dist x z).trans (hZ x hx z hz)
    exact mem_disk_of_rho_lt (by omega)
  -- the heights of the sites of the term
  have hc := h.crosses hZc hp hq h₁ h₂
  have h₃ := (elev_bounds_disk hZ ho hd hc hx).1 a y hy
  intro z hz
  obtain ⟨-, h₄, h₅⟩ := elev_of_crosses_disk hZ ho hd hc hz
  refine (mem_filter_univ z).mpr ⟨h₄, h₅, ?_⟩
  have h₆ := (supDist_le_dist z x).trans (hZ z hz x hx)
  have h₇ := rho_le_two_mul hd hx
  have h₈ := rho_le_two_mul hd hz
  rw [(A.dsk v).toRingData.supDist_eq_face (A.endMark v f (j + 1)).1 (by omega)] at h₆
  rw [elev] at h₃ ⊢
  omega

end Ends

end MeshData

/-! ### Numbers of sites, and the storage for the copies -/

namespace CorridorChambers
open MeshData RingGeometry Assembly

section Sites
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {e : Edg A.n} {x y : Site L} {c : ℕ}

/-- The coordinates along the edge of the sites of the corridor. -/
def longRange (A : MeshData G) (e : Edg A.n) : Finset (ZMod L) :=
  {a | A.col a = lon e.2 e.1 ∧ (A.r : ℤ) ≤ (a - A.start (lon e.2 e.1)).valMinAbs + 4 * (A.N * A.g : ℕ) ∧
    (A.r : ℤ) ≤ -(a - A.start (lon e.2 e.1 + 1)).valMinAbs + 4 * (A.N * A.g : ℕ)}

/-- **The corridor is a rectangle.** -/
theorem mem_corr_iff_longRange : x ∈ A.corr e ↔
    lon e.2 x ∈ longRange A e ∧ A.linePos e 1 ≤ A.tr e x ∧ A.tr e x < A.linePos e 4 := by
  have h₀ := A.sizes
  constructor
  · intro hx
    obtain ⟨h₁, h₂, h₃⟩ := tr_le_of_mem (mem_union_left _ hx)
    exact ⟨(mem_filter_univ _).mpr ⟨h₁, lg_of_notMem h₁ (by omega) h₃⟩, (mem_corr.mp hx).2.1⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨h₃, h₄, h₅⟩ := (mem_filter_univ _).mp h₁
    refine mem_corr.mpr ⟨h₃, h₂, fun h₆ => ?_⟩
    obtain ⟨v, h₇⟩ := mem_removed.mp h₆
    rw [rho_dsk e.2] at h₇
    have h₈ : cyc (lon e.2 x - A.start (lon e.2 v)) + 4 * (A.N * A.g) < A.r :=
      lt_of_le_of_lt (Nat.add_le_add_right (le_max_left _ _) _) h₇
    by_cases c₁ : lon e.2 v = lon e.2 e.1
    · rw [c₁, cyc] at h₈
      omega
    by_cases c₂ : lon e.2 v = lon e.2 e.1 + 1
    · rw [c₂, cyc] at h₈
      omega
    · have := le_cyc_start h₃ c₁ c₂
      omega

/-- The site with given coordinates along and across an edge. -/
def edgeSite (A : MeshData G) (e : Edg A.n) (a : ZMod L) (t : ℤ) : Site L :=
  if e.2 then (A.start (tra e.2 e.1) + (t : ZMod L), a) else (a, A.start (tra e.2 e.1) + (t : ZMod L))

theorem edgeSite_spec (A : MeshData G) (e : Edg A.n) (a : ZMod L) {t : ℤ} (ht : 2 * t.natAbs < L) :
    lon e.2 (edgeSite A e a t) = a ∧ A.tr e (edgeSite A e a t) = t := by
  obtain ⟨v, b⟩ := e
  cases b
  · exact ⟨rfl, valMinAbs_add_sub ht⟩
  · exact ⟨rfl, valMinAbs_add_sub ht⟩

omit [NeZero L] in
/-- A site is determined by its coordinates. -/
theorem ext_edge (h₁ : lon e.2 x = lon e.2 y) (h₂ : A.tr e x = A.tr e y) : x = y := by
  have h₃ : tra e.2 x = tra e.2 y := sub_left_injective (ZMod.injective_valMinAbs h₂)
  obtain ⟨v, b⟩ := e
  cases b
  · exact Prod.ext h₁ h₃
  · exact Prod.ext h₃ h₁

/-- **The number of sites of a chamber.** -/
theorem card_chamber (A : MeshData G) (e : Edg A.n) (hc : c < A.numCh) :
    #{x ∈ A.corr e | A.chamber e x = c} =
      #(longRange A e) * (A.chPos e (c + 1) - A.chPos e c).toNat := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := chPos_add e (c := 0) (k := c) (by omega)
  have h₂ := chPos_add e (c := c + 1) (k := A.numCh - (c + 1)) (by omega)
  rw [Nat.zero_add, chPos_zero] at h₁
  rw [Nat.add_sub_of_le (by omega), chPos_numCh] at h₂
  have h₃ : (0 : ℤ) ≤ (A.u : ℤ) * c := by positivity
  have h₄ : (0 : ℤ) ≤ (A.u : ℤ) * (A.numCh - (c + 1) : ℕ) := by positivity
  have l₁ := natAbs_linePos_le e 1
  have l₄ := natAbs_linePos_le e 4
  rw [← Int.card_Ico, ← card_product]
  refine card_nbij' (fun x => (lon e.2 x, A.tr e x)) (fun z => edgeSite A e z.1 z.2) (fun x hx => ?_)
    (fun z hz => ?_) (fun x hx => ?_) fun z hz => ?_
  · obtain ⟨h₅, h₆⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨(mem_corr_iff_longRange.mp h₅).1, mem_Ico.mpr ((chamber_eq_iff h₅ hc).mp h₆)⟩
  · obtain ⟨h₅, h₆⟩ := mem_product.mp hz
    rw [mem_Ico] at h₆
    obtain ⟨h₇, h₈⟩ := edgeSite_spec A e z.1 (t := z.2) (by omega)
    have h₉ : edgeSite A e z.1 z.2 ∈ A.corr e := mem_corr_iff_longRange.mpr
      ⟨by rw [h₇]; exact h₅, by rw [h₈]; omega⟩
    exact mem_filter.mpr ⟨h₉, (chamber_eq_iff h₉ hc).mpr (by rwa [h₈])⟩
  · obtain ⟨h₅, h₆⟩ := mem_filter.mp hx
    obtain ⟨-, h₇, -⟩ := tr_le_of_mem (mem_union_left _ h₅)
    obtain ⟨h₈, h₉⟩ := edgeSite_spec A e (lon e.2 x) (t := A.tr e x) (by omega)
    exact ext_edge h₈ h₉
  · obtain ⟨h₅, h₆⟩ := mem_product.mp hz
    rw [mem_Ico] at h₆
    obtain ⟨h₇, h₈⟩ := edgeSite_spec A e z.1 (t := z.2) (by omega)
    exact Prod.ext h₇ h₈

/-- The number of sites in a set of chambers. -/
theorem card_chambers (A : MeshData G) (e : Edg A.n) (p : ℕ → Prop) [DecidablePred p] :
    #(longRange A e) * A.u * #{c ∈ range A.numCh | p c} ≤ #{x ∈ A.corr e | p (A.chamber e x)} ∧
      #{x ∈ A.corr e | p (A.chamber e x)} ≤ #(longRange A e) * A.u * (2 * #{c ∈ range A.numCh | p c}) := by
  have h₁ : #{x ∈ A.corr e | p (A.chamber e x)} =
      ∑ c ∈ range A.numCh with p c, #{x ∈ A.corr e | A.chamber e x = c} := by
    rw [card_eq_sum_card_fiberwise (f := A.chamber e) (t := {c ∈ range A.numCh | p c}) fun x hx => ?_]
    · refine sum_congr rfl fun c hc => congrArg card ?_
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨h₂, -⟩, h₃⟩; exact ⟨h₂, h₃⟩
      · rintro ⟨h₂, h₃⟩; exact ⟨⟨h₂, h₃ ▸ (mem_filter.mp hc).2⟩, h₃⟩
    · obtain ⟨h₂, h₃⟩ := mem_filter.mp (mem_coe.mp hx)
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (chamber_spec h₂).1, h₃⟩)
  have h₂ : ∀ c ∈ ({c ∈ range A.numCh | p c} : Finset ℕ), #(longRange A e) * A.u ≤
      #{x ∈ A.corr e | A.chamber e x = c} ∧ #{x ∈ A.corr e | A.chamber e x = c} ≤
        #(longRange A e) * A.u * 2 := fun c hc => by
    have h₃ := mem_range.mp (mem_filter.mp hc).1
    have h₄ := chPos_add e (c := c) (k := 1) h₃
    rw [card_chamber A e h₃, Nat.mul_assoc]
    exact ⟨Nat.mul_le_mul_left _ (by omega), Nat.mul_le_mul_left _ (by omega)⟩
  rw [h₁]
  constructor
  · rw [mul_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun c hc => (h₂ c hc).1
  · refine (sum_le_card_nsmul _ _ _ fun c hc => (h₂ c hc).2).trans_eq ?_
    rw [smul_eq_mul]
    ring

/-- **The storage for the copies exists in the middle of the corridor.** -/
theorem exists_store (A : MeshData G) (e : Edg A.n) : ∃ store : Site L → Site L,
    Set.InjOn store {x | x ∈ A.corr e ∧ |chamberLevel A.numCh (A.chamber e x)| ≤ 6} ∧
      ∀ x ∈ A.corr e, |chamberLevel A.numCh (A.chamber e x)| ≤ 6 →
        store x ∈ A.corr e ∧ 10 < chamberLevel A.numCh (A.chamber e (store x)) := by
  have hn := A.numCh_bounds.2.2
  obtain ⟨store, h₁, h₂⟩ := exists_corridorStore (D := A.corr e) (n := A.numCh) (ch := A.chamber e)
    (T := {x ∈ A.corr e | 10 < chamberLevel A.numCh (A.chamber e x)}) <| by
      refine (card_chambers A e fun c => |chamberLevel A.numCh c| ≤ 6).2.trans
        (le_trans (Nat.mul_le_mul_left _ (card_levels (by omega))) ?_)
      exact (card_chambers A e fun c => 10 < chamberLevel A.numCh c).1
  exact ⟨store, h₁, fun x h₃ h₄ => mem_filter.mp (h₂ x h₃ h₄)⟩

theorem card_longRange_le (A : MeshData G) (e : Edg A.n) : #(longRange A e) ≤ A.m + 1 := by
  have h : #(longRange A e) ≤ #(range (A.len (lon e.2 e.1))) := by
    refine card_le_card_of_injOn (fun a => (a - A.start (lon e.2 e.1)).valMinAbs.toNat) (fun a ha => ?_)
      fun a ha a' ha' h => ?_
    · have h₁ := disp_of_col ((mem_filter_univ _).mp (mem_coe.mp ha)).1
      exact mem_coe.mpr (mem_range.mpr (by dsimp only; omega))
    · have h₁ := disp_of_col ((mem_filter_univ _).mp (mem_coe.mp ha)).1
      have h₂ := disp_of_col ((mem_filter_univ _).mp (mem_coe.mp ha')).1
      dsimp only at h
      have h₃ : (a - A.start (lon e.2 e.1)).valMinAbs = (a' - A.start (lon e.2 e.1)).valMinAbs := by omega
      exact sub_left_injective (ZMod.injective_valMinAbs h₃)
  rw [card_range] at h
  exact h.trans (len_bounds _).2

/-- **The number of sites of a corridor.** -/
theorem card_corr_le (A : MeshData G) (e : Edg A.n) : #(A.corr e) ≤ A.r * A.m := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := A.sizes
  have l₁ := natAbs_linePos_le e 1
  have l₄ := natAbs_linePos_le e 4
  have h₂ : #(A.corr e) ≤ #(longRange A e ×ˢ Ico (A.linePos e 1) (A.linePos e 4)) :=
    card_le_card_of_injOn (fun x => (lon e.2 x, A.tr e x)) (fun x hx => by
      obtain ⟨h₃, h₄⟩ := mem_corr_iff_longRange.mp (mem_coe.mp hx)
      exact mem_coe.mpr (mem_product.mpr ⟨h₃, mem_Ico.mpr h₄⟩))
      fun x _ y _ h => ext_edge (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2
  rw [card_product, Int.card_Ico] at h₂
  calc #(A.corr e) ≤ (2 * A.m) * (A.r / 2) :=
        h₂.trans (Nat.mul_le_mul ((card_longRange_le A e).trans (by omega)) (by omega))
    _ = 2 * (A.r / 2) * A.m := by ring
    _ ≤ A.r * A.m := Nat.mul_le_mul_right _ (by omega)

omit [NeZero L] in
/-- The number of marks of a face. -/
theorem marks_le (A : MeshData G) : A.K ≤ A.r := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := A.step_bounds
  have h₂ : 1 ≤ A.K := Nat.succ_le_succ (Nat.zero_le _)
  have h₃ := A.mul_step_le (k := A.K - 1) (by omega)
  have h₄ : (A.K - 1) * 2 ≤ (A.K - 1) * A.step := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The terms that meet a set `B` have total norm at most `b` for each site of `B`. -/
theorem sum_norm_term_le {q : ℕ} {b : ℝ} (H : Interaction L q ρ₀ b) {s : Finset (Finset (Site L))}
    {B : Finset (Site L)} (h : ∀ Z ∈ s, (Z ∩ B).Nonempty) : ∑ Z ∈ s, ‖H.term Z‖ ≤ #B * b :=
  (sum_le_sum_of_subset_of_nonneg (fun Z hZ => mem_filter.mpr ⟨mem_univ _, h Z hZ⟩)
    fun _ _ _ => norm_nonneg _).trans (EvoAux.sum_touching_le (J := univ) (w := fun Z => ‖H.term Z‖) (S := id)
      (X := B) (b := b) (fun _ _ => norm_nonneg _) fun x _ => H.strength x)

end Sites

end CorridorChambers

/-! ### Terminals, middle, and separate fields -/

namespace MeshData
open Assembly CorridorChambers

section Regions
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] (A : MeshData G) (e : Edg A.n)

/-- The level of a site of the corridor. The cut lines have the level `-50`, the middle has the level `50`. -/
abbrev chLevel (x : Site L) : ℝ := chamberLevel A.numCh (A.chamber e x)

/-- **The terminals**: the sites of the corridor in the first `k` and in the last `k` chambers. -/
def terminals (k : ℕ) : Finset (Site L) := {x ∈ A.corr e | A.chamber e x < k ∨ A.numCh ≤ A.chamber e x + k}

/-- The sites of the corridor with levels at least `-10`. They are far from the two cut lines. They may be
close to the disks at the ends, in contrast to the sites in `midCorr`. -/
def middle : Finset (Site L) := {x ∈ A.corr e | -10 ≤ A.chLevel e x}

/-- The sites on which the copies are stored. They have levels above `10`. -/
def store : Site L → Site L := (exists_store A e).choose

/-- The sites of the separate field on the arm `i`: the sites of the arm with levels in `[-10, 10]`, and the
stored copies of its sites with levels in `[-6, 6]`. -/
def fieldSites (i : Bool) : Finset (Site L) :=
  corridorFieldSites (A.corr e) A.numCh (A.chamber e) (A.store e) i

/-- **Pairs of separate fields**: Hermitian operators on the two arms, with norms at most `cap`. -/
def SepFields (q : ℕ) (cap : ℝ) : Type :=
  {F : Bool → Op (Site L) q // ∀ i, (F i).IsHermitian ∧ ‖F i‖ ≤ cap ∧ SupportedOn (A.fieldSites e i) (F i)}

variable {A e} {x : Site L} {k : ℕ}

theorem mem_terminals : x ∈ A.terminals e k ↔
    x ∈ A.corr e ∧ (A.chamber e x < k ∨ A.numCh ≤ A.chamber e x + k) := mem_filter

theorem mem_middle : x ∈ A.middle e ↔ x ∈ A.corr e ∧ -10 ≤ A.chLevel e x := mem_filter

/-- The sites near the first cut line lie in the first chambers. -/
theorem chamber_lt_of_near (hx : x ∈ A.corr e) (hk : k ≤ A.numCh)
    (h : A.tr e x < A.linePos e 1 + A.u * k) : A.chamber e x < k := by
  by_contra h₁
  have h₂ := (le_chamber_iff (mem_corr.mp hx).2.1.1 hk).mp (not_lt.mp h₁)
  have h₃ := (chPos_add e (c := 0) (k := k) (by omega)).1
  rw [Nat.zero_add, chPos_zero] at h₃
  omega

/-- The sites near the second cut line lie in the last chambers. -/
theorem numCh_le_of_near (hx : x ∈ A.corr e) (hk : k ≤ A.numCh)
    (h : A.linePos e 4 ≤ A.tr e x + A.u * k) : A.numCh ≤ A.chamber e x + k := by
  have h₁ := (chPos_add e (c := A.numCh - k) (k := k) (by omega)).1
  rw [Nat.sub_add_cancel hk, chPos_numCh] at h₁
  have h₂ := (le_chamber_iff (mem_corr.mp hx).2.1.1 (Nat.sub_le A.numCh k)).mpr (by omega)
  omega

/-- The sites of the corridor outside the terminals are far from the cut lines. -/
theorem tr_of_notMem_terminals (hx : x ∈ A.corr e) (hk : k ≤ A.numCh) (h : x ∉ A.terminals e k) :
    A.linePos e 1 + A.u * k ≤ A.tr e x ∧ A.tr e x + A.u * k < A.linePos e 4 := by
  rw [mem_terminals, not_and, not_or] at h
  exact ⟨not_lt.mp fun h₁ => (h hx).1 (chamber_lt_of_near hx hk h₁),
    not_le.mp fun h₁ => (h hx).2 (numCh_le_of_near hx hk h₁)⟩

/-- The sites within `r / 100` of a cut line lie in the outer eighths of the chambers. -/
theorem outer_of_near (hx : x ∈ A.corr e) :
    (A.tr e x < A.linePos e 1 + (A.r / 100 : ℕ) → A.chamber e x < A.numCh / 8) ∧
      (A.linePos e 4 ≤ A.tr e x + (A.r / 100 : ℕ) → A.numCh ≤ A.chamber e x + A.numCh / 8) := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := A.numCh_bounds.1
  have h₂ : A.u * A.numCh ≤ A.u * (8 * (A.numCh / 8) + 8) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_left_comm] at h₂
  have h₃ : (A.u : ℤ) * (A.numCh / 8 : ℕ) = (A.u * (A.numCh / 8) : ℕ) := (Nat.cast_mul _ _).symm
  exact ⟨fun h => chamber_lt_of_near hx (Nat.div_le_self _ _) (by rw [h₃]; omega),
    fun h => numCh_le_of_near hx (Nat.div_le_self _ _) (by rw [h₃]; omega)⟩

/-- The terminals contain the part of the bands of the edge that lies in the corridor. -/
theorem corr_inter_band_subset (A : MeshData G) (e : Edg A.n) :
    A.corr e ∩ A.band e ⊆ A.terminals e (A.numCh / 8) := fun x hx => by
  obtain ⟨h₁, h₂⟩ := mem_inter.mp hx
  have h₀ := A.toDiskLengths.scales
  have h₃ := outer_of_near h₁
  exact mem_terminals.mpr ⟨h₁, (mem_band.mp h₂).2.1.imp (fun h => h₃.1 (by omega)) fun h => h₃.2 (by omega)⟩

/-- **The middle is far from the cut lines.** Its sites do not lie in the outer eighths of the chambers, and
their transverse distance from both cut lines is at least `r / 100`. -/
theorem middle_spec (hx : x ∈ A.middle e) :
    (A.numCh / 8 ≤ A.chamber e x ∧ A.chamber e x + A.numCh / 8 < A.numCh) ∧
      A.linePos e 1 + (A.r / 100 : ℕ) ≤ A.tr e x ∧ A.tr e x + (A.r / 100 : ℕ) < A.linePos e 4 := by
  obtain ⟨h₁, h₂⟩ := mem_middle.mp hx
  have hn := A.numCh_bounds.2.2
  obtain ⟨h₃, h₄⟩ := (le_chamberLevel_iff (by omega) _).mp h₂
  have h₅ : 2 * A.numCh ≤ 10 * A.chamber e x + 5 := by
    have : (2 : ℝ) * A.numCh ≤ 10 * A.chamber e x + 5 := by linarith
    exact_mod_cast this
  have h₆ : 10 * A.chamber e x + 5 ≤ 8 * A.numCh := by
    have : (10 : ℝ) * A.chamber e x + 5 ≤ 8 * A.numCh := by linarith
    exact_mod_cast this
  have h₇ := outer_of_near h₁
  refine ⟨by omega, not_lt.mp fun h => ?_, not_le.mp fun h => ?_⟩
  · have := h₇.1 h
    omega
  · have := h₇.2 h
    omega

theorem disjoint_terminals_middle (hk : 8 * k ≤ A.numCh) : Disjoint (A.terminals e k) (A.middle e) :=
  disjoint_left.mpr fun x hx hx' => by
    have h₁ := (middle_spec hx').1
    have h₂ := (mem_terminals.mp hx).2
    omega

theorem store_injOn (A : MeshData G) (e : Edg A.n) :
    Set.InjOn (A.store e) {x | x ∈ A.corr e ∧ |A.chLevel e x| ≤ 6} := (exists_store A e).choose_spec.1

theorem store_spec (hx : x ∈ A.corr e) (h : |A.chLevel e x| ≤ 6) :
    A.store e x ∈ A.corr e ∧ 10 < A.chLevel e (A.store e x) := (exists_store A e).choose_spec.2 x hx h

/-- **The separate fields act in the middle.** -/
theorem fieldSites_subset (A : MeshData G) (e : Edg A.n) (i : Bool) : A.fieldSites e i ⊆ A.middle e :=
  fun x hx => by
    rcases mem_union.mp hx with h | h
    · obtain ⟨h₁, -, h₂⟩ := mem_filter.mp h
      exact mem_middle.mpr ⟨h₁, (abs_le.mp h₂).1⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      obtain ⟨h₁, -, h₂⟩ := mem_filter.mp hy
      obtain ⟨h₃, h₄⟩ := store_spec h₁ h₂
      exact mem_middle.mpr ⟨h₃, by linarith⟩

end Regions

end MeshData

open Assembly

/-! ### The Hamiltonian of a corridor -/

/-- **The Hamiltonian of a corridor between two opened disks.** It has ordinary terms of the interaction `H`
and fields on the arcs of the disks at the ends `e.1` and `tip e`. The ordinary terms are those with supports
in the set `F`. Such a term lies in the corridor, and in each of the two disks it is disjoint from the box
`cbox` inside the curve `c`, or it is a term of the opened disk. There are no conditions for the sets `Z ∈ F`
with `H.term Z = 0`. -/
structure CorridorHam {L ρ₀ q : ℕ} [NeZero L] {b : ℝ} {G : Scales L ρ₀} (A : MeshData G) (e : Edg A.n)
    (H : Interaction L q ρ₀ b) where
  /-- The openings of the disk at the first end. -/
  σ₁ : (A.dsk e.1).Choice
  /-- The openings of the disk at the second end. -/
  σ₂ : (A.dsk (tip e)).Choice
  /-- The fields on the arcs of the first disk. -/
  P₁ : (A.dsk e.1).Arc → Op (Site L) q
  /-- The fields on the arcs of the second disk. -/
  P₂ : (A.dsk (tip e)).Arc → Op (Site L) q
  /-- The supports of the ordinary terms. -/
  F : Finset (Finset (Site L))
  herm₁ : ∀ a, (P₁ a).IsHermitian
  herm₂ : ∀ a, (P₂ a).IsHermitian
  supp₁ : ∀ a, SupportedOn ((A.dsk e.1).fld σ₁ a) (P₁ a)
  supp₂ : ∀ a, SupportedOn ((A.dsk (tip e)).fld σ₂ a) (P₂ a)
  inside : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ A.corr e
  opened₁ : ∀ Z ∈ F, H.term Z ≠ 0 → Disjoint Z (A.dsk e.1).cbox ∨ (A.dsk e.1).IsOuter σ₁ Z
  opened₂ : ∀ Z ∈ F, H.term Z ≠ 0 → Disjoint Z (A.dsk (tip e)).cbox ∨ (A.dsk (tip e)).IsOuter σ₂ Z

namespace CorridorHam
open MeshData RingData DiskData RingGeometry CorridorChambers

section Defs
variable {L ρ₀ q : ℕ} [NeZero L] {b : ℝ} {G : Scales L ρ₀} {A : MeshData G} {e : Edg A.n}
  {H : Interaction L q ρ₀ b} (T : CorridorHam A e H)

/-- The Hamiltonian: the ordinary terms minus the fields whose supports lie in the corridor. -/
def K : Op (Site L) q :=
  ∑ Z ∈ T.F, H.term Z - ∑ a with (A.dsk e.1).fld T.σ₁ a ⊆ A.corr e, T.P₁ a -
    ∑ a with (A.dsk (tip e)).fld T.σ₂ a ⊆ A.corr e, T.P₂ a

open Classical in
/-- The indices of the terms of `K`: the supports of the ordinary terms, and the arcs of the two disks. -/
def idx : Finset (Finset (Site L) ⊕ (A.dsk e.1).Arc ⊕ (A.dsk (tip e)).Arc) :=
  disjSum {Z ∈ T.F | H.term Z ≠ 0} (disjSum {a | (A.dsk e.1).fld T.σ₁ a ⊆ A.corr e}
    {a | (A.dsk (tip e)).fld T.σ₂ a ⊆ A.corr e})

/-- The terms of `K`. The fields have a minus sign. -/
def op : Finset (Site L) ⊕ (A.dsk e.1).Arc ⊕ (A.dsk (tip e)).Arc → Op (Site L) q :=
  Sum.elim H.term (Sum.elim (fun a => -T.P₁ a) fun a => -T.P₂ a)

/-- The supports of the terms of `K`. -/
def Sp : Finset (Site L) ⊕ (A.dsk e.1).Arc ⊕ (A.dsk (tip e)).Arc → Finset (Site L) :=
  Sum.elim id (Sum.elim ((A.dsk e.1).fld T.σ₁) ((A.dsk (tip e)).fld T.σ₂))

/-- The sites of the fields in the corridor. -/
def core : Finset (Site L) :=
  ({a | (A.dsk e.1).fld T.σ₁ a ⊆ A.corr e} : Finset (A.dsk e.1).Arc).biUnion ((A.dsk e.1).fld T.σ₁) ∪
    ({a | (A.dsk (tip e)).fld T.σ₂ a ⊆ A.corr e} : Finset (A.dsk (tip e)).Arc).biUnion
      ((A.dsk (tip e)).fld T.σ₂)

end Defs

section Terms
variable {L ρ₀ q : ℕ} [NeZero L] {b : ℝ} {G : Scales L ρ₀} {A : MeshData G} {e : Edg A.n}
  {H : Interaction L q ρ₀ b} {T : CorridorHam A e H}
  {i : Finset (Site L) ⊕ (A.dsk e.1).Arc ⊕ (A.dsk (tip e)).Arc} {Z : Finset (Site L)}

theorem inl_mem_idx : .inl Z ∈ T.idx ↔ Z ∈ T.F ∧ H.term Z ≠ 0 := by
  rw [idx, inl_mem_disjSum, mem_filter]

theorem inr_inl_mem_idx {a : (A.dsk e.1).Arc} :
    .inr (.inl a) ∈ T.idx ↔ (A.dsk e.1).fld T.σ₁ a ⊆ A.corr e := by
  rw [idx, inr_mem_disjSum, inl_mem_disjSum, mem_filter_univ]

theorem inr_inr_mem_idx {a : (A.dsk (tip e)).Arc} :
    .inr (.inr a) ∈ T.idx ↔ (A.dsk (tip e)).fld T.σ₂ a ⊆ A.corr e := by
  rw [idx, inr_mem_disjSum, inr_mem_disjSum, mem_filter_univ]

/-- A sum over the terms of `K` in explicit form. -/
theorem sum_idx {M : Type*} [AddCommMonoid M]
    (g : Finset (Site L) ⊕ (A.dsk e.1).Arc ⊕ (A.dsk (tip e)).Arc → M)
    (hg : ∀ Z, H.term Z = 0 → g (.inl Z) = 0) : ∑ i ∈ T.idx, g i = ∑ Z ∈ T.F, g (.inl Z) +
      (∑ a with (A.dsk e.1).fld T.σ₁ a ⊆ A.corr e, g (.inr (.inl a)) +
        ∑ a with (A.dsk (tip e)).fld T.σ₂ a ⊆ A.corr e, g (.inr (.inr a))) := by
  rw [idx, sum_disjSum, sum_disjSum]
  exact congrArg (· + _) (sum_filter_of_ne fun Z _ h h' => h (hg Z h'))

theorem K_eq_sum (T : CorridorHam A e H) : T.K = ∑ i ∈ T.idx, T.op i := by
  rw [sum_idx T.op fun Z h => h]
  simp only [op, Sum.elim_inl, Sum.elim_inr, sum_neg_distrib]
  rw [K]
  abel

theorem op_isHermitian (T : CorridorHam A e H)
    (i : Finset (Site L) ⊕ (A.dsk e.1).Arc ⊕ (A.dsk (tip e)).Arc) : (T.op i).IsHermitian := by
  rcases i with Z | a | a
  exacts [H.hermitian Z, (T.herm₁ a).neg, (T.herm₂ a).neg]

theorem supportedOn_op (T : CorridorHam A e H)
    (i : Finset (Site L) ⊕ (A.dsk e.1).Arc ⊕ (A.dsk (tip e)).Arc) : SupportedOn (T.Sp i) (T.op i) := by
  rcases i with Z | a | a
  exacts [H.support Z, (T.supp₁ a).neg, (T.supp₂ a).neg]

theorem Sp_subset (hi : i ∈ T.idx) : T.Sp i ⊆ A.corr e := by
  rcases i with Z | a | a
  · obtain ⟨h₁, h₂⟩ := inl_mem_idx.mp hi
    exact T.inside Z h₁ h₂
  · exact inr_inl_mem_idx.mp hi
  · exact inr_inr_mem_idx.mp hi

theorem K_isHermitian (T : CorridorHam A e H) : T.K.IsHermitian := by
  rw [K_eq_sum]
  exact EvoAux.isHermitian_sum fun i _ => T.op_isHermitian i

theorem supportedOn_K (T : CorridorHam A e H) : SupportedOn (A.corr e) T.K := by
  rw [K_eq_sum]
  exact SupportedOn.sum fun i hi => (T.supportedOn_op i).mono (Sp_subset hi)

/-- The support of a field in the corridor belongs to the core, and it lies in one chamber. -/
theorem field_spec (hi : i ∈ T.idx) (ho : ¬ i.isLeft = true) :
    T.Sp i ⊆ T.core ∧ ∀ x ∈ T.Sp i, ∀ y ∈ T.Sp i, A.chamber e x = A.chamber e y := by
  have h₁ := Sp_subset hi
  rcases i with Z | a | a
  · exact absurd rfl ho
  · exact ⟨fun x hx => mem_union_left _ (mem_biUnion.mpr ⟨a, (mem_filter_univ a).mpr h₁, hx⟩),
      fun x hx y hy => (isEnd_fst e).chamber_eq (h₁ hx) (h₁ hy) hx hy⟩
  · exact ⟨fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨a, (mem_filter_univ a).mpr h₁, hx⟩),
      fun x hx y hy => (isEnd_tip e).chamber_eq (h₁ hx) (h₁ hy) hx hy⟩

/-- A sum over some of the ordinary terms. -/
theorem sum_ordinary (T : CorridorHam A e H)
    (p : Finset (Site L) ⊕ (A.dsk e.1).Arc ⊕ (A.dsk (tip e)).Arc → Prop) [DecidablePred p]
    [DecidablePred fun Z => H.term Z ≠ 0 ∧ p (.inl Z)] : ∑ i ∈ T.idx with i.isLeft = true ∧ p i, ‖T.op i‖ =
      ∑ Z ∈ T.F with H.term Z ≠ 0 ∧ p (.inl Z), ‖H.term Z‖ := by
  have h : ({i ∈ T.idx | i.isLeft = true ∧ p i} : Finset _) =
      ({Z ∈ T.F | H.term Z ≠ 0 ∧ p (.inl Z)} : Finset _).map Function.Embedding.inl := by
    ext i
    rcases i with Z | a
    · simp [inl_mem_idx, and_assoc]
    · simp
  rw [h, sum_map]
  rfl

/-- **The clearance at the lines.** The ordinary terms that cross one mark line within the distance `l < u` of
the fields have total norm at most `(8 ρ₀ + 4) b (l + w)`. -/
theorem clearance (T : CorridorHam A e H) {j l : ℕ} (hl : l < A.u) :
    ∑ i ∈ T.idx with i.isLeft = true ∧ (∃ x ∈ T.Sp i, A.chamber e x = j) ∧
      (∃ x ∈ T.Sp i, A.chamber e x = j + 1) ∧ ∃ x ∈ T.Sp i, ∃ y ∈ T.core, Site.dist x y ≤ l, ‖T.op i‖ ≤
        (8 * ρ₀ + 4) * b * (l + A.w) := by
  classical
  have hb := Restoration.strength_nonneg H
  set B := (A.dsk e.1).lineBox T.σ₁ (A.endMark e.1 (out e.2) (j + 1)) l ∪
    (A.dsk (tip e)).lineBox T.σ₂ (A.endMark (tip e) (inn e.2) (j + 1)) l with hB
  rw [T.sum_ordinary]
  have h₁ : ∀ Z ∈ T.F.filter (fun Z => H.term Z ≠ 0 ∧ (∃ x ∈ Z, A.chamber e x = j) ∧
      (∃ x ∈ Z, A.chamber e x = j + 1) ∧ ∃ x ∈ Z, ∃ y ∈ T.core, Site.dist x y ≤ l), (Z ∩ B).Nonempty := by
    intro Z hZ
    obtain ⟨hZF, h0, ⟨p, hp, ep⟩, ⟨p', hp', ep'⟩, x, hx, y, hy, hxy⟩ := mem_filter.mp hZ
    have hZc := T.inside Z hZF h0
    refine ⟨x, mem_inter.mpr ⟨hx, ?_⟩⟩
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨a, -, hy⟩ := mem_biUnion.mp hy
      exact mem_union_left _ ((isEnd_fst e).subset_lineBox (H.range Z h0) hZc (T.opened₁ Z hZF h0) hp hp' ep
        ep' hx hy hl hxy hx)
    · obtain ⟨a, -, hy⟩ := mem_biUnion.mp hy
      exact mem_union_right _ ((isEnd_tip e).subset_lineBox (H.range Z h0) hZc (T.opened₂ Z hZF h0) hp hp' ep
        ep' hx hy hl hxy hx)
  refine (sum_norm_term_le H h₁).trans ?_
  have h₂ : #B ≤ 2 * ((2 * ρ₀ + 1) * (2 * l + ρ₀)) := by
    refine (card_union_le _ _).trans ?_
    rw [two_mul]
    exact Nat.add_le_add (card_lineBox_le _ _ _) (card_lineBox_le _ _ _)
  have h₃ : (#B : ℝ) ≤ 2 * ((2 * ρ₀ + 1) * (2 * l + ρ₀)) := by exact_mod_cast h₂
  have h₄ : (ρ₀ : ℝ) ≤ A.w := by exact_mod_cast A.range_le
  calc (#B : ℝ) * b ≤ 2 * ((2 * ρ₀ + 1) * (2 * l + ρ₀)) * b := by gcongr
    _ ≤ 2 * ((2 * ρ₀ + 1) * (2 * l + 2 * A.w)) * b := by
      gcongr
      linarith [(Nat.cast_nonneg ρ₀ : (0 : ℝ) ≤ ρ₀)]
    _ = _ := by ring

/-- **The corridor of the mesh as a system of chambers.** This holds for every set `J` of terminals, since all
fields lie in single chambers. -/
theorem corridorTerms (T : CorridorHam A e H) (J : Finset (Site L)) :
    CorridorTerms (A.corr e) Site.dist (A.chamber e) T.idx T.op T.Sp (fun i => i.isLeft = true) T.core J
      ((2 * ρ₀ + 1) ^ 2) ρ₀ A.u b A.w (8 * ρ₀ + 4) where
  herm i _ := T.op_isHermitian i
  supp i _ := T.supportedOn_op i
  nonneg := Restoration.strength_nonneg H
  triangle := Site.dist_triangle
  card i hi ho := by
    rcases i with Z | a
    · exact EvoAux.card_le_of_diamLE (H.range Z (inl_mem_idx.mp hi).2)
    · exact absurd ho (by simp)
  diam i hi ho := by
    rcases i with Z | a
    · exact H.range Z (inl_mem_idx.mp hi).2
    · exact absurd ho (by simp)
  incident x := by
    classical
    rw [T.sum_ordinary]
    exact (sum_le_sum_of_subset_of_nonneg (fun Z hZ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hZ).2.2⟩)
      fun _ _ _ => norm_nonneg _).trans (H.strength x)
  dist_self := Site.dist_self
  inside i hi := Sp_subset hi
  far x hx y hy h := by
    have h₁ := mul_le_dist_of_chamber (k := 1) hx hy h
    rwa [Nat.mul_one] at h₁
  large i hi ho := .inl (field_spec hi ho)
  clear j l hl := T.clearance hl

end Terms

end CorridorHam

/-! ### Separate fields, and the comparison -/

/-- The scale from which on the errors for a corridor of the mesh are at most `M⁻ᵃ`. It depends only on the
dimension `q` of a spin, the range `ρ₀`, the constant `C₀` in the bound for `log M`, and the exponent `a`. -/
def meshCorridorScale (q ρ₀ : ℕ) (C₀ a : ℝ) : ℝ :=
  corridorScale q ((2 * ρ₀ + 1) ^ 2) ρ₀ C₀ (8 * ρ₀ + 4) a

namespace CorridorHam
open MeshData CorridorChambers

section Result
variable {L ρ₀ q : ℕ} [NeZero L] {b : ℝ} {G : Scales L ρ₀} {A : MeshData G} {e : Edg A.n}
  {H : Interaction L q ρ₀ b} (T : CorridorHam A e H) {cap : ℝ}

/-- The sum of the terms of `K` that meet the levels below `-1`. -/
def outer : Op (Site L) q := ∑ i ∈ T.idx with ∃ x ∈ T.Sp i, A.chLevel e x < -1, T.op i

/-- The sum of the other terms of `K`. -/
def inner : Op (Site L) q := ∑ i ∈ T.idx with ¬ ∃ x ∈ T.Sp i, A.chLevel e x < -1, T.op i

/-- **The Hamiltonian with separate fields**: the terms that meet the levels below `-1`, minus one field on
each arm. -/
def withFields (θ : A.SepFields e q cap) : Op (Site L) q := T.outer - ∑ i, θ.1 i

variable {T}

theorem outer_add_inner (T : CorridorHam A e H) : T.outer + T.inner = T.K := by
  rw [K_eq_sum, outer, inner, sum_filter_add_sum_filter_not]

/-- **The terms of `K` that are missing in `outer` act in the middle.** -/
theorem Sp_subset_middle {i : Finset (Site L) ⊕ (A.dsk e.1).Arc ⊕ (A.dsk (tip e)).Arc} (hi : i ∈ T.idx)
    (h : ¬ ∃ x ∈ T.Sp i, A.chLevel e x < -1) : T.Sp i ⊆ A.middle e := fun x hx => by
  refine mem_middle.mpr ⟨Sp_subset hi hx, ?_⟩
  by_contra h₁
  exact h ⟨x, hx, by linarith⟩

theorem supportedOn_inner (T : CorridorHam A e H) : SupportedOn (A.middle e) T.inner :=
  SupportedOn.sum fun i hi => (T.supportedOn_op i).mono
    (Sp_subset_middle (mem_filter.mp hi).1 (mem_filter.mp hi).2)

theorem withFields_isHermitian (T : CorridorHam A e H) (θ : A.SepFields e q cap) :
    (T.withFields θ).IsHermitian :=
  (EvoAux.isHermitian_sum fun i _ => T.op_isHermitian i).sub (EvoAux.isHermitian_sum fun i _ => (θ.2 i).1)

/-- **The change of the Hamiltonian.** The missing terms and the separate fields act in the middle, see
`Sp_subset_middle` and `fieldSites_subset`. -/
theorem withFields_sub_K (T : CorridorHam A e H) (θ : A.SepFields e q cap) :
    T.withFields θ - T.K = -T.inner - ∑ i, θ.1 i := by
  rw [← outer_add_inner, withFields]
  abel

theorem supportedOn_withFields_sub_K (T : CorridorHam A e H) (θ : A.SepFields e q cap) :
    SupportedOn (A.middle e) (T.withFields θ - T.K) := by
  rw [withFields_sub_K]
  exact T.supportedOn_inner.neg.sub (SupportedOn.sum fun i _ => (θ.2 i).2.2.mono (A.fieldSites_subset e i))

theorem norm_withFields_sub_K_le (T : CorridorHam A e H) (θ : A.SepFields e q cap) :
    ‖T.withFields θ - T.K‖ ≤ ∑ i ∈ T.idx, ‖T.op i‖ + 2 * cap := by
  rw [withFields_sub_K, sub_eq_add_neg]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
      norm_nonneg _)
  · rw [norm_neg, Fintype.sum_bool, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (θ.2 _).2.1 (θ.2 _).2.1)

/-- **Separate fields act on two arms**, Section 16.4. The region `Z₁` lies near the first cut line and `Z₂`
near the second one. They may contain sites outside `N`, but their sites in `N` have to lie in the first `k`
and in the last `k` chambers of the corridor. -/
theorem onTwoArms (T : CorridorHam A e H) (θ : A.SepFields e q cap) {k : ℕ} (hk : 8 * k ≤ A.numCh)
    {N Z₁ Z₂ : Finset (Site L)} (hN : A.corr e ⊆ N)
    (h₁ : ∀ x ∈ Z₁ ∩ N, x ∈ A.corr e ∧ A.chamber e x < k)
    (h₂ : ∀ x ∈ Z₂ ∩ N, x ∈ A.corr e ∧ A.numCh ≤ A.chamber e x + k) : OnTwoArms N Z₁ Z₂ (T.withFields θ) := by
  have h₀ := A.toDiskLengths.scales
  have hn := A.numCh_bounds.2.2
  have hs : ∀ x ∈ A.corr e, |chamberLevel A.numCh (A.chamber e x)| ≤ 6 → A.store e x ∈ A.corr e ∧
      10 < chamberLevel A.numCh (A.chamber e (A.store e x)) := fun x hx h => store_spec hx h
  obtain ⟨K', hK, e₁⟩ := (T.corridorTerms ∅).outer_split (n := A.numCh) (by omega) (by omega)
    (fun i hi ho => (field_spec hi ho).2) (store := A.store e) (F := θ.1) fun i => ⟨(θ.2 i).1, (θ.2 i).2.2⟩
  have hsub : ∀ i, corridorArmSites (A.corr e) A.numCh (A.chamber e) (A.store e) i ⊆ N := fun i x hx => by
    rcases mem_union.mp hx with h | h
    · exact hN (mem_filter.mp h).1
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      obtain ⟨h₃, -, h₄⟩ := mem_filter.mp hy
      exact hN (hs y h₃ h₄).1
  refine ⟨_, _, K' false, K' true, hsub false, hsub true, disjoint_corridorArmSites (A.store_injOn e) hs,
    fun x hx => ?_, fun x hx => ?_, (hK false).2, (hK true).2, ?_⟩
  · obtain ⟨h₃, h₄⟩ := h₁ x hx
    have h₅ := chamberLevel_lt_of_outer hk (.inl h₄) (chamber_spec h₃).1
    exact mem_union_left _ (mem_filter.mpr ⟨h₃, (chamberArm_of_outer hk).1 h₄, by linarith⟩)
  · obtain ⟨h₃, h₄⟩ := h₂ x hx
    have h₅ := chamberLevel_lt_of_outer hk (.inr h₄) (chamber_spec h₃).1
    exact mem_union_left _ (mem_filter.mpr ⟨h₃, (chamberArm_of_outer hk).2 h₄, by linarith⟩)
  · refine e₁.trans ?_
    rw [Fintype.sum_bool, add_comm]

/-- The same with the regions in the other order: `Z₁` lies near the second cut line, on the side of the
square `side1 e`, and `Z₂` near the first one, on the side of `side2 e`. -/
theorem onTwoArms_swap (T : CorridorHam A e H) (θ : A.SepFields e q cap) {k : ℕ} (hk : 8 * k ≤ A.numCh)
    {N Z₁ Z₂ : Finset (Site L)} (hN : A.corr e ⊆ N)
    (h₁ : ∀ x ∈ Z₁ ∩ N, x ∈ A.corr e ∧ A.numCh ≤ A.chamber e x + k)
    (h₂ : ∀ x ∈ Z₂ ∩ N, x ∈ A.corr e ∧ A.chamber e x < k) : OnTwoArms N Z₁ Z₂ (T.withFields θ) :=
  onTwoArms_symm (T.onTwoArms θ hk hN h₂ h₁)

/-- **The comparison of pressures for a corridor of the mesh**, Section 16.4, Eq. (398). If the pressures of
`T.withFields θ + B₁` and `T.withFields θ + B₂` compare for all pairs `θ` of separate fields with norms at
most `M ^ (2 a + 40)`, then so do those of `T.K + B₁` and `T.K + B₂`, with the additional error `M⁻ᵃ`. The
operators `B₁`, `B₂` act on the terminals and have norms at most `M`. They may couple the two sides of the
corridor.

* `M` bounds the log dimension of the corridor and the total norm of the terms, see `card_corr_le` and
  `sum_norm_op_le`.
* `d` is at least `meshCorridorScale q ρ₀ C₀ a`, which does not depend on the corridor. It bounds the strength
  `b` of the interaction, the radius `w ≤ d⁴` of the openings, and `log M ≤ C₀ d⁴`.
* The marks have gaps `u ≥ 3 d²⁰ (ρ₀ + 1)`, and there are `A.numCh ≥ 6000 (a + 21) d³² log M` chambers. By
  `le_numCh_of_le` it is enough that `r ≥ 66000 (a + 21) d³² u log M`. -/
theorem pressureComparison [NeZero q] (T : CorridorHam A e H) {C₀ a d M : ℝ} (ha : 0 ≤ a)
    (hd : meshCorridorScale q ρ₀ C₀ a ≤ d) (hb : b ≤ d) (hw : (A.w : ℝ) ≤ d ^ 4)
    (hu : 3 * d ^ 20 * (ρ₀ + 1) ≤ A.u) (hM : 2 ≤ M) (hlog : Real.log M ≤ C₀ * d ^ 4)
    (hn : 6000 * (a + 21) * d ^ 32 * Real.log M ≤ A.numCh) (hdim : #(A.corr e) * Real.log q ≤ M)
    (hnorm : ∑ i ∈ T.idx, ‖T.op i‖ ≤ M) {k : ℕ} (hk : 8 * k ≤ A.numCh) :
    PressureComparison (A.terminals e k) T.K (T.withFields (cap := M ^ (2 * a + 40))) M (M ^ (-a)) := by
  intro B₁ B₂ h₁ h₂ s₁ s₂ n₁ n₂ η₀ hη
  rw [K_eq_sum]
  exact corridor_pressure_le ha (by positivity) (T.corridorTerms (A.terminals e k)) hd hb hw hu hM hlog hn
    hdim hnorm (filter_subset _ _) (fun x hx => chamberLevel_lt_of_outer hk (mem_terminals.mp hx).2
      (chamber_spec (mem_terminals.mp hx).1).1) h₁ h₂ s₁ s₂ n₁ n₂ (A.store_injOn e)
    (fun x hx h => store_spec hx h) fun F hF => hη ⟨F, hF⟩

/-- **The total norm of the terms**, if the fields have norms at most `cap`. A term on the empty set is a
scalar, and its norm is not bounded by the strength of the interaction. So it has to be zero. -/
theorem sum_norm_op_le (T : CorridorHam A e H) (h₀ : ∅ ∈ T.F → H.term ∅ = 0) (h₁ : ∀ a, ‖T.P₁ a‖ ≤ cap)
    (h₂ : ∀ a, ‖T.P₂ a‖ ≤ cap) : ∑ i ∈ T.idx, ‖T.op i‖ ≤ A.r * A.m * b + 8 * A.r * cap := by
  classical
  have hb := Restoration.strength_nonneg H
  have hcap : 0 ≤ cap := (norm_nonneg _).trans (h₁ (.inr 0))
  have hK : (A.K : ℝ) ≤ A.r := by exact_mod_cast marks_le A
  -- the number of arcs of a disk
  have harc : ∀ (v : Vtx A.n) (s : Finset (A.dsk v).Arc) (g : (A.dsk v).Arc → ℝ), (∀ a, g a ≤ cap) →
      ∑ a ∈ s, g a ≤ 4 * A.r * cap := fun v s g hg => by
    have h₃ : #s ≤ 4 * A.K := (card_le_univ s).trans_eq (RingData.card_arc (A.dsk v).toRingData)
    have h₄ : (#s : ℝ) ≤ 4 * A.K := by exact_mod_cast h₃
    refine (sum_le_card_nsmul s g cap fun a _ => hg a).trans ?_
    rw [nsmul_eq_mul]
    gcongr
    linarith
  -- the ordinary terms
  have hord : ∑ Z ∈ T.F, ‖H.term Z‖ ≤ A.r * A.m * b := by
    have h₃ : ∑ Z ∈ T.F with H.term Z ≠ 0, ‖H.term Z‖ ≤ #(A.corr e) * b := sum_norm_term_le H fun Z hZ => by
      obtain ⟨h₄, h₅⟩ := mem_filter.mp hZ
      rw [inter_eq_left.mpr (T.inside Z h₄ h₅), nonempty_iff_ne_empty]
      rintro rfl
      exact h₅ (h₀ h₄)
    rw [sum_filter_of_ne fun Z _ h => norm_ne_zero_iff.mp h] at h₃
    refine h₃.trans ?_
    gcongr
    exact_mod_cast card_corr_le A e
  rw [sum_idx (fun i => ‖T.op i‖) fun Z h => norm_eq_zero.mpr h]
  have h₃ := harc e.1 {a | (A.dsk e.1).fld T.σ₁ a ⊆ A.corr e} (fun a => ‖-T.P₁ a‖) fun a =>
    (norm_neg _).trans_le (h₁ a)
  have h₄ := harc (tip e) {a | (A.dsk (tip e)).fld T.σ₂ a ⊆ A.corr e} (fun a => ‖-T.P₂ a‖) fun a =>
    (norm_neg _).trans_le (h₂ a)
  exact (add_le_add hord (add_le_add h₃ h₄)).trans_eq (by ring)

end Result

end CorridorHam

/-- **Section 16.4 for the corridors of the mesh.** For every `a ≥ 0` there is a constant `C`, which depends
only on `a`, the dimension `q` of a spin and the range `ρ₀`, with the following property. Let `d ≥ C` with
`b ≤ d`, `w ≤ d⁴` and `u ≥ 3 d²⁰ (ρ₀ + 1)`, and let `M ≥ 2` with `log M ≤ d⁴` bound the log dimension of the
corridor and the total norm of the terms. If there are at least `C d³² log M` chambers, then the comparison of
pressures passes from the Hamiltonians with separate fields to `T.K`, with the error `M⁻ᵃ`. By
`CorridorHam.onTwoArms` the Hamiltonians with separate fields act on two arms. -/
theorem exists_corridor_comparison (q ρ₀ : ℕ) [NeZero q] {a : ℝ} (ha : 0 ≤ a) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} {G : Scales L ρ₀} {A : MeshData G} {e : Edg A.n} {H : Interaction L q ρ₀ b}
      (T : CorridorHam A e H) {d M : ℝ} {k : ℕ}, C ≤ d → b ≤ d → (A.w : ℝ) ≤ d ^ 4 →
      3 * d ^ 20 * (ρ₀ + 1) ≤ A.u → 2 ≤ M → Real.log M ≤ d ^ 4 → C * d ^ 32 * Real.log M ≤ A.numCh →
      #(A.corr e) * Real.log q ≤ M → ∑ i ∈ T.idx, ‖T.op i‖ ≤ M → 8 * k ≤ A.numCh →
      PressureComparison (A.terminals e k) T.K (T.withFields (cap := M ^ (2 * a + 40))) M (M ^ (-a)) := by
  refine ⟨max (meshCorridorScale q ρ₀ 1 a) (6000 * (a + 21)), le_max_of_le_right (by linarith), ?_⟩
  intro L _ b G A e H T d M k hd hb hw hu hM hlog hn hdim hnorm hk
  have hd' := max_le_iff.mp hd
  have h₁ : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have h₂ : 0 ≤ d := by linarith [hd'.2]
  refine T.pressureComparison ha hd'.1 hb hw hu hM (by rwa [one_mul]) (le_trans ?_ hn) hdim hnorm hk
  gcongr
  exact le_max_right _ _

end GibbsDepth
