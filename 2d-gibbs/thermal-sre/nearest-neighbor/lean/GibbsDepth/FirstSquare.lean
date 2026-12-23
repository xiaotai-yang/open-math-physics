import GibbsDepth.FirstRing
import GibbsDepth.FirstSquareAux

/-!
# The trial with one first square (Section 15.2)

A first ring opens a disk with a constant relative accuracy. This file turns the comparison of pressures for
this ring into a trial. The original partition function is a positive combination of the partition functions
of finitely many opened disks, the successes, and of one failure. In the failure all terms that meet the disk
are deleted, and one local operator `B` is added on a collar outside of the disk. So the failure is again an
ordinary Gibbs problem near all other disks, and the trials can be repeated.

The coefficients, the openings and `B` work at once for all Hamiltonians with the same terms near the disk.
The rest of the Hamiltonian is an arbitrary Hermitian operator `T` beyond twice the radius of the ring, with
norm at most `e^r`. It contains the ordinary terms far away, and the fields and the failure terms of other
trials.

**Main results**
* `RingData.IsTrial`: the data of a trial and their properties. The number `ε` is the relative error.
* `exists_first_square`: the trial, if the comparison of pressures holds for the ring with a loss of at most
  `1 / 1000`. The relative error is `e^{-r^{1/4}}`, and the successes have at least one third of the weight.
  The conditions are `log r ≥ C₀ (1 + b)` and `r / 20000 ≤ D ≤ r / 4` for the width `D` of the margin of the
  disk. Nothing is aligned with the cells.
* `exists_first_trial`: the same with Proposition 12, `exists_first_ring_comparison`, in place of the
  hypothesis on the pressures.
* `FirstSquare.Setting.exists_trial`: the same for the region `{rho ≤ r₁}` of any distance function `rho` and
  for any family of changes deep inside of the region.

**The proof**, for the region `N` of radius `r + D`.
1. `Setting.trace_le`: the terms across the boundary of `N` are removed by one gate `G`, which acts within
  `D / 16` of the boundary. It depends neither on the changes inside nor on `T`.
2. `trace_cut`: after the cut the partition function is the expectation of a weight `Q` on the collar.
3. `order_disk`: the comparison of pressures gives a positive combination `S` of the weights of the openings
  with `(1 - 1/4) Q₀ ≤ S ≤ (1 + 1/4) Q₀`.
4. Half of `S` is kept for the successes. The rest `Q₀ - S / 2` is positive, and Proposition 9 turns it into
  the operator `B`.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth

/-! ### The near terms and the disk of a ring -/

namespace RingData
variable {L : ℕ} [NeZero L] (R : RingData L)

open Classical in
/-- **The near terms of a trial**: the sets of diameter at most `ρ₀` with a site at distance at most `5 r / 2`
from the center of the ring. -/
def nearTerms (ρ₀ : ℕ) : Finset (Finset (Site L)) := {Z | DiamLE Z ρ₀ ∧ ∃ p ∈ Z, 2 * R.rho p ≤ 5 * R.r}

/-- **The disk of a trial**: the square of the ring with a margin of width `D`. -/
def trialDisk (D : ℕ) : Finset (Site L) := {p | R.rho p ≤ R.r + D}

variable {R}

open Classical in
theorem mem_nearTerms {ρ₀ : ℕ} {Z : Finset (Site L)} :
    Z ∈ R.nearTerms ρ₀ ↔ DiamLE Z ρ₀ ∧ ∃ p ∈ Z, 2 * R.rho p ≤ 5 * R.r := by
  rw [nearTerms, mem_filter_univ]

theorem mem_trialDisk {D : ℕ} {p : Site L} : p ∈ R.trialDisk D ↔ R.rho p ≤ R.r + D := mem_filter_univ p

omit [NeZero L] in
/-- The terms that are deleted by an opening are near the ring or inside. -/
theorem rho_le_of_not_isOuter {ρ₀ : ℕ} {σ : R.Choice} {Z : Finset (Site L)} (hZ : DiamLE Z ρ₀)
    (h : ¬ R.IsOuter σ Z) {x : Site L} (hx : x ∈ Z) : R.rho x ≤ R.r + 2 * R.hmax + ρ₀ := by
  by_contra hcon
  have h₁ : ∀ y ∈ Z, R.Occ σ y ∧ R.lev σ y ≤ -2 := fun y hy => by
    have h₂ := R.rho_le_add x y
    have h₃ := (supDist_le_dist x y).trans (hZ x hx y hy)
    exact R.lev_le_of_depth (by norm_num)
      (by exact_mod_cast (by omega : R.r + 2 * R.hmax ≤ R.rho y))
  exact h ⟨fun y hy => (h₁ y hy).1, x, hx, by linarith [(h₁ x hx).2]⟩

omit [NeZero L] in
/-- The number of arcs. -/
theorem card_arc_le (R : RingData L) : Fintype.card R.Arc ≤ 12 * R.r := by
  have h₀ := R.scales
  have hK := R.one_le_K
  have key : ∀ k (hk : k < R.K), R.pos 0 ⟨0, hK⟩ + k ≤ R.pos 0 ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have h₁ := ih (by omega)
      have h₂ := R.gap 0 ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Fin.lt_def.mpr (Nat.lt_succ_self k))
      push_cast
      omega
  have h₁ := key (R.K - 1) (by omega)
  have h₂ := R.pos_le 0 ⟨0, hK⟩
  have h₃ := R.pos_le 0 ⟨R.K - 1, by omega⟩
  rw [R.card_arc]
  omega

end RingData

namespace FirstSquare
open RegularAmplitude Schedule Insertion LinkedOperations OrderOnSpins OrderFromPressure
open Reg (IsDensity)

/-! ### One trial -/

section Trial
variable {L q ρ₀ : ℕ} [NeZero L] {b : ℝ}

/-- The region of radius `r₁` for a distance function `rho`. -/
def ball (rho : Site L → ℕ) (r₁ : ℕ) : Finset (Site L) := {p | rho p ≤ r₁}

/-- The sites of the region at distance at least `d` from its boundary. -/
def deep (rho : Site L → ℕ) (r₁ d : ℕ) : Finset (Site L) := {p | rho p + d ≤ r₁}

/-- The sites at distance at least `d` outside of the region. -/
def far (rho : Site L → ℕ) (r₁ d : ℕ) : Finset (Site L) := {p | r₁ + d ≤ rho p}

/-- The terms that cross the boundary of the region. -/
def crossing (F : Finset (Finset (Site L))) (rho : Site L → ℕ) (r₁ : ℕ) : Finset (Finset (Site L)) :=
  {Z ∈ F | (∃ x ∈ Z, rho x ≤ r₁) ∧ ∃ x ∈ Z, r₁ < rho x}

/-- The terms inside the region. -/
def inside (F : Finset (Finset (Site L))) (rho : Site L → ℕ) (r₁ : ℕ) : Finset (Finset (Site L)) :=
  {Z ∈ F | ∀ x ∈ Z, rho x ≤ r₁}

/-- The terms outside of the region. -/
def outside (F : Finset (Finset (Site L))) (rho : Site L → ℕ) (r₁ : ℕ) : Finset (Finset (Site L)) :=
  {Z ∈ F | ∀ x ∈ Z, r₁ < rho x}

theorem mem_ball {rho : Site L → ℕ} {r₁ : ℕ} {p : Site L} : p ∈ ball rho r₁ ↔ rho p ≤ r₁ := mem_filter_univ p
theorem mem_deep {rho : Site L → ℕ} {r₁ d : ℕ} {p : Site L} : p ∈ deep rho r₁ d ↔ rho p + d ≤ r₁ :=
  mem_filter_univ p
theorem mem_far {rho : Site L → ℕ} {r₁ d : ℕ} {p : Site L} : p ∈ far rho r₁ d ↔ r₁ + d ≤ rho p :=
  mem_filter_univ p

/-- The gate at the boundary of the region. -/
def boundaryGate (H : Interaction L q ρ₀ b) (F : Finset (Finset (Site L))) (rho : Site L → ℕ) (r₁ l : ℕ) :
    Gate (Site L) q := restoreGate H F (crossing F rho r₁) l

/-- **The setting of one trial.** The function `rho` is the distance from a center, `ball rho r₁` is the
region that is cut out, and `l` is the radius of the balls in the flow. The near terms are `H.term Z` for
`Z ∈ F`. The number `Λ` bounds the cost of the terms that cross the boundary, `T` is the real time, and `m`
bounds the norms of all operators far from the boundary. All errors are at most `θ`. -/
structure Setting (H : Interaction L q ρ₀ b) (F : Finset (Finset (Site L))) (rho : Site L → ℕ) (r₁ l : ℕ)
    (Λ T ε₀ θ m : ℝ) : Prop where
  lip : ∀ x y, rho x ≤ rho y + Site.dist x y
  term : ∀ Z ∈ F, Z.Nonempty ∧ DiamLE Z ρ₀
  /-- The region is not everything. -/
  nonempty : (far rho r₁ (5 * l)).Nonempty
  scale : ∃ W : Finset (Site L), (∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ W) ∧ LineScale (lineConst ρ₀) b T 0 l #W
  cost : flowConst * ∑ Z ∈ crossing F rho r₁, ‖H.term Z‖ ≤ Λ
  tail : 4 * (Λ + 1) ≤ Real.cosh T
  time : ε₀ * T ≤ 1 / 2
  quiet : 2 * Real.exp (2 * (Λ + 1)) * (2 * m * Real.exp (-(lineRate ρ₀ * l * Real.log l))) ≤ ε₀
  cut_le : cutErr Λ T (Real.exp (-(lineRate ρ₀ * l * Real.log l))) ≤ θ
  move_le : cutMoveErr ε₀ (Λ + 1) T ≤ θ
  small : θ ≤ 1 / 10000
  inner_le : ‖∑ Z ∈ inside F rho r₁, H.term Z‖ ≤ m
  outer_le : ‖∑ Z ∈ outside F rho r₁, H.term Z‖ ≤ m

namespace Setting
variable {H : Interaction L q ρ₀ b} {F : Finset (Finset (Site L))} {rho : Site L → ℕ} {r₁ l : ℕ}
  {Λ T ε₀ θ m : ℝ} (h : Setting H F rho r₁ l Λ T ε₀ θ m)
include h

theorem cost_nonneg : 0 ≤ Λ :=
  (mul_nonneg flowConst_nonneg (sum_nonneg fun _ _ => norm_nonneg _)).trans h.cost

theorem range_le : ρ₀ ≤ l := by
  obtain ⟨W, -, hs⟩ := h.scale
  exact hs.range_le

theorem time_ge : 1 ≤ T := by
  obtain ⟨W, -, hs⟩ := h.scale
  exact hs.time_ge

/-- The gate at the boundary acts within `2 l` of the boundary. -/
theorem zone {x : Site L}
    (hx : x ∈ (boundaryGate H F rho r₁ l).supp) :
    r₁ < rho x + 2 * l ∧ rho x ≤ r₁ + 2 * l := by
  rw [boundaryGate, restoreGate_supp] at hx
  obtain ⟨Z, hZ, hx⟩ := mem_biUnion.mp hx
  obtain ⟨hZF, ⟨u, hu, hu'⟩, v, hv, hv'⟩ := mem_filter.mp hZ
  obtain ⟨z, hz, hxz⟩ := mem_thicken.mp hx
  have h₁ := (h.term Z hZF).2 z hz u hu
  have h₂ := (h.term Z hZF).2 v hv z hz
  have h₃ := h.lip x z
  have h₄ := h.lip z u
  have h₅ := h.lip v z
  have h₆ := h.lip z x
  have h₇ := h.range_le
  rw [Site.dist_comm z x] at h₆
  omega

/-- The terms that do not cross the boundary lie inside or outside. -/
theorem sum_sdiff : ∑ Z ∈ F \ crossing F rho r₁, H.term Z =
    ∑ Z ∈ inside F rho r₁, H.term Z + ∑ Z ∈ outside F rho r₁, H.term Z := by
  rw [← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext Z
    simp only [crossing, inside, outside, mem_sdiff, mem_filter, mem_union, not_and, not_exists, not_lt]
    constructor
    · rintro ⟨hZ, h₁⟩
      by_cases h₂ : ∃ x ∈ Z, rho x ≤ r₁
      · exact Or.inl ⟨hZ, fun x hx => h₁ hZ h₂ x hx⟩
      · push Not at h₂
        exact Or.inr ⟨hZ, h₂⟩
    · rintro (⟨hZ, h₁⟩ | ⟨hZ, h₁⟩)
      · exact ⟨hZ, fun _ _ x hx => h₁ x hx⟩
      · exact ⟨hZ, fun _ ⟨x, hx, hx'⟩ => absurd (h₁ x hx) (not_lt.mpr hx')⟩
  · refine disjoint_left.mpr fun Z h₁ h₂ => ?_
    obtain ⟨hZ, h₁⟩ := mem_filter.mp h₁
    obtain ⟨x, hx⟩ := (h.term Z hZ).1
    exact absurd ((mem_filter.mp h₂).2 x hx) (not_lt.mpr (h₁ x hx))

/-- **The partition function after the cut**, for a change `D` of the Hamiltonian inside and an operator `X`
outside of the region, both far from the boundary. -/
theorem trace_le {D X : Op (Site L) q} (hD : D.IsHermitian) (hX : X.IsHermitian)
    (sD : SupportedOn (deep rho r₁ (5 * l)) D) (sX : SupportedOn (far rho r₁ (5 * l)) X) :
    |(trace (NormedSpace.exp (-(∑ Z ∈ F, H.term Z + (D + X))))).re -
      (trace (NormedSpace.exp (-((∑ Z ∈ inside F rho r₁, H.term Z + D) +
        (∑ Z ∈ outside F rho r₁, H.term Z + X))) *
          ((boundaryGate H F rho r₁ l).op *
            (boundaryGate H F rho r₁ l).opᴴ))).re| ≤
      3 * θ * (trace (NormedSpace.exp (-((∑ Z ∈ inside F rho r₁, H.term Z + D) +
        (∑ Z ∈ outside F rho r₁, H.term Z + X))) *
          ((boundaryGate H F rho r₁ l).op *
            (boundaryGate H F rho r₁ l).opᴴ))).re := by
  obtain ⟨W, hW, hs⟩ := h.scale
  obtain ⟨y₀, hy₀⟩ := h.nonempty
  have hHF : ∀ F' : Finset (Finset (Site L)), (∑ Z ∈ F', H.term Z).IsHermitian := fun F' =>
    EvoAux.isHermitian_sum fun Z _ => H.hermitian Z
  obtain ⟨U, E, hU, e, hE⟩ := exists_exact_cut (H := H) (F := F)
    (C := (crossing F rho r₁))
    (Y := deep rho r₁ (5 * l) ∪ far rho r₁ (5 * l)) (X := D + X) (filter_subset _ _) hs hW
    ⟨y₀, mem_union_right _ hy₀⟩ (fun Z hZ x hx y hy => by
      obtain ⟨hZF, ⟨u, hu, hu'⟩, v, hv, hv'⟩ := mem_filter.mp hZ
      have h₁ := (h.term Z hZF).2 x hx u hu
      have h₂ := (h.term Z hZF).2 v hv x hx
      have h₃ := h.lip x u
      have h₄ := h.lip v x
      have h₅ := h.lip x y
      have h₆ := h.lip y x
      have h₇ := h.range_le
      have hl := hs.size_pos
      rw [Site.dist_comm y x] at h₆
      rcases mem_union.mp hy with hy | hy
      · have := mem_deep.mp hy; omega
      · have := mem_far.mp hy; omega)
    h.cost (hD.add hX) ((sD.mono subset_union_left).add (sX.mono subset_union_right))
  have hsum := h.sum_sdiff
  have e₂ : ∑ Z ∈ F \ crossing F rho r₁, H.term Z + (D + X) =
      (∑ Z ∈ inside F rho r₁, H.term Z + D) +
        (∑ Z ∈ outside F rho r₁, H.term Z + X) := by rw [hsum]; abel
  rw [e₂] at e
  exact abs_trace_cut_le ((hHF F).add (hD.add hX)) (((hHF _).add hD).add ((hHF _).add hX)) hU e
    (hE.trans h.cut_le) (h.small.trans (by norm_num))

omit h in
theorem hermitian_sum (F' : Finset (Finset (Site L))) : (∑ Z ∈ F', H.term Z).IsHermitian :=
  EvoAux.isHermitian_sum fun Z _ => H.hermitian Z

omit h in
theorem supportedOn_inside : SupportedOn (ball rho r₁) (∑ Z ∈ inside F rho r₁, H.term Z) :=
  SupportedOn.sum fun Z hZ => (H.support Z).mono fun x hx => mem_ball.mpr ((mem_filter.mp hZ).2 x hx)

omit h in
theorem supportedOn_outside : SupportedOn (ball rho r₁)ᶜ (∑ Z ∈ outside F rho r₁, H.term Z) :=
  SupportedOn.sum fun Z hZ => (H.support Z).mono fun x hx => mem_compl.mpr fun hx' =>
    absurd ((mem_filter.mp hZ).2 x hx) (not_lt.mpr (mem_ball.mp hx'))

/-- An operator with one of the two supports is quiet for gates near the boundary. -/
theorem quiet_of_far {g : Gate (Site L) q} (hg : g.CostLE (Λ + 1))
    (hs : g.supp ⊆ (boundaryGate H F rho r₁ l).supp) {F' : Finset (Finset (Site L))} (hF' : F' ⊆ F)
    {A : Op (Site L) q} (hA : SupportedOn (deep rho r₁ (5 * l)) A ∨ SupportedOn (far rho r₁ (5 * l)) A)
    (nA : ‖A‖ ≤ 2 * m) {t : ℝ} (ht : |t| ≤ T) :
    ‖g.inv * evo (∑ Z ∈ F', H.term Z) t A * g.op - evo (∑ Z ∈ F', H.term Z) t A‖ ≤ ε₀ := by
  obtain ⟨W, hW, hsc⟩ := h.scale
  have hl := hsc.size_pos
  have h0 := h.cost_nonneg
  have key : ∀ S₀ : Finset (Site L), SupportedOn S₀ A → Disjoint g.supp (thicken S₀ l) →
      ‖g.inv * evo (∑ Z ∈ F', H.term Z) t A * g.op - evo (∑ Z ∈ F', H.term Z) t A‖ ≤ ε₀ := fun S₀ hS hd => by
    refine (norm_conj_evo_le hsc (fun Z hZ => hW Z (hF' hZ)) hS hg (by linarith) hd ht).trans
      (le_trans ?_ h.quiet)
    gcongr
  rcases hA with hA | hA
  · refine key _ hA (disjoint_left.mpr fun x hx hx' => ?_)
    obtain ⟨z, hz, h₁⟩ := mem_thicken.mp hx'
    have h₂ := (h.zone (hs hx)).1
    have h₃ := mem_deep.mp hz
    have h₄ := h.lip x z
    omega
  · refine key _ hA (disjoint_left.mpr fun x hx hx' => ?_)
    obtain ⟨z, hz, h₁⟩ := mem_thicken.mp hx'
    have h₂ := (h.zone (hs hx)).2
    have h₃ := mem_far.mp hz
    have h₄ := h.lip z x
    rw [Site.dist_comm z x] at h₄
    omega

/-- The hypotheses of Proposition 9 inside and outside of the region. -/
theorem quietCut {g : Gate (Site L) q} (hg : g.CostLE (Λ + 1))
    (hs : g.supp ⊆ (boundaryGate H F rho r₁ l).supp) :
    QuietCut (ball rho r₁) (deep rho r₁ (6 * l)) g (∑ Z ∈ inside F rho r₁, H.term Z) (Λ + 1) ε₀ T ∧
      QuietCut (ball rho r₁)ᶜ (far rho r₁ (6 * l)) g (∑ Z ∈ outside F rho r₁, H.term Z) (Λ + 1) ε₀ T := by
  obtain ⟨W, hW, hsc⟩ := h.scale
  have hl := hsc.size_pos
  have h0 := h.cost_nonneg
  have h7 := h.range_le
  constructor
  · refine quietCut_ordinary (S₀ := deep rho r₁ (5 * l)) hsc (fun Z hZ => hW Z (filter_subset _ _ hZ))
      (fun x hx => mem_ball.mpr (by have := mem_deep.mp hx; omega))
      (fun Z hZ x hx => mem_ball.mpr ((mem_filter.mp hZ).2 x hx)) hg
      (fun x hx => mem_deep.mpr (by have := mem_deep.mp hx; omega)) (fun Z hZ _ hd x hx => ?_)
      (disjoint_left.mpr fun x hx hx' => ?_) (by linarith) h.tail h.time (le_trans ?_ h.quiet)
    · obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp hd
      have h₁ := (h.term Z (mem_filter.mp hZ).1).2 x hx y hy
      have h₂ := h.lip x y
      have h₃ := mem_deep.mp hy'
      exact mem_deep.mpr (by omega)
    · obtain ⟨z, hz, h₁⟩ := mem_thicken.mp hx'
      have h₂ := (h.zone (hs hx)).1
      have h₃ := mem_deep.mp hz
      have h₄ := h.lip x z
      omega
    · have := h.inner_le
      gcongr
  · refine quietCut_ordinary (S₀ := far rho r₁ (5 * l)) hsc (fun Z hZ => hW Z (filter_subset _ _ hZ))
      (fun x hx => mem_compl.mpr fun hx' => by
        have h₁ := mem_far.mp hx
        have h₂ := mem_ball.mp hx'
        omega)
      (fun Z hZ x hx => mem_compl.mpr fun hx' =>
        absurd ((mem_filter.mp hZ).2 x hx) (not_lt.mpr (mem_ball.mp hx'))) hg
      (fun x hx => mem_far.mpr (by have := mem_far.mp hx; omega)) (fun Z hZ _ hd x hx => ?_)
      (disjoint_left.mpr fun x hx hx' => ?_) (by linarith) h.tail h.time (le_trans ?_ h.quiet)
    · obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp hd
      have h₁ := (h.term Z (mem_filter.mp hZ).1).2 y hy x hx
      have h₂ := h.lip y x
      have h₃ := mem_far.mp hy'
      exact mem_far.mpr (by omega)
    · obtain ⟨z, hz, h₁⟩ := mem_thicken.mp hx'
      have h₂ := (h.zone (hs hx)).2
      have h₃ := mem_far.mp hz
      have h₄ := h.lip z x
      rw [Site.dist_comm z x] at h₄
      omega
    · have := h.outer_le
      gcongr

/-- **One trial for all far operators at once** (Section 15.2, Eqs. (371)-(375)). The Hamiltonian is the sum
of the near terms and of an arbitrary operator `X` far outside of the region. The members of the family `Ξ`
change it by operators `Δ ξ` deep inside of the region. Suppose that the comparison of pressures passes from
the family to the original terms inside of the region, with a small loss. Then there are nonnegative
coefficients for finitely many members of the family, one Hermitian operator `B` near the outer boundary and
a constant `c`, such that for every `X` the original partition function is the weighted sum of the partition
functions of the members and of the failure, up to a small relative error. In the failure all terms that meet
the region are deleted and `B` is added. The members have at least one third of the total weight. The
coefficients, the members, `B` and `c` do not depend on `X`. -/
theorem exists_trial [NeZero q] {Ξ : Type*} {Δ : Ξ → Op (Site L) q} (hΔ : ∀ ξ, (Δ ξ).IsHermitian)
    (sΔ : ∀ ξ, SupportedOn (deep rho r₁ (5 * l)) (Δ ξ)) (nΔ : ∀ ξ, ‖Δ ξ‖ ≤ m) {c₀ : ℝ} (hc₀ : c₀ ≤ 1 / 1000)
    (hP : PressureComparison (ball rho r₁ \ deep rho r₁ (6 * l)) (∑ Z ∈ inside F rho r₁, H.term Z)
      (fun ξ => ∑ Z ∈ inside F rho r₁, H.term Z + Δ ξ) (2 * (Λ + 1)) c₀) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (ξ : Fin n → Ξ) (B : Op (Site L) q) (c : ℝ), (∀ j, 0 ≤ a j) ∧ B.IsHermitian ∧
      SupportedOn ((ball rho r₁)ᶜ \ far rho r₁ (6 * l)) B ∧ ‖B‖ ≤ 2 * (Λ + 1) ∧
        ∀ X : Op (Site L) q, X.IsHermitian → SupportedOn (far rho r₁ (5 * l)) X → ‖X‖ ≤ m →
          |∑ j, a j * Real.exp (Reg.pressure (∑ Z ∈ F, H.term Z + (Δ (ξ j) + X))) +
              Real.exp (c + Reg.pressure (∑ Z ∈ outside F rho r₁, H.term Z + X + B)) -
              Real.exp (Reg.pressure (∑ Z ∈ F, H.term Z + X))| ≤
            8 * θ * Real.exp (Reg.pressure (∑ Z ∈ F, H.term Z + X)) ∧
          Real.exp (Reg.pressure (∑ Z ∈ F, H.term Z + X)) / 3 ≤
            ∑ j, a j * Real.exp (Reg.pressure (∑ Z ∈ F, H.term Z + (Δ (ξ j) + X))) := by
  haveI : Nonempty (Word (Site L) q) := ⟨fun _ => 0⟩
  have h0 := h.cost_nonneg
  have hT := h.time_ge
  have hT0 : 0 ≤ T := by linarith
  have hsm := h.small
  have hm0 : 0 ≤ m := (norm_nonneg _).trans h.inner_le
  have hε₀ : 0 ≤ ε₀ := le_trans (by positivity) h.quiet
  have hθ0 : 0 ≤ θ := (cutMoveErr_pos hε₀ hT0 (by linarith)).le.trans h.move_le
  -- names
  set N := ball rho r₁ with hN
  set G := boundaryGate H F rho r₁ l with hG
  set K₀ := ∑ Z ∈ inside F rho r₁, H.term Z with hK₀
  set Kr := ∑ Z ∈ outside F rho r₁, H.term Z with hKr
  have hK₀h : K₀.IsHermitian := hermitian_sum _
  have hKrh : Kr.IsHermitian := hermitian_sum _
  have sK₀ : SupportedOn N K₀ := supportedOn_inside
  have sKr : SupportedOn Nᶜ Kr := supportedOn_outside
  have hdeep : deep rho r₁ (5 * l) ⊆ N := fun x hx => mem_ball.mpr (by have := mem_deep.mp hx; omega)
  have hfar : far rho r₁ (5 * l) ⊆ Nᶜ := fun x hx => mem_compl.mpr fun hx' => by
    obtain ⟨W, -, hsc⟩ := h.scale
    have h₁ := mem_far.mp hx
    have h₂ := mem_ball.mp hx'
    have h₃ := hsc.size_pos
    omega
  have cG : G.CostLE Λ := restoreGate_costLE h.cost
  have cG' : G.CostLE (Λ + 1) :=
    ⟨cG.1.trans (Real.exp_le_exp.mpr (by linarith)), cG.2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  -- the relative order
  have reg : ∀ K : Op (Site L) q, CutRegular N G K 0 (gibbsRoot K) := fun K =>
    ⟨1, 1, 1, one_ne_zero, one_mem _, SupportedOn.one N, SupportedOn.one N,
      by rw [one_smul, Matrix.one_mul, Matrix.mul_one],
      by rw [sub_self, Matrix.mul_zero, Matrix.zero_mul, norm_zero], by rw [sub_self, norm_zero]⟩
  obtain ⟨n, a, ξ, ha, hS⟩ := order_disk (δ := 1 / 4) (h.quietCut cG' Subset.rfl).1
    (K := fun ξ => K₀ + Δ ξ) (M₀ := gibbsRoot K₀) (M := fun ξ => gibbsRoot (K₀ + Δ ξ))
    (fun ξ => hK₀h.add (hΔ ξ)) (fun ξ => sK₀.add ((sΔ ξ).mono hdeep))
    (fun ξ s hs => by
      rw [add_sub_cancel_left]
      exact h.quiet_of_far cG' Subset.rfl (filter_subset _ _) (Or.inl (sΔ ξ)) (by linarith [nΔ ξ]) hs)
    (reg K₀) (fun ξ => reg _) hP (by rw [cutOrderErr]; linarith [h.move_le]) (by norm_num)
  set S := ∑ j, (a j : ℂ) • cutWeight N G (gibbsRoot (K₀ + Δ (ξ j))) with hSdef
  set Q₀ := cutWeight N G (gibbsRoot K₀) with hQ₀
  have hin : ∀ j, (K₀ + Δ (ξ j)).IsHermitian ∧ SupportedOn N (K₀ + Δ (ξ j)) := fun j =>
    ⟨hK₀h.add (hΔ _), sK₀.add ((sΔ _).mono hdeep)⟩
  have sS : SupportedOn (G.supp \ N) S := SupportedOn.sum fun j _ =>
    (supportedOn_cutWeight (supportedOn_gibbsRoot (hin j).2) G.supp_op).smul _
  -- the failure
  obtain ⟨g, gs, gQ, gc⟩ := exists_failure_gate hK₀h sK₀ cG hS sS
  have gs' : g.supp ⊆ G.supp := gs ▸ sdiff_subset
  obtain ⟨B, hB, sB, nB, hBT⟩ := exists_weight_term (h.quietCut gc gs').2
    (gs ▸ fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2)
  -- the coefficients
  set κ₀ := ((q : ℝ) ^ #N)⁻¹ * cutNorm N (gibbsRoot K₀) with hκ₀
  set κ : Fin n → ℝ := fun j => ((q : ℝ) ^ #N)⁻¹ * cutNorm N (gibbsRoot (K₀ + Δ (ξ j))) with hκ
  have hqN : 0 < ((q : ℝ) ^ #N)⁻¹ := inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) _)
  have pκ₀ : 0 < κ₀ := mul_pos hqN (cutNorm_gibbsRoot hK₀h sK₀)
  have pκ : ∀ j, 0 < κ j := fun j => mul_pos hqN (cutNorm_gibbsRoot (hin j).1 (hin j).2)
  refine ⟨n, fun j => a j / 2 * κ₀ / κ j, ξ, B, Real.log κ₀, fun j =>
    div_nonneg (mul_nonneg (by linarith [ha j]) pκ₀.le) (pκ j).le, hB, sB, nB, fun X hX sX nX => ?_⟩
  have hF : (∑ Z ∈ F, H.term Z).IsHermitian := hermitian_sum F
  have hKX : (Kr + X).IsHermitian := hKrh.add hX
  have sKX : SupportedOn Nᶜ (Kr + X) := sKr.add (sX.mono hfar)
  have hR : (NormedSpace.exp (-(Kr + X))).PosDef := posSemidef_exp hKX.neg
  -- expectations of the weights
  set w : Op (Site L) q → ℝ := fun Q => (trace (NormedSpace.exp (-(Kr + X)) * Q)).re with hw
  have wpos : ∀ {Q : Op (Site L) q}, Q.PosSemidef → 0 ≤ w Q := fun hQ =>
    (OrderCriterion.trace_mul_posDef hR hQ).1
  have wsmul : ∀ (r : ℝ) (Q : Op (Site L) q), w ((r : ℂ) • Q) = r * w Q := fun r Q => by
    simp only [hw]
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have wsub : ∀ Q Q' : Op (Site L) q, w (Q - Q') = w Q - w Q' := fun Q Q' => by
    simp only [hw]
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  have wS : w S = ∑ j, a j * w (cutWeight N G (gibbsRoot (K₀ + Δ (ξ j)))) := by
    simp only [hw]
    rw [hSdef, Matrix.mul_sum, trace_sum, Complex.re_sum]
    exact sum_congr rfl fun j _ => wsmul _ _
  have wf : w (g.op * g.opᴴ) = w Q₀ - w S / 2 := by
    rw [gQ, wsub, wsmul]; ring
  have hQpos : ∀ {K : Op (Site L) q}, SupportedOn N K → (cutWeight N G (gibbsRoot K)).PosSemidef := fun sK =>
    (cutWeight_posDef (supportedOn_gibbsRoot sK) (isUnit_gibbsRoot _)).posSemidef
  -- the partition functions after the cut
  have cut : ∀ {D : Op (Site L) q}, D.IsHermitian → SupportedOn (deep rho r₁ (5 * l)) D →
      |Real.exp (Reg.pressure (∑ Z ∈ F, H.term Z + (D + X))) -
        ((q : ℝ) ^ #N)⁻¹ * cutNorm N (gibbsRoot (K₀ + D)) * w (cutWeight N G (gibbsRoot (K₀ + D)))| ≤
          3 * θ * (((q : ℝ) ^ #N)⁻¹ * cutNorm N (gibbsRoot (K₀ + D)) *
            w (cutWeight N G (gibbsRoot (K₀ + D)))) := fun {D} hD sD => by
    have h₁ := h.trace_le hD hX sD sX
    rw [trace_cut (hK₀h.add hD) (sK₀.add (sD.mono hdeep)) sKX] at h₁
    rwa [exp_pressure (hF.add (hD.add hX))]
  have key := trial_balance (Z := fun j => Real.exp (Reg.pressure (∑ Z ∈ F, H.term Z + (Δ (ξ j) + X))))
    (w := fun j => w (cutWeight N G (gibbsRoot (K₀ + Δ (ξ j))))) (κ := κ) (κ₀ := κ₀) (w₀ := w Q₀)
    (wf := w (g.op * g.opᴴ)) (Z₀ := Real.exp (Reg.pressure (∑ Z ∈ F, H.term Z + X)))
    (Zf := Real.exp (Real.log κ₀ + Reg.pressure (Kr + X + B))) (θ := θ) ha pκ pκ₀
    (fun j => wpos (hQpos (hin j).2)) (wpos (posSemidef_self_mul_conjTranspose g.op)) (by rw [wf, wS]) ?_
    (fun j => cut (hΔ _) (sΔ _)) ?_ ?_ hθ0 (by linarith)
  · exact key
  · -- the weight of the successes
    rw [← wS]
    have h₁ := wpos (Matrix.le_iff.mp hS.order_le')
    rw [wsub, wsmul] at h₁
    linarith
  · have h₁ := cut (D := 0) isHermitian_zero (supportedOn_zero _)
    rw [zero_add, add_zero] at h₁
    exact h₁
  · -- the failure
    have h₁ := hBT (Kr + X) hKX sKX fun s hs => by
      rw [add_sub_cancel_left]
      exact h.quiet_of_far gc gs' (filter_subset _ _) (Or.inr sX) (by linarith) hs
    have h₂ : 0 < w (g.op * g.opᴴ) := by
      refine (wpos (posSemidef_self_mul_conjTranspose g.op)).lt_of_ne fun h₃ => ?_
      have h₄ := (OrderCriterion.trace_mul_posDef hR (posSemidef_self_mul_conjTranspose g.op)).2 h₃.symm
      have h₅ : g.op * g.opᴴ * (g.invᴴ * g.inv) = 1 := by
        calc _ = g.op * (g.inv * g.op)ᴴ * g.inv := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [g.inv_op, conjTranspose_one, Matrix.mul_one, g.op_inv]
      rw [h₄, Matrix.zero_mul] at h₅
      exact zero_ne_one h₅
    have h₃ := (h₁.trans (mul_le_mul_of_nonneg_left h.move_le zero_le_two))
    set P := Reg.pressure (Kr + X + B)
    have h₄ : Real.exp (Real.log κ₀ + P) = κ₀ * Real.exp P := by rw [Real.exp_add, Real.exp_log pκ₀]
    have h₅ : w (g.op * g.opᴴ) = Real.exp (Real.log (w (g.op * g.opᴴ))) := (Real.exp_log h₂).symm
    set u := w (g.op * g.opᴴ) with hu
    have h₆ : |Real.exp P - u| ≤ 3 * θ * u := by
      have h₇ : Real.exp P = u * Real.exp (P - Real.log u) := by
        rw [Real.exp_sub, Real.exp_log h₂]; field_simp
      have h₈ : |P - Real.log u| ≤ 2 * θ := by rw [abs_sub_comm]; exact h₃
      have h₉ : |Real.exp (P - Real.log u) - 1| ≤ 3 * θ := by
        have k₁ := Real.abs_exp_sub_one_sub_id_le (x := P - Real.log u) (h₈.trans (by linarith))
        have k₂ : (P - Real.log u) ^ 2 ≤ (2 * θ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₈ 2
        have k₃ : (2 * θ) ^ 2 ≤ θ := by nlinarith
        rw [abs_le] at k₁ h₈ ⊢
        constructor <;> linarith [k₁.1, k₁.2, h₈.1, h₈.2]
      rw [h₇]
      calc |u * Real.exp (P - Real.log u) - u| = u * |Real.exp (P - Real.log u) - 1| := by
            rw [← abs_of_pos h₂, ← abs_mul, abs_of_pos h₂, mul_sub, mul_one]
        _ ≤ u * (3 * θ) := mul_le_mul_of_nonneg_left h₉ h₂.le
        _ = _ := by ring
    rw [h₄, ← mul_sub, abs_mul, abs_of_pos pκ₀]
    calc κ₀ * |Real.exp P - u| ≤ κ₀ * (3 * θ * u) := mul_le_mul_of_nonneg_left h₆ pκ₀.le
      _ = _ := by ring

end Setting

end Trial

/-! ### A trial at a first ring -/

section Ring
variable {L q ρ₀ : ℕ} [NeZero L] {b : ℝ}

/-- The norms of the terms that meet a set. -/
theorem sum_norm_le (H : Interaction L q ρ₀ b) {F' : Finset (Finset (Site L))} {S : Finset (Site L)}
    (h : ∀ Z ∈ F', ∃ p ∈ S, p ∈ Z) : ∑ Z ∈ F', ‖H.term Z‖ ≤ #S * b := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun _ _ _ => norm_nonneg _)
    (EvoAux.sum_touching_le (J := univ) (w := fun Z => ‖H.term Z‖) (S := id) (X := S) (b := b)
      (fun Z _ => norm_nonneg _) fun x _ => H.strength x)
  obtain ⟨p, hp, hpZ⟩ := h Z hZ
  exact (mem_filter_univ Z).mpr ⟨p, mem_inter.mpr ⟨hpZ, hp⟩⟩

/-- The sites of the near terms. -/
def nearSites (R : RingData L) : Finset (Site L) := {p | R.rho p ≤ 3 * R.r}

theorem card_nearSites_le (R : RingData L) : #(nearSites R) ≤ 112 * R.r ^ 2 := by
  have h₀ := R.scales
  have h₁ := RingPressure.card_shell_le R.c (3 * R.r) (3 * R.r + 1)
  have h₂ : nearSites R ⊆ ({p | supDist p R.c ≤ 3 * R.r ∧ 3 * R.r < supDist p R.c + (3 * R.r + 1)} :
      Finset (Site L)) := fun p hp => by
    have h₃ : supDist p R.c ≤ 3 * R.r := (mem_filter_univ p).mp hp
    exact (mem_filter_univ p).mpr ⟨h₃, by omega⟩
  refine (card_le_card h₂).trans (h₁.trans ?_)
  have h₃ : 1 ≤ R.r := by omega
  nlinarith

theorem subset_nearSites {R : RingData L} (hρ : ρ₀ ≤ R.r₀) {Z : Finset (Site L)} (hZ : Z ∈ R.nearTerms ρ₀) :
    Z ⊆ nearSites R := fun x hx => by
  obtain ⟨h₁, p, hp, h₂⟩ := RingData.mem_nearTerms.mp hZ
  have h₀ := R.scales
  have h₃ := R.rho_le_add x p
  have h₄ := (supDist_le_dist x p).trans (h₁ x hx p hp)
  exact (mem_filter_univ x).mpr (by omega)

/-- **The cost of the boundary of the disk** is proportional to its length. -/
theorem sum_crossing_le (H : Interaction L q ρ₀ b) (R : RingData L) {D : ℕ} (hD : 4 * D ≤ R.r) :
    ∑ Z ∈ crossing (R.nearTerms ρ₀) R.rho (R.r + D), ‖H.term Z‖ ≤ 16 * (ρ₀ + 1) * b * R.r := by
  have hb := Restoration.strength_nonneg H
  have h₀ := R.scales
  set S : Finset (Site L) := {p | supDist p R.c ≤ R.r + D ∧ R.r + D < supDist p R.c + ρ₀} with hS
  have h₁ : ∑ Z ∈ crossing (R.nearTerms ρ₀) R.rho (R.r + D), ‖H.term Z‖ ≤ #S * b :=
    sum_norm_le H fun Z hZ => by
      obtain ⟨hZF, ⟨u, hu, hu'⟩, v, hv, hv'⟩ := mem_filter.mp hZ
      have h₂ := (RingData.mem_nearTerms.mp hZF).1 v hv u hu
      have h₃ := R.rho_le_add v u
      have h₄ := supDist_le_dist v u
      have h₅ : R.r + D < R.rho u + ρ₀ := by omega
      exact ⟨u, (mem_filter_univ u).mpr ⟨hu', h₅⟩, hu⟩
  have h₂ : #S ≤ 16 * (ρ₀ + 1) * R.r := by
    refine (RingPressure.card_shell_le R.c (R.r + D) ρ₀).trans ?_
    have h₃ : 2 * (R.r + D) + 1 ≤ 4 * R.r := by omega
    calc 4 * ρ₀ * (2 * (R.r + D) + 1) ≤ 4 * (ρ₀ + 1) * (4 * R.r) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) h₃
      _ = _ := by ring
  have h₃ : (#S : ℝ) ≤ 16 * (ρ₀ + 1) * R.r := by exact_mod_cast h₂
  calc _ ≤ (#S : ℝ) * b := h₁
    _ ≤ 16 * (ρ₀ + 1) * R.r * b := mul_le_mul_of_nonneg_right h₃ hb
    _ = _ := by ring

/-- There are sites far outside of the disk. -/
theorem exists_far_site (R : RingData L) : ∃ p : Site L, 2 * R.r ≤ R.rho p := by
  have h₀ := R.scales
  refine ⟨R.site 0 (2 * R.r) 0, ?_⟩
  have h₁ : R.nrm 0 (R.site 0 (2 * R.r) 0) = 2 * R.r := R.nrm_site 0 (by omega)
  have h₂ := R.nrm_le_rho 0 (R.site 0 (2 * R.r) 0)
  rw [h₁] at h₂
  exact_mod_cast h₂

/-- The norm of a sum of near terms. -/
theorem norm_sum_near_le (H : Interaction L q ρ₀ b) {R : RingData L} (hρ : ρ₀ ≤ R.r₀)
    (hbr : 1 + b ≤ Real.log R.r) {F' : Finset (Finset (Site L))} (hF' : F' ⊆ R.nearTerms ρ₀) :
    ‖∑ Z ∈ F', H.term Z‖ ≤ Real.exp R.r / 2 := by
  have hb := Restoration.strength_nonneg H
  have h₀ := R.scales
  have hr6 : (10 : ℝ) ^ 6 ≤ R.r := by exact_mod_cast (by omega : 10 ^ 6 ≤ R.r)
  have hr0 : (0 : ℝ) ≤ R.r := Nat.cast_nonneg _
  have hW : (#(nearSites R) : ℝ) ≤ 112 * R.r ^ 2 := by exact_mod_cast card_nearSites_le R
  have hbr' : b ≤ R.r := by linarith [Real.log_le_self hr0]
  have h₁ : ∑ Z ∈ F', ‖H.term Z‖ ≤ #(nearSites R) * b := sum_norm_le H fun Z hZ => by
    obtain ⟨-, p, hp, -⟩ := RingData.mem_nearTerms.mp (hF' hZ)
    exact ⟨p, subset_nearSites hρ (hF' hZ) hp, hp⟩
  have h₂ : (R.r : ℝ) ^ 4 / 24 ≤ Real.exp R.r := by
    have h₃ := Real.pow_div_factorial_le_exp (R.r : ℝ) hr0 4
    have h₄ : ((4).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rwa [h₄] at h₃
  have h₃ : 0 ≤ (R.r : ℝ) ^ 3 := by positivity
  have h₄ : 5376 * (R.r : ℝ) ^ 3 ≤ R.r * R.r ^ 3 := mul_le_mul_of_nonneg_right (by linarith) h₃
  calc _ ≤ ∑ Z ∈ F', ‖H.term Z‖ := norm_sum_le _ _
    _ ≤ 112 * R.r ^ 2 * R.r := h₁.trans (mul_le_mul hW hbr' hb (by positivity))
    _ = (5376 * R.r ^ 3) / 48 := by ring
    _ ≤ (R.r * R.r ^ 3) / 48 := by linarith
    _ = R.r ^ 4 / 24 / 2 := by ring
    _ ≤ _ := by linarith

/-- **The setting of a trial at a first ring.** The constants depend only on the range. The balls have a
radius proportional to `r`, and all errors are at most `e^{-r^{1/4}} / 8`. -/
theorem exists_setting (ρ₀ : ℕ) : ∃ (C₀ κ : ℝ), 1 ≤ C₀ ∧ 0 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) (R : RingData L) {D : ℕ}, ρ₀ ≤ R.r₀ →
      C₀ * (1 + b) ≤ Real.log R.r → R.r ≤ 20000 * D → 4 * D ≤ R.r → 1 + b ≤ Real.log R.r ∧
        ∃ Λ T ε₀ : ℝ, 2 * (Λ + 1) ≤ κ * (1 + b) * R.r ∧
          Setting H (R.nearTerms ρ₀) R.rho (R.r + D) (D / 32) Λ T ε₀
            (Real.exp (-(R.r : ℝ) ^ (1 / 4 : ℝ)) / 8) (Real.exp R.r) := by
  have hfc := flowConst_nonneg
  set K₁ := 16 * (flowConst * (ρ₀ + 1)) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  obtain ⟨C₀, hC₀, key⟩ := exists_numbers ρ₀ hK₁0
  refine ⟨C₀, 2 * K₁ + 2, hC₀, by positivity, ?_⟩
  intro L q _ b H R D hρ hlog hD₁ hD₂
  have hb := Restoration.strength_nonneg H
  have h₀ := R.scales
  obtain ⟨hbr, T, ε₀, hsc, e₁, e₂, e₃, e₄, e₅, e₆⟩ :=
    key (l := D / 32) hb hlog (by omega) (by omega)
  have hr1 : (1 : ℝ) ≤ R.r := by exact_mod_cast (by omega : 1 ≤ R.r)
  have hyr : (1 : ℝ) ≤ (1 + b) * R.r := one_le_mul_of_one_le_of_one_le (by linarith) hr1
  have hnorm : ∀ F' ⊆ R.nearTerms ρ₀, ‖∑ Z ∈ F', H.term Z‖ ≤ Real.exp R.r := fun F' hF' =>
    (norm_sum_near_le H hρ hbr hF').trans (by linarith [Real.exp_pos (R.r : ℝ)])
  refine ⟨hbr, K₁ * (1 + b) * R.r, T, ε₀, by linarith, ?_⟩
  exact
    { lip := fun u v => (R.rho_le_add u v).trans (Nat.add_le_add_left (supDist_le_dist u v) _)
      term := fun Z hZ => by
        obtain ⟨h₁, p, hp, -⟩ := RingData.mem_nearTerms.mp hZ
        exact ⟨⟨p, hp⟩, h₁⟩
      nonempty := by
        obtain ⟨p, hp⟩ := exists_far_site R
        exact ⟨p, mem_far.mpr (by omega)⟩
      scale := ⟨nearSites R, fun Z hZ _ => subset_nearSites hρ hZ, hsc _ (card_nearSites_le R)⟩
      cost := by
        have h₁ : K₁ * b * R.r ≤ K₁ * (1 + b) * R.r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK₁0) (by linarith)
        calc _ ≤ flowConst * (16 * (ρ₀ + 1) * b * R.r) :=
              mul_le_mul_of_nonneg_left (sum_crossing_le H R hD₂) hfc
          _ = K₁ * b * R.r := by rw [hK₁]; ring
          _ ≤ _ := h₁
      tail := e₁
      time := e₂
      quiet := e₃
      cut_le := e₄
      move_le := e₅
      small := e₆
      inner_le := hnorm _ (filter_subset _ _)
      outer_le := hnorm _ (filter_subset _ _) }

end Ring

section Opened
variable {L q ρ₀ : ℕ} [NeZero L] {b : ℝ} {R : RingData L} {D : ℕ}

theorem inside_eq (R : RingData L) (D : ℕ) : inside (R.nearTerms ρ₀) R.rho (R.r + D) =
    {Z ∈ R.nearTerms ρ₀ | Z ⊆ R.trialDisk D} :=
  filter_congr fun _ _ => forall₂_congr fun _ _ => RingData.mem_trialDisk.symm

theorem outside_eq (R : RingData L) (D : ℕ) : outside (R.nearTerms ρ₀) R.rho (R.r + D) =
    {Z ∈ R.nearTerms ρ₀ | Disjoint Z (R.trialDisk D)} :=
  filter_congr fun _ _ => by
    rw [disjoint_left]
    exact forall₂_congr fun _ _ => by rw [RingData.mem_trialDisk, not_le]

/-- The change of the Hamiltonian by an opening of the ring. -/
def change (R : RingData L) (H : Interaction L q ρ₀ b) (ξ : R.Choice × (R.Arc → Op (Site L) q)) :
    Op (Site L) q :=
  -(∑ Z ∈ R.nearTerms ρ₀ with ¬ R.IsOuter ξ.1 Z, H.term Z) - ∑ α, ξ.2 α

theorem opened_eq (R : RingData L) (H : Interaction L q ρ₀ b) (ξ : R.Choice × (R.Arc → Op (Site L) q)) :
    R.opened H (R.nearTerms ρ₀) ξ.1 ξ.2 = ∑ Z ∈ R.nearTerms ρ₀, H.term Z + change R H ξ := by
  rw [RingData.opened, change, ← sum_filter_add_sum_filter_not (R.nearTerms ρ₀) (fun Z => R.IsOuter ξ.1 Z)]
  abel

omit [NeZero L] in
/-- The scales of the ring are small compared with the width `D` of the margin. -/
theorem margin (hρ : ρ₀ ≤ R.r₀) (hD : R.r ≤ 20000 * D) : 100 * (R.hmax + ρ₀) ≤ D := by
  have h₀ := R.scales
  omega

theorem opened_inside_eq (hρ : ρ₀ ≤ R.r₀) (hD : R.r ≤ 20000 * D) (H : Interaction L q ρ₀ b)
    (ξ : R.Choice × (R.Arc → Op (Site L) q)) :
    R.opened H {Z ∈ R.nearTerms ρ₀ | Z ⊆ R.trialDisk D} ξ.1 ξ.2 =
      ∑ Z ∈ R.nearTerms ρ₀ with Z ⊆ R.trialDisk D, H.term Z + change R H ξ := by
  have h₁ : ({Z ∈ R.nearTerms ρ₀ | ¬ R.IsOuter ξ.1 Z} : Finset (Finset (Site L))) =
      {Z ∈ ({Z ∈ R.nearTerms ρ₀ | Z ⊆ R.trialDisk D} : Finset (Finset (Site L))) | ¬ R.IsOuter ξ.1 Z} := by
    ext Z
    rw [mem_filter, mem_filter, mem_filter]
    refine ⟨fun h => ⟨⟨h.1, fun x hx => RingData.mem_trialDisk.mpr ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    have h₂ := RingData.rho_le_of_not_isOuter (RingData.mem_nearTerms.mp h.1).1 h.2 hx
    have h₃ := margin hρ hD
    omega
  rw [RingData.opened, change, h₁, ← sum_filter_add_sum_filter_not
    ({Z ∈ R.nearTerms ρ₀ | Z ⊆ R.trialDisk D} : Finset (Finset (Site L))) (fun Z => R.IsOuter ξ.1 Z)]
  abel

variable {cap : ℝ}

theorem change_isHermitian (H : Interaction L q ρ₀ b) (ξ : R.Opening q cap) : (change R H ξ.1).IsHermitian :=
  (Setting.hermitian_sum _).neg.sub (EvoAux.isHermitian_sum fun α _ => (ξ.2 α).1)

theorem supportedOn_change (hρ : ρ₀ ≤ R.r₀) (hD : R.r ≤ 20000 * D) (H : Interaction L q ρ₀ b)
    (ξ : R.Opening q cap) : SupportedOn (deep R.rho (R.r + D) (5 * (D / 32))) (change R H ξ.1) := by
  have h₃ := margin hρ hD
  refine (SupportedOn.sum fun Z hZ => (H.support Z).mono fun x hx => mem_deep.mpr ?_).neg.sub
    (SupportedOn.sum fun α _ => (ξ.2 α).2.1.mono fun x hx => mem_deep.mpr ?_)
  · obtain ⟨h₁, h₂⟩ := mem_filter.mp hZ
    have h₄ := RingData.rho_le_of_not_isOuter (RingData.mem_nearTerms.mp h₁).1 h₂ hx
    omega
  · have h₄ := (RingData.rho_of_mem_fld hx).2
    omega

theorem norm_change_le (hρ : ρ₀ ≤ R.r₀) (hbr : 1 + b ≤ Real.log R.r) (hcap : cap ≤ Real.exp (R.r / 2))
    (H : Interaction L q ρ₀ b) (ξ : R.Opening q cap) : ‖change R H ξ.1‖ ≤ Real.exp R.r := by
  have h₀ := R.scales
  have hr6 : (10 : ℝ) ^ 6 ≤ R.r := by exact_mod_cast (by omega : 10 ^ 6 ≤ R.r)
  have hr0 : (0 : ℝ) ≤ R.r := Nat.cast_nonneg _
  have h₁ := norm_sum_near_le H hρ hbr
    (filter_subset (fun Z => ¬ R.IsOuter ξ.1.1 Z) (R.nearTerms ρ₀))
  have h₂ : ‖∑ α, ξ.1.2 α‖ ≤ Real.exp R.r / 2 := by
    have h₃ : (Fintype.card R.Arc : ℝ) ≤ 12 * R.r := by exact_mod_cast R.card_arc_le
    have h₄ : (R.r / 2 : ℝ) ^ 2 / 2 ≤ Real.exp (R.r / 2) := by
      have h₅ := Real.pow_div_factorial_le_exp (R.r / 2 : ℝ) (by linarith) 2
      have h₆ : ((2).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
      rwa [h₆] at h₅
    have h₅ : 24 * (R.r : ℝ) ≤ (R.r / 2 : ℝ) ^ 2 / 2 := by nlinarith
    calc ‖∑ α, ξ.1.2 α‖ ≤ ∑ _α : R.Arc, Real.exp (R.r / 2) :=
          (norm_sum_le _ _).trans (sum_le_sum fun α _ => (ξ.2 α).2.2.trans hcap)
      _ = Fintype.card R.Arc * Real.exp (R.r / 2) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ 12 * R.r * Real.exp (R.r / 2) := mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
      _ ≤ Real.exp (R.r / 2) / 2 * Real.exp (R.r / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp R.r / 2 := by rw [div_mul_eq_mul_div, ← Real.exp_add, add_halves]
  calc _ ≤ ‖∑ Z ∈ R.nearTerms ρ₀ with ¬ R.IsOuter ξ.1.1 Z, H.term Z‖ + ‖∑ α, ξ.1.2 α‖ := by
        rw [change, ← norm_neg (∑ Z ∈ R.nearTerms ρ₀ with ¬ R.IsOuter ξ.1.1 Z, H.term Z)]
        exact norm_sub_le _ _
    _ ≤ _ := by linarith

end Opened

end FirstSquare

open FirstSquare

/-- **The data of a trial with one first square** (Section 15.2). The ring `R` of radius `r` lies in the disk
`R.trialDisk D` of radius `r + D`, and the ordinary terms near this disk are those in `R.nearTerms ρ₀`. The
openings `ξ j` of the ring with the coefficients `a j` are the successes. In the failure all terms that meet
the disk are deleted, and the operator `B` on the collar between the radii `r + D` and `2 r` is added. The
last two fields hold for ALL Hermitian operators `T` beyond the radius `2 r` with norm at most `e^r`. Such a
`T` contains the rest of the Hamiltonian: the ordinary terms far from the disk, and the fields and failure
terms of other trials. -/
structure RingData.IsTrial {L q ρ₀ : ℕ} [NeZero L] {b : ℝ} (R : RingData L) (H : Interaction L q ρ₀ b) (D : ℕ)
    (β ε : ℝ) {cap : ℝ} {n : ℕ} (a : Fin n → ℝ) (ξ : Fin n → R.Opening q cap) (B : Op (Site L) q) (c : ℝ) :
    Prop where
  nonneg : ∀ j, 0 ≤ a j
  herm : B.IsHermitian
  supp : SupportedOn ({p | R.r + D < R.rho p ∧ R.rho p ≤ 2 * R.r} : Finset (Site L)) B
  norm_le : ‖B‖ ≤ β
  /-- The partition function is the weighted sum of the partition functions of the successes and of the
  failure, Eq. (375), up to the relative error `ε`. -/
  balance : ∀ T : Op (Site L) q, T.IsHermitian →
    SupportedOn ({p | 2 * R.r ≤ R.rho p} : Finset (Site L)) T → ‖T‖ ≤ Real.exp R.r →
      |∑ j, a j * Real.exp (Reg.pressure (R.opened H (R.nearTerms ρ₀) (ξ j).1.1 (ξ j).1.2 + T)) +
          Real.exp (c + Reg.pressure
            (∑ Z ∈ R.nearTerms ρ₀ with Disjoint Z (R.trialDisk D), H.term Z + B + T)) -
          Real.exp (Reg.pressure (∑ Z ∈ R.nearTerms ρ₀, H.term Z + T))| ≤
        ε * Real.exp (Reg.pressure (∑ Z ∈ R.nearTerms ρ₀, H.term Z + T))
  /-- The successes have at least one third of the total weight. -/
  success : ∀ T : Op (Site L) q, T.IsHermitian →
    SupportedOn ({p | 2 * R.r ≤ R.rho p} : Finset (Site L)) T → ‖T‖ ≤ Real.exp R.r →
      Real.exp (Reg.pressure (∑ Z ∈ R.nearTerms ρ₀, H.term Z + T)) / 3 ≤
        ∑ j, a j * Real.exp (Reg.pressure (R.opened H (R.nearTerms ρ₀) (ξ j).1.1 (ξ j).1.2 + T))

/-- **The trial with one first square** (Section 15.2). Suppose that the comparison of pressures passes from
the openings of a ring to its disk of radius `r + D` with the loss `c₀ ≤ 1 / 1000`, where `D` is between
`r / 20000` and `r / 4`. Then there are finitely many openings with nonnegative coefficients, a failure term
`B` and a constant `c` as in `RingData.IsTrial`: for all operators far from the disk at once, the original
partition function is the weighted sum of those of the successes and of the failure, and the successes have
at least one third of the weight. The relative error is at most `e^{-r^{1/4}}`, and `B` has norm at most
`κ (1 + b) r`.

The constants `C₀` and `κ` depend only on the range `ρ₀`. The number `n`, the coefficients, the openings, `B`
and `c` do not depend on the far operator. -/
theorem exists_first_square (ρ₀ : ℕ) : ∃ (C₀ κ : ℝ), 1 ≤ C₀ ∧ 0 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} (H : Interaction L q ρ₀ b) (R : RingData L) {D D₀ : ℕ}
      {cap c₀ : ℝ}, ρ₀ ≤ R.r₀ → C₀ * (1 + b) ≤ Real.log R.r → R.r ≤ 20000 * D → 4 * D ≤ R.r → 2 * D₀ ≤ D →
        cap ≤ Real.exp (R.r / 2) → c₀ ≤ 1 / 1000 →
          PressureComparison (R.farSites (R.trialDisk D) D₀)
            (∑ Z ∈ R.nearTerms ρ₀ with Z ⊆ R.trialDisk D, H.term Z)
            (fun ξ : R.Opening q cap => R.opened H {Z ∈ R.nearTerms ρ₀ | Z ⊆ R.trialDisk D} ξ.1.1 ξ.1.2)
            (κ * (1 + b) * R.r) c₀ →
          ∃ (n : ℕ) (a : Fin n → ℝ) (ξ : Fin n → R.Opening q cap) (B : Op (Site L) q) (c : ℝ),
            R.IsTrial H D (κ * (1 + b) * R.r) (Real.exp (-(R.r : ℝ) ^ (1 / 4 : ℝ))) a ξ B c := by
  obtain ⟨C₀, κ, hC₀, hκ, key⟩ := exists_setting ρ₀
  refine ⟨C₀, κ, hC₀, hκ, ?_⟩
  intro L q _ _ b H R D D₀ cap c₀ hρ hlog hD₁ hD₂ hD₀ hcap hc₀ hP
  have h₀ := R.scales
  obtain ⟨hbr, Λ, T₁, ε₀, hΛ, h⟩ := key H R hρ hlog hD₁ hD₂
  have hP' : PressureComparison (ball R.rho (R.r + D) \ deep R.rho (R.r + D) (6 * (D / 32)))
      (∑ Z ∈ inside (R.nearTerms ρ₀) R.rho (R.r + D), H.term Z)
      (fun ξ : R.Opening q cap => ∑ Z ∈ inside (R.nearTerms ρ₀) R.rho (R.r + D), H.term Z + change R H ξ.1)
      (2 * (Λ + 1)) c₀ := by
    rw [inside_eq]
    have e : (fun ξ : R.Opening q cap => R.opened H {Z ∈ R.nearTerms ρ₀ | Z ⊆ R.trialDisk D} ξ.1.1 ξ.1.2) =
        fun ξ => ∑ Z ∈ R.nearTerms ρ₀ with Z ⊆ R.trialDisk D, H.term Z + change R H ξ.1 :=
      funext fun ξ => opened_inside_eq hρ hD₁ H ξ.1
    rw [e] at hP
    refine hP.mono (fun p hp => ?_) hΛ le_rfl
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
    have h₃ := mem_ball.mp h₁
    have h₄ : ¬ R.rho p + 6 * (D / 32) ≤ R.r + D := fun h₅ => h₂ (mem_deep.mpr h₅)
    exact mem_filter.mpr ⟨RingData.mem_trialDisk.mpr h₃, by omega⟩
  obtain ⟨n, a, ξ, B, c, ha, hB, sB, nB, hT⟩ := h.exists_trial (fun ξ : R.Opening q cap =>
    change_isHermitian H ξ) (fun ξ => supportedOn_change hρ hD₁ H ξ) (fun ξ => norm_change_le hρ hbr hcap H ξ)
    hc₀ hP'
  have main : ∀ T : Op (Site L) q, T.IsHermitian →
      SupportedOn ({p | 2 * R.r ≤ R.rho p} : Finset (Site L)) T → ‖T‖ ≤ Real.exp R.r → _ := fun T hTh sT nT =>
    hT T hTh (sT.mono fun p hp => mem_far.mpr (by
      have := (mem_filter_univ p).mp hp
      omega)) nT
  have e₁ : ∀ T j, ∑ Z ∈ R.nearTerms ρ₀, H.term Z + (change R H (ξ j).1 + T) =
      R.opened H (R.nearTerms ρ₀) (ξ j).1.1 (ξ j).1.2 + T := fun T j => by rw [opened_eq, add_assoc]
  have e₂ : 8 * (Real.exp (-(R.r : ℝ) ^ (1 / 4 : ℝ)) / 8) = Real.exp (-(R.r : ℝ) ^ (1 / 4 : ℝ)) := by ring
  simp only [e₁, e₂, outside_eq] at main
  refine ⟨n, a, ξ, B, c, ha, hB, sB.mono fun p hp => ?_, nB.trans hΛ, fun T hTh sT nT => ?_,
    fun T hTh sT nT => (main T hTh sT nT).2⟩
  · obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
    have h₃ : ¬ R.rho p ≤ R.r + D := fun h₅ => mem_compl.mp h₁ (mem_ball.mpr h₅)
    have h₄ : ¬ R.r + D + 6 * (D / 32) ≤ R.rho p := fun h₅ => h₂ (mem_far.mpr h₅)
    exact (mem_filter_univ p).mpr (by omega)
  · rw [add_right_comm (∑ Z ∈ R.nearTerms ρ₀ with Disjoint Z (R.trialDisk D), H.term Z) B T]
    exact (main T hTh sT nT).1

/-- **The trial with one first square for the first ring of the paper**, without the hypothesis on the
pressures. The numerical conditions on the ring are those of Proposition 12, `exists_first_ring_comparison`,
and the disk has the radius `r + D` with `D` between `r / 20000` and `r / 4`. The fields have norm at most
`r^{12 (a + 9)}`. -/
theorem exists_first_trial (ρ₀ q : ℕ) [NeZero q] :
    ∃ (Ch : ℕ) (Cw κ : ℝ), 1 ≤ Ch ∧ 1 ≤ Cw ∧ 0 ≤ κ ∧ ∀ (a k e : ℕ), 2 ≤ a → 1 ≤ e → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) (G : Scales L ρ₀) (R : RingData L) {D : ℕ}
        {v : ℝ},
        G.M = 10000 → R.s = G.s → ρ₀ ≤ R.r₀ → R.Separated →
        C * (1 + b) ≤ Real.log R.s → Ch * R.s ≤ R.hmax → R.hmax ≤ R.s ^ 2 →
        Cw * (1 + b) * Real.log R.s ≤ R.w →
        12 * (ρ₀ + 1) * (1 + b) * R.w ≤ v → v ≤ R.s →
        (4 * e + 4) * Real.log R.s * Real.exp ((trialCost e + 1) * v) ≤ R.N →
        R.N ≤ Real.exp ((trialCost e + 2) * v) →
        4 * (R.K : ℝ) ≤ Real.log R.s ^ k → Real.log R.r ≤ Real.log R.s ^ 4 →
        R.r ≤ 20000 * D → 4 * D ≤ R.r →
        ∃ (n : ℕ) (p : Fin n → ℝ) (ξ : Fin n → R.Opening q ((R.r : ℝ) ^ (12 * (a + 9))))
          (B : Op (Site L) q) (c : ℝ),
          R.IsTrial H D (κ * (1 + b) * R.r) (Real.exp (-(R.r : ℝ) ^ (1 / 4 : ℝ))) p ξ B c := by
  obtain ⟨C₀, κ, hC₀, hκ, trial⟩ := exists_first_square ρ₀
  obtain ⟨Ch, Cw, hCh, hCw, ring⟩ := exists_first_ring_comparison ρ₀ q
  refine ⟨Ch, Cw, κ, hCh, hCw, hκ, fun a k e ha he => ?_⟩
  obtain ⟨C₁, hC₁, ring⟩ := ring a k e (by omega) he
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  refine ⟨C₀ + C₁ + κ + 2000 + 48 * (a + 9), by linarith, ?_⟩
  intro L _ b H G R D v hM hs hρ hg hlog h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hD₁ hD₂
  have hb := Restoration.strength_nonneg H
  have h₀ := R.scales
  have use : ∀ {u : ℝ}, u ≤ C₀ + C₁ + κ + 2000 + 48 * (a + 9) → u * (1 + b) ≤ Real.log R.s := fun hu =>
    (mul_le_mul_of_nonneg_right hu (by linarith)).trans hlog
  have hs2000 : 2000 ≤ Real.log R.s := by
    have := use (u := 2000) (by linarith)
    linarith
  have hs0 : 0 < R.s := by
    rcases Nat.eq_zero_or_pos R.s with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hs2000; linarith
    · exact h
  have hsr : R.s ≤ R.r := by omega
  have hr0 : (0 : ℝ) < R.r := by exact_mod_cast hs0.trans_le hsr
  have hr1 : (1 : ℝ) ≤ R.r := by exact_mod_cast hs0.trans_le hsr
  have hsr' : Real.log R.s ≤ Real.log R.r := Real.log_le_log (by exact_mod_cast hs0) (by exact_mod_cast hsr)
  have hlogr := Real.log_le_self hr0.le
  have hcard : #(R.trialDisk D) ≤ R.r ^ 4 := by
    have h₁₀ : R.trialDisk D ⊆ nearSites R := fun p hp => (mem_filter_univ p).mpr (by
      have := RingData.mem_trialDisk.mp hp
      omega)
    refine (card_le_card h₁₀).trans ((card_nearSites_le R).trans ?_)
    calc 112 * R.r ^ 2 ≤ R.r ^ 2 * R.r ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = R.r ^ 4 := by ring
  have hP := ring H G R (Dsk := R.trialDisk D) (F := {Z ∈ R.nearTerms ρ₀ | Z ⊆ R.trialDisk D}) (D₀ := R.g)
    hM hs hρ hg (use (by linarith)) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hcard le_rfl fun Z hZ _ => (mem_filter.mp hZ).2
  refine trial H R (D₀ := R.g) hρ ((use (by linarith)).trans hsr') hD₁ hD₂ (by omega) ?_ ?_
    (hP.mono Subset.rfl ?_ le_rfl)
  · -- the caps of the fields
    set x := Real.log R.r with hx
    have hrx : (R.r : ℝ) = Real.exp x := (Real.exp_log hr0).symm
    have hxa : 48 * ((a : ℝ) + 9) ≤ x := by
      have := use (u := 48 * (a + 9)) (by linarith)
      nlinarith
    have h₁₀ : 24 * ((a : ℝ) + 9) * x ≤ R.r := by
      have h₁₁ := Real.quadratic_le_exp_of_nonneg (x := x) (by linarith)
      rw [← hrx] at h₁₁
      nlinarith
    calc (R.r : ℝ) ^ (12 * (a + 9)) = Real.exp ((12 * (a + 9) : ℕ) * x) := by rw [Real.exp_nat_mul, ← hrx]
      _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith)
  · -- the loss
    have h₁₀ : 2000 ≤ Real.log R.s ^ a := hs2000.trans (le_self_pow₀ (by linarith) (by omega))
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · -- the norms of the operators on the collar
    have h₁₀ : κ * (1 + b) ≤ R.r := ((use (by linarith)).trans hsr').trans hlogr
    calc κ * (1 + b) * R.r ≤ R.r * R.r := mul_le_mul_of_nonneg_right h₁₀ hr0.le
      _ = (R.r : ℝ) ^ 2 := by ring
      _ ≤ (R.r : ℝ) ^ a := pow_le_pow_right₀ hr1 ha

end GibbsDepth
