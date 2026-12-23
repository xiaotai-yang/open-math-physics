import LocalExpectations.CutVariance
import LocalExpectations.ExplicitStatements

/-!
# The recursion over boxes (Lemma 6 with an explicit constant)

Lemma 6 bounds the conditional variance over all labels in a box by the sum of the conditional variances over
single labels. The short proof in `BoundaryCost.lean` exchanges the letters one after the other. This file is
the second half of the long proof, where the exponent is proportional to the cost of a cut of the thermal
state. It is purely classical: the hypothesis `RegionCuts` (`CutRegions.lean`) says that the labels on the two
sides of every region are almost independent.

**The proof** (Section 5.3 and Figure 3 of the paper).
* `exists_region`: for a box whose first side is the longer one, choose a region that ends in the middle of
  this side. Its other walls lie farther than `2 h` from the box. If the side is a full circle, the region is
  one half of the circle and has two walls in the box. If the shorter side leaves no room for the walls, the
  region contains the full circle in this direction. The sites off the box that are near the box and near a
  wall are the ends of the strips around the walls, and there are only `O(h²)` of them.
* `far_sum_le`: the labels farther than `h` from the box have a total influence that is linear in its sides.
* `exists_step`: one cut. The variance for the box is at most `2 e^w` times the sum of the variances for two
  boxes with the first side `n₁ / 2 + O(h)`. Here `w` is linear in the sides. The variance lemma is in
  `CutVariance.lean`.
* `regionCuts_swap`: the hypothesis is symmetric under the exchange of the axes, so the longer side can always
  be the first one.
* `condVar_box_le`: the recursion. The costs of the cuts along one branch form a geometric series, and the
  exponent is at most `10 (A + 1) (n₁ + n₂)`. It stops at boxes with sides below a fixed size, where the
  trivial bound `condVar_le_of_single` is used.

**The result** is `boundaryCost_of_regionCuts`, the bound of Lemma 6 for all balls. The sum on the right is
over a ball that is four times as large, because the recursion works with boxes, and because a side of more
than two thirds of a circle is replaced by the full circle.
-/

noncomputable section
open Finset GibbsDepth

namespace LocalExpectations

namespace BoxRecursion

/-! ### Arcs -/

section Arcs
variable {L : ℕ} [NeZero L] {a b s x y : ZMod L} {g h k n r : ℕ}

theorem mem_box_iff_val {n₁ n₂ : ℕ} {x : Site L} :
    x ∈ box a b n₁ n₂ ↔ (x.1 - a).val < n₁ ∧ (x.2 - b).val < n₂ := by
  rw [mem_box]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    rw [add_sub_cancel_left, add_sub_cancel_left, ZMod.val_natCast, ZMod.val_natCast]
    exact ⟨(Nat.mod_le i L).trans_lt hi, (Nat.mod_le j L).trans_lt hj⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, h₁, _, h₂, by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel, add_sub_cancel]⟩

/-- The distance from zero of a number of at most one full turn. -/
theorem cyc_natCast (hk : k ≤ L) : cyc (k : ZMod L) = min k (L - k) := by
  rcases hk.lt_or_eq with h | rfl
  · rw [cyc_eq_min, ZMod.val_natCast_of_lt h]
  · rw [ZMod.natCast_self, cyc_zero, Nat.sub_self, Nat.min_zero]

/-- The distance from the end of an arc. -/
theorem cyc_sub_end (x s : ZMod L) (hk : k ≤ L) : cyc (x - (s + (k : ZMod L))) =
    min (((x - s).val - k) + (k - (x - s).val)) (L - (((x - s).val - k) + (k - (x - s).val))) := by
  have h0 := ZMod.val_lt (x - s)
  have e : x - s = (((x - s).val : ℕ) : ZMod L) := (ZMod.natCast_zmod_val _).symm
  rcases le_total k (x - s).val with h | h
  · rw [Nat.sub_eq_zero_of_le h, add_zero, ← cyc_natCast (by omega), Nat.cast_sub h, ← e, sub_sub]
  · rw [Nat.sub_eq_zero_of_le h, zero_add, ← cyc_natCast (by omega), Nat.cast_sub h, ← e, ← cyc_neg]
    congr 1
    ring

/-- A shift of the origin by `g` to the left. -/
theorem val_sub_shift (hg : (x - a).val + g < L) : (x - (a - (g : ZMod L))).val = (x - a).val + g := by
  have e : x - (a - (g : ZMod L)) = (((x - a).val + g : ℕ) : ZMod L) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  rw [e, ZMod.val_natCast_of_lt hg]

/-- A shift of the origin by `k` to the right. -/
theorem val_sub_add (hk : k ≤ L) : (x - (a + (k : ZMod L))).val =
    if k ≤ (x - a).val then (x - a).val - k else (x - a).val + L - k := by
  have h0 := ZMod.val_lt (x - a)
  rw [← sub_sub]
  split_ifs with h
  · have e : ((k : ZMod L)).val = k := ZMod.val_natCast_of_lt (h.trans_lt h0)
    rw [ZMod.val_sub (by rw [e]; exact h), e]
  · have e : x - a - (k : ZMod L) = (((x - a).val + (L - k) : ℕ) : ZMod L) := by
      rw [Nat.cast_add, Nat.cast_sub hk, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val, sub_eq_add_neg]
    rw [e, ZMod.val_natCast_of_lt (by omega)]
    omega

/-- **Crossing the end of an arc.** If only one of two near points lies in an arc, then the points are near
one of its ends. -/
theorem cyc_le_of_cross (hk : k ≤ L) (hxy : (x - s).val < k ↔ ¬ (y - s).val < k) (h : cyc (x - y) ≤ r) :
    cyc (x - s) ≤ r ∨ cyc (x - (s + (k : ZMod L))) ≤ r := by
  have hx := ZMod.val_lt (x - s)
  have hy := ZMod.val_lt (y - s)
  have e : x - y = (x - s) - (y - s) := by ring
  have h1 : cyc (x - s) = min (x - s).val (L - (x - s).val) := cyc_eq_min _
  have h2 := cyc_sub_end x s hk
  rcases le_total (y - s).val (x - s).val with h3 | h3
  · rw [e, cyc_sub_of_le h3] at h
    omega
  · rw [e, cyc_sub_comm, cyc_sub_of_le h3] at h
    omega

/-- **The second side of the region.** Every arc of length `n` lies in an arc whose ends are farther than
`2 h` from it, or in the full circle. -/
theorem exists_side (hn : 0 < n) (hnL : n ≤ L) (b : ZMod L) (h : ℕ) : ∃ (s : ZMod L) (k : ℕ), 1 ≤ k ∧ k ≤ L ∧
    k ≤ n + (4 * h + 2) ∧ (∀ y, (y - b).val < n → (y - s).val < k) ∧
      ∀ x y, (y - b).val < n → cyc (x - y) ≤ h → k < L →
        h < cyc (x - s) ∧ h < cyc (x - (s + (k : ZMod L))) := by
  rcases le_or_gt (n + 2 * (2 * h + 1)) L with hL | hL
  · refine ⟨b - ((2 * h + 1 : ℕ) : ZMod L), n + 2 * (2 * h + 1), by omega, hL, by omega, fun y hy => ?_,
      fun x y hy hxy _ => ?_⟩
    · rw [val_sub_shift (by omega)]
      omega
    · have e : b - ((2 * h + 1 : ℕ) : ZMod L) + ((n + 2 * (2 * h + 1) : ℕ) : ZMod L) =
          b + ((n + (2 * h + 1) : ℕ) : ZMod L) := by push_cast; ring
      have h1 : cyc (y - (b - ((2 * h + 1 : ℕ) : ZMod L))) = min ((y - b).val + (2 * h + 1))
          (L - ((y - b).val + (2 * h + 1))) := by rw [cyc_eq_min, val_sub_shift (by omega)]
      have h2 := cyc_sub_end y b (k := n + (2 * h + 1)) (by omega)
      have h3 := cyc_sub_le y x (b - ((2 * h + 1 : ℕ) : ZMod L))
      have h4 := cyc_sub_le y x (b + ((n + (2 * h + 1) : ℕ) : ZMod L))
      rw [cyc_sub_comm y x] at h3 h4
      rw [e]
      omega
  · exact ⟨b, L, NeZero.one_le, le_rfl, by omega, fun y _ => ZMod.val_lt _,
      fun x y _ _ h => absurd h (lt_irrefl _)⟩

/-- **The first side of the region, and the cut of the longer side.** An arc of length `n` is cut in the
middle, and a full circle at two opposite points. The region is the arc of length `k` from `s`. The smaller
arcs from `a'` and `a''` contain all points of the arc that are not deep inside or outside of the region. The
ends of the region that lie outside of the arc are far from it. -/
theorem exists_cut (hn : 20 * h + 40 ≤ n) (g₁ : 3 * n ≤ 2 * L ∨ n = L) (a : ZMod L) :
    ∃ (s : ZMod L) (k : ℕ) (a' a'' : ZMod L) (m' m'' : ℕ), 1 ≤ k ∧ k ≤ L ∧ k ≤ n + (2 * h + 1) ∧
      (3 * m' ≤ 2 * L ∧ 3 * m'' ≤ 2 * L) ∧ (2 * m' ≤ n + 4 * h + 5 ∧ 2 * m'' ≤ n + 4 * h + 5) ∧
      (∀ x, (x - a').val < m' → (x - a).val < n) ∧ (∀ x, (x - a'').val < m'' → (x - a).val < n) ∧
      (∀ x, (x - a).val < n → ¬ (x - a').val < m' →
        (x - s).val < k ∧ h < cyc (x - s) ∧ h < cyc (x - (s + (k : ZMod L)))) ∧
      (∀ x, (x - a).val < n → ¬ (x - a'').val < m'' →
        ¬ (x - s).val < k ∧ h < cyc (x - s) ∧ h < cyc (x - (s + (k : ZMod L)))) ∧
      ∀ x y, (y - a).val < n → cyc (x - y) ≤ h →
        cyc (x - s) ≤ h ∨ cyc (x - (s + (k : ZMod L))) ≤ h → (x - a).val < n := by
  rcases g₁ with g₁ | rfl
  · -- the region starts to the left of the arc and ends in the middle
    have e : a - ((2 * h + 1 : ℕ) : ZMod L) + ((2 * h + 1 + n / 2 : ℕ) : ZMod L) =
        a + ((n / 2 : ℕ) : ZMod L) := by push_cast; ring
    have dist_s (x : ZMod L) (hx : (x - a).val < n) : cyc (x - (a - ((2 * h + 1 : ℕ) : ZMod L))) =
        min ((x - a).val + (2 * h + 1)) (L - ((x - a).val + (2 * h + 1))) := by
      rw [cyc_eq_min, val_sub_shift (by omega)]
    have dist_e (x : ZMod L) := cyc_sub_end x a (k := n / 2) (by omega)
    refine ⟨a - ((2 * h + 1 : ℕ) : ZMod L), 2 * h + 1 + n / 2, a + ((n / 2 - (h + 1) : ℕ) : ZMod L), a,
      n - (n / 2 - (h + 1)), n / 2 + (h + 1), by omega, by omega, by omega, by omega, by omega,
      fun x hx => ?_, fun x hx => by omega, fun x hx hx' => ?_, fun x hx hx' => ?_, fun x y hy hxy hx => ?_⟩
    · have h0 := ZMod.val_lt (x - a)
      rw [val_sub_add (by omega)] at hx
      split_ifs at hx <;> omega
    · have h1 := dist_s x hx
      have h2 := dist_e x
      rw [val_sub_add (by omega)] at hx'
      rw [e, val_sub_shift (by omega)]
      split_ifs at hx' <;> omega
    · have h1 := dist_s x hx
      have h2 := dist_e x
      rw [e, val_sub_shift (by omega)]
      omega
    · have h0 := ZMod.val_lt (x - a)
      have h1 := dist_s y hy
      have h2 := dist_e x
      have h3 := cyc_sub_le y x (a - ((2 * h + 1 : ℕ) : ZMod L))
      rw [cyc_sub_comm y x] at h3
      rw [e] at hx
      omega
  · -- the region is one half of the circle
    have dist_s (x : ZMod n) : cyc (x - a) = min (x - a).val (n - (x - a).val) := cyc_eq_min _
    have dist_e (x : ZMod n) := cyc_sub_end x a (k := n / 2) (by omega)
    refine ⟨a, n / 2, a + ((n / 2 - (h + 1) : ℕ) : ZMod n), a + ((n - (h + 1) : ℕ) : ZMod n),
      n - n / 2 + 2 * (h + 1), n / 2 + 2 * (h + 1), by omega, by omega, by omega, by omega, by omega,
      fun x _ => ZMod.val_lt _, fun x _ => ZMod.val_lt _, fun x hx hx' => ?_, fun x hx hx' => ?_,
      fun x y _ _ _ => ZMod.val_lt _⟩
    · have h1 := dist_s x
      have h2 := dist_e x
      rw [val_sub_add (by omega)] at hx'
      split_ifs at hx' <;> omega
    · have h1 := dist_s x
      have h2 := dist_e x
      rw [val_sub_add (by omega)] at hx'
      split_ifs at hx' <;> omega

end Arcs

/-! ### Walls of boxes -/

section Walls
variable {L : ℕ} [NeZero L] {a b s₁ s₂ : ZMod L} {n₁ n₂ k₁ k₂ h r : ℕ} {x : Site L}

/-- A site near the other side of a box is near one of the four walls. A full circle has no walls. -/
theorem near_of_mem_wall (hk₁ : k₁ ≤ L) (hk₂ : k₂ ≤ L) (hx : x ∈ wall (box s₁ s₂ k₁ k₂) r) :
    (k₁ < L ∧ (cyc (x.1 - s₁) ≤ r ∨ cyc (x.1 - (s₁ + (k₁ : ZMod L))) ≤ r)) ∨
      (k₂ < L ∧ (cyc (x.2 - s₂) ≤ r ∨ cyc (x.2 - (s₂ + (k₂ : ZMod L))) ≤ r)) := by
  obtain ⟨y, hy, hd⟩ := mem_wall.mp hx
  rw [mem_box_iff_val, mem_box_iff_val] at hy
  have full (k : ℕ) (hk : k ≤ L) (u v : ZMod L) (h : u.val < k ↔ ¬ v.val < k) : k < L := by
    have h1 := ZMod.val_lt u
    have h2 := ZMod.val_lt v
    omega
  by_cases h1 : (x.1 - s₁).val < k₁ ↔ (y.1 - s₁).val < k₁
  · have h2 : (x.2 - s₂).val < k₂ ↔ ¬ (y.2 - s₂).val < k₂ := by tauto
    exact Or.inr ⟨full _ hk₂ _ _ h2, cyc_le_of_cross hk₂ h2 ((Site.cyc_snd_le x y).trans hd)⟩
  · have h2 : (x.1 - s₁).val < k₁ ↔ ¬ (y.1 - s₁).val < k₁ := by tauto
    exact Or.inl ⟨full _ hk₁ _ _ h2, cyc_le_of_cross hk₁ h2 ((Site.cyc_fst_le x y).trans hd)⟩

/-- The number of points near one of two points of a circle. -/
theorem card_near_le (p q : ZMod L) (h : ℕ) :
    #({u | cyc (u - p) ≤ h ∨ cyc (u - q) ≤ h} : Finset (ZMod L)) ≤ 2 * (2 * h + 1) := by
  rw [filter_or, two_mul]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine le_trans (le_of_eq (congrArg card (filter_congr fun u _ => ?_))) (card_cyc_le p h)
    rw [cyc_sub_comm]
  · refine le_trans (le_of_eq (congrArg card (filter_congr fun u _ => ?_))) (card_cyc_le q h)
    rw [cyc_sub_comm]

/-- **The region for one cut** (Figure 3). For every box whose longer side is at least `20 h + 40` there are a
region and two smaller boxes in the box. The sites of the box outside of the first smaller box lie deep in the
region, and the sites of the box outside of the second one lie deep in its complement. Only `O(h²)` sites near
the box and off the box are near the walls of the region. -/
theorem exists_region (hn₁ : 20 * h + 40 ≤ n₁) (g₁ : 3 * n₁ ≤ 2 * L ∨ n₁ = L) (hn₂ : 0 < n₂) (hn₂L : n₂ ≤ L)
    (a b : ZMod L) : ∃ (s₁ s₂ a' a'' : ZMod L) (k₁ k₂ m' m'' : ℕ), (1 ≤ k₁ ∧ k₁ ≤ L ∧ 1 ≤ k₂ ∧ k₂ ≤ L) ∧
      k₁ + k₂ ≤ n₁ + n₂ + (6 * h + 3) ∧ (3 * m' ≤ 2 * L ∧ 3 * m'' ≤ 2 * L) ∧
      (2 * m' ≤ n₁ + 4 * h + 5 ∧ 2 * m'' ≤ n₁ + 4 * h + 5) ∧
      (box a' b m' n₂ ⊆ box a b n₁ n₂ ∧ box a'' b m'' n₂ ⊆ box a b n₁ n₂) ∧
      (∀ x ∈ box a b n₁ n₂, x ∉ box a' b m' n₂ →
        x ∈ (box a b n₁ n₂ ∩ box s₁ s₂ k₁ k₂) \ wall (box s₁ s₂ k₁ k₂) h) ∧
      (∀ x ∈ box a b n₁ n₂, x ∉ box a'' b m'' n₂ →
        x ∈ (box a b n₁ n₂ \ box s₁ s₂ k₁ k₂) \ wall (box s₁ s₂ k₁ k₂) h) ∧
      #{x ∈ wall (box s₁ s₂ k₁ k₂) h | x ∉ box a b n₁ n₂ ∧ ∃ y ∈ box a b n₁ n₂, Site.dist x y ≤ h} ≤
        4 * (2 * h + 1) ^ 2 := by
  obtain ⟨s₁, k₁, a', a'', m', m'', c1, c2, c3, c4, c5, i', i'', in₁, out₁, far₁⟩ := exists_cut hn₁ g₁ a
  obtain ⟨s₂, k₂, d1, d2, d3, in₂, far₂⟩ := exists_side hn₂ hn₂L b h
  -- the sites near the box are far from the walls along the longer side
  have hfar (x y : Site L) (hy : y ∈ box a b n₁ n₂) (hd : Site.dist x y ≤ h)
      (hx : x ∈ wall (box s₁ s₂ k₁ k₂) h) :
      cyc (x.1 - s₁) ≤ h ∨ cyc (x.1 - (s₁ + (k₁ : ZMod L))) ≤ h := by
    rcases near_of_mem_wall c2 d2 hx with ⟨-, h1⟩ | ⟨h1, h2⟩
    · exact h1
    · have h3 := far₂ x.2 y.2 (mem_box_iff_val.mp hy).2 ((Site.cyc_snd_le x y).trans hd) h1
      omega
  have h0 (x : Site L) : Site.dist x x ≤ h := by rw [Site.dist_self]; exact Nat.zero_le h
  refine ⟨s₁, s₂, a', a'', k₁, k₂, m', m'', ⟨c1, c2, d1, d2⟩, by omega, c4, c5,
    ⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx hx' => ?_, fun x hx hx' => ?_, ?_⟩
  · rw [mem_box_iff_val] at hx ⊢
    exact ⟨i' _ hx.1, hx.2⟩
  · rw [mem_box_iff_val] at hx ⊢
    exact ⟨i'' _ hx.1, hx.2⟩
  · have hx₀ := mem_box_iff_val.mp hx
    obtain ⟨h1, h2, h3⟩ := in₁ x.1 hx₀.1 fun h => hx' (mem_box_iff_val.mpr ⟨h, hx₀.2⟩)
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx, mem_box_iff_val.mpr ⟨h1, in₂ _ hx₀.2⟩⟩, fun hw => ?_⟩
    have h4 := hfar x x hx (h0 x) hw
    omega
  · have hx₀ := mem_box_iff_val.mp hx
    obtain ⟨h1, h2, h3⟩ := out₁ x.1 hx₀.1 fun h => hx' (mem_box_iff_val.mpr ⟨h, hx₀.2⟩)
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx, fun h => h1 (mem_box_iff_val.mp h).1⟩, fun hw => ?_⟩
    have h4 := hfar x x hx (h0 x) hw
    omega
  · -- the two ends of the strips
    calc _ ≤ #(({u | cyc (u - s₁) ≤ h ∨ cyc (u - (s₁ + (k₁ : ZMod L))) ≤ h} : Finset (ZMod L)) ×ˢ
          ({u | cyc (u - b) ≤ h ∨ cyc (u - (b + (n₂ : ZMod L))) ≤ h} : Finset (ZMod L))) := by
          refine card_le_card fun x hx => ?_
          obtain ⟨hw, hxS, y, hy, hd⟩ := mem_filter.mp hx
          have hy₀ := mem_box_iff_val.mp hy
          have h1 := hfar x y hy hd hw
          have h2 := far₁ x.1 y.1 hy₀.1 ((Site.cyc_fst_le x y).trans hd) h1
          refine mem_product.mpr ⟨(mem_filter_univ _).mpr h1, (mem_filter_univ _).mpr ?_⟩
          refine cyc_le_of_cross hn₂L (y := y.2) (iff_of_false (fun h => hxS ?_) (not_not.mpr hy₀.2))
            ((Site.cyc_snd_le x y).trans hd)
          exact mem_box_iff_val.mpr ⟨h2, h⟩
      _ ≤ 2 * (2 * h + 1) * (2 * (2 * h + 1)) := by
          rw [card_product]
          exact Nat.mul_le_mul (card_near_le _ _ h) (card_near_le _ _ h)
      _ = _ := by ring

end Walls

/-! ### Exchange of the axes -/

section Swap
variable {L : ℕ} [NeZero L] {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]
  {pos : I → Site L} {π : (I → 𝒜) → ℝ}

omit [NeZero L] in
theorem dist_swap (x y : Site L) : Site.dist x.swap y.swap = Site.dist x y := by
  rw [Site.dist, Site.dist, add_comm]
  rfl

theorem mem_box_swap {a b : ZMod L} {n₁ n₂ : ℕ} {x : Site L} :
    x.swap ∈ box b a n₂ n₁ ↔ x ∈ box a b n₁ n₂ := by
  rw [mem_box_iff_val, mem_box_iff_val]
  exact and_comm

theorem mem_wall_swap {a b : ZMod L} {n₁ n₂ r : ℕ} {x : Site L} :
    x.swap ∈ wall (box b a n₂ n₁) r ↔ x ∈ wall (box a b n₁ n₂) r := by
  rw [mem_wall, mem_wall]
  constructor
  · rintro ⟨y, hy, hd⟩
    refine ⟨y.swap, ?_, by rw [← dist_swap, Prod.swap_swap]; exact hd⟩
    rwa [← mem_box_swap, ← mem_box_swap (x := y.swap), Prod.swap_swap]
  · rintro ⟨y, hy, hd⟩
    exact ⟨y.swap, by rwa [mem_box_swap, mem_box_swap], by rwa [dist_swap]⟩

/-- **The hypothesis on the regions is symmetric** under the exchange of the axes. -/
theorem regionCuts_swap {h : ℕ} {A E T C₁ C : ℝ} (hr : RegionCuts pos π h A E T C₁ C) :
    RegionCuts (fun i => (pos i).swap) π h A E T C₁ C := by
  intro S a b n₁ n₂ h1 h2 h3 h4
  -- the reflected set
  set S' : Finset (Site L) := univ.filter fun x => x.swap ∈ S with hS'
  have mS (x : Site L) : x ∈ S' ↔ x.swap ∈ S := by rw [hS', mem_filter_univ]
  have mb (x : Site L) : x ∈ box b a n₂ n₁ ↔ x.swap ∈ box a b n₁ n₂ := mem_box_swap.symm
  have mw (x : Site L) : x ∈ wall (box b a n₂ n₁) h ↔ x.swap ∈ wall (box a b n₁ n₂) h := mem_wall_swap.symm
  have near (x : Site L) (P : ℕ → Prop) :
      (∃ y ∈ S', P (Site.dist x y)) ↔ ∃ y ∈ S, P (Site.dist x.swap y) := by
    constructor
    · rintro ⟨y, hy, hd⟩
      exact ⟨y.swap, (mS y).mp hy, by rwa [dist_swap]⟩
    · rintro ⟨y, hy, hd⟩
      exact ⟨y.swap, (mS _).mpr (by rwa [Prod.swap_swap]), by rwa [← dist_swap, Prod.swap_swap]⟩
  have hcut := hr S' b a n₂ n₁ h3 h4 h1 h2
  have e1 : labelsAt pos S' = labelsAt (fun i => (pos i).swap) S := by
    ext i; rw [mem_labelsAt, mem_labelsAt, mS]
  have e2 : labelsAt pos ((S' ∩ box b a n₂ n₁) \ wall (box b a n₂ n₁) h) =
      labelsAt (fun i => (pos i).swap) ((S ∩ box a b n₁ n₂) \ wall (box a b n₁ n₂) h) := by
    ext i; rw [mem_labelsAt, mem_labelsAt, mem_sdiff, mem_inter, mem_sdiff, mem_inter, mS, mb, mw]
  have e3 : labelsAt pos ((S' \ box b a n₂ n₁) \ wall (box b a n₂ n₁) h) =
      labelsAt (fun i => (pos i).swap) ((S \ box a b n₁ n₂) \ wall (box a b n₁ n₂) h) := by
    ext i; rw [mem_labelsAt, mem_labelsAt, mem_sdiff, mem_sdiff, mem_sdiff, mem_sdiff, mS, mb, mw]
  have e4 : #{x ∈ wall (box b a n₂ n₁) h | x ∉ S' ∧ ∃ y ∈ S', Site.dist x y ≤ h} =
      #{x ∈ wall (box a b n₁ n₂) h | x ∉ S ∧ ∃ y ∈ S, Site.dist x y ≤ h} := by
    refine card_nbij' Prod.swap Prod.swap (fun x hx => ?_) (fun x hx => ?_) (fun x _ => Prod.swap_swap x)
      fun x _ => Prod.swap_swap x
    · rw [mem_coe, mem_filter] at hx ⊢
      rwa [mw, mS, near x fun d => d ≤ h] at hx
    · rw [mem_coe, mem_filter] at hx ⊢
      rwa [mw, mS, near x.swap fun d => d ≤ h, Prod.swap_swap]
  have e5 (i : I) : ∑ j with ∀ y ∈ S', h < Site.dist (pos j) y,
        C₁ * Real.exp (-(Site.dist (pos i) (pos j) / C)) =
      ∑ j with ∀ y ∈ S, h < Site.dist (pos j).swap y,
        C₁ * Real.exp (-(Site.dist (pos i).swap (pos j).swap / C)) := by
    refine sum_congr (filter_congr fun j _ => ?_) fun j _ => by rw [dist_swap]
    have h5 := not_congr (near (pos j) fun d => d ≤ h)
    push Not at h5
    exact h5
  rw [e2, e3, e4, e1, sum_congr rfl fun i _ => e5 i, add_comm (n₂ : ℝ)] at hcut
  exact hcut

end Swap

section Recursion
variable {L : ℕ} [NeZero L] {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]
  {pos : I → Site L} {π : (I → 𝒜) → ℝ} {N₀ n₁ n₂ n₀ h : ℕ} {A E T T' C₁ C a₁ E₁ : ℝ}

/-! ### The labels far from a box -/

omit [DecidableEq I] in
/-- **The influence of the far labels.** The sum of the mixed differences between the labels in a box and the
labels farther than `h` from it is at most linear in the sides of the box, if `h` is large. -/
theorem far_sum_le (hN : ∀ x, #{i | pos i = x} ≤ N₀) (hC₁ : 0 ≤ C₁) (hC : 1 ≤ C)
    (hh : C₁ * N₀ ^ 2 * (32 * (1 + 2 * C) ^ 3) * Real.exp (-(h / (2 * C))) ≤ 1) (a b : ZMod L) (n₁ n₂ : ℕ) :
    ∑ i ∈ labelsAt pos (box a b n₁ n₂), ∑ j with ∀ y ∈ box a b n₁ n₂, h < Site.dist (pos j) y,
      C₁ * Real.exp (-(Site.dist (pos i) (pos j) / C)) ≤ n₁ + n₂ := by
  classical
  have hΛ : 0 < 2 * C := by linarith
  set Λ := 2 * C with hΛ'
  set P := labelsAt pos (box a b n₁ n₂) with hP
  set q := C₁ * Real.exp (-(h / Λ)) / Λ with hq
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hC₁ (Real.exp_pos _).le) hΛ.le
  set S₁ : Finset I := {j | n₁ ≤ ((pos j).1 - a).val} with hS₁
  set S₂ : Finset I := {j | n₂ ≤ ((pos j).2 - b).val} with hS₂
  let F : I → I → ℝ := fun i j => Λ * Real.exp (-(Site.dist (pos i) (pos j) / Λ))
  have hF0 (i j : I) : 0 ≤ F i j := mul_nonneg hΛ.le (Real.exp_pos _).le
  have hP' (i : I) (hi : i ∈ P) : ((pos i).1 - a).val < n₁ ∧ ((pos i).2 - b).val < n₂ :=
    mem_box_iff_val.mp (mem_labelsAt.mp hi)
  -- one pair
  have h1 (i : I) (hi : i ∈ P) : ∑ j with ∀ y ∈ box a b n₁ n₂, h < Site.dist (pos j) y,
      C₁ * Real.exp (-(Site.dist (pos i) (pos j) / C)) ≤ q * (∑ j ∈ S₁, F i j + ∑ j ∈ S₂, F i j) := by
    calc _ ≤ ∑ j with ∀ y ∈ box a b n₁ n₂, h < Site.dist (pos j) y, q * F i j := by
          refine sum_le_sum fun j hj => ?_
          have h2 := (mem_filter.mp hj).2 (pos i) (mem_labelsAt.mp hi)
          rw [Site.dist_comm] at h2
          have h3 : (h : ℝ) / Λ ≤ Site.dist (pos i) (pos j) / Λ :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr h2.le) hΛ.le
          have h4 : (Site.dist (pos i) (pos j) : ℝ) / C =
              Site.dist (pos i) (pos j) / Λ + Site.dist (pos i) (pos j) / Λ := by
            rw [hΛ']; field_simp; ring
          have h5 : q * F i j =
              C₁ * (Real.exp (-(h / Λ)) * Real.exp (-(Site.dist (pos i) (pos j) / Λ))) := by
            change C₁ * Real.exp (-(h / Λ)) / Λ * (Λ * _) = _
            field_simp
          rw [h5, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [h4]; linarith)) hC₁
      _ ≤ ∑ j ∈ S₁ ∪ S₂, q * F i j := by
          refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => mul_nonneg hq0 (hF0 i j)
          by_contra h2
          rw [mem_union, hS₁, hS₂, mem_filter_univ, mem_filter_univ, not_or, not_le, not_le] at h2
          have h3 := (mem_filter.mp hj).2 (pos j) (mem_box_iff_val.mpr h2)
          rw [Site.dist_self] at h3
          exact absurd h3 (Nat.not_lt_zero _)
      _ ≤ _ := by
          have h2 := sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := fun j => q * F i j)
          have h3 : 0 ≤ ∑ j ∈ S₁ ∩ S₂, q * F i j := sum_nonneg fun j _ => mul_nonneg hq0 (hF0 i j)
          rw [mul_add, mul_sum, mul_sum]
          linarith
  -- the pairs that are separated along one of the two axes
  have h2 : ∑ i ∈ P, ∑ j ∈ S₁, F i j ≤ 4 * N₀ ^ 2 * Λ * (1 + Λ) ^ 3 * n₂ :=
    BoundaryCost.sum_mixed_le hΛ hN a b n₂ n₁ (fun i hi => ⟨(hP' i hi).1.le, (hP' i hi).2⟩)
      fun i hi => (mem_filter.mp hi).2
  have h3 : ∑ i ∈ P, ∑ j ∈ S₂, F i j ≤ 4 * N₀ ^ 2 * Λ * (1 + Λ) ^ 3 * n₁ := by
    have h4 := BoundaryCost.sum_mixed_le (pos := fun i => (pos i).swap) hΛ
      (fun x => by simpa only [Prod.swap_eq_iff_eq_swap] using hN x.swap) b a n₁ n₂ (P := P) (S := S₂)
      (fun i hi => ⟨(hP' i hi).2.le, (hP' i hi).1⟩) fun i hi => (mem_filter.mp hi).2
    simpa only [dist_swap] using h4
  have h4 : q * (4 * N₀ ^ 2 * Λ * (1 + Λ) ^ 3) * 8 ≤ 1 := by
    refine le_trans (le_of_eq ?_) hh
    rw [hq]
    field_simp
    ring
  have h5 : 0 ≤ q * (4 * N₀ ^ 2 * Λ * (1 + Λ) ^ 3) := mul_nonneg hq0 (by positivity)
  calc _ ≤ ∑ i ∈ P, q * (∑ j ∈ S₁, F i j + ∑ j ∈ S₂, F i j) := sum_le_sum h1
    _ = q * (∑ i ∈ P, ∑ j ∈ S₁, F i j + ∑ i ∈ P, ∑ j ∈ S₂, F i j) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ q * (4 * N₀ ^ 2 * Λ * (1 + Λ) ^ 3 * n₂ + 4 * N₀ ^ 2 * Λ * (1 + Λ) ^ 3 * n₁) :=
        mul_le_mul_of_nonneg_left (add_le_add h2 h3) hq0
    _ = q * (4 * N₀ ^ 2 * Λ * (1 + Λ) ^ 3) * (n₁ + n₂) := by ring
    _ ≤ 1 * (n₁ + n₂) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := one_mul _

/-! ### One cut -/

/-- **One cut.** The variance for a box is bounded by the variances for two boxes that contain a little more
than one half of it. The first side is cut. -/
theorem exists_step (hr : RegionCuts pos π h A E T' C₁ C) (hπ : ∀ z, 0 < π z) (hA : 0 ≤ A) (hT' : 0 ≤ T')
    (hfar : ∀ (a b : ZMod L) (n₁ n₂ : ℕ), ∑ i ∈ labelsAt pos (box a b n₁ n₂),
      ∑ j with ∀ y ∈ box a b n₁ n₂, h < Site.dist (pos j) y,
        C₁ * Real.exp (-(Site.dist (pos i) (pos j) / C)) ≤ n₁ + n₂)
    (hn₁ : 20 * h + 40 ≤ n₁) (g₁ : 3 * n₁ ≤ 2 * L ∨ n₁ = L) (hn₂ : 0 < n₂) (hn₂L : n₂ ≤ L)
    (a b : ZMod L) (f : (I → 𝒜) → ℝ) : ∃ (a' a'' : ZMod L) (m' m'' : ℕ),
      (3 * m' ≤ 2 * L ∧ 3 * m'' ≤ 2 * L) ∧ (2 * m' ≤ n₁ + 4 * h + 5 ∧ 2 * m'' ≤ n₁ + 4 * h + 5) ∧
      (box a' b m' n₂ ⊆ box a b n₁ n₂ ∧ box a'' b m'' n₂ ⊆ box a b n₁ n₂) ∧
      condVar π (labelsAt pos (box a b n₁ n₂)) f ≤ 2 * Real.exp ((A + 1) * (n₁ + n₂) +
        (A * (6 * h + 3) + E + T' * (4 * (2 * h + 1) ^ 2))) *
          (condVar π (labelsAt pos (box a' b m' n₂)) f + condVar π (labelsAt pos (box a'' b m'' n₂)) f) := by
  obtain ⟨s₁, s₂, a', a'', k₁, k₂, m', m'', ⟨c1, c2, d1, d2⟩, hk, hm, hm', ⟨i', i''⟩, hX, hY, hcard⟩ :=
    exists_region hn₁ g₁ hn₂ hn₂L a b
  refine ⟨a', a'', m', m'', hm, hm', ⟨i', i''⟩, ?_⟩
  have h1 := (hr (box a b n₁ n₂) s₁ s₂ k₁ k₂ c1 c2 d1 d2).mono hπ (w' := (A + 1) * (n₁ + n₂) +
      (A * (6 * h + 3) + E + T' * (4 * (2 * h + 1) ^ 2))) (by
    have h2 : ((k₁ : ℝ) + k₂) ≤ n₁ + n₂ + (6 * h + 3) := by exact_mod_cast hk
    have h3 := mul_le_mul_of_nonneg_left h2 hA
    have h4 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hcard) hT'
    have h5 := hfar a b n₁ n₂
    push_cast at h4
    linarith)
  refine (h1.condVar_le hπ (fun i hi => ?_) (fun i hi => ?_) (disjoint_left.mpr fun i hi hi' => ?_) f).trans
    (mul_le_mul_of_nonneg_left (add_le_add (condVar_mono hπ (fun i hi => ?_) f)
      (condVar_mono hπ (fun i hi => ?_) f)) (by positivity))
  · rw [mem_labelsAt] at hi ⊢
    exact (mem_inter.mp (mem_sdiff.mp hi).1).1
  · rw [mem_labelsAt] at hi ⊢
    exact (mem_sdiff.mp (mem_sdiff.mp hi).1).1
  · rw [mem_labelsAt] at hi hi'
    exact (mem_sdiff.mp (mem_sdiff.mp hi').1).2 (mem_inter.mp (mem_sdiff.mp hi).1).2
  · rw [mem_sdiff, mem_labelsAt, mem_labelsAt] at hi
    rw [mem_labelsAt]
    by_contra h2
    exact hi.2 (hX _ hi.1 h2)
  · rw [mem_sdiff, mem_labelsAt, mem_labelsAt] at hi
    rw [mem_labelsAt]
    by_contra h2
    exact hi.2 (hY _ hi.1 h2)

omit [NeZero L] [DecidableEq I] in
/-- The number of the labels in a box. -/
theorem card_labelsAt_box_le (hN : ∀ x, #{i | pos i = x} ≤ N₀) (a b : ZMod L) (n₁ n₂ : ℕ) :
    #(labelsAt pos (box a b n₁ n₂)) ≤ N₀ * (n₁ * n₂) := by
  refine (card_le_mul_card_image (f := pos) _ N₀ fun x _ => (card_le_card fun i hi =>
    (mem_filter_univ i).mpr (mem_filter.mp hi).2).trans (hN x)).trans (Nat.mul_le_mul_left _ ?_)
  calc #((labelsAt pos (box a b n₁ n₂)).image pos) ≤ #(box a b n₁ n₂) := card_le_card fun x hx => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact mem_labelsAt.mp hi
    _ ≤ #(range n₁ ×ˢ range n₂) := card_image_le
    _ = n₁ * n₂ := by rw [card_product, card_range, card_range]

/-! ### The recursion -/

/-- **The costs along one branch of the recursion add up.** The cost of one cut and the cost of a smaller box
are together at most the cost of the box. -/
theorem potential_le {x y m c : ℝ} (ha : 1 ≤ a₁) (hE : 0 ≤ E₁) (hc : 0 ≤ c) (hx : 20 * c + E₁ + 40 ≤ x)
    (hyx : y ≤ x) (hm : 2 * m ≤ x + 4 * c + 5) (E₀ : ℝ) :
    2 * Real.exp (a₁ * (x + y) + E₁) * (2 * Real.exp (10 * a₁ * (m + y) + E₀)) ≤
      Real.exp (10 * a₁ * (x + y) + E₀) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (2 : ℝ) * 2 ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    norm_num
    nlinarith [Real.exp_pos (1 : ℝ)]
  calc _ = 2 * 2 * (Real.exp (a₁ * (x + y) + E₁) * Real.exp (10 * a₁ * (m + y) + E₀)) := by ring
    _ ≤ Real.exp 2 * (Real.exp (a₁ * (x + y) + E₁) * Real.exp (10 * a₁ * (m + y) + E₀)) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = Real.exp (2 + (a₁ * (x + y) + E₁ + (10 * a₁ * (m + y) + E₀))) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by
        have h5 : a₁ * y ≤ a₁ * x := mul_le_mul_of_nonneg_left hyx (by linarith)
        have h6 : a₁ * (2 * m) ≤ a₁ * (x + 4 * c + 5) := mul_le_mul_of_nonneg_left hm (by linarith)
        have h7 : a₁ * (20 * c + E₁ + 40) ≤ a₁ * x := mul_le_mul_of_nonneg_left hx (by linarith)
        have h8 : 0 ≤ (a₁ - 1) * E₁ := mul_nonneg (by linarith) hE
        have h9 : 0 ≤ a₁ * c := mul_nonneg (by linarith) hc
        nlinarith)

/-- **The recursion over boxes** (the end of the proof of Lemma 6). Every side is a full circle or at most two
thirds of one. The exponent is linear in the sides. -/
theorem condVar_box_le (hπ : ∀ z, 0 < π z)
    (hT : ∀ i z a, |Real.log (π (Function.update z i a)) - Real.log (π z)| ≤ T) (hT0 : 0 ≤ T) (hA : 0 ≤ A)
    (hE : 0 ≤ E) (hT' : 0 ≤ T') (hC₁ : 0 ≤ C₁) (hC : 1 ≤ C)
    (hh : C₁ * N₀ ^ 2 * (32 * (1 + 2 * C) ^ 3) * Real.exp (-(h / (2 * C))) ≤ 1)
    (hE₁ : A * (6 * h + 3) + E + T' * (4 * (2 * h + 1) ^ 2) = E₁) (hn₀ : 20 * h + E₁ + 40 ≤ n₀) {E₀ : ℝ}
    (hE₀ : (2 * T + 1) * (N₀ * n₀ ^ 2) + T + Fintype.card 𝒜 ≤ E₀) (f : (I → 𝒜) → ℝ) (N : ℕ) :
    ∀ pos : I → Site L, (∀ x, #{i | pos i = x} ≤ N₀) → RegionCuts pos π h A E T' C₁ C →
      ∀ (a b : ZMod L) (n₁ n₂ : ℕ), n₁ + n₂ ≤ N → (3 * n₁ ≤ 2 * L ∨ n₁ = L) → (3 * n₂ ≤ 2 * L ∨ n₂ = L) →
        condVar π (labelsAt pos (box a b n₁ n₂)) f ≤ Real.exp (10 * (A + 1) * (n₁ + n₂) + E₀) *
          ∑ i ∈ labelsAt pos (box a b n₁ n₂), condVar π {i} f := by
  have hE₁0 : 0 ≤ E₁ := by rw [← hE₁]; positivity
  have hn₀' : 20 * h + 40 ≤ n₀ := by
    have : ((20 * h + 40 : ℕ) : ℝ) ≤ n₀ := by push_cast; linarith
    exact_mod_cast this
  have hv (i : I) : 0 ≤ condVar π {i} f := condVar_nonneg hπ {i} f
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  -- it is enough to consider the case where the first side is the longer one
  have key : ∀ pos : I → Site L, (∀ x, #{i | pos i = x} ≤ N₀) → RegionCuts pos π h A E T' C₁ C →
      ∀ (a b : ZMod L) (n₁ n₂ : ℕ), n₂ ≤ n₁ → n₁ + n₂ ≤ N → (3 * n₁ ≤ 2 * L ∨ n₁ = L) →
        (3 * n₂ ≤ 2 * L ∨ n₂ = L) → condVar π (labelsAt pos (box a b n₁ n₂)) f ≤
          Real.exp (10 * (A + 1) * (n₁ + n₂) + E₀) * ∑ i ∈ labelsAt pos (box a b n₁ n₂), condVar π {i} f := by
    intro pos hN hr a b n₁ n₂ hn hN' g₁ g₂
    rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
    · have h0 : labelsAt pos (box a b n₁ 0) = ∅ := filter_eq_empty_iff.mpr fun i _ h =>
        Nat.not_lt_zero _ (mem_box_iff_val.mp h).2
      rw [h0, sum_empty, mul_zero]
      exact ((condVar_eq_zero_iff hπ).mpr (by
        rw [coe_empty, Set.compl_empty]; exact dependsOn_univ f)).le
    rcases le_or_gt n₀ n₁ with hn₁ | hn₁
    · -- one cut
      obtain ⟨a', a'', m', m'', ⟨q', q''⟩, ⟨s', s''⟩, ⟨i', i''⟩, hcut⟩ := exists_step hr hπ hA hT'
        (far_sum_le hN hC₁ hC hh) (hn₀'.trans hn₁) g₁ hn₂ (by omega) a b f
      rw [hE₁] at hcut
      have hx : (20 * (h : ℝ) + E₁ + 40) ≤ n₁ := hn₀.trans (Nat.cast_le.mpr hn₁)
      have child (a' : ZMod L) (m' : ℕ) (q' : 3 * m' ≤ 2 * L) (s' : 2 * m' ≤ n₁ + 4 * h + 5)
          (i' : box a' b m' n₂ ⊆ box a b n₁ n₂) : 2 * Real.exp ((A + 1) * (n₁ + n₂) + E₁) *
            (2 * condVar π (labelsAt pos (box a' b m' n₂)) f) ≤
              Real.exp (10 * (A + 1) * (n₁ + n₂) + E₀) *
                ∑ i ∈ labelsAt pos (box a b n₁ n₂), condVar π {i} f := by
        have h3 := ih (m' + n₂) (by omega) pos hN hr a' b m' n₂ le_rfl (Or.inl q') g₂
        have h4 : ∑ i ∈ labelsAt pos (box a' b m' n₂), condVar π {i} f ≤
            ∑ i ∈ labelsAt pos (box a b n₁ n₂), condVar π {i} f :=
          sum_le_sum_of_subset_of_nonneg (fun i hi => mem_labelsAt.mpr (i' (mem_labelsAt.mp hi)))
            fun i _ _ => hv i
        have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)
        have h6 := potential_le (a₁ := A + 1) (by linarith) hE₁0 (Nat.cast_nonneg h) hx (y := n₂) (m := m')
          (Nat.cast_le.mpr hn) (by exact_mod_cast s') E₀
        calc _ ≤ 2 * Real.exp ((A + 1) * (n₁ + n₂) + E₁) *
              (2 * (Real.exp (10 * (A + 1) * (m' + n₂) + E₀) *
                ∑ i ∈ labelsAt pos (box a b n₁ n₂), condVar π {i} f)) := by gcongr
          _ = 2 * Real.exp ((A + 1) * (n₁ + n₂) + E₁) * (2 * Real.exp (10 * (A + 1) * (m' + n₂) + E₀)) *
              ∑ i ∈ labelsAt pos (box a b n₁ n₂), condVar π {i} f := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h6 (sum_nonneg fun i _ => hv i)
      have c' := child a' m' q' s' i'
      have c'' := child a'' m'' q'' s'' i''
      linarith
    · -- a small box
      refine (condVar_le_of_single hπ hT _ f).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ?_) (sum_nonneg fun i _ => hv i))
      have h3 : (#(labelsAt pos (box a b n₁ n₂)) : ℝ) ≤ N₀ * n₀ ^ 2 := by
        have h4 : #(labelsAt pos (box a b n₁ n₂)) ≤ N₀ * n₀ ^ 2 := (card_labelsAt_box_le hN a b n₁ n₂).trans
          (Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul hn₁.le (hn.trans hn₁.le)))
        exact_mod_cast h4
      have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 * T + 1 by linarith)
      have h6 : (0 : ℝ) ≤ 10 * (A + 1) * (n₁ + n₂) := by positivity
      linarith
  intro pos hN hr a b n₁ n₂ hN' g₁ g₂
  rcases le_total n₂ n₁ with hn | hn
  · exact key pos hN hr a b n₁ n₂ hn hN' g₁ g₂
  · have h3 := key (fun i => (pos i).swap) (fun x => by
      simpa only [Prod.swap_eq_iff_eq_swap] using hN x.swap) (regionCuts_swap hr) b a n₂ n₁ hn (by omega)
      g₂ g₁
    have e : labelsAt (fun i => (pos i).swap) (box b a n₂ n₁) = labelsAt pos (box a b n₁ n₂) := by
      ext i; rw [mem_labelsAt, mem_labelsAt, mem_box_swap]
    rwa [e, add_comm (n₂ : ℝ)] at h3

end Recursion

/-! ### Balls -/

section Balls
variable {L : ℕ} [NeZero L]

/-- The arc of length `2 ℓ + 1` around `x` is the ball with the radius `ℓ`. -/
theorem val_sub_center_lt_iff {u x : ZMod L} {ℓ : ℕ} :
    (u - (x - (ℓ : ZMod L))).val < 2 * ℓ + 1 ↔ cyc (x - u) ≤ ℓ := by
  have h1 := TorusGeometry.exists_lt_enlarge (a := x) (z := u) one_pos ℓ
  have h2 : (∃ j : ℕ, j < 1 ∧ cyc (u - (x + (j : ZMod L))) ≤ ℓ) ↔ cyc (x - u) ≤ ℓ := by
    rw [cyc_sub_comm x u]
    constructor
    · rintro ⟨j, hj, h⟩
      obtain rfl : j = 0 := by omega
      rwa [Nat.cast_zero, add_zero] at h
    · exact fun h => ⟨0, one_pos, by rwa [Nat.cast_zero, add_zero]⟩
  rw [← h2, ← h1, add_comm (2 * ℓ) 1]
  constructor
  · intro h
    exact ⟨_, h, by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩
  · rintro ⟨i, hi, rfl⟩
    rw [add_sub_cancel_left, ZMod.val_natCast]
    exact (Nat.mod_le i L).trans_lt hi

/-- **A box around a ball.** The sides are full circles or at most two thirds of one, and the box lies in a
ball with a radius that is four times as large. -/
theorem exists_box_ball (x : Site L) (ℓ : ℕ) : ∃ (a b : ZMod L) (n : ℕ), (3 * n ≤ 2 * L ∨ n = L) ∧
    n ≤ 3 * ℓ + 1 ∧ (∀ y, Site.dist x y ≤ ℓ → y ∈ box a b n n) ∧
      ∀ y ∈ box a b n n, Site.dist x y ≤ 4 * ℓ := by
  rcases le_or_gt (3 * (2 * ℓ + 1)) (2 * L) with h | h
  · refine ⟨x.1 - (ℓ : ZMod L), x.2 - (ℓ : ZMod L), 2 * ℓ + 1, Or.inl h, by omega, fun y hy => ?_,
      fun y hy => ?_⟩
    · exact mem_box_iff_val.mpr ⟨val_sub_center_lt_iff.mpr ((Site.cyc_fst_le x y).trans hy),
        val_sub_center_lt_iff.mpr ((Site.cyc_snd_le x y).trans hy)⟩
    · obtain ⟨h1, h2⟩ := mem_box_iff_val.mp hy
      have h3 := val_sub_center_lt_iff.mp h1
      have h4 := val_sub_center_lt_iff.mp h2
      rw [Site.dist]
      omega
  · refine ⟨0, 0, L, Or.inr rfl, by omega, fun y _ => mem_box_iff_val.mpr ⟨ZMod.val_lt _, ZMod.val_lt _⟩,
      fun y _ => ?_⟩
    have h1 := cyc_le_half (x.1 - y.1)
    have h2 := cyc_le_half (x.2 - y.2)
    rw [Site.dist]
    omega

end Balls

/-- The numbers of the recursion are bounded by a power of the sum of the given numbers. -/
theorem numbers_le {A E T T' N₀ h n₀ : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E) (hT : 0 ≤ T) (hT' : 0 ≤ T') (hN : 0 ≤ N₀)
    (hh : 0 ≤ h) (hn₀ : 0 ≤ n₀) (hn : n₀ ≤ 20 * h + (A * (6 * h + 3) + E + T' * (4 * (2 * h + 1) ^ 2)) + 41) :
    40 * A + ((2 * T + 1) * (N₀ * n₀ ^ 2) + T + 2) ≤ (2 + A + E + T + T' + N₀ + h) ^ 15 := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 + A + E + T + T' + N₀ + h := ⟨_, rfl⟩
  rw [← hP]
  have hP3 : 3 ≤ P := by linarith
  have hP0 : 0 ≤ P := by linarith
  have e1 : A * (6 * h + 3) ≤ P * (6 * P) := mul_le_mul (by linarith) (by linarith) (by linarith) hP0
  have e2 : T' * (4 * (2 * h + 1) ^ 2) ≤ P * (4 * (2 * P) ^ 2) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      (by norm_num)) (by positivity) hP0
  have e3 : 3 * P ≤ P ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hP3 hP0
  have e4 : 3 * P ^ 2 ≤ P ^ 3 := by
    rw [pow_succ' P 2]; exact mul_le_mul_of_nonneg_right hP3 (sq_nonneg P)
  have e5 : 27 * P ^ 3 ≤ P ^ 6 := by
    have h1 : (27 : ℝ) ≤ P ^ 3 := by linarith
    calc 27 * P ^ 3 ≤ P ^ 3 * P ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = P ^ 6 := by ring
  have e6 : n₀ ≤ P ^ 6 := by
    have h1 : P * (6 * P) = 6 * P ^ 2 := by ring
    have h2 : P * (4 * (2 * P) ^ 2) = 16 * P ^ 3 := by ring
    linarith
  have e7 : n₀ ^ 2 ≤ P ^ 12 := (pow_le_pow_left₀ hn₀ e6 2).trans_eq (by ring)
  have e8 : (2 * T + 1) * (N₀ * n₀ ^ 2) ≤ (2 * P) * (P * P ^ 12) :=
    mul_le_mul (by linarith) (mul_le_mul (by linarith) e7 (sq_nonneg _) hP0) (by positivity) (by linarith)
  have e9 : 42 * P ≤ P ^ 14 := by
    have h1 : (42 : ℝ) ≤ P ^ 13 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hP3 13)
    calc 42 * P ≤ P ^ 13 * P := mul_le_mul_of_nonneg_right h1 hP0
      _ = P ^ 14 := by ring
  have e10 : 3 * P ^ 14 ≤ P ^ 15 := by
    calc 3 * P ^ 14 ≤ P * P ^ 14 := mul_le_mul_of_nonneg_right hP3 (by positivity)
      _ = P ^ 15 := by ring
  have e11 : (2 * P) * (P * P ^ 12) = 2 * P ^ 14 := by ring
  linarith

end BoxRecursion

open BoxRecursion in
/-- **Lemma 6 (the cost of a boundary) with an explicit constant**, from the cuts of regions. Suppose that the
labels on the two sides of every region are almost independent (`RegionCuts`), with the cost `A` per unit of
length of the boundary. Then the variance over the labels in a ball of radius `ℓ`, given all other labels, is
at most `exp (120 A ℓ + E₀)` times the sum of the one-site variances over a larger ball. Here `E₀` is the 15th
power of the sum of the given numbers: the constant `E` of the cuts, the cost `T'` of one site near a cut, the
largest change `T` of the logarithm of the weights for one label, the number `N₀` of labels at one site, and
the half-width `h` of the strips. -/
theorem boundaryCost_of_regionCuts {L : ℕ} [NeZero L] {I : Type*} [Fintype I] [DecidableEq I]
    {pos : I → Site L} {π : (I → Fin 2) → ℝ} {N₀ h : ℕ} (hN : ∀ x, #{i | pos i = x} ≤ N₀) (hπ : ∀ z, 0 < π z)
    {T A E T' C₁ C : ℝ} (hT : ∀ i z a, |Real.log (π (Function.update z i a)) - Real.log (π z)| ≤ T)
    (hA : 1 ≤ A) (hE : 0 ≤ E) (hT' : 0 ≤ T') (hC₁ : 0 ≤ C₁) (hC : 1 ≤ C) (hr : RegionCuts pos π h A E T' C₁ C)
    (hh : C₁ * N₀ ^ 2 * (32 * (1 + 2 * C) ^ 3) * Real.exp (-(h / (2 * C))) ≤ 1) :
    BoundaryCost pos π (120 * A) ((2 + A + E + T + T' + N₀ + h) ^ 15) := by
  intro x ℓ f
  have hv (i : I) : 0 ≤ condVar π {i} f := condVar_nonneg hπ {i} f
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · rw [eq_empty_of_isEmpty ({i | Site.dist x (pos i) ≤ ℓ} : Finset I)]
    refine ((condVar_eq_zero_iff hπ).mpr ?_).le.trans
      (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun i _ => hv i))
    rw [coe_empty, Set.compl_empty]
    exact dependsOn_univ f
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT i₀ (fun _ => 0) 0)
  obtain ⟨a, b, n, g, hn, hball, hbox⟩ := exists_box_ball x ℓ
  set E₁ := A * (6 * h + 3) + E + T' * (4 * (2 * h + 1) ^ 2) with hE₁
  have hE₁0 : 0 ≤ E₁ := by positivity
  set n₀ := ⌈20 * (h : ℝ) + E₁ + 40⌉₊ with hn₀
  have h1 := condVar_box_le hπ hT hT0 (by linarith) hE hT' hC₁ hC hh hE₁.symm (Nat.le_ceil _)
    (E₀ := (2 * T + 1) * (N₀ * n₀ ^ 2) + T + 2) (by rw [Fintype.card_fin]; push_cast; exact le_rfl) f
    (n + n) pos hN hr a b n n le_rfl g g
  have h2 := numbers_le (N₀ := N₀) (h := h) (n₀ := n₀) hA hE hT0 hT' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 20 * (h : ℝ) + E₁ + 40 by positivity)).le
      rw [← hn₀] at this
      linarith)
  generalize (2 + A + E + T + T' + N₀ + h) ^ 15 = Q at h2 ⊢
  generalize (2 * T + 1) * (N₀ * (n₀ : ℝ) ^ 2) + T + 2 = E₀ at h1 h2
  calc condVar π {i | Site.dist x (pos i) ≤ ℓ} f ≤ condVar π (labelsAt pos (box a b n n)) f :=
        condVar_mono hπ (fun i hi => mem_labelsAt.mpr (hball _ ((mem_filter_univ i).mp hi))) f
    _ ≤ _ := h1
    _ ≤ Real.exp (120 * A * ℓ + Q) *
        ∑ i with Site.dist x (pos i) ≤ 4 * ℓ, condVar π {i} f := by
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) (sum_le_sum_of_subset_of_nonneg (fun i hi =>
          (mem_filter_univ i).mpr (hbox _ (mem_labelsAt.mp hi))) fun i _ _ => hv i)
          (sum_nonneg fun i _ => hv i) (Real.exp_pos _).le
        have h3 : (n : ℝ) ≤ 3 * ℓ + 1 := by exact_mod_cast hn
        have h4 : (A + 1) * n ≤ 2 * A * (3 * ℓ + 1) :=
          mul_le_mul (by linarith) h3 (Nat.cast_nonneg _) (by linarith)
        linarith

end LocalExpectations
