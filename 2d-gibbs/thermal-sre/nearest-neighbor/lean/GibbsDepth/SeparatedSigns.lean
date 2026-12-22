import GibbsDepth.Model
import GibbsDepth.Polymers
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 14: positive regrouping

Lemma 14 writes a tensor product of `1 + x_i`, with `x_i` Hermitian and `‖x_i‖ ≤ c/l²`, as a
positive combination of product factors that are within `ζ` of the identity except on well separated
groups. Put `ε_i = ‖x_i‖` and `x_i = ε_i u_i`. Only the products of the `x_i` over sets of indices
enter, so it is enough to find a finite positive measure on vectors `t ∈ [-1, 1]^I` with the moments
`∏_{i ∈ A} ε_i`. Then `⊗ (1 + x_i)` is the same combination of the factors `⊗ (1 + t_i u_i) ≥ 0`,
see `multiaffine_eq_sum`. A factor is within `ζ` of the identity at `i` when `|t_i| ≤ ζ`.

* `supDist`: the sup-distance on the discrete torus.
* `SeparatedSigns.exists_grid`: the translated grid of Eq. (225).
* `SeparatedSigns.sum_groups_rescale`: the sign law (226) and its mean (227).
* `separated_signs_width`: the lemma for an arbitrary separation `W`.
* `separated_signs`, `separated_signs_explicit`: **Lemma 14**, with separation `4l + 4`.
* `separated_signs_edges`: the same with distances between endpoint sets, for edges.
-/

noncomputable section
open Finset

namespace GibbsDepth

/-- Sup-distance on the discrete torus `ZMod N₁ × ZMod N₂`: the larger of the two cyclic distances
of the coordinates. -/
def supDist {N₁ N₂ : ℕ} (x y : ZMod N₁ × ZMod N₂) : ℕ :=
  max (cyc (x.1 - y.1)) (cyc (x.2 - y.2))

/-- On the square torus the sup-distance is at most the graph distance. -/
theorem supDist_le_dist {L : ℕ} (x y : Site L) : supDist x y ≤ Site.dist x y := by
  rw [supDist, Site.dist]; omega

/-- On the square torus the graph distance is at most twice the sup-distance. -/
theorem dist_le_two_mul_supDist {L : ℕ} (x y : Site L) : Site.dist x y ≤ 2 * supDist x y := by
  rw [supDist, Site.dist]; omega

namespace SeparatedSigns

/-! ### The discrete torus -/

section Torus
variable {N N₁ N₂ : ℕ}

theorem cyc_sub_comm (x y : ZMod N) : cyc (x - y) = cyc (y - x) := by
  rw [cyc, cyc, ← ZMod.natAbs_valMinAbs_neg, neg_sub]

theorem cyc_sub_le (x y z : ZMod N) : cyc (x - z) ≤ cyc (x - y) + cyc (y - z) := by
  rw [← sub_add_sub_cancel x y z]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

theorem supDist_comm (x y : ZMod N₁ × ZMod N₂) : supDist x y = supDist y x := by
  rw [supDist, supDist, cyc_sub_comm, cyc_sub_comm x.2]

theorem supDist_triangle (x y z : ZMod N₁ × ZMod N₂) :
    supDist x z ≤ supDist x y + supDist y z := by
  have h1 := cyc_sub_le x.1 y.1 z.1
  have h2 := cyc_sub_le x.2 y.2 z.2
  simp only [supDist]; omega

/-- The cyclic distance is the shorter of the two arcs. -/
theorem cyc_sub_of_le [NeZero N] {x y : ZMod N} (h : y.val ≤ x.val) :
    cyc (x - y) = min (x.val - y.val) (N - (x.val - y.val)) := by
  rw [cyc, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h]

theorem card_cyc_le [NeZero N] (x : ZMod N) (R : ℕ) :
    (univ.filter fun y : ZMod N => cyc (x - y) ≤ R).card ≤ 2 * R + 1 := by
  have h : (Icc (-(R : ℤ)) R).card = 2 * R + 1 := by rw [Int.card_Icc]; omega
  rw [← h]
  refine card_le_card_of_injOn (fun y => (x - y).valMinAbs) (fun y hy => ?_) ?_
  · have h1 : (x - y).valMinAbs.natAbs ≤ R := (mem_filter.mp hy).2
    have h2 : (x - y).valMinAbs ∈ Icc (-(R : ℤ)) R := mem_Icc.mpr (by omega)
    exact h2
  · intro y _ z _ hyz
    exact sub_right_injective (ZMod.injective_valMinAbs hyz)

theorem card_supDist_le [NeZero N₁] [NeZero N₂] (x : ZMod N₁ × ZMod N₂) (R : ℕ) :
    (univ.filter fun y => supDist x y ≤ R).card ≤ (2 * R + 1) ^ 2 := by
  have h : (univ.filter fun y => supDist x y ≤ R) ⊆
      (univ.filter fun y => cyc (x.1 - y) ≤ R) ×ˢ (univ.filter fun y => cyc (x.2 - y) ≤ R) := by
    intro y hy
    have hy := (mem_filter.mp hy).2
    rw [supDist, max_le_iff] at hy
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy.1⟩, mem_filter.mpr ⟨mem_univ _, hy.2⟩⟩
  calc _ ≤ _ := card_le_card h
    _ ≤ (2 * R + 1) * (2 * R + 1) := by
        rw [card_product]; exact Nat.mul_le_mul (card_cyc_le _ _) (card_cyc_le _ _)
    _ = _ := (sq _).symm

/-! ### The grid of Eq. (225) -/

/-- Cut the cycle of length `N` into intervals of length between `D` and `2D` and mark the first `W`
points of each. Shorter cycles are not cut. Unmarked points of one interval are within `2D`, and
unmarked points of different intervals are farther apart than `W`. -/
theorem exists_cut (N : ℕ) [NeZero N] (W : ℕ) {D : ℕ} (hD : 0 < D) :
    ∃ (M : Finset (ZMod N)) (b : ZMod N → ℕ), D * M.card ≤ W * N ∧ ∀ x ∉ M, ∀ y ∉ M,
      (b x = b y → cyc (x - y) ≤ 2 * D) ∧ (b x ≠ b y → W < cyc (x - y)) := by
  rcases lt_or_ge N D with hND | hND
  · refine ⟨∅, fun _ => 0, by simp, fun x _ y _ => ⟨fun _ => ?_, fun h => absurd rfl h⟩⟩
    have := ZMod.natAbs_valMinAbs_le (x - y)
    rw [cyc]; omega
  -- `K` intervals, the last one collects the remainder
  set K := N / D with hK
  have hK1 : 1 ≤ K := (Nat.one_le_div_iff hD).mpr hND
  have hKN : D * K ≤ N := Nat.mul_div_le N D
  have hKN' : N < D * K + D := by
    have := Nat.lt_div_mul_add (a := N) hD
    rw [← hK] at this; linarith
  set b : ZMod N → ℕ := fun x => min (x.val / D) (K - 1) with hb
  have hbK : ∀ x, b x + 1 ≤ K := fun x => by simp only [hb]; omega
  have hlow : ∀ x, D * b x ≤ x.val := fun x =>
    (Nat.mul_le_mul_left D (min_le_left _ _)).trans (Nat.mul_div_le _ _)
  have hup : ∀ x : ZMod N, x.val < D * b x + D ∨ (b x + 1 = K ∧ x.val < D * b x + 2 * D) := by
    intro x
    rcases le_total (x.val / D) (K - 1) with h | h
    · left
      have h1 : b x = x.val / D := min_eq_left h
      have := Nat.lt_div_mul_add (a := x.val) hD
      rw [h1]; linarith
    · right
      have h1 : b x = K - 1 := min_eq_right h
      have h2 : b x + 1 = K := by omega
      refine ⟨h2, (ZMod.val_lt x).trans ?_⟩
      have h3 : D * K = D * b x + D := by rw [← h2]; ring
      omega
  refine ⟨univ.filter fun x => x.val < D * b x + W, b, ?_, ?_⟩
  · have h1 : (univ.filter fun x : ZMod N => x.val < D * b x + W).card ≤ K * W := by
      have h2 : (range K ×ˢ range W).card = K * W := by rw [card_product, card_range, card_range]
      rw [← h2]
      refine card_le_card_of_injOn (fun x => (b x, x.val - D * b x)) (fun x hx => ?_) ?_
      · have hx := (mem_filter.mp hx).2
        have h3 := hbK x
        have h4 := hlow x
        exact mem_product.mpr ⟨mem_range.mpr h3, mem_range.mpr (show x.val - D * b x < W by omega)⟩
      · intro x _ y _ hxy
        obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
        have h3 := hlow x
        have h4 := hlow y
        rw [h1] at h2 h3
        exact ZMod.val_injective N (by omega)
    calc D * _ ≤ D * (K * W) := Nat.mul_le_mul_left D h1
      _ = (D * K) * W := by ring
      _ ≤ N * W := Nat.mul_le_mul_right W hKN
      _ = W * N := mul_comm _ _
  · -- points of different intervals, the short way and around the cycle
    have key : ∀ x y : ZMod N, D * b x + W ≤ x.val → D * b y + W ≤ y.val → b x < b y →
        W < cyc (y - x) := by
      intro x y hx hy hxy
      have h1 : D * (b x + 1) ≤ D * b y := Nat.mul_le_mul_left D hxy
      have h2 : x.val < D * b x + D := by
        rcases hup x with h | ⟨h, _⟩
        · exact h
        · have := hbK y; omega
      have h3 : D * (b x + 1) = D * b x + D := by ring
      have h4 := ZMod.val_lt y
      rw [cyc_sub_of_le (by omega), lt_min_iff]
      omega
    intro x hx y hy
    have hx : D * b x + W ≤ x.val := by simpa using hx
    have hy : D * b y + W ≤ y.val := by simpa using hy
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : x.val < D * b x + 2 * D := by rcases hup x with h | ⟨_, h⟩ <;> omega
      have h2 : y.val < D * b y + 2 * D := by rcases hup y with h | ⟨_, h⟩ <;> omega
      rw [h] at h1 hx
      rcases le_total y.val x.val with h3 | h3
      · rw [cyc_sub_of_le h3]
        exact (min_le_left _ _).trans (by omega)
      · rw [cyc_sub_comm, cyc_sub_of_le h3]
        exact (min_le_left _ _).trans (by omega)
    · rcases lt_or_gt_of_ne h with h | h
      · rw [cyc_sub_comm]; exact key x y hx hy h
      · exact key y x hy hx h

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Averaging over the translations of a cut: some translate marks at most the fraction `W/D` of the
indices in `S`. -/
theorem exists_translated_cut [NeZero N] (W : ℕ) {D : ℕ} (hD : 0 < D) (p : I → ZMod N)
    (S : Finset I) : ∃ (M : Finset I) (b : I → ℕ), D * (S ∩ M).card ≤ W * S.card ∧
      ∀ i ∉ M, ∀ j ∉ M, (b i = b j → cyc (p i - p j) ≤ 2 * D) ∧
        (b i ≠ b j → W < cyc (p i - p j)) := by
  obtain ⟨M, b, hM, hb⟩ := exists_cut N W hD
  have hshift : ∀ i : I, (univ.filter fun τ => p i + τ ∈ M).card = M.card := by
    intro i
    refine card_bij (fun τ _ => p i + τ) (fun τ hτ => (mem_filter.mp hτ).2)
      (fun _ _ _ _ h => add_left_cancel h) fun x hx => ⟨x - p i, ?_, add_sub_cancel _ _⟩
    exact mem_filter.mpr ⟨mem_univ _, by simpa using hx⟩
  have hsum : ∑ τ : ZMod N, D * (S ∩ univ.filter fun i => p i + τ ∈ M).card ≤
      ∑ _τ : ZMod N, W * S.card := by
    have h1 : ∑ τ : ZMod N, (S ∩ univ.filter fun i => p i + τ ∈ M).card = S.card * M.card := by
      calc ∑ τ : ZMod N, (S ∩ univ.filter fun i => p i + τ ∈ M).card
          = ∑ τ : ZMod N, ∑ i ∈ S, if p i + τ ∈ M then 1 else 0 := by
            refine sum_congr rfl fun τ _ => ?_
            rw [← card_filter]
            congr 1
            ext i
            simp
        _ = ∑ i ∈ S, ∑ τ : ZMod N, if p i + τ ∈ M then 1 else 0 := sum_comm
        _ = ∑ i ∈ S, M.card := sum_congr rfl fun i _ => by rw [← card_filter, hshift i]
        _ = S.card * M.card := by rw [sum_const, smul_eq_mul]
    rw [← mul_sum, h1, sum_const, card_univ, ZMod.card, smul_eq_mul]
    calc D * (S.card * M.card) = S.card * (D * M.card) := by ring
      _ ≤ S.card * (W * N) := Nat.mul_le_mul_left _ hM
      _ = N * (W * S.card) := by ring
  obtain ⟨τ, _, hτ⟩ := exists_le_of_sum_le univ_nonempty hsum
  refine ⟨univ.filter fun i => p i + τ ∈ M, fun i => b (p i + τ), hτ, fun i hi j hj => ?_⟩
  have h := hb (p i + τ) (by simpa using hi) (p j + τ) (by simpa using hj)
  rwa [add_sub_add_right_eq_sub] at h

/-- **The grid of Eq. (225).** Cuts along both axes. For every set `S` of indices there is a set `M`
of marked indices, at most the fraction `2W/D` of `S`, and a labelling `b` of the boxes: unmarked
indices of one box are within `2D`, those of different boxes are farther apart than `W`. -/
theorem exists_grid [NeZero N₁] [NeZero N₂] (W : ℕ) {D : ℕ} (hD : 0 < D)
    (pos : I → ZMod N₁ × ZMod N₂) (S : Finset I) :
    ∃ (M : Finset I) (b : I → ℕ × ℕ), D * (S ∩ M).card ≤ 2 * W * S.card ∧
      ∀ i ∉ M, ∀ j ∉ M, (b i = b j → supDist (pos i) (pos j) ≤ 2 * D) ∧
        (b i ≠ b j → W < supDist (pos i) (pos j)) := by
  obtain ⟨M₁, b₁, h₁, hb₁⟩ := exists_translated_cut W hD (fun i => (pos i).1) S
  obtain ⟨M₂, b₂, h₂, hb₂⟩ := exists_translated_cut W hD (fun i => (pos i).2) S
  refine ⟨M₁ ∪ M₂, fun i => (b₁ i, b₂ i), ?_, fun i hi j hj => ?_⟩
  · have h : (S ∩ (M₁ ∪ M₂)).card ≤ (S ∩ M₁).card + (S ∩ M₂).card := by
      rw [inter_union_distrib_left]; exact card_union_le _ _
    calc D * (S ∩ (M₁ ∪ M₂)).card ≤ D * ((S ∩ M₁).card + (S ∩ M₂).card) := Nat.mul_le_mul_left D h
      _ = D * (S ∩ M₁).card + D * (S ∩ M₂).card := by ring
      _ ≤ W * S.card + W * S.card := Nat.add_le_add h₁ h₂
      _ = 2 * W * S.card := by ring
  · rw [mem_union, not_or] at hi hj
    have e₁ := hb₁ i hi.1 j hj.1
    have e₂ := hb₂ i hi.2 j hj.2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact max_le (e₁.1 h1) (e₂.1 h2)
    · by_cases h1 : b₁ i = b₁ j
      · exact lt_max_of_lt_right (e₂.2 fun h2 => h (Prod.ext h1 h2))
      · exact lt_max_of_lt_left (e₁.2 h1)

/-! ### The proximity graph -/

/-- Join distinct indices whose positions are within distance `W`. -/
def proximity (pos : I → ZMod N₁ × ZMod N₂) (W : ℕ) : SimpleGraph I where
  Adj i j := i ≠ j ∧ supDist (pos i) (pos j) ≤ W
  symm := fun _ _ h => ⟨h.1.symm, supDist_comm _ _ ▸ h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (pos : I → ZMod N₁ × ZMod N₂) (W : ℕ) : DecidableRel (proximity pos W).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ supDist (pos i) (pos j) ≤ W))

/-- The degree is at most `C₀ W²`. -/
theorem proximity_degree_le [NeZero N₁] [NeZero N₂] {κ : ℕ} (pos : I → ZMod N₁ × ZMod N₂)
    (hκ : ∀ p, (univ.filter fun i => pos i = p).card ≤ κ) (W : ℕ) (i : I) :
    (proximity pos W).degree i ≤ κ * (2 * W + 1) ^ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (card_le_mul_card_image_of_maps_to (f := pos)
    (t := univ.filter fun p => supDist (pos i) p ≤ W) (fun j hj => ?_) κ fun p _ => ?_).trans
    (Nat.mul_le_mul_left κ (card_supDist_le _ _))
  · rw [SimpleGraph.mem_neighborFinset] at hj
    exact mem_filter.mpr ⟨mem_univ _, hj.2⟩
  · exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hκ p)

end Torus

/-! ### Signs in which only full products have a mean -/

section Signs
variable {I : Type*} [DecidableEq I] {G : SimpleGraph I}

/-- The sign of a bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

/-- The member of `P` that contains `i`, or the empty set. -/
def groupOf (P : Finset (Finset I)) (i : I) : Finset I := (P.filter (i ∈ ·)).biUnion id

theorem groupOf_eq {P : Finset (Finset I)} (hP : Compatible G P) {S : Finset I} (hS : S ∈ P)
    {i : I} (hi : i ∈ S) : groupOf P i = S := by
  have h : P.filter (i ∈ ·) = {S} := by
    ext T
    rw [mem_filter, mem_singleton]
    exact ⟨fun h => hP.eq_of_mem h.1 hS h.2 hi, fun h => h ▸ ⟨hS, hi⟩⟩
  rw [groupOf, h, singleton_biUnion, id]

theorem groupOf_mem {P : Finset (Finset I)} (hP : Compatible G P) {i : I} (hi : i ∈ groupOf P i) :
    groupOf P i ∈ P := by
  obtain ⟨S, hS, hiS⟩ := mem_biUnion.mp hi
  obtain ⟨hS, _⟩ := mem_filter.mp hS
  rwa [groupOf_eq hP hS hiS]

variable [Fintype I]

/-- Products of independent fair signs over different sets are orthogonal. -/
theorem sum_sgn_mul (A B : Finset I) :
    ∑ s : I → Bool, (∏ i ∈ A, sgn (s i)) * ∏ i ∈ B, sgn (s i) =
      if A = B then 2 ^ Fintype.card I else 0 := by
  have h1 : ∀ s : I → Bool, (∏ i ∈ A, sgn (s i)) * ∏ i ∈ B, sgn (s i) =
      ∏ i, (if i ∈ A then sgn (s i) else 1) * (if i ∈ B then sgn (s i) else 1) := fun s => by
    rw [prod_mul_distrib, Fintype.prod_ite_mem, Fintype.prod_ite_mem]
  rw [sum_congr rfl fun s _ => h1 s,
    ← Fintype.prod_sum (fun (i : I) (b : Bool) =>
      (if i ∈ A then sgn b else 1) * (if i ∈ B then sgn b else 1))]
  have h2 : ∀ i, ∑ b : Bool, (if i ∈ A then sgn b else 1) * (if i ∈ B then sgn b else 1) =
      if (i ∈ A ↔ i ∈ B) then 2 else 0 := by
    intro i
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> norm_num [hA, hB, sgn]
  rw [prod_congr rfl fun i _ => h2 i]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ A ↔ i ∈ B) := by
      by_contra hn
      push Not at hn
      exact h (Finset.ext hn)
    exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- Moments of the density `∏_{S ∈ P} (1 + v_S ∏_{i ∈ S} s_i)` of Eq. (226) for all groups of a
retained collection: only unions of groups have a nonzero mean. -/
theorem sum_groups_mul {P : Finset (Finset I)} (hP : Compatible G P) (v : Finset I → ℝ)
    (A : Finset I) :
    ∑ s : I → Bool, (∏ S ∈ P, (1 + v S * ∏ i ∈ S, sgn (s i))) * ∏ i ∈ A, sgn (s i) =
      ∑ Q ∈ P.powerset, (∏ S ∈ Q, v S) * if Q.biUnion id = A then 2 ^ Fintype.card I else 0 := by
  have h1 : ∀ s : I → Bool, (∏ S ∈ P, (1 + v S * ∏ i ∈ S, sgn (s i))) * ∏ i ∈ A, sgn (s i) =
      ∑ Q ∈ P.powerset, (∏ S ∈ Q, v S) *
        ((∏ i ∈ Q.biUnion id, sgn (s i)) * ∏ i ∈ A, sgn (s i)) := by
    intro s
    rw [prod_one_add, sum_mul]
    refine sum_congr rfl fun Q hQ => ?_
    rw [prod_mul_distrib, (hP.mono (mem_powerset.mp hQ)).prod_biUnion, mul_assoc]
  rw [sum_congr rfl fun s _ => h1 s, sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [← mul_sum, sum_sgn_mul]

/-- **Eq. (227)** for all groups of a retained collection. Replacing the sign `s_i` by `a_i s_i` is
compensated by dividing the bias of each group by the product of its `a_i`. -/
theorem sum_groups_rescale {P : Finset (Finset I)} (hP : Compatible G P) {u v : Finset I → ℝ}
    {a : I → ℝ} (h : ∀ S ∈ P, v S * ∏ i ∈ S, a i = u S) (A : Finset I) :
    ∑ s : I → Bool, (∏ S ∈ P, (1 + v S * ∏ i ∈ S, sgn (s i))) * ∏ i ∈ A, (sgn (s i) * a i) =
      ∑ s : I → Bool, (∏ S ∈ P, (1 + u S * ∏ i ∈ S, sgn (s i))) * ∏ i ∈ A, sgn (s i) := by
  have h1 : ∀ s : I → Bool,
      (∏ S ∈ P, (1 + v S * ∏ i ∈ S, sgn (s i))) * ∏ i ∈ A, (sgn (s i) * a i) =
      (∏ i ∈ A, a i) * ((∏ S ∈ P, (1 + v S * ∏ i ∈ S, sgn (s i))) * ∏ i ∈ A, sgn (s i)) := by
    intro s
    rw [prod_mul_distrib]; ring
  rw [sum_congr rfl fun s _ => h1 s, ← mul_sum, sum_groups_mul hP, sum_groups_mul hP, mul_sum]
  refine sum_congr rfl fun Q hQ => ?_
  split_ifs with hA
  · have hQP := mem_powerset.mp hQ
    have h2 : ∏ S ∈ Q, u S = (∏ S ∈ Q, v S) * ∏ i ∈ A, a i := by
      rw [← hA, (hP.mono hQP).prod_biUnion, ← prod_mul_distrib]
      exact prod_congr rfl fun S hS => (h S (hQP hS)).symm
    rw [h2]; ring
  · simp

/-- Fair signs read off the coefficients of `∏ (1 + ε_i s_i)`. -/
theorem sum_prod_one_add_mul (ε : I → ℝ) (A : Finset I) :
    ∑ s : I → Bool, (∏ i, (1 + ε i * sgn (s i))) * ∏ i ∈ A, sgn (s i) =
      2 ^ Fintype.card I * ∏ i ∈ A, ε i := by
  have h1 : ∀ s : I → Bool, (∏ i, (1 + ε i * sgn (s i))) * ∏ i ∈ A, sgn (s i) =
      ∑ B : Finset I, (∏ i ∈ B, ε i) * ((∏ i ∈ B, sgn (s i)) * ∏ i ∈ A, sgn (s i)) := by
    intro s
    rw [prod_one_add, powerset_univ, sum_mul]
    exact sum_congr rfl fun B _ => by rw [prod_mul_distrib, mul_assoc]
  rw [sum_congr rfl fun s _ => h1 s, sum_comm]
  simp_rw [← mul_sum, sum_sgn_mul]
  simp [mul_comm]

/-- The weight of a retained collection `P` with signs `s`: the coefficient of Eq. (67) times the
sign law (226) with biases `v`. -/
def weight (G : SimpleGraph I) [DecidableRel G.Adj] (lam : ℝ) (v : Finset I → ℝ)
    (P : Finset (Finset I)) (s : I → Bool) : ℝ :=
  polymerCoef G lam univ P * (2 ^ Fintype.card I)⁻¹ * ∏ S ∈ P, (1 + v S * ∏ i ∈ S, sgn (s i))

/-- The mixture over retained collections and signs has the moments `∏ ε_i`. Here `a P i` is the
size of the coordinate `i`, and the biases obey `v_S ∏_{i ∈ S} a_i = λ^{-|S|} ∏_{i ∈ S} ε_i`. -/
theorem sum_weight_mul [DecidableRel G.Adj] {lam : ℝ} (h0 : lam ≠ 0) {ε : I → ℝ}
    {v : Finset I → ℝ} {a : Finset (Finset I) → I → ℝ}
    (h : ∀ P, Compatible G P → ∀ S ∈ P,
      v S * ∏ i ∈ S, a P i = (lam ^ S.card)⁻¹ * ∏ i ∈ S, ε i) (A : Finset I) :
    ∑ P ∈ polymers G univ, ∑ s : I → Bool, weight G lam v P s * ∏ i ∈ A, (sgn (s i) * a P i) =
      ∏ i ∈ A, ε i := by
  set u : Finset I → ℝ := fun S => (lam ^ S.card)⁻¹ * ∏ i ∈ S, ε i with hu
  -- Eq. (227) for one collection
  have h1 : ∀ P ∈ polymers G (univ : Finset I),
      ∑ s : I → Bool, weight G lam v P s * ∏ i ∈ A, (sgn (s i) * a P i) =
        ∑ s : I → Bool, (2 ^ Fintype.card I)⁻¹ * ((polymerCoef G lam univ P *
          ∏ S ∈ P, (1 + u S * ∏ i ∈ S, sgn (s i))) * ∏ i ∈ A, sgn (s i)) := by
    intro P hP
    have hP := (mem_polymers.mp hP).2
    calc ∑ s : I → Bool, weight G lam v P s * ∏ i ∈ A, (sgn (s i) * a P i)
        = polymerCoef G lam univ P * (2 ^ Fintype.card I)⁻¹ *
            ∑ s : I → Bool, (∏ S ∈ P, (1 + v S * ∏ i ∈ S, sgn (s i))) *
              ∏ i ∈ A, (sgn (s i) * a P i) := by
          rw [mul_sum]
          exact sum_congr rfl fun s _ => by rw [weight, mul_assoc]
      _ = _ := by
          rw [sum_groups_rescale hP (h P hP) A, mul_sum]
          exact sum_congr rfl fun s _ => by ring
  -- Eq. (67) for fixed signs
  have h2 : ∀ s : I → Bool, ∑ P ∈ polymers G univ, polymerCoef G lam univ P *
      ∏ S ∈ P, (1 + u S * ∏ i ∈ S, sgn (s i)) = ∏ i, (1 + ε i * sgn (s i)) := by
    intro s
    rw [prod_one_add_eq_sum_polymers G,
      polymer_expansion G h0 (fun S => ∏ i ∈ S, (ε i * sgn (s i))) univ]
    refine sum_congr rfl fun P _ => ?_
    rw [smul_eq_mul]
    congr 1
    refine prod_congr rfl fun S _ => ?_
    rw [smul_eq_mul, prod_mul_distrib, ← mul_assoc]
  rw [sum_congr rfl h1, sum_comm]
  calc _ = ∑ s : I → Bool, (2 ^ Fintype.card I)⁻¹ *
        ((∏ i, (1 + ε i * sgn (s i))) * ∏ i ∈ A, sgn (s i)) := by
        refine sum_congr rfl fun s _ => ?_
        rw [← h2 s, sum_mul, mul_sum]
    _ = ∏ i ∈ A, ε i := by
        rw [← mul_sum, sum_prod_one_add_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-! ### The bias of Eq. (226) is at most one -/

theorem quarter_pow_le {ζ : ℝ} (h0 : 0 < ζ) {s m : ℕ} (h : m * Real.log (1 / ζ) ≤ s) :
    (1 / 4 : ℝ) ^ s ≤ ζ ^ m := by
  have h1 : ζ ^ m = Real.exp (-(m * Real.log (1 / ζ))) := by
    rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log h0]
  have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  calc (1 / 4 : ℝ) ^ s ≤ Real.exp (-1) ^ s := pow_le_pow_left₀ (by norm_num) h2 s
    _ = Real.exp (-s) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ ζ ^ m := by rw [h1]; exact Real.exp_le_exp.mpr (neg_le_neg h)

omit [Fintype I] in
/-- **Eqs. (225)-(226).** If at most the fraction `2W/D` of `S` is marked and `D ≥ 2W log (1/ζ)`,
then `λ^{-|S|} ∏ ε_i / a_i ≤ 1` for `ε_i ≤ λ/4`, where `a_i = ζ` at marked indices and `a_i = 1`
elsewhere. -/
theorem bias_le {ζ lam : ℝ} (hζ : 0 < ζ) (hlam : 0 < lam) {ε : I → ℝ} (hε0 : ∀ i, 0 ≤ ε i)
    (hε1 : ∀ i, ε i ≤ lam * (1 / 4)) {W D : ℕ} (hW : 1 ≤ W)
    (hD : 2 * W * Real.log (1 / ζ) ≤ D) {S M : Finset I}
    (hM : D * (S ∩ M).card ≤ 2 * W * S.card) :
    (lam ^ S.card)⁻¹ * ∏ i ∈ S, ε i ≤ ∏ i ∈ S, if i ∈ M then ζ else 1 := by
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have h1 : ∏ i ∈ S, ε i ≤ lam ^ S.card * (1 / 4) ^ S.card := by
    rw [← mul_pow, ← prod_const]
    exact prod_le_prod (fun i _ => hε0 i) fun i _ => hε1 i
  have h2 : (∏ i ∈ S, if i ∈ M then ζ else 1) = ζ ^ (S ∩ M).card := by
    rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter]
  have h3 : ((S ∩ M).card : ℝ) * Real.log (1 / ζ) ≤ S.card := by
    have h4 : (D : ℝ) * (S ∩ M).card ≤ 2 * W * S.card := by exact_mod_cast hM
    have h5 : (2 * W : ℝ) * ((S ∩ M).card * Real.log (1 / ζ)) ≤ 2 * W * S.card := by
      calc (2 * W : ℝ) * ((S ∩ M).card * Real.log (1 / ζ))
          = 2 * W * Real.log (1 / ζ) * (S ∩ M).card := by ring
        _ ≤ D * (S ∩ M).card := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _)
        _ ≤ _ := h4
    exact le_of_mul_le_mul_left h5 (by positivity)
  rw [h2, inv_mul_le_iff₀ (pow_pos hlam _)]
  exact h1.trans (mul_le_mul_of_nonneg_left (quarter_pow_le hζ h3) (pow_nonneg hlam.le _))

end Signs

end SeparatedSigns

/-! ### Lemma 14 -/

section Main
open SeparatedSigns
variable {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {I : Type*} [Fintype I] [DecidableEq I]

/-- **Lemma 14 for an arbitrary separation `W ≥ 1`.** Here `κ` bounds the number of indices per
position. Eq. (67) with `λ = 1/(1000 (κ + 1) (2W + 1)²)` retains a collection of separated
components of the graph "distance at most `W`". Each component gets the grid of Eq. (225) and signs
with the law (226). An index has `t_i = 0` off the retained components, `|t_i| = ζ` near a grid
line, and `|t_i| = 1` otherwise. The name of a group is the pair of a component and a box. -/
theorem separated_signs_width {κ W : ℕ} (hW : 1 ≤ W) (pos : I → ZMod N₁ × ZMod N₂)
    (hκ : ∀ p, (univ.filter fun i => pos i = p).card ≤ κ) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    {ε : I → ℝ} (hε0 : ∀ i, 0 ≤ ε i)
    (hε1 : ∀ i, ε i ≤ 1 / (4000 * ((κ + 1) * (2 * W + 1) ^ 2))) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (t : Fin n → I → ℝ), (∀ j, 0 ≤ w j) ∧ (∀ j i, |t j i| ≤ 1) ∧
      (∀ A : Finset I, ∑ j, w j * ∏ i ∈ A, t j i = ∏ i ∈ A, ε i) ∧
      ∀ j, ∃ g : I → ℕ, ∀ i i', ζ < |t j i| → ζ < |t j i'| →
        (g i = g i' → supDist (pos i) (pos i') ≤ 2 * ⌈2 * W * Real.log (1 / ζ)⌉₊) ∧
        (g i ≠ g i' → W < supDist (pos i) (pos i')) := by
  classical
  -- the graph and the constants
  set G := proximity pos W with hG
  set d : ℕ := (κ + 1) * (2 * W + 1) ^ 2 with hd
  have hd2 : 2 ≤ d := by
    have h1 : 9 ≤ (2 * W + 1) ^ 2 := by nlinarith
    calc 2 ≤ 1 * 9 := by norm_num
      _ ≤ (κ + 1) * (2 * W + 1) ^ 2 := Nat.mul_le_mul (by omega) h1
  have hdeg : ∀ i, G.degree i ≤ d := fun i =>
    (proximity_degree_le pos hκ W i).trans (Nat.mul_le_mul_right _ (Nat.le_succ κ))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set lam : ℝ := 1 / (1000 * d) with hlam
  have hlam0 : 0 < lam := by positivity
  have hεlam : ∀ i, ε i ≤ lam * (1 / 4) := by
    intro i
    refine (hε1 i).trans_eq ?_
    rw [hlam, hd]; push_cast; field_simp; norm_num
  have hlog : 0 < Real.log (1 / ζ) := Real.log_pos (by rw [lt_div_iff₀ hζ0]; linarith)
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  set D : ℕ := ⌈2 * W * Real.log (1 / ζ)⌉₊ with hD
  have hD0 : 0 < D := Nat.ceil_pos.mpr (by positivity)
  -- the grid, the sizes and the bias of a component `S`
  choose M b hM hb using fun S : Finset I => exists_grid W hD0 pos S
  set a : Finset I → I → ℝ := fun S i => if i ∈ M S then ζ else 1 with ha
  have ha0 : ∀ S i, 0 < a S i := fun S i => by simp only [ha]; split_ifs <;> linarith
  have ha1 : ∀ S i, a S i ≤ 1 := fun S i => by simp only [ha]; split_ifs <;> linarith
  have haS : ∀ S, 0 < ∏ i ∈ S, a S i := fun S => prod_pos fun i _ => ha0 S i
  set v : Finset I → ℝ := fun S =>
    (lam ^ S.card)⁻¹ * (∏ i ∈ S, ε i) / ∏ i ∈ S, a S i with hv
  have hv0 : ∀ S, 0 ≤ v S := fun S => div_nonneg
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg hlam0.le _)) (prod_nonneg fun i _ => hε0 i)) (haS S).le
  have hv1 : ∀ S, v S ≤ 1 := fun S =>
    (div_le_one (haS S)).mpr (bias_le hζ0 hlam0 hε0 hεlam hW (Nat.le_ceil _) (hM S))
  set amp : Finset (Finset I) → I → ℝ := fun P i =>
    if i ∈ groupOf P i then a (groupOf P i) i else 0 with hamp
  have hamp1 : ∀ P i, |amp P i| ≤ 1 := by
    intro P i
    simp only [hamp]
    split_ifs
    · rw [abs_of_pos (ha0 _ _)]; exact ha1 _ _
    · simp
  have hampS : ∀ P, Compatible G P → ∀ S ∈ P,
      v S * ∏ i ∈ S, amp P i = (lam ^ S.card)⁻¹ * ∏ i ∈ S, ε i := by
    intro P hP S hS
    have h1 : ∏ i ∈ S, amp P i = ∏ i ∈ S, a S i := by
      refine prod_congr rfl fun i hi => ?_
      simp only [hamp]
      rw [groupOf_eq hP hS hi, if_pos hi]
    rw [h1]
    exact div_mul_cancel₀ _ (haS S).ne'
  have hweight : ∀ P s, 0 ≤ weight G lam v P s := by
    intro P s
    refine mul_nonneg (mul_nonneg (polymerCoef_pos G hd2 hdeg hlam0 le_rfl univ P).le
      (by positivity)) (prod_nonneg fun S _ => ?_)
    have h1 : |v S * ∏ i ∈ S, sgn (s i)| ≤ 1 := by
      rw [abs_mul, abs_prod, prod_congr rfl fun i _ => abs_sgn (s i), prod_const_one, mul_one,
        abs_of_nonneg (hv0 S)]
      exact hv1 S
    linarith [(abs_le.mp h1).1]
  -- the measure is indexed by a retained collection and signs
  let J := {P // P ∈ polymers G (univ : Finset I)} × (I → Bool)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let w : J → ℝ := fun j => weight G lam v j.1.1 j.2
  let t : J → I → ℝ := fun j i => sgn (j.2 i) * amp j.1.1 i
  have habs : ∀ j i, |t j i| = |amp j.1.1 i| := fun j i => by
    simp only [t]; rw [abs_mul, abs_sgn, one_mul]
  refine ⟨Fintype.card J, w ∘ e, t ∘ e, fun j => hweight _ _, fun j i => ?_, fun A => ?_,
    fun j => ?_⟩
  · exact (habs _ _).trans_le (hamp1 _ _)
  · rw [← sum_weight_mul hlam0.ne' hampS A, ← sum_coe_sort (polymers G univ)]
    exact (e.sum_comp fun j => w j * ∏ i ∈ A, t j i).trans (Fintype.sum_prod_type _)
  · -- the exceptional indices are unmarked members of retained components
    obtain ⟨code, hcode⟩ := Countable.exists_injective_nat (Finset I × ℕ × ℕ)
    set P := (e j).1.1
    have hP : Compatible G P := (mem_polymers.mp (e j).1.2).2
    have hexc : ∀ i, ζ < |(t ∘ e) j i| → i ∈ groupOf P i ∧ i ∉ M (groupOf P i) := by
      intro i hi
      have h1 : ζ < |amp P i| := hi.trans_eq (habs (e j) i)
      simp only [hamp] at h1
      split_ifs at h1 with h2
      · refine ⟨h2, fun h3 => ?_⟩
        simp only [ha] at h1
        rw [if_pos h3, abs_of_pos hζ0] at h1
        exact lt_irrefl _ h1
      · rw [abs_zero] at h1
        exact absurd h1 (not_lt.mpr hζ0.le)
    refine ⟨fun i => code (groupOf P i, b (groupOf P i) i), fun i i' hi hi' => ?_⟩
    obtain ⟨h1, h2⟩ := hexc i hi
    obtain ⟨h3, h4⟩ := hexc i' hi'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h5, h6⟩ := Prod.mk.inj (hcode h)
      rw [← h5] at h4 h6
      exact (hb (groupOf P i) i h2 i' h4).1 h6
    · by_cases h5 : groupOf P i = groupOf P i'
      · -- one component, different boxes
        rw [← h5] at h4
        refine (hb (groupOf P i) i h2 i' h4).2 fun h6 => h ?_
        simp only [← h5, h6]
      · -- different components are not adjacent
        have h6 := hP.2 _ (groupOf_mem hP h1) _ (groupOf_mem hP h3) h5
        by_contra h7
        refine h6.2 i h1 i' h3 ⟨fun h8 => ?_, not_lt.mp h7⟩
        exact disjoint_left.mp h6.1 h1 (h8 ▸ h3)

/-- **Lemma 14 (positive regrouping), scalar form with explicit constants.** Let finitely many
indices sit at positions of a discrete torus, at most `κ` per position, and let
`0 ≤ ε_i ≤ c/l²` with `c = 1/(10⁶ (κ + 1))`. Then there is a finite positive measure on vectors
`t ∈ [-1, 1]^I` such that

* the mean of `∏_{i ∈ A} t_i` is `∏_{i ∈ A} ε_i` for every `A`, and in particular the mass is one;
* the exceptional indices `{i | ζ < |t_i|}` of every vector form groups, named by `g`, of diameter
  at most `24 l (1 + log (1/ζ))` and at mutual distances larger than `4 l + 4`.

Distances are `supDist` between positions. -/
theorem separated_signs_explicit {κ : ℕ} (pos : I → ZMod N₁ × ZMod N₂)
    (hκ : ∀ p, (univ.filter fun i => pos i = p).card ≤ κ) {l : ℕ} (hl : 2 ≤ l) {ζ : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2) {ε : I → ℝ}
    (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1 / (10 ^ 6 * (κ + 1)) / l ^ 2) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (t : Fin n → I → ℝ), (∀ j, 0 ≤ w j) ∧ (∀ j i, |t j i| ≤ 1) ∧
      (∀ A : Finset I, ∑ j, w j * ∏ i ∈ A, t j i = ∏ i ∈ A, ε i) ∧
      ∀ j, ∃ g : I → ℕ, ∀ i i', ζ < |t j i| → ζ < |t j i'| →
        (g i = g i' → (supDist (pos i) (pos i') : ℝ) ≤ 24 * l * (1 + Real.log (1 / ζ))) ∧
        (g i ≠ g i' → 4 * l + 4 < supDist (pos i) (pos i')) := by
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hlog : 0 < Real.log (1 / ζ) := Real.log_pos (by rw [lt_div_iff₀ hζ0]; linarith)
  have hsize : ∀ i, ε i ≤ 1 / (4000 * ((κ + 1) * (2 * ((4 * l + 4 : ℕ) : ℝ) + 1) ^ 2)) := by
    intro i
    refine (hε i).2.trans ?_
    rw [div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : 4000 * (2 * ((4 * l + 4 : ℕ) : ℝ) + 1) ^ 2 ≤ 10 ^ 6 * (l : ℝ) ^ 2 := by
      push_cast; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ κ + 1)]
  obtain ⟨n, w, t, hw, ht, hmom, hg⟩ := separated_signs_width (W := 4 * l + 4) (by omega) pos hκ hζ0
    (by linarith) (fun i => (hε i).1) hsize
  refine ⟨n, w, t, hw, ht, hmom, fun j => ?_⟩
  obtain ⟨g, hg⟩ := hg j
  refine ⟨g, fun i i' hi hi' => ⟨fun h => ?_, (hg i i' hi hi').2⟩⟩
  have h1 : (supDist (pos i) (pos i') : ℝ) ≤
      2 * (⌈2 * ((4 * l + 4 : ℕ) : ℝ) * Real.log (1 / ζ)⌉₊ : ℝ) := by
    exact_mod_cast (hg i i' hi hi').1 h
  have h2 : (⌈2 * ((4 * l + 4 : ℕ) : ℝ) * Real.log (1 / ζ)⌉₊ : ℝ) <
      2 * ((4 * l + 4 : ℕ) : ℝ) * Real.log (1 / ζ) + 1 := Nat.ceil_lt_add_one (by positivity)
  push_cast at h1 h2
  nlinarith [mul_nonneg (sub_nonneg.mpr hl2) hlog.le]

/-- **Lemma 14 (positive regrouping), scalar form.** The constants `c` and `C` depend only on the
number `κ` of indices per position; `separated_signs_explicit` gives values. -/
theorem separated_signs (κ : ℕ) : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {I : Type*} [Fintype I] [DecidableEq I]
      (pos : I → ZMod N₁ × ZMod N₂), (∀ p, (univ.filter fun i => pos i = p).card ≤ κ) →
    ∀ l : ℕ, 2 ≤ l → ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 2 →
    ∀ ε : I → ℝ, (∀ i, 0 ≤ ε i ∧ ε i ≤ c / l ^ 2) →
    ∃ (n : ℕ) (w : Fin n → ℝ) (t : Fin n → I → ℝ), (∀ j, 0 ≤ w j) ∧ (∀ j i, |t j i| ≤ 1) ∧
      (∀ A : Finset I, ∑ j, w j * ∏ i ∈ A, t j i = ∏ i ∈ A, ε i) ∧
      ∀ j, ∃ g : I → ℕ, ∀ i i', ζ < |t j i| → ζ < |t j i'| →
        (g i = g i' → (supDist (pos i) (pos i') : ℝ) ≤ C * l * (1 + Real.log (1 / ζ))) ∧
        (g i ≠ g i' → 4 * l + 4 < supDist (pos i) (pos i')) :=
  ⟨1 / (10 ^ 6 * (κ + 1)), by positivity, 24, by norm_num,
    fun pos hκ _ hl _ hζ0 hζ1 _ hε => separated_signs_explicit pos hκ hl hζ0 hζ1 hε⟩

/-- **Lemma 14 for edges.** The index `i` occupies the positions in `ends i`, all within distance
one of `pos i`. For an edge these are its two endpoints, with `pos i` one of them. The diameters and
the separations are now those of the endpoint sets. -/
theorem separated_signs_edges {κ : ℕ} (pos : I → ZMod N₁ × ZMod N₂)
    (hκ : ∀ p, (univ.filter fun i => pos i = p).card ≤ κ)
    (ends : I → Finset (ZMod N₁ × ZMod N₂)) (hends : ∀ i, ∀ p ∈ ends i, supDist (pos i) p ≤ 1)
    {l : ℕ} (hl : 2 ≤ l) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2) {ε : I → ℝ}
    (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1 / (10 ^ 6 * (κ + 1)) / l ^ 2) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (t : Fin n → I → ℝ), (∀ j, 0 ≤ w j) ∧ (∀ j i, |t j i| ≤ 1) ∧
      (∀ A : Finset I, ∑ j, w j * ∏ i ∈ A, t j i = ∏ i ∈ A, ε i) ∧
      ∀ j, ∃ g : I → ℕ, ∀ i i', ζ < |t j i| → ζ < |t j i'| → ∀ p ∈ ends i, ∀ q ∈ ends i',
        (g i = g i' → (supDist p q : ℝ) ≤ 28 * l * (1 + Real.log (1 / ζ))) ∧
        (g i ≠ g i' → 4 * l + 4 < supDist p q) := by
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hlog : 0 < Real.log (1 / ζ) := Real.log_pos (by rw [lt_div_iff₀ hζ0]; linarith)
  have hsize : ∀ i, ε i ≤ 1 / (4000 * ((κ + 1) * (2 * ((4 * l + 6 : ℕ) : ℝ) + 1) ^ 2)) := by
    intro i
    refine (hε i).2.trans ?_
    rw [div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : 4000 * (2 * ((4 * l + 6 : ℕ) : ℝ) + 1) ^ 2 ≤ 10 ^ 6 * (l : ℝ) ^ 2 := by
      push_cast; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ κ + 1)]
  obtain ⟨n, w, t, hw, ht, hmom, hg⟩ := separated_signs_width (W := 4 * l + 6) (by omega) pos hκ hζ0
    (by linarith) (fun i => (hε i).1) hsize
  refine ⟨n, w, t, hw, ht, hmom, fun j => ?_⟩
  obtain ⟨g, hg⟩ := hg j
  refine ⟨g, fun i i' hi hi' p hp q hq => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 : supDist p q ≤ 1 + (supDist (pos i) (pos i') + 1) := by
      have e1 := supDist_triangle p (pos i) q
      have e2 := supDist_triangle (pos i) (pos i') q
      have e3 := hends i p hp
      have e4 := hends i' q hq
      rw [supDist_comm] at e3
      omega
    have h2 : (supDist p q : ℝ) ≤
        2 * (⌈2 * ((4 * l + 6 : ℕ) : ℝ) * Real.log (1 / ζ)⌉₊ : ℝ) + 2 := by
      have := (hg i i' hi hi').1 h
      exact_mod_cast (show supDist p q ≤
        2 * ⌈2 * ((4 * l + 6 : ℕ) : ℝ) * Real.log (1 / ζ)⌉₊ + 2 by omega)
    have h3 : (⌈2 * ((4 * l + 6 : ℕ) : ℝ) * Real.log (1 / ζ)⌉₊ : ℝ) <
        2 * ((4 * l + 6 : ℕ) : ℝ) * Real.log (1 / ζ) + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast at h2 h3
    nlinarith [mul_nonneg (sub_nonneg.mpr hl2) hlog.le]
  · have h1 := (hg i i' hi hi').2 h
    have e1 := supDist_triangle (pos i) p (pos i')
    have e2 := supDist_triangle p q (pos i')
    have e3 := hends i p hp
    have e4 := hends i' q hq
    rw [supDist_comm] at e4
    omega

omit [Fintype I] [DecidableEq I] in
/-- How the moments are used. For a multi-affine expression `∑_A (∏_{i ∈ A} z_i) Φ(A)`, such as
`⊗ (1 + z_i u_i)` with `Φ(A) = ⊗_{i ∈ A} u_i`, the value at `ε` is the combination, with the weights
`w_j`, of the values at `t_j`. -/
theorem multiaffine_eq_sum {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ} {w : Fin n → ℝ}
    {t : Fin n → I → ℝ} {ε : I → ℝ}
    (h : ∀ A : Finset I, ∑ j, w j * ∏ i ∈ A, t j i = ∏ i ∈ A, ε i) (T : Finset (Finset I))
    (Φ : Finset I → E) :
    ∑ A ∈ T, (∏ i ∈ A, ε i) • Φ A = ∑ j, w j • ∑ A ∈ T, (∏ i ∈ A, t j i) • Φ A := by
  simp_rw [smul_sum, smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun A _ => by rw [← h A, sum_smul]

end Main

end GibbsDepth
