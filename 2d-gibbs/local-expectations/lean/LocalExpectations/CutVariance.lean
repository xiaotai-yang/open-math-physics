import LocalExpectations.CutRegions

/-!
# The variance over two almost independent parts (the end of the proof of Lemma 6)

Let `X` and `Y` be disjoint parts of a set `B` of labels that are almost independent for all given letters
off `B` (`AlmostIndependent`, `CutRegions.lean`). Then the conditional variance over `B` is at most a constant
times the sum of the conditional variances over the smaller sets `B \ X` and `B \ Y`.

* `AlmostIndependent.condVar_le` is this estimate, with the constant `2 e^w`. The proof goes from one word to
  another one in two steps. The first step keeps the letters on `X`, and the second step keeps the letters on
  `Y`. The letters that are neither on `X` nor on `Y` are drawn again in between.
* `AlmostIndependent.of_cross`, `AlmostIndependent.of_factors`: two sufficient conditions, an exchange of the
  letters on `Y` between two words, and a comparison with a product.
* `condVar_le_of_single`: the trivial bound for the variance, exponential in the number of the labels. It
  starts the recursion in `BoxRecursion.lean`.
-/

noncomputable section
open Finset

namespace LocalExpectations

/-! ### The variance lemma -/

section Variance
variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] {π : (I → 𝒜) → ℝ}
  {B X Y : Finset I} {w : ℝ} {f : (I → 𝒜) → ℝ} {y z : I → 𝒜}

theorem blockSum_pos (hπ : ∀ z, 0 < π z) (B : Finset I) (z : I → 𝒜) : 0 < blockSum π B z :=
  fiber_weight_pos hπ B z

theorem blockSum_congr (h : y ∈ fiber B z) : blockSum π B y = blockSum π B z := by
  rw [blockSum, blockSum, fiber_eq h]

theorem fiber_mono {B B' : Finset I} (h : B ⊆ B') (z : I → 𝒜) : fiber B z ⊆ fiber B' z := fun _ hy =>
  mem_fiber.mpr fun i hi => mem_fiber.mp hy i fun h' => hi (h h')

/-- One draw of all letters on `B`, followed by one draw of the letters outside of `X` and `Y`, where the
letters on `X` are the old ones and the letters on `Y` are the new ones. This is at most `e^w` times one draw
of the letters off `X`. -/
theorem sum_blockStep_splice_le (hπ : ∀ z, 0 < π z) (hY : Y ⊆ B) (hXY : Disjoint X Y)
    (h : AlmostIndependent π B X Y w) (z v : I → 𝒜) :
    ∑ y, blockStep π B z y * blockStep π (B \ (X ∪ Y)) (splice Y y z) v ≤
      Real.exp w * blockStep π (B \ X) z v := by
  set O := B \ (X ∪ Y) with hO
  have hsum (y : I → 𝒜) : blockStep π B z y * blockStep π O (splice Y y z) v ≤
      if v ∈ fiber (B \ X) z ∧ y ∈ fiber (B \ Y) v then
        π y / blockSum π B v * (π v / blockSum π O v) else 0 := by
    rw [blockStep, blockStep]
    by_cases h1 : y ∈ fiber B z
    · by_cases h2 : v ∈ fiber O (splice Y y z)
      · have h3 : v ∈ fiber (B \ X) z := mem_fiber.mpr fun i hi => by
          rw [mem_fiber.mp h2 i fun h' => hi (by
            rw [hO, mem_sdiff, mem_union] at h'
            exact mem_sdiff.mpr ⟨h'.1, fun h => h'.2 (Or.inl h)⟩)]
          by_cases hiY : i ∈ Y
          · exact absurd (mem_sdiff.mpr ⟨hY hiY, disjoint_right.mp hXY hiY⟩) hi
          · exact splice_of_notMem hiY
        have h4 : y ∈ fiber (B \ Y) v := mem_fiber.mpr fun i hi => by
          by_cases hiB : i ∈ B
          · have hiY : i ∈ Y := by
              by_contra h'
              exact hi (mem_sdiff.mpr ⟨hiB, h'⟩)
            rw [mem_fiber.mp h2 i fun h' => (mem_sdiff.mp h').2 (mem_union_right _ hiY), splice_of_mem hiY]
          · rw [mem_fiber.mp h1 i hiB, mem_fiber.mp h3 i fun h' => hiB (mem_sdiff.mp h').1]
        rw [if_pos h1, if_pos h2, if_pos ⟨h3, h4⟩]
        have h5 : fiber O (splice Y y z) = fiber O v := (fiber_eq h2).symm
        have h6 : fiber B z = fiber B v := (fiber_eq (fiber_mono sdiff_subset z h3)).symm
        rw [h5, h6]
        exact le_rfl
      · rw [if_neg h2, mul_zero]
        split_ifs
        exacts [mul_nonneg (div_nonneg (hπ y).le (blockSum_pos hπ B v).le)
          (div_nonneg (hπ v).le (blockSum_pos hπ O v).le), le_rfl]
    · rw [if_neg h1, zero_mul]
      split_ifs
      exacts [mul_nonneg (div_nonneg (hπ y).le (blockSum_pos hπ B v).le)
        (div_nonneg (hπ v).le (blockSum_pos hπ O v).le), le_rfl]
  refine (sum_le_sum fun y _ => hsum y).trans ?_
  by_cases h3 : v ∈ fiber (B \ X) z
  · have e1 : (∑ y, if v ∈ fiber (B \ X) z ∧ y ∈ fiber (B \ Y) v then
        π y / blockSum π B v * (π v / blockSum π O v) else 0) =
        blockSum π (B \ Y) v / blockSum π B v * (π v / blockSum π O v) := by
      simp only [h3, true_and]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_mul, ← sum_div]
      rfl
    have e2 : blockStep π (B \ X) z v = π v / blockSum π (B \ X) v := by
      rw [blockStep, if_pos h3, ← fiber_eq h3]
      rfl
    rw [e1, e2, div_mul_div_comm, mul_div_assoc', div_le_div_iff₀
      (mul_pos (blockSum_pos hπ B v) (blockSum_pos hπ O v)) (blockSum_pos hπ _ v)]
    have h4 := mul_le_mul_of_nonneg_left (h v) (hπ v).le
    calc _ = π v * (blockSum π (B \ X) v * blockSum π (B \ Y) v) := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  · simp only [h3, false_and, if_false, sum_const_zero]
    exact mul_nonneg (Real.exp_pos _).le (blockStep_nonneg hπ _ _ _)

theorem AlmostIndependent.symm (h : AlmostIndependent π B X Y w) : AlmostIndependent π B Y X w := fun z => by
  rw [mul_comm, union_comm]
  exact h z

theorem AlmostIndependent.mono (hπ : ∀ z, 0 < π z) (h : AlmostIndependent π B X Y w) {w' : ℝ} (hw : w ≤ w') :
    AlmostIndependent π B X Y w' := fun z =>
  (h z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hw)
    (mul_pos (blockSum_pos hπ _ z) (blockSum_pos hπ _ z)).le)

/-- **The variance lemma** (the end of the proof of Lemma 6). If two disjoint parts `X` and `Y` of `B` are
almost independent for all given letters off `B`, then the conditional variance for `B` is at most `2 e^w`
times the sum of the conditional variances for `B \ X` and `B \ Y`. -/
theorem AlmostIndependent.condVar_le (h : AlmostIndependent π B X Y w) (hπ : ∀ z, 0 < π z) (hX : X ⊆ B)
    (hY : Y ⊆ B) (hXY : Disjoint X Y) (f : (I → 𝒜) → ℝ) :
    condVar π B f ≤ 2 * Real.exp w * (condVar π (B \ X) f + condVar π (B \ Y) f) := by
  set O := B \ (X ∪ Y) with hO
  -- the intermediate word is the same for both orders
  have hmid (z y v : I → 𝒜) : blockStep π B z y * blockStep π O (splice Y y z) v =
      blockStep π B z y * blockStep π O (splice X z y) v := by
    by_cases h1 : y ∈ fiber B z
    · have h2 : splice Y y z ∈ fiber O (splice X z y) := mem_fiber.mpr fun i hi => by
        by_cases hiB : i ∈ B
        · have hi' : i ∈ X ∨ i ∈ Y := by
            by_contra h'
            exact hi (mem_sdiff.mpr ⟨hiB, fun h => h' (mem_union.mp h)⟩)
          rcases hi' with h3 | h3
          · rw [splice_of_mem h3, splice_of_notMem (disjoint_left.mp hXY h3)]
          · rw [splice_of_mem h3, splice_of_notMem (disjoint_right.mp hXY h3)]
        · rw [splice_of_notMem fun h' => hiB (hY h'), splice_of_notMem fun h' => hiB (hX h'),
            mem_fiber.mp h1 i hiB]
      rw [blockStep, blockStep, blockStep, fiber_eq h2]
    · rw [blockStep, if_neg h1, zero_mul, zero_mul]
  have hB := isReversible_blockStep hπ B
  have hsum (z : I → 𝒜) : ∑ v, blockStep π O z v = 1 := (isReversible_blockStep hπ O).sum_one z
  -- the first half of the way
  have h1 : ∑ z, ∑ y, ∑ v, π z * blockStep π B z y * blockStep π O (splice Y y z) v * (f v - f z) ^ 2 ≤
      Real.exp w * (2 * condVar π (B \ X) f) := by
    calc _ = ∑ z, ∑ v, π z * (f v - f z) ^ 2 *
          ∑ y, blockStep π B z y * blockStep π O (splice Y y z) v := by
          refine sum_congr rfl fun z _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring
      _ ≤ ∑ z, ∑ v, π z * (f v - f z) ^ 2 * (Real.exp w * blockStep π (B \ X) z v) :=
          sum_le_sum fun z _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (sum_blockStep_splice_le hπ hY hXY h z v) (mul_nonneg (hπ z).le (sq_nonneg _))
      _ = _ := by
          rw [← half_mean_sq_blockStep hπ, mul_div_cancel₀ _ (two_ne_zero' ℝ), mul_sum]
          refine sum_congr rfl fun z _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun v _ => by ring
  -- the second half
  have h2 : ∑ z, ∑ y, ∑ v, π z * blockStep π B z y * blockStep π O (splice Y y z) v * (f y - f v) ^ 2 ≤
      Real.exp w * (2 * condVar π (B \ Y) f) := by
    calc _ = ∑ y, ∑ v, π y * (f v - f y) ^ 2 *
          ∑ z, blockStep π B y z * blockStep π O (splice X z y) v := by
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun z _ => ?_
          rw [mul_assoc (π z), hmid, ← mul_assoc, hB.balance]
          ring
      _ ≤ ∑ y, ∑ v, π y * (f v - f y) ^ 2 * (Real.exp w * blockStep π (B \ Y) y v) := by
          refine sum_le_sum fun y _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (hπ y).le (sq_nonneg _))
          have h3 := sum_blockStep_splice_le hπ hX hXY.symm h.symm y v
          rwa [union_comm Y X] at h3
      _ = _ := by
          rw [← half_mean_sq_blockStep hπ, mul_div_cancel₀ _ (two_ne_zero' ℝ), mul_sum]
          refine sum_congr rfl fun z _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun v _ => by ring
  have h3 : 2 * condVar π B f ≤ 2 * (Real.exp w * (2 * condVar π (B \ X) f)) +
      2 * (Real.exp w * (2 * condVar π (B \ Y) f)) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h1 two_pos.le)
      (mul_le_mul_of_nonneg_left h2 two_pos.le))
    rw [← half_mean_sq_blockStep hπ, mul_div_cancel₀ _ (two_ne_zero' ℝ), mul_sum, mul_sum,
      ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    calc _ = ∑ v, π z * blockStep π B z y * blockStep π O (splice Y y z) v * (f y - f z) ^ 2 := by
          rw [← sum_mul, ← mul_sum, hsum, mul_one]
      _ ≤ _ := sum_le_sum fun v _ => by
          have h4 : 0 ≤ π z * blockStep π B z y * blockStep π O (splice Y y z) v :=
            mul_nonneg (mul_nonneg (hπ z).le (blockStep_nonneg hπ B z y)) (blockStep_nonneg hπ O _ _)
          have h5 : (f y - f z) ^ 2 ≤ 2 * (f v - f z) ^ 2 + 2 * (f y - f v) ^ 2 := by
            nlinarith [sq_nonneg ((f v - f z) - (f y - f v))]
          calc _ ≤ _ := mul_le_mul_of_nonneg_left h5 h4
            _ = _ := by ring
  linarith

/-! ### Ways to almost independent parts -/

/-- The sum over the letters on two disjoint sets, one after the other. -/
theorem sum_fiber_union (h : Disjoint X Y) (z : I → 𝒜) (F : (I → 𝒜) → ℝ) :
    ∑ y ∈ fiber (X ∪ Y) z, F y = ∑ v ∈ fiber X z, ∑ y ∈ fiber Y v, F y := by
  rw [sum_sigma']
  refine sum_nbij' (fun y => ⟨splice X y z, y⟩) (fun p => p.2) (fun y hy => ?_) (fun p hp => ?_)
    (fun y _ => rfl) (fun p hp => ?_) fun y _ => rfl
  · refine mem_sigma.mpr ⟨splice_mem_fiber Subset.rfl y z, mem_fiber.mpr fun i hi => ?_⟩
    change y i = splice X y z i
    by_cases hX : i ∈ X
    · exact (splice_of_mem hX).symm
    · rw [splice_of_notMem hX]
      exact mem_fiber.mp hy i fun h => (mem_union.mp h).elim hX hi
  · obtain ⟨h1, h2⟩ := mem_sigma.mp hp
    exact mem_fiber.mpr fun i hi => by
      rw [mem_union, not_or] at hi
      exact (mem_fiber.mp h2 i hi.2).trans (mem_fiber.mp h1 i hi.1)
  · obtain ⟨h1, h2⟩ := mem_sigma.mp hp
    refine Sigma.ext (funext fun i => ?_) HEq.rfl
    by_cases hX : i ∈ X
    · exact (splice_of_mem hX).trans (mem_fiber.mp h2 i (disjoint_left.mp h hX))
    · exact (splice_of_notMem hX).trans (mem_fiber.mp h1 i hX).symm

/-- The sum of the weights over the letters on two disjoint sets. -/
theorem blockSum_union (h : Disjoint X Y) (π : (I → 𝒜) → ℝ) (z : I → 𝒜) :
    blockSum π (X ∪ Y) z = ∑ v ∈ fiber X z, blockSum π Y v := sum_fiber_union h z π

/-- The letters on `X` in one word are put into another word. -/
theorem sum_fiber_splice (X : Finset I) (z v : I → 𝒜) (F : (I → 𝒜) → ℝ) :
    ∑ y ∈ fiber X z, F y = ∑ y ∈ fiber X v, F (splice X y z) := by
  refine sum_nbij' (fun y => splice X y v) (fun y => splice X y z)
    (fun y _ => splice_mem_fiber Subset.rfl y v) (fun y _ => splice_mem_fiber Subset.rfl y z)
    (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
  · funext i
    change splice X (splice X y v) z i = y i
    by_cases hX : i ∈ X
    · rw [splice_of_mem hX, splice_of_mem hX]
    · rw [splice_of_notMem hX, mem_fiber.mp hy i hX]
  · funext i
    change splice X (splice X y z) v i = y i
    by_cases hX : i ∈ X
    · rw [splice_of_mem hX, splice_of_mem hX]
    · rw [splice_of_notMem hX, mem_fiber.mp hy i hX]
  · refine congrArg F (funext fun i => ?_)
    change y i = splice X (splice X y v) z i
    by_cases hX : i ∈ X
    · rw [splice_of_mem hX, splice_of_mem hX]
    · rw [splice_of_notMem hX, mem_fiber.mp hy i hX]

/-- **Almost independent parts from an exchange.** Let `W` be the weight after the sum over the letters that
are neither on `X` nor on `Y`. It is enough that the product of the weights of two words decreases at most by
the factor `e^{-w}`, if they exchange their letters on `Y`. -/
theorem AlmostIndependent.of_cross (hX : X ⊆ B) (hY : Y ⊆ B) (hXY : Disjoint X Y)
    (h : ∀ z, ∀ y ∈ fiber B z, blockSum π (B \ (X ∪ Y)) (splice Y y z) *
      blockSum π (B \ (X ∪ Y)) (splice X y z) ≤
        Real.exp w * (blockSum π (B \ (X ∪ Y)) z * blockSum π (B \ (X ∪ Y)) y)) :
    AlmostIndependent π B X Y w := by
  intro z
  set O := B \ (X ∪ Y) with hO
  have dX : Disjoint X O := disjoint_left.mpr fun i hi h' => (mem_sdiff.mp h').2 (mem_union_left _ hi)
  have dY : Disjoint Y O := disjoint_left.mpr fun i hi h' => (mem_sdiff.mp h').2 (mem_union_right _ hi)
  have eX : B \ X = Y ∪ O := by
    ext i
    rw [hO, mem_union, mem_sdiff, mem_sdiff, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : i ∈ Y
      · exact Or.inl h3
      · exact Or.inr ⟨h1, fun h' => h'.elim h2 h3⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact ⟨hY h1, disjoint_right.mp hXY h1⟩
      · exact ⟨h1, fun h' => h2 (Or.inl h')⟩
  have eY : B \ Y = X ∪ O := by
    ext i
    rw [hO, mem_union, mem_sdiff, mem_sdiff, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : i ∈ X
      · exact Or.inl h3
      · exact Or.inr ⟨h1, fun h' => h'.elim h3 h2⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact ⟨hX h1, disjoint_left.mp hXY h1⟩
      · exact ⟨h1, fun h' => h2 (Or.inr h')⟩
  have eB : B = Y ∪ (X ∪ O) := by
    rw [← eY, union_sdiff_of_subset hY]
  have dB : Disjoint Y (X ∪ O) := disjoint_union_right.mpr ⟨hXY.symm, dY⟩
  have e1 : blockSum π B z = ∑ v ∈ fiber Y z, ∑ y ∈ fiber X v, blockSum π O y := by
    conv_lhs => rw [eB]
    rw [blockSum_union dB]
    exact sum_congr rfl fun v _ => blockSum_union dX π v
  rw [eX, eY, blockSum_union dY, blockSum_union dX, e1, sum_mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [← mul_sum, sum_fiber_splice X z v fun y => blockSum π O y, mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun y hy => ?_
  have h1 : splice Y y z = v := funext fun i => by
    by_cases hi : i ∈ Y
    · rw [splice_of_mem hi, mem_fiber.mp hy i (disjoint_right.mp hXY hi)]
    · rw [splice_of_notMem hi, mem_fiber.mp hv i hi]
  have h2 : y ∈ fiber B z := mem_fiber.mpr fun i hi => by
    rw [mem_fiber.mp hy i fun h' => hi (hX h'), mem_fiber.mp hv i fun h' => hi (hY h')]
  have h3 := h z y h2
  rwa [h1] at h3

/-- **Almost independent parts from a product.** Let `W` be the weight after the sum over the letters that are
neither on `X` nor on `Y`. If `W` is within the factors `e^{± w}` of `F G`, where `F` does not depend on the
letters on `B \ X` and `G` does not depend on the letters on `B \ Y`, then `X` and `Y` are almost
independent. -/
theorem AlmostIndependent.of_factors (hX : X ⊆ B) (hY : Y ⊆ B) (hXY : Disjoint X Y) {F G : (I → 𝒜) → ℝ}
    (hF : ∀ z, ∀ y ∈ fiber (B \ X) z, F y = F z) (hG : ∀ z, ∀ y ∈ fiber (B \ Y) z, G y = G z)
    (hF0 : ∀ z, 0 ≤ F z) (hG0 : ∀ z, 0 ≤ G z)
    (h₁ : ∀ z, Real.exp (-w) * (F z * G z) ≤ blockSum π (B \ (X ∪ Y)) z)
    (h₂ : ∀ z, blockSum π (B \ (X ∪ Y)) z ≤ Real.exp w * (F z * G z)) :
    AlmostIndependent π B X Y (4 * w) := by
  refine .of_cross hX hY hXY fun z y hy => ?_
  set W := blockSum π (B \ (X ∪ Y)) with hW
  have a1 : F (splice Y y z) = F z := hF z _ (mem_fiber.mpr fun i hi => by
    rw [splice_of_notMem fun h => hi (mem_sdiff.mpr ⟨hY h, disjoint_right.mp hXY h⟩)])
  have a2 : G (splice X y z) = G z := hG z _ (mem_fiber.mpr fun i hi => by
    rw [splice_of_notMem fun h => hi (mem_sdiff.mpr ⟨hX h, disjoint_left.mp hXY h⟩)])
  have a3 : G (splice Y y z) = G y := hG y _ (mem_fiber.mpr fun i hi => by
    by_cases hiY : i ∈ Y
    · rw [splice_of_mem hiY]
    · rw [splice_of_notMem hiY, mem_fiber.mp hy i fun h => hi (mem_sdiff.mpr ⟨h, hiY⟩)])
  have a4 : F (splice X y z) = F y := hF y _ (mem_fiber.mpr fun i hi => by
    by_cases hiX : i ∈ X
    · rw [splice_of_mem hiX]
    · rw [splice_of_notMem hiX, mem_fiber.mp hy i fun h => hi (mem_sdiff.mpr ⟨h, hiX⟩)])
  have b1 := h₂ (splice Y y z)
  have b2 := h₂ (splice X y z)
  rw [a1, a3] at b1
  rw [a4, a2] at b2
  have p1 : 0 ≤ F z * G y := mul_nonneg (hF0 z) (hG0 y)
  have p2 : 0 ≤ F y * G z := mul_nonneg (hF0 y) (hG0 z)
  have W0 (v : I → 𝒜) : 0 ≤ W v :=
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hF0 v) (hG0 v))).trans (h₁ v)
  have c1 : F z * G z ≤ Real.exp w * W z := by
    have := mul_le_mul_of_nonneg_left (h₁ z) (Real.exp_pos w).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  have c2 : F y * G y ≤ Real.exp w * W y := by
    have := mul_le_mul_of_nonneg_left (h₁ y) (Real.exp_pos w).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  have e4 : Real.exp (4 * w) = Real.exp w * Real.exp w * (Real.exp w * Real.exp w) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc W (splice Y y z) * W (splice X y z)
      ≤ (Real.exp w * (F z * G y)) * (Real.exp w * (F y * G z)) :=
        mul_le_mul b1 b2 (W0 _) (mul_nonneg (Real.exp_pos _).le p1)
    _ = Real.exp w * Real.exp w * ((F z * G z) * (F y * G y)) := by ring
    _ ≤ Real.exp w * Real.exp w * ((Real.exp w * W z) * (Real.exp w * W y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul c1 c2 (mul_nonneg (hF0 y) (hG0 y))
          (mul_nonneg (Real.exp_pos _).le (W0 z))) (by positivity)
    _ = _ := by rw [e4]; ring

end Variance

/-! ### Small sets of labels -/

section Small
variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] {π : (I → 𝒜) → ℝ}
  {B : Finset I} {T : ℝ}

omit [Fintype I] [Fintype 𝒜] [DecidableEq 𝒜] in
/-- A change of the letters on `P` changes the logarithm of the weight at most by `T` for each letter. -/
theorem abs_log_splice_sub_le
    (hT : ∀ i z a, |Real.log (π (Function.update z i a)) - Real.log (π z)| ≤ T) (P : Finset I) (y z : I → 𝒜) :
    |Real.log (π (splice P y z)) - Real.log (π z)| ≤ T * #P := by
  induction P using Finset.induction_on with
  | empty => rw [splice_empty, sub_self, abs_zero, card_empty, Nat.cast_zero, mul_zero]
  | insert i P hi ih =>
    rw [splice_insert, card_insert_of_notMem hi]
    have h1 := hT i (splice P y z) (y i)
    push_cast
    calc _ = |(Real.log (π (Function.update (splice P y z) i (y i))) - Real.log (π (splice P y z))) +
          (Real.log (π (splice P y z)) - Real.log (π z))| := by congr 1; ring
      _ ≤ T + T * #P := (abs_add_le _ _).trans (add_le_add h1 ih)
      _ = _ := by ring

/-- **The trivial bound for the variance.** If a change of one letter changes the logarithm of the weight at
most by `T`, then the constant in Lemma 6 is at most exponential in the number of labels. -/
theorem condVar_le_of_single (hπ : ∀ z, 0 < π z)
    (hT : ∀ i z a, |Real.log (π (Function.update z i a)) - Real.log (π z)| ≤ T) (B : Finset I)
    (f : (I → 𝒜) → ℝ) : condVar π B f ≤
      Real.exp ((2 * T + 1) * #B + T + Fintype.card 𝒜) * ∑ i ∈ B, condVar π {i} f := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · have h0 : condVar π ∅ f = 0 :=
      (condVar_eq_zero_iff hπ).mpr (by rw [coe_empty, Set.compl_empty]; exact dependsOn_univ f)
    rw [h0, sum_empty, mul_zero]
  obtain ⟨e, he, hBe, -⟩ := BoundaryCost.exists_enum hne fun _ => 0
  by_cases hz : IsEmpty (I → 𝒜)
  · have h0 (B' : Finset I) : condVar π B' f = 0 := by
      rw [condVar, mean, Finset.univ_eq_empty, sum_empty]
    simp only [h0, sum_const_zero, mul_zero, le_refl]
  obtain ⟨z₀⟩ := not_isEmpty_iff.mp hz
  obtain ⟨i₀, hi₀⟩ := hne
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT i₀ z₀ (z₀ i₀))
  have hbath (i : I) (z : I → 𝒜) (a : 𝒜) : 1 ≤ Fintype.card 𝒜 * Real.exp T * heatBath π i z a := by
    have h1 (b : 𝒜) : π (Function.update z i b) ≤ Real.exp T * π (Function.update z i a) := by
      have h2 := (abs_le.mp (hT i (Function.update z i a) b)).2
      rw [Function.update_idem] at h2
      rw [← Real.exp_log (hπ (Function.update z i b)), ← Real.exp_log (hπ (Function.update z i a)),
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h3 : ∑ b, π (Function.update z i b) ≤ Fintype.card 𝒜 * Real.exp T * π (Function.update z i a) := by
      refine (sum_le_sum fun b _ => h1 b).trans_eq ?_
      rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
    rw [heatBath, mul_div_assoc', one_le_div (sum_pos (fun b _ => hπ _) ⟨a, mem_univ a⟩)]
    exact h3
  have h1 := condVar_le_of_path hπ (E := Real.exp (2 * T * #B)) (K := Fintype.card 𝒜 * Real.exp T) e he hBe
    (Real.exp_pos _).le (fun k hk z y _ => by
      set P := (range k).image e with hP
      have h2 : (#P : ℝ) ≤ #B := Nat.cast_le.mpr
        ((card_image_le.trans_eq (card_range k)).trans hk.le)
      have h3 := (abs_le.mp (abs_log_splice_sub_le hT P y z)).1
      have h4 := (abs_le.mp (abs_log_splice_sub_le hT P z y)).1
      have h5 := mul_le_mul_of_nonneg_left h2 hT0
      rw [← Real.exp_log (hπ z), ← Real.exp_log (hπ y), ← Real.exp_log (hπ (splice P y z)),
        ← Real.exp_log (hπ (splice P z y)), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)) (fun i _ z a => hbath i z a) f
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ => condVar_nonneg hπ {i} f))
  have self_le (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc (#B : ℝ) * (Real.exp (2 * T * #B) * (Fintype.card 𝒜 * Real.exp T))
      ≤ Real.exp #B * (Real.exp (2 * T * #B) * (Real.exp (Fintype.card 𝒜) * Real.exp T)) := by
        gcongr
        exacts [self_le _, self_le _]
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

end Small

end LocalExpectations
