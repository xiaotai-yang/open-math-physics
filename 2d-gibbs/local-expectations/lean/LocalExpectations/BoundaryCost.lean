import GibbsDepth.TorusGeometry
import LocalExpectations.Chain
import Mathlib.Algebra.Order.Chebyshev

/-!
# The cost of a boundary (Lemma 6) at fixed temperature

Lemma 6 bounds the conditional variance over all labels in a box by the sum of the conditional variances
over single labels. The factor is `e^{C (ℓ + 1)}` for a box with sides `ℓ`, so it is exponential in the
length of the boundary and not in the area. This file proves it with the shorter argument after Lemma 6 in
the paper, with the explicit constant `C = boundaryConst Λ N₀ #𝒜`. The longer proof in the paper gives
`e^{L_β + C (1 + β J) ℓ}`, with a better dependence on the temperature. That version is not proved here.

The hypothesis is `LocalInfluence pos Λ π`, Eq. (41) for the logarithms of the label weights. It is purely
classical. `LocalInfluence.of_exp` gives it from separate constants.

**The proof.**
* `condVar_le_of_path`: take two words with the same letters off `B`, and exchange their letters one after
  the other. The current word and the word with the complementary letters determine the two original words
  (`exchange`). So the cost is the largest change of the product of the weights under a partial exchange,
  times the number of the labels and the inverse conditional probability of one letter.
* `abs_mixed_le`: this change is a sum of mixed differences over all pairs of an exchanged label and a label
  that is not yet exchanged.
* `BoundaryCost.sum_interface_le`: in the order of the rows, this sum is at most a constant times the length
  of a row.

**The results.**
* `LocalInfluence.condVar_le`: Lemma 6 for all sets of labels in a box.
* `LocalInfluence.sum_condVar_le`, `LocalInfluence.sum_box_le`: the sums over families of boxes, as in Eq.
  (51).

The paper assumes that every side of the box is a full circle or at most two thirds of one. This is not
needed here: the last row can be next to the first one, and the sum over pairs of rows only doubles.
-/

noncomputable section
open Finset

namespace LocalExpectations

/-! ### Redrawing a block of labels -/

section Block
variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] {π : (I → 𝒜) → ℝ}
  {B P : Finset I} {f : (I → 𝒜) → ℝ} {y z : I → 𝒜} {i : I}

/-- The transition that redraws all coordinates in `B` conditionally on the others. -/
def blockStep (π : (I → 𝒜) → ℝ) (B : Finset I) (z y : I → 𝒜) : ℝ :=
  if y ∈ fiber B z then π y / ∑ x ∈ fiber B z, π x else 0

theorem blockStep_nonneg (hπ : ∀ z, 0 < π z) (B : Finset I) (z y : I → 𝒜) : 0 ≤ blockStep π B z y := by
  rw [blockStep]
  split_ifs
  exacts [div_nonneg (hπ y).le (fiber_weight_pos hπ B z).le, le_rfl]

theorem sum_blockStep_mul (π : (I → 𝒜) → ℝ) (B : Finset I) (z : I → 𝒜) (F : (I → 𝒜) → ℝ) :
    ∑ y, blockStep π B z y * F y = ∑ y ∈ fiber B z, π y / (∑ x ∈ fiber B z, π x) * F y := by
  simp only [blockStep, ite_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

theorem kernelOp_blockStep (π : (I → 𝒜) → ℝ) (B : Finset I) (f : (I → 𝒜) → ℝ) :
    kernelOp (blockStep π B) f = condMean π B f := by
  funext z
  rw [kernelOp, sum_blockStep_mul, condMean, sum_div]
  exact sum_congr rfl fun y _ => by rw [div_mul_eq_mul_div]

theorem isReversible_blockStep (hπ : ∀ z, 0 < π z) (B : Finset I) : IsReversible π (blockStep π B) := by
  refine ⟨blockStep_nonneg hπ B, fun z => ?_, fun z y => ?_⟩
  · have h := sum_blockStep_mul π B z fun _ => 1
    simp only [mul_one] at h
    rw [h, ← sum_div, div_self (fiber_weight_pos hπ B z).ne']
  · rw [blockStep, blockStep]
    by_cases h : y ∈ fiber B z
    · rw [if_pos h, if_pos (mem_fiber_comm.mp h), fiber_eq h]
      ring
    · rw [if_neg h, if_neg fun h' => h (mem_fiber_comm.mp h'), mul_zero, mul_zero]

/-- The conditional variance as the mean square change in one step that redraws the block. -/
theorem half_mean_sq_blockStep (hπ : ∀ z, 0 < π z) (B : Finset I) (f : (I → 𝒜) → ℝ) :
    (∑ z, ∑ y, π z * blockStep π B z y * (f y - f z) ^ 2) / 2 = condVar π B f := by
  rw [(isReversible_blockStep hπ B).half_mean_sq, chainForm, kernelOp_blockStep, condVar_eq hπ]
  have h := mean_mul_condMean hπ (dependsOn_condMean π B f) f
  simp only [mul_comm (condMean π B f _) (f _), ← sq] at h
  rw [h]

/-- The conditional variance for one coordinate. -/
theorem half_mean_sq_heatBath (hπ : ∀ z, 0 < π z) (i : I) (f : (I → 𝒜) → ℝ) :
    (∑ z, ∑ a, π z * heatBath π i z a * (f (Function.update z i a) - f z) ^ 2) / 2 = condVar π {i} f := by
  rw [← half_mean_sq_blockStep hπ]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  have h := sum_blockStep_mul π {i} z fun y => π z * (f y - f z) ^ 2
  rw [sum_fiber_singleton, sum_fiber_singleton] at h
  calc _ = ∑ a, π (Function.update z i a) / (∑ b, π (Function.update z i b)) *
        (π z * (f (Function.update z i a) - f z) ^ 2) := sum_congr rfl fun a _ => by rw [heatBath]; ring
    _ = _ := by rw [← h]; exact sum_congr rfl fun y _ => by ring

/-! ### The path between two words -/

/-- The word with the letters of `y` on `P` and of `z` off `P`. -/
def splice (P : Finset I) (y z : I → 𝒜) : I → 𝒜 := P.piecewise y z

omit [Fintype I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem splice_of_mem (h : i ∈ P) : splice P y z i = y i := piecewise_eq_of_mem _ _ _ h

omit [Fintype I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem splice_of_notMem (h : i ∉ P) : splice P y z i = z i := piecewise_eq_of_notMem _ _ _ h

omit [Fintype I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem splice_splice (P : Finset I) (y z : I → 𝒜) : splice P (splice P z y) (splice P y z) = z := by
  funext i
  by_cases h : i ∈ P
  · rw [splice_of_mem h, splice_of_mem h]
  · rw [splice_of_notMem h, splice_of_notMem h]

omit [Fintype I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem splice_empty (y z : I → 𝒜) : splice ∅ y z = z := piecewise_empty _ _

omit [Fintype I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem splice_insert (P : Finset I) (i : I) (y z : I → 𝒜) :
    splice (insert i P) y z = Function.update (splice P y z) i (y i) := by
  rw [splice, splice, piecewise_insert]

theorem splice_mem_fiber (hP : P ⊆ B) (y z : I → 𝒜) : splice P y z ∈ fiber B z :=
  mem_fiber.mpr fun _ hi => splice_of_notMem fun h => hi (hP h)

theorem splice_of_mem_fiber (h : y ∈ fiber B z) : splice B y z = y := by
  funext i
  by_cases hi : i ∈ B
  · exact splice_of_mem hi
  · rw [splice_of_notMem hi, mem_fiber.mp h i hi]

/-- The exchange of the letters on `P` between two words. -/
def exchange (P : Finset I) : Equiv.Perm ((I → 𝒜) × (I → 𝒜)) where
  toFun p := (splice P p.2 p.1, splice P p.1 p.2)
  invFun p := (splice P p.2 p.1, splice P p.1 p.2)
  left_inv p := Prod.ext (splice_splice P p.2 p.1) (splice_splice P p.1 p.2)
  right_inv p := Prod.ext (splice_splice P p.2 p.1) (splice_splice P p.1 p.2)

theorem exchange_mem_fiber (hP : P ⊆ B) (y z : I → 𝒜) :
    splice P z y ∈ fiber B (splice P y z) ↔ y ∈ fiber B z := by
  rw [mem_fiber, mem_fiber]
  refine forall₂_congr fun i hi => ?_
  rw [splice_of_notMem fun h => hi (hP h), splice_of_notMem fun h => hi (hP h)]

/-- **One step of the path.** Exchange the letters on `P ⊆ B` between two words with the same letters off
`B`. If this changes the product of the weights at most by the factor `E`, and if `K` bounds the inverse
conditional probabilities of one letter, then changing the coordinate `i ∉ P` along the path costs at most
`2 E K` times the conditional variance at `i`. -/
theorem sum_step_le (hπ : ∀ z, 0 < π z) {E K : ℝ} (hP : P ⊆ B) (hi : i ∉ P) (hE0 : 0 ≤ E)
    (hE : ∀ z, ∀ y ∈ fiber B z, π z * π y ≤ E * (π (splice P y z) * π (splice P z y)))
    (hK : ∀ z a, 1 ≤ K * heatBath π i z a) (f : (I → 𝒜) → ℝ) :
    ∑ z, ∑ y, π z * blockStep π B z y * (f (splice (insert i P) y z) - f (splice P y z)) ^ 2 ≤
      E * K * (2 * condVar π {i} f) := by
  -- the summand after the exchange
  let F : (I → 𝒜) × (I → 𝒜) → ℝ := fun p =>
    π p.1 * blockStep π B p.1 p.2 * (f (Function.update p.1 i (p.2 i)) - f p.1) ^ 2
  have h1 (z y : I → 𝒜) : π z * blockStep π B z y * (f (splice (insert i P) y z) - f (splice P y z)) ^ 2 ≤
      E * F (exchange P (z, y)) := by
    change _ ≤ E * (π (splice P y z) * blockStep π B (splice P y z) (splice P z y) *
      (f (Function.update (splice P y z) i (splice P z y i)) - f (splice P y z)) ^ 2)
    rw [splice_insert, splice_of_notMem hi, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [blockStep, blockStep]
    by_cases h : y ∈ fiber B z
    · rw [if_pos h, if_pos ((exchange_mem_fiber hP y z).mpr h), fiber_eq (splice_mem_fiber hP y z),
        mul_div_assoc', mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right (hE z y h) (fiber_weight_pos hπ B z).le
    · rw [if_neg h, if_neg fun h' => h ((exchange_mem_fiber hP y z).mp h'), mul_zero, mul_zero, mul_zero]
  have h2 (z : I → 𝒜) : ∑ y, F (z, y) ≤ ∑ a, K * (π z * heatBath π i z a *
      (f (Function.update z i a) - f z) ^ 2) := by
    calc ∑ y, F (z, y) ≤ ∑ y, blockStep π B z y * ∑ a, π z * (f (Function.update z i a) - f z) ^ 2 := by
          refine sum_le_sum fun y _ => ?_
          have h3 := single_le_sum (f := fun a => π z * (f (Function.update z i a) - f z) ^ 2)
            (fun a _ => mul_nonneg (hπ z).le (sq_nonneg _)) (mem_univ (y i))
          calc F (z, y) = blockStep π B z y * (π z * (f (Function.update z i (y i)) - f z) ^ 2) := by
                change π z * blockStep π B z y * _ = _
                ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h3 (blockStep_nonneg hπ B z y)
      _ = ∑ a, π z * (f (Function.update z i a) - f z) ^ 2 := by
          rw [← sum_mul, (isReversible_blockStep hπ B).sum_one, one_mul]
      _ ≤ _ := sum_le_sum fun a _ => by
          have h3 := mul_le_mul_of_nonneg_right (hK z a) (mul_nonneg (hπ z).le
            (sq_nonneg (f (Function.update z i a) - f z)))
          rw [one_mul] at h3
          exact h3.trans_eq (by ring)
  calc _ ≤ ∑ z, ∑ y, E * F (exchange P (z, y)) := sum_le_sum fun z _ => sum_le_sum fun y _ => h1 z y
    _ = E * ∑ p : (I → 𝒜) × (I → 𝒜), F (exchange P p) := by
        rw [Fintype.sum_prod_type, mul_sum]
        exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm
    _ = E * ∑ z, ∑ y, F (z, y) := by rw [Equiv.sum_comp (exchange P) F, Fintype.sum_prod_type]
    _ ≤ E * ∑ z, ∑ a, K * (π z * heatBath π i z a * (f (Function.update z i a) - f z) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => h2 z) hE0
    _ = E * K * (2 * condVar π {i} f) := by
        rw [← half_mean_sq_heatBath hπ, mul_div_cancel₀ _ (two_ne_zero' ℝ), mul_assoc, mul_sum]
        simp only [mul_sum]

/-- **The path argument.** Let `e 0, …, e (n - 1)` be the coordinates in `B` in any order. For two words
with the same letters off `B` exchange the letters on the first `k` coordinates. If this changes the product
of the weights at most by the factor `E` for every `k < n`, and if `K` bounds the inverse conditional
probabilities of one letter, then `E_π Var (f | z_{Bᶜ}) ≤ n E K ∑ i ∈ B, E_π Var (f | z_{-i})`. -/
theorem condVar_le_of_path (hπ : ∀ z, 0 < π z) {E K : ℝ} {n : ℕ} (e : ℕ → I) (he : Set.InjOn e (Set.Iio n))
    (hB : B = (range n).image e) (hE0 : 0 ≤ E) (hE : ∀ k < n, ∀ z, ∀ y ∈ fiber B z,
      π z * π y ≤ E * (π (splice ((range k).image e) y z) * π (splice ((range k).image e) z y)))
    (hK : ∀ i ∈ B, ∀ z a, 1 ≤ K * heatBath π i z a) (f : (I → 𝒜) → ℝ) :
    condVar π B f ≤ n * (E * K) * ∑ i ∈ B, condVar π {i} f := by
  have hstep (k : ℕ) (hk : k ∈ range n) := sum_step_le hπ (P := (range k).image e) (B := B) (i := e k)
    (by rw [hB]; exact image_subset_image (range_subset_range.mpr (mem_range.mp hk).le)) (fun h => by
      obtain ⟨j, hj, h⟩ := mem_image.mp h
      have hj := mem_range.mp hj
      have := he (Set.mem_Iio.mpr (hj.trans (mem_range.mp hk))) (Set.mem_Iio.mpr (mem_range.mp hk)) h
      omega) hE0 (hE k (mem_range.mp hk))
    (hK (e k) (by rw [hB]; exact mem_image_of_mem e hk)) f
  have hpath (z y : I → 𝒜) : π z * blockStep π B z y * (f y - f z) ^ 2 ≤ n * ∑ k ∈ range n,
      π z * blockStep π B z y * (f (splice (insert (e k) ((range k).image e)) y z) -
        f (splice ((range k).image e) y z)) ^ 2 := by
    by_cases h : y ∈ fiber B z
    · have h1 : f y - f z = ∑ k ∈ range n, (f (splice ((range (k + 1)).image e) y z) -
          f (splice ((range k).image e) y z)) := by
        rw [sum_range_sub fun k => f (splice ((range k).image e) y z), ← hB, splice_of_mem_fiber h,
          range_zero, image_empty, splice_empty]
      have h2 := sq_sum_le_card_mul_sum_sq (s := range n) (f := fun k =>
        f (splice ((range (k + 1)).image e) y z) - f (splice ((range k).image e) y z))
      rw [← h1, card_range] at h2
      calc _ ≤ π z * blockStep π B z y * (n * ∑ k ∈ range n, (f (splice ((range (k + 1)).image e) y z) -
            f (splice ((range k).image e) y z)) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (hπ z).le (blockStep_nonneg hπ B z y))
        _ = _ := by
            rw [mul_left_comm, mul_sum]
            simp only [range_add_one, image_insert]
    · rw [blockStep, if_neg h]
      simp
  have h3 : 2 * condVar π B f ≤ n * ∑ k ∈ range n, E * K * (2 * condVar π {e k} f) := by
    rw [← half_mean_sq_blockStep hπ, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    calc _ ≤ ∑ z, ∑ y, n * ∑ k ∈ range n, π z * blockStep π B z y *
          (f (splice (insert (e k) ((range k).image e)) y z) - f (splice ((range k).image e) y z)) ^ 2 :=
          sum_le_sum fun z _ => sum_le_sum fun y _ => hpath z y
      _ = n * ∑ k ∈ range n, ∑ z, ∑ y, π z * blockStep π B z y *
          (f (splice (insert (e k) ((range k).image e)) y z) - f (splice ((range k).image e) y z)) ^ 2 := by
          refine (sum_congr rfl fun z _ => ?_).trans ((mul_sum _ _ _).symm.trans (congrArg _ sum_comm))
          rw [← mul_sum, sum_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum hstep) (Nat.cast_nonneg n)
  have h4 : ∑ i ∈ B, condVar π {i} f = ∑ k ∈ range n, condVar π {e k} f := by
    rw [hB, sum_image fun j hj k hk h =>
      he (Set.mem_Iio.mpr (mem_range.mp hj)) (Set.mem_Iio.mpr (mem_range.mp hk)) h]
  have h5 : (n : ℝ) * ∑ k ∈ range n, E * K * (2 * condVar π {e k} f) =
      2 * (n * (E * K) * ∑ i ∈ B, condVar π {i} f) := by
    rw [h4, ← mul_sum, ← mul_sum]
    ring
  rw [h5] at h3
  linarith

end Block
/-! ### Mixed differences -/

section Mixed
variable {I 𝒜 : Type*} [DecidableEq I]

/-- **Mixed differences add up.** If the mixed difference of `w` for changes of the letters at `i ≠ j` is at
most `η i j`, then exchanging the letters on two disjoint sets `P` and `S` has a mixed difference of at most
`∑ i ∈ P, ∑ j ∈ S, η i j`. -/
theorem abs_mixed_le {w : (I → 𝒜) → ℝ} {η : I → I → ℝ}
    (h : ∀ i j, i ≠ j → ∀ z a b, |w (Function.update (Function.update z i a) j b) -
      w (Function.update z i a) - w (Function.update z j b) + w z| ≤ η i j)
    {P S : Finset I} (hd : Disjoint P S) (y z : I → 𝒜) :
    |w (splice (P ∪ S) y z) - w (splice P y z) - w (splice S y z) + w z| ≤ ∑ i ∈ P, ∑ j ∈ S, η i j := by
  -- one letter against a set
  have h1 (i : I) (S : Finset I) (hi : i ∉ S) (z : I → 𝒜) : |w (splice (insert i S) y z) -
      w (splice S y z) - w (Function.update z i (y i)) + w z| ≤ ∑ j ∈ S, η i j := by
    induction S using Finset.induction_on with
    | empty =>
      rw [splice_insert, splice_empty, sum_empty, sub_right_comm, sub_self, zero_sub, neg_add_cancel,
        abs_zero]
    | insert j S hj ih =>
      rw [mem_insert, not_or] at hi
      have h2 := ih hi.2
      have h3 := h i j hi.1 (splice S y z) (y i) (y j)
      rw [sum_insert hj, insert_comm, splice_insert (insert i S), splice_insert S i, splice_insert S j]
      rw [splice_insert S i] at h2
      calc _ = |(w (Function.update (Function.update (splice S y z) i (y i)) j (y j)) -
            w (Function.update (splice S y z) i (y i)) - w (Function.update (splice S y z) j (y j)) +
              w (splice S y z)) + (w (Function.update (splice S y z) i (y i)) - w (splice S y z) -
                w (Function.update z i (y i)) + w z)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h3 h2)
  induction P using Finset.induction_on with
  | empty =>
    rw [empty_union, splice_empty, sum_empty, sub_right_comm, sub_self, zero_sub, neg_add_cancel, abs_zero]
  | insert i P hi ih =>
    rw [disjoint_insert_left] at hd
    have h2 := ih hd.2
    have h3 := h1 i S hd.1 (splice P y z)
    have e (T : Finset I) : splice T y (splice P y z) = splice (P ∪ T) y z := by
      funext j
      by_cases hT : j ∈ T <;> by_cases hP : j ∈ P <;> simp [splice, hT, hP]
    rw [e, e, union_insert, ← splice_insert] at h3
    rw [sum_insert hi, insert_union]
    calc _ = |(w (splice (insert i (P ∪ S)) y z) - w (splice (P ∪ S) y z) - w (splice (insert i P) y z) +
            w (splice P y z)) + (w (splice (P ∪ S) y z) - w (splice P y z) - w (splice S y z) + w z)| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h3 h2)

end Mixed

/-! ### Sums over the torus -/

namespace BoundaryCost
open GibbsDepth
variable {L : ℕ} [NeZero L] {θ : ℝ}

/-- A sum of different powers of `θ`. -/
theorem sum_pow_le {α : Type*} (h0 : 0 ≤ θ) (h1 : θ < 1) (s : Finset α) (h : α → ℕ) (hh : Set.InjOn h s) :
    ∑ x ∈ s, θ ^ h x ≤ (1 - θ)⁻¹ := by
  classical
  rw [← sum_image (f := fun m => θ ^ m) hh, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun m _ => pow_nonneg h0 m

theorem val_sub_injective (a : ZMod L) : Function.Injective fun u : ZMod L => (u - a).val := fun _ _ h =>
  sub_left_injective (ZMod.val_injective L h)

theorem pow_cyc_le (h0 : 0 ≤ θ) (u : ZMod L) : θ ^ cyc u ≤ θ ^ u.val + θ ^ (L - u.val) := by
  rw [cyc_eq_min]
  rcases min_choice u.val (L - u.val) with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (pow_nonneg h0 _)
  · exact le_add_of_nonneg_left (pow_nonneg h0 _)

/-- The sum over a full circle. -/
theorem sum_circle_le (h0 : 0 ≤ θ) (h1 : θ < 1) (v : ZMod L) :
    ∑ v' : ZMod L, θ ^ cyc (v - v') ≤ 2 * (1 - θ)⁻¹ := by
  have h2 : Set.InjOn (fun u : ZMod L => (u - v).val) (univ : Finset (ZMod L)) := (val_sub_injective v).injOn
  have h3 : Set.InjOn (fun u : ZMod L => L - (u - v).val) (univ : Finset (ZMod L)) := fun u _ u' _ h =>
    val_sub_injective v (by
      have := ZMod.val_lt (u - v)
      have := ZMod.val_lt (u' - v)
      simp only at h ⊢
      omega)
  calc _ ≤ ∑ v' : ZMod L, (θ ^ (v' - v).val + θ ^ (L - (v' - v).val)) := sum_le_sum fun v' _ => by
        rw [cyc_sub_comm]
        exact pow_cyc_le h0 (v' - v)
    _ ≤ _ := by
        rw [sum_add_distrib, two_mul]
        exact add_le_add (sum_pow_le h0 h1 _ _ h2) (sum_pow_le h0 h1 _ _ h3)

/-- **Pairs of rows on the two sides of a row `ρ`.** The rows are counted from `a`, and the last row is next
to the first one. -/
theorem sum_rows_le (h0 : 0 ≤ θ) (h1 : θ < 1) (a : ZMod L) (ρ : ℕ) :
    ∑ u : ZMod L with (u - a).val ≤ ρ, ∑ u' : ZMod L with ρ ≤ (u' - a).val, θ ^ cyc (u - u') ≤
      2 * (1 - θ)⁻¹ ^ 2 := by
  set K := (1 - θ)⁻¹ with hK
  have hK0 : 0 ≤ K := inv_nonneg.mpr (by linarith)
  have h2 (u u' : ZMod L) (hu : (u - a).val ≤ ρ) (hu' : ρ ≤ (u' - a).val) : θ ^ cyc (u - u') ≤
      θ ^ (ρ - (u - a).val) * θ ^ ((u' - a).val - ρ) + θ ^ (u - a).val * θ ^ (L - (u' - a).val) := by
    have h3 : (u' - u).val = (u' - a).val - (u - a).val := by
      rw [show u' - u = (u' - a) - (u - a) by ring, ZMod.val_sub (hu.trans hu')]
    have h4 := ZMod.val_lt (u' - a)
    rw [cyc_sub_comm, ← pow_add, ← pow_add]
    refine (pow_cyc_le h0 (u' - u)).trans (le_of_eq ?_)
    rw [h3]
    congr 2 <;> omega
  have inj (s : Finset (ZMod L)) (h : ℕ → ℕ) (hh : ∀ u ∈ s, ∀ u' ∈ s, h (u - a).val = h (u' - a).val →
      (u - a).val = (u' - a).val) : ∑ u ∈ s, θ ^ h (u - a).val ≤ K :=
    sum_pow_le h0 h1 s (fun u => h (u - a).val) fun u hu u' hu' e => val_sub_injective a (hh u hu u' hu' e)
  have b1 := inj {u : ZMod L | (u - a).val ≤ ρ} (fun m => ρ - m) fun u hu u' hu' e => by
    rw [mem_filter_univ] at hu hu'; dsimp only at e; omega
  have b2 := inj {u : ZMod L | ρ ≤ (u - a).val} (fun m => m - ρ) fun u hu u' hu' e => by
    rw [mem_filter_univ] at hu hu'; dsimp only at e; omega
  have b3 := inj {u : ZMod L | (u - a).val ≤ ρ} (fun m => m) fun u _ u' _ e => e
  have b4 := inj {u : ZMod L | ρ ≤ (u - a).val} (fun m => L - m) fun u _ u' _ e => by
    have := ZMod.val_lt (u - a)
    have := ZMod.val_lt (u' - a)
    dsimp only at e
    omega
  have nn (s : Finset (ZMod L)) (h : ZMod L → ℕ) : 0 ≤ ∑ u ∈ s, θ ^ h u :=
    sum_nonneg fun u _ => pow_nonneg h0 _
  calc _ ≤ ∑ u : ZMod L with (u - a).val ≤ ρ, ∑ u' : ZMod L with ρ ≤ (u' - a).val,
        (θ ^ (ρ - (u - a).val) * θ ^ ((u' - a).val - ρ) + θ ^ (u - a).val * θ ^ (L - (u' - a).val)) :=
        sum_le_sum fun u hu => sum_le_sum fun u' hu' => h2 u u' (mem_filter.mp hu).2 (mem_filter.mp hu').2
    _ = (∑ u : ZMod L with (u - a).val ≤ ρ, θ ^ (ρ - (u - a).val)) *
          (∑ u' : ZMod L with ρ ≤ (u' - a).val, θ ^ ((u' - a).val - ρ)) +
        (∑ u : ZMod L with (u - a).val ≤ ρ, θ ^ (u - a).val) *
          ∑ u' : ZMod L with ρ ≤ (u' - a).val, θ ^ (L - (u' - a).val) := by
        rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun u _ => sum_add_distrib
    _ ≤ K * K + K * K := add_le_add (mul_le_mul b1 b2 (nn _ _) hK0) (mul_le_mul b3 b4 (nn _ _) hK0)
    _ = _ := by ring

/-- **The interface between two parts of a box.** The first part lies in the rows up to `ρ`, and the second
one in the rows from `ρ` on. The sum over all pairs of sites is at most a constant times the length `n₂` of
a row. -/
theorem sum_interface_le (h0 : 0 ≤ θ) (h1 : θ < 1) (a b : ZMod L) (n₂ ρ : ℕ) {X Y : Finset (Site L)}
    (hX : ∀ x ∈ X, (x.1 - a).val ≤ ρ ∧ (x.2 - b).val < n₂) (hY : ∀ y ∈ Y, ρ ≤ (y.1 - a).val) :
    ∑ x ∈ X, ∑ y ∈ Y, θ ^ Site.dist x y ≤ 4 * (1 - θ)⁻¹ ^ 3 * n₂ := by
  set K := (1 - θ)⁻¹ with hK
  have hK0 : 0 ≤ K := inv_nonneg.mpr (by linarith)
  set C : Finset (ZMod L) := {v | (v - b).val < n₂} with hC
  have hCc : #C ≤ n₂ := by
    rw [← card_range n₂]
    exact card_le_card_of_injOn (fun v => (v - b).val) (fun v hv => by
      rw [hC, coe_filter] at hv; exact mem_coe.mpr (mem_range.mpr hv.2)) (val_sub_injective b).injOn
  have hX' : X ⊆ ({u : ZMod L | (u - a).val ≤ ρ} : Finset _) ×ˢ C := fun x hx => by
    rw [mem_product, mem_filter_univ, hC, mem_filter_univ]
    exact hX x hx
  have hY' : Y ⊆ ({u : ZMod L | ρ ≤ (u - a).val} : Finset _) ×ˢ (univ : Finset (ZMod L)) := fun y hy => by
    rw [mem_product, mem_filter_univ]
    exact ⟨hY y hy, mem_univ _⟩
  calc _ ≤ ∑ x ∈ ({u : ZMod L | (u - a).val ≤ ρ} : Finset _) ×ˢ C,
        ∑ y ∈ ({u : ZMod L | ρ ≤ (u - a).val} : Finset _) ×ˢ (univ : Finset (ZMod L)), θ ^ Site.dist x y :=
        (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg hY' fun y _ _ => pow_nonneg h0 _).trans
          (sum_le_sum_of_subset_of_nonneg hX' fun x _ _ => sum_nonneg fun y _ => pow_nonneg h0 _)
    _ = (∑ u : ZMod L with (u - a).val ≤ ρ, ∑ u' : ZMod L with ρ ≤ (u' - a).val, θ ^ cyc (u - u')) *
          ∑ v ∈ C, ∑ v' : ZMod L, θ ^ cyc (v - v') := by
        simp only [sum_product, Site.dist, pow_add]
        rw [sum_mul_sum]
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        rw [sum_mul_sum]
    _ ≤ (2 * K ^ 2) * ∑ v ∈ C, 2 * K := mul_le_mul (sum_rows_le h0 h1 a ρ)
        (sum_le_sum fun v _ => sum_circle_le h0 h1 v)
        (sum_nonneg fun v _ => sum_nonneg fun v' _ => pow_nonneg h0 _) (by positivity)
    _ = 4 * K ^ 3 * #C := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hCc) (by positivity)

/-- The constant of the geometric series with the ratio `e^{-1/Λ}`. -/
theorem inv_one_sub_exp_le {Λ : ℝ} (hΛ : 0 < Λ) : (1 - Real.exp (-(1 / Λ)))⁻¹ ≤ 1 + Λ := by
  have h1 : 0 < 1 / Λ := by positivity
  have h2 : Real.exp (-(1 / Λ)) ≤ (1 + 1 / Λ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / Λ)])
  have h3 : (1 + Λ)⁻¹ ≤ 1 - Real.exp (-(1 / Λ)) := by
    have h4 : (1 + 1 / Λ)⁻¹ = 1 - (1 + Λ)⁻¹ := by field_simp; ring
    linarith
  calc _ ≤ ((1 + Λ)⁻¹)⁻¹ := inv_anti₀ (by positivity) h3
    _ = _ := inv_inv _

end BoundaryCost
/-! ### Local influence and the cost of a boundary -/

section Boundary
open GibbsDepth BoundaryCost
variable {L : ℕ} [NeZero L] {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]

/-- **Eq. (41) for the logarithms of the label weights.** The label `i` sits at the site `pos i`. A change
of one label changes `log π` at most by `Λ`, and the mixed difference for changes of two different labels is
at most `Λ e^{-dist / Λ}`. -/
structure LocalInfluence (pos : I → Site L) (Λ : ℝ) (π : (I → 𝒜) → ℝ) : Prop where
  weight_pos : ∀ z, 0 < π z
  single : ∀ i z a, |Real.log (π (Function.update z i a)) - Real.log (π z)| ≤ Λ
  mixed : ∀ i j, i ≠ j → ∀ z a b, |Real.log (π (Function.update (Function.update z i a) j b)) -
    Real.log (π (Function.update z i a)) - Real.log (π (Function.update z j b)) + Real.log (π z)| ≤
      Λ * Real.exp (-(Site.dist (pos i) (pos j) / Λ))

variable {π : (I → 𝒜) → ℝ} {pos : I → Site L} {Λ : ℝ} {N₀ : ℕ} {B P : Finset I} {y z : I → 𝒜}

omit [NeZero L] [Fintype I] [DecidableEq 𝒜] in
/-- The conditional probabilities of one label are at least `e^{-Λ} / #𝒜`. -/
theorem LocalInfluence.one_le_heatBath (h : LocalInfluence pos Λ π) (i : I) (z : I → 𝒜) (a : 𝒜) :
    1 ≤ Fintype.card 𝒜 * Real.exp Λ * heatBath π i z a := by
  have h0 := h.weight_pos (Function.update z i a)
  have h1 (b : 𝒜) : π (Function.update z i b) ≤ Real.exp Λ * π (Function.update z i a) := by
    have h2 := (abs_le.mp (h.single i (Function.update z i a) b)).2
    rw [Function.update_idem] at h2
    rw [← Real.exp_log (h.weight_pos (Function.update z i b)), ← Real.exp_log h0, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h3 : ∑ b, π (Function.update z i b) ≤ Fintype.card 𝒜 * Real.exp Λ * π (Function.update z i a) := by
    refine (sum_le_sum fun b _ => h1 b).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
  rw [heatBath, mul_div_assoc', one_le_div (sum_pos (fun b _ => h.weight_pos _) ⟨a, mem_univ a⟩)]
  exact h3

omit [NeZero L] [Fintype I] [Fintype 𝒜] [DecidableEq 𝒜] in
/-- Eq. (41) from bounds with separate constants, as they come out of Lemma 5. -/
theorem LocalInfluence.of_exp {C c : ℝ} (hc : 0 < c) (h0 : ∀ z, 0 < π z)
    (h1 : ∀ i z a, |Real.log (π (Function.update z i a)) - Real.log (π z)| ≤ C)
    (h2 : ∀ i j, i ≠ j → ∀ z a b, |Real.log (π (Function.update (Function.update z i a) j b)) -
      Real.log (π (Function.update z i a)) - Real.log (π (Function.update z j b)) + Real.log (π z)| ≤
        C * Real.exp (-(c * Site.dist (pos i) (pos j))))
    (hC : C ≤ Λ) (hcΛ : 1 / c ≤ Λ) : LocalInfluence pos Λ π := by
  have hΛ : 0 < Λ := lt_of_lt_of_le (by positivity) hcΛ
  refine ⟨h0, fun i z a => (h1 i z a).trans hC, fun i j hij z a b => (h2 i j hij z a b).trans ?_⟩
  refine mul_le_mul hC (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le hΛ.le
  rw [div_le_iff₀ hΛ, mul_right_comm]
  refine le_mul_of_one_le_left (Nat.cast_nonneg _) ?_
  rwa [div_le_iff₀ hc, mul_comm] at hcΛ

omit [NeZero L] in
/-- Exchanging the letters on `P ⊆ B` between two words with the same letters off `B`. -/
theorem LocalInfluence.exchange_le (h : LocalInfluence pos Λ π) (hP : P ⊆ B) (hy : y ∈ fiber B z) {V : ℝ}
    (hV : ∑ i ∈ P, ∑ j ∈ B \ P, Λ * Real.exp (-(Site.dist (pos i) (pos j) / Λ)) ≤ V) :
    π z * π y ≤ Real.exp V * (π (splice P y z) * π (splice P z y)) := by
  have h1 := abs_mixed_le (w := fun z => Real.log (π z))
    (η := fun i j => Λ * Real.exp (-(Site.dist (pos i) (pos j) / Λ))) h.mixed
    (disjoint_sdiff (s := P) (t := B)) y z
  have h2 : splice (B \ P) y z = splice P z y := by
    funext i
    by_cases hi : i ∈ P
    · rw [splice_of_mem hi, splice_of_notMem fun h => (mem_sdiff.mp h).2 hi]
    · rw [splice_of_notMem hi]
      by_cases hB : i ∈ B
      · exact splice_of_mem (mem_sdiff.mpr ⟨hB, hi⟩)
      · rw [splice_of_notMem fun h => hB (mem_sdiff.mp h).1, mem_fiber.mp hy i hB]
  rw [union_sdiff_of_subset hP, splice_of_mem_fiber hy, h2] at h1
  have h3 := (abs_le.mp (h1.trans hV)).2
  rw [← Real.exp_log (h.weight_pos z), ← Real.exp_log (h.weight_pos y),
    ← Real.exp_log (h.weight_pos (splice P y z)), ← Real.exp_log (h.weight_pos (splice P z y)),
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

namespace BoundaryCost

omit [NeZero L] [DecidableEq I] in
/-- A sum over labels as a sum over their sites. -/
theorem sum_pos_le (hN : ∀ x, #{i | pos i = x} ≤ N₀) (P : Finset I) {F : Site L → ℝ} (hF : ∀ x, 0 ≤ F x) :
    ∑ i ∈ P, F (pos i) ≤ N₀ * ∑ x ∈ P.image pos, F x := by
  rw [sum_comp F pos, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card fun i hi => ?_).trans (hN x))) (hF x)
  exact (mem_filter_univ i).mpr (mem_filter.mp hi).2

omit [Fintype I] in
/-- An enumeration of a finite set by increasing values of `r`. -/
theorem exists_enum {B : Finset I} (hB : B.Nonempty) (r : I → ℕ) : ∃ e : ℕ → I, Set.InjOn e (Set.Iio #B) ∧
    B = (range #B).image e ∧ ∀ j k, j ≤ k → k < #B → r (e j) ≤ r (e k) := by
  obtain ⟨i₀, -⟩ := hB
  let g : Fin #B ≃ B := B.equivFin.symm
  let σ := Tuple.sort fun j => r (g j)
  let e : ℕ → I := fun j => if h : j < #B then g (σ ⟨j, h⟩) else i₀
  have he (j : ℕ) (h : j < #B) : e j = g (σ ⟨j, h⟩) := dif_pos h
  refine ⟨e, fun j hj k hk h => ?_, ?_, fun j k hjk hk => ?_⟩
  · rw [he j hj, he k hk] at h
    exact congrArg Fin.val (σ.injective (g.injective (Subtype.ext h)))
  · ext i
    rw [mem_image]
    constructor
    · intro hi
      refine ⟨(σ.symm (g.symm ⟨i, hi⟩)).val, mem_range.mpr (Fin.is_lt _), ?_⟩
      rw [he _ (Fin.is_lt _), Fin.eta, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rintro ⟨j, hj, rfl⟩
      rw [he j (mem_range.mp hj)]
      exact (g _).2
  · rw [he j (hjk.trans_lt hk), he k hk]
    exact Tuple.monotone_sort (fun j => r (g j)) (show (⟨j, hjk.trans_lt hk⟩ : Fin #B) ≤ ⟨k, hk⟩ from hjk)

omit [DecidableEq I] in
/-- **The sum of the mixed differences across the interface.** In the order of the rows, the labels `P` come
before the labels `S`, and both lie in a box with rows of length `n₂`. -/
theorem sum_mixed_le (hΛ : 0 < Λ) (hN : ∀ x, #{i | pos i = x} ≤ N₀) (a b : ZMod L) (n₂ ρ : ℕ) {P S : Finset I}
    (hP : ∀ i ∈ P, ((pos i).1 - a).val ≤ ρ ∧ ((pos i).2 - b).val < n₂)
    (hS : ∀ i ∈ S, ρ ≤ ((pos i).1 - a).val) :
    ∑ i ∈ P, ∑ j ∈ S, Λ * Real.exp (-(Site.dist (pos i) (pos j) / Λ)) ≤
      4 * N₀ ^ 2 * Λ * (1 + Λ) ^ 3 * n₂ := by
  set θ := Real.exp (-(1 / Λ)) with hθ
  have h0 : 0 ≤ θ := (Real.exp_pos _).le
  have h1 : θ < 1 := Real.exp_zero ▸ Real.exp_lt_exp.mpr (neg_neg_of_pos (by positivity))
  have h2 (d : ℕ) : Real.exp (-(d / Λ)) = θ ^ d := by
    rw [hθ, ← Real.exp_nat_mul]
    congr 1
    ring
  have h3 := sum_interface_le h0 h1 a b n₂ ρ (X := P.image pos) (Y := S.image pos)
    (fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact hP i hi)
    fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact hS i hi
  have h4 : (1 - θ)⁻¹ ^ 3 ≤ (1 + Λ) ^ 3 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) (inv_one_sub_exp_le hΛ) 3
  calc _ = Λ * ∑ i ∈ P, ∑ j ∈ S, θ ^ Site.dist (pos i) (pos j) := by
        simp only [h2, mul_sum]
    _ ≤ Λ * (N₀ * ∑ x ∈ P.image pos, N₀ * ∑ y ∈ S.image pos, θ ^ Site.dist x y) := by
        refine mul_le_mul_of_nonneg_left ?_ hΛ.le
        refine (sum_le_sum fun i _ => sum_pos_le hN S (F := fun y => θ ^ Site.dist (pos i) y)
          fun y => pow_nonneg h0 _).trans ?_
        exact sum_pos_le hN P (F := fun x => N₀ * ∑ y ∈ S.image pos, θ ^ Site.dist x y)
          fun x => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun y _ => pow_nonneg h0 _)
    _ = N₀ ^ 2 * Λ * ∑ x ∈ P.image pos, ∑ y ∈ S.image pos, θ ^ Site.dist x y := by rw [← mul_sum]; ring
    _ ≤ N₀ ^ 2 * Λ * (4 * (1 + Λ) ^ 3 * n₂) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
        gcongr
    _ = _ := by ring

omit [NeZero L] in
theorem val_lt_of_mem_box {a b : ZMod L} {n₁ n₂ : ℕ} {x : Site L} (h : x ∈ box a b n₁ n₂) :
    (x.2 - b).val < n₂ := by
  obtain ⟨i, -, j, hj, rfl⟩ := mem_box.mp h
  rw [add_sub_cancel_left, ZMod.val_natCast]
  exact (Nat.mod_le j L).trans_lt hj

end BoundaryCost

/-- The constant in Lemma 6 at fixed temperature. The arguments are the constant `Λ` of Eq. (41), the
largest number `N₀` of labels at one site and the size of the alphabet. -/
def boundaryConst (Λ : ℝ) (N₀ n : ℕ) : ℝ := 4 * N₀ ^ 2 * Λ * (1 + Λ) ^ 3 + Λ + N₀ + n + 2

theorem boundaryConst_nonneg (hΛ : 0 ≤ Λ) (N₀ n : ℕ) : 0 ≤ boundaryConst Λ N₀ n := by
  rw [boundaryConst]; positivity

/-- **Lemma 6 (the cost of a boundary) at fixed temperature.** Suppose that the label weights satisfy Eq.
(41) and that every site has at most `N₀` labels. Let all labels in `B` sit in a box with sides at most `ℓ`.
Then `E_π Var (f | z_{Bᶜ}) ≤ e^{C (ℓ + 1)} ∑ i ∈ B, E_π Var (f | z_{-i})`. The box can be a full circle or
wrap around the torus. -/
theorem LocalInfluence.condVar_le (h : LocalInfluence pos Λ π) (hΛ : 0 < Λ) (hN : ∀ x, #{i | pos i = x} ≤ N₀)
    {a b : ZMod L} {ℓ : ℕ} (hB : ∀ i ∈ B, pos i ∈ box a b ℓ ℓ) (f : (I → 𝒜) → ℝ) :
    condVar π B f ≤ Real.exp (boundaryConst Λ N₀ (Fintype.card 𝒜) * (ℓ + 1)) * ∑ i ∈ B, condVar π {i} f := by
  have hπ := h.weight_pos
  rcases B.eq_empty_or_nonempty with rfl | hne
  · have h0 : condVar π ∅ f = 0 :=
      (condVar_eq_zero_iff hπ).mpr (by rw [coe_empty, Set.compl_empty]; exact dependsOn_univ f)
    rw [h0, sum_empty, mul_zero]
  -- the labels in the order of the rows
  obtain ⟨e, he, hBe, hmono⟩ := exists_enum hne fun i => ((pos i).1 - a).val
  set V := 4 * N₀ ^ 2 * Λ * (1 + Λ) ^ 3 * ℓ with hV
  have h1 := condVar_le_of_path hπ (E := Real.exp V) (K := Fintype.card 𝒜 * Real.exp Λ) e he hBe
    (Real.exp_pos V).le (fun k hk z y hy => by
      have hsub : (range k).image e ⊆ B := by
        rw [hBe]
        exact image_subset_image (range_subset_range.mpr hk.le)
      refine h.exchange_le hsub hy (sum_mixed_le hΛ hN a b ℓ (((pos (e k)).1 - a).val) (fun i hi => ?_)
        fun i hi => ?_)
      · refine ⟨?_, val_lt_of_mem_box (hB i (hsub hi))⟩
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
        exact hmono j k (mem_range.mp hj).le hk
      · obtain ⟨hi, hi'⟩ := mem_sdiff.mp hi
        rw [hBe] at hi
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
        refine hmono k j ?_ (mem_range.mp hj)
        by_contra hjk
        exact hi' (mem_image_of_mem e (mem_range.mpr (not_le.mp hjk))))
    (fun i _ z a => h.one_le_heatBath i z a) f
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ => condVar_nonneg hπ {i} f))
  -- the constants
  have h2 : (#B : ℝ) ≤ N₀ * ℓ ^ 2 := by
    have h3 : #B ≤ N₀ * (ℓ * ℓ) := by
      refine (card_le_mul_card_image (f := pos) B N₀ fun x _ => (card_le_card fun i hi =>
        (mem_filter_univ i).mpr (mem_filter.mp hi).2).trans (hN x)).trans (Nat.mul_le_mul_left _ ?_)
      calc #(B.image pos) ≤ #(box a b ℓ ℓ) := card_le_card fun x hx => by
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
            exact hB i hi
        _ ≤ #(range ℓ ×ˢ range ℓ) := card_image_le
        _ = ℓ * ℓ := by rw [card_product, card_range]
    calc (#B : ℝ) ≤ ((N₀ * (ℓ * ℓ) : ℕ) : ℝ) := Nat.cast_le.mpr h3
      _ = _ := by push_cast; ring
  have self_le (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h3 : (ℓ : ℝ) ^ 2 ≤ Real.exp (ℓ + 1) := by
    have h4 := Real.quadratic_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) ℓ)
    have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_add]
    nlinarith [Real.exp_pos (ℓ : ℝ), Nat.cast_nonneg (α := ℝ) ℓ]
  have h4 : (0 : ℝ) ≤ 4 * N₀ ^ 2 * Λ * (1 + Λ) ^ 3 := by positivity
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  calc (#B : ℝ) * (Real.exp V * (Fintype.card 𝒜 * Real.exp Λ))
      ≤ (Real.exp N₀ * Real.exp (ℓ + 1)) * (Real.exp V * (Real.exp (Fintype.card 𝒜) * Real.exp Λ)) := by
        refine mul_le_mul (h2.trans (mul_le_mul (self_le _) h3 (sq_nonneg _) (Real.exp_pos _).le)) ?_
          (by positivity) (by positivity)
        gcongr
        exact self_le _
    _ = Real.exp (N₀ + (ℓ + 1) + (V + (Fintype.card 𝒜 + Λ))) := by simp only [Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by
        rw [boundaryConst, hV]
        have h5 : (0 : ℝ) ≤ (Λ + N₀ + Fintype.card 𝒜) * ℓ := by positivity
        nlinarith)

/-- **Lemma 6 for a family of regions**, as in Eq. (51). Every region `B t` lies in a box with sides `ℓ`,
and every label belongs to at most `N` of the regions. -/
theorem LocalInfluence.sum_condVar_le (h : LocalInfluence pos Λ π) (hΛ : 0 < Λ)
    (hN : ∀ x, #{i | pos i = x} ≤ N₀) {T : Type*} (s : Finset T) (R : T → Finset I)
    {a b : T → ZMod L} {ℓ N : ℕ}
    (hR : ∀ t ∈ s, ∀ i ∈ R t, pos i ∈ box (a t) (b t) ℓ ℓ) (hN' : ∀ i, #{t ∈ s | i ∈ R t} ≤ N)
    (f : (I → 𝒜) → ℝ) : ∑ t ∈ s, condVar π (R t) f ≤
      N * Real.exp (boundaryConst Λ N₀ (Fintype.card 𝒜) * (ℓ + 1)) * ∑ i, condVar π {i} f := by
  have hπ := h.weight_pos
  set C := Real.exp (boundaryConst Λ N₀ (Fintype.card 𝒜) * (ℓ + 1)) with hC
  calc _ ≤ ∑ t ∈ s, C * ∑ i ∈ R t, condVar π {i} f :=
        sum_le_sum fun t ht => h.condVar_le hΛ hN (hR t ht) f
    _ = C * ∑ i, ∑ t ∈ s with i ∈ R t, condVar π {i} f := by
        rw [← mul_sum, sum_comm' (t' := univ) (s' := fun i => {t ∈ s | i ∈ R t}) (by simp)]
    _ ≤ C * ∑ i, N * condVar π {i} f := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Real.exp_pos _).le
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN' i)) (condVar_nonneg hπ {i} f)
    _ = _ := by rw [← mul_sum]; ring

/-- **Eq. (51).** Lemma 6 summed over all boxes with sides `ℓ`. -/
theorem LocalInfluence.sum_box_le (h : LocalInfluence pos Λ π) (hΛ : 0 < Λ) (hN : ∀ x, #{i | pos i = x} ≤ N₀)
    (ℓ : ℕ) (f : (I → 𝒜) → ℝ) : ∑ c : Site L, condVar π {i | pos i ∈ box c.1 c.2 ℓ ℓ} f ≤
      ℓ ^ 2 * Real.exp (boundaryConst Λ N₀ (Fintype.card 𝒜) * (ℓ + 1)) * ∑ i, condVar π {i} f := by
  have h1 := h.sum_condVar_le hΛ hN (univ : Finset (Site L)) (fun c => {i | pos i ∈ box c.1 c.2 ℓ ℓ})
    (a := Prod.fst) (b := Prod.snd) (ℓ := ℓ) (N := ℓ ^ 2) (fun c _ i hi => (mem_filter.mp hi).2)
    (fun i => ?_) f
  · rwa [Nat.cast_pow] at h1
  · calc _ ≤ #((range ℓ ×ˢ range ℓ).image fun p =>
          ((pos i).1 - (p.1 : ZMod L), (pos i).2 - (p.2 : ZMod L))) :=
          card_le_card fun c hc => by
            obtain ⟨u, hu, v, hv, e⟩ := mem_box.mp (mem_filter.mp (mem_filter.mp hc).2).2
            refine mem_image.mpr ⟨(u, v), mem_product.mpr ⟨mem_range.mpr hu, mem_range.mpr hv⟩, ?_⟩
            rw [← e]
            exact Prod.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _)
      _ ≤ _ := card_image_le.trans (by rw [card_product, card_range, sq])

end Boundary
end LocalExpectations
