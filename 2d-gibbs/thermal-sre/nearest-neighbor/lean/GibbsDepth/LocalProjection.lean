import GibbsDepth.ParentGap
import GibbsDepth.GateCalculus
import GibbsDepth.ExactFlow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Section 20: a uniform gap, and localizing the projection onto one vector

Let `F` be an ordered product of local gates, and let `Q_i` be the projection onto the wrong letters at the
site `i` for a word `w`. The vector `F |w⟩` spans the common kernel of the rows `q_i = F Q_i F⁻¹`, Eq. (516).
The auxiliary Hamiltonians `H_J = ∑_{i ∈ J} q_i† q_i` of Eq. (517) have a uniform gap, and their terms have
small tails (Lemma 37). On a vector `A ψ` with `ψ ∝ F |w⟩` and a local `A`, the projection onto the line of
`ψ` can therefore be replaced by the projection `P_J` onto the common kernel of the rows near `A` (Lemma 38).

**Lieb-Robinson bounds.** `lieb_robinson_exp_tails` is Eq. (525): supports of any size, with the weighted
bound (518) at every site. It estimates the path sums of `LiebRobinson.lean`.

**Lemma 38, abstract form.**
* `kerProj` is the projection onto the kernel of a Hermitian matrix, and `rowHam`, `rowProj` are `H_J` and
  `P_J`. By `IsProj.eq_rowProj` every orthogonal projection with the right range is `P_J`.
* `LocalProjection.norm_kerProj_sub_gauss_le` and `LocalProjection.gauss_eq_integral` are Eq. (527).
* `LocalRows` collects the hypotheses: commuting idempotents with small commutators, and a decomposition of
  their squares into local terms. `LocalRows.gap` is the gap `1/2`.
* `LocalRows.vnorm_rowProj_sub_ket_le` is the general estimate. It contains only the total weight of the
  omitted terms, seen from the support of `A`. `LocalRows.vnorm_rowProj_sub_ket_le_of_far` is Eq. (524). In
  the versions `…_of_anchor`, `…_of_anchor_far` and `…_of_growth` only the anchors of the omitted rows have
  to be far from `A`. Their terms can come close to it.

**Lemma 37 for layers of weak gates.**
* `WeakLayers` collects the hypotheses on a list from which the unitary frame has been removed: layers of
  commuting weak gates with radii. `WeakLayers.of_radii`, `WeakLayers.of_cone`, `WeakLayers.sublist`,
  `WeakLayers.behind_of_sorted` and `WeakLayers.behind_of_total` are ways to verify them.
* `WeakLayers.localRows` and `WeakLayers.row_decomposition` are Lemma 37 for the squares of the rows and for
  the rows. `exists_localRows` is the form with a threshold for the length `ℓ`.
* `gateRow_kernel`: the common kernel of the rows is the line of `F |w⟩`.
* `exists_line_projection` is Lemma 38 for such lists, and `exists_line_projection_frame` is the version in
  physical coordinates, with a unitary frame in front of the list.

**The list of gates of Section 20.1.**
* `PreparationList`: layers of disjoint gates with increasing lengths. At the first length the gates are
  unitary or weak, and later they are weak. `PreparationList.sublist` passes to sublists.
* `exists_gap_of_preparation` and `exists_line_projection_of_preparation` are Lemmas 37 and 38 for these
  lists, with constants that depend only on the constants of the list. `exists_line_projection_torus` is the
  statement on the torus.
* `preparationList_stageList` and `PreparationList.append_branch`: the thermal corrections, followed by the
  layers of a branch, form such a list.

**Differences from the paper.** The factor `L^C` in Eq. (524) is not needed. It is replaced by a multiple of
the size of the support of `A`, so `log L ≤ E` is not used in Eq. (529). The proof of Lemma 37 uses that the
lengths increase in the order in which the gates act. If many small gates act after a large one, they can
multiply the change made by the large gate by a factor exponential in their number. The field
`WeakLayers.behind_le` excludes this. It is void for a sorted list.
-/

noncomputable section
open Matrix Finset CkgGap MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-- An integer distance: symmetric, zero on the diagonal, with the triangle inequality. Different points
may have distance zero. -/
structure IsDist {V : Type*} (dist : V → V → ℕ) : Prop where
  self : ∀ x, dist x x = 0
  comm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

theorem IsDist.disjoint {V : Type*} {dist : V → V → ℕ} (hd : IsDist dist) {X Y : Finset V} {l : ℕ}
    (hl : 0 < l) (h : ∀ x ∈ X, ∀ y ∈ Y, l ≤ dist x y) : Disjoint X Y :=
  Finset.disjoint_left.mpr fun x hx hy => by
    have := h x hx x hy
    rw [hd.self] at this
    omega

/-! ### The decay away from a set -/

namespace LocalProjection

section Decay
variable {V : Type*} {dist : V → V → ℕ} {μ : ℝ} {S : Finset V} {x y : V}

/-- `e^{-μ dist(x, S)}`, and zero if `S` is empty. -/
def decayTo (dist : V → V → ℕ) (μ : ℝ) (S : Finset V) (x : V) : ℝ :=
  if h : S.Nonempty then Real.exp (-(μ * (S.inf' h (dist x) : ℕ))) else 0

theorem decayTo_nonneg : 0 ≤ decayTo dist μ S x := by
  unfold decayTo; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]

theorem one_le_decayTo (hd : IsDist dist) (hx : x ∈ S) : 1 ≤ decayTo dist μ S x := by
  have h0 : S.inf' ⟨x, hx⟩ (dist x) = 0 := Nat.le_zero.mp ((inf'_le (dist x) hx).trans (hd.self x).le)
  rw [decayTo, dif_pos ⟨x, hx⟩, h0]
  simp

theorem decayTo_le (hd : IsDist dist) (hμ : 0 ≤ μ) (x y : V) :
    decayTo dist μ S x ≤ Real.exp (μ * dist x y) * decayTo dist μ S y := by
  unfold decayTo
  split_ifs with h
  · rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    obtain ⟨z, hz, he⟩ := exists_mem_eq_inf' h (dist x)
    have h1 : S.inf' h (dist y) ≤ dist x y + S.inf' h (dist x) := by
      rw [he]
      calc S.inf' h (dist y) ≤ dist y z := inf'_le _ hz
        _ ≤ dist y x + dist x z := hd.triangle y x z
        _ = _ := by rw [hd.comm y x]
    have h2 : ((S.inf' h (dist y) : ℕ) : ℝ) ≤ dist x y + (S.inf' h (dist x) : ℕ) := by
      exact_mod_cast h1
    nlinarith
  · simp

theorem decayTo_le_exp (hμ : 0 ≤ μ) {l : ℕ} (h : ∀ y ∈ S, l ≤ dist x y) :
    decayTo dist μ S x ≤ Real.exp (-(μ * l)) := by
  unfold decayTo
  split_ifs with h0
  · have h1 : (l : ℝ) ≤ (S.inf' h0 (dist x) : ℕ) := by exact_mod_cast le_inf' h0 _ h
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h1 hμ))
  · exact (Real.exp_pos _).le

end Decay

end LocalProjection

/-! ### Lieb-Robinson bounds for terms with exponentially decaying tails -/

namespace LocalProjection

section Paths
variable {V I : Type*} [DecidableEq V] {J : Finset I} {w g : I → ℝ} {S : I → Finset V}
  {X Y : Finset V} {C₁ : ℝ} {f : V → ℝ}

/-- A sum over the terms that touch `X` is at most the sum over the sites of `X`. -/
theorem sum_touching_le_sum {u : I → ℝ} (hu : ∀ a ∈ J, 0 ≤ u a) :
    ∑ a ∈ J with (S a ∩ X).Nonempty, u a ≤ ∑ x ∈ X, ∑ a ∈ J with x ∈ S a, u a := by
  calc ∑ a ∈ J with (S a ∩ X).Nonempty, u a
      ≤ ∑ a ∈ J with (S a ∩ X).Nonempty, ∑ x ∈ X, if x ∈ S a then u a else 0 := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨haJ, x, hx⟩ := mem_filter.mp ha
        obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
        refine (if_pos hx1).ge.trans (single_le_sum (f := fun x => if x ∈ S a then u a else 0)
          (fun y _ => ?_) hx2)
        dsimp only; split_ifs; exacts [hu a haJ, le_rfl]
    _ ≤ ∑ a ∈ J, ∑ x ∈ X, if x ∈ S a then u a else 0 := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a ha _ =>
          sum_nonneg fun x _ => ?_
        split_ifs; exacts [hu a ha, le_rfl]
    _ = ∑ x ∈ X, ∑ a ∈ J with x ∈ S a, u a := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => (sum_filter _ _).symm

/-- **The sum over chains behind Eq. (525).** Let `f` be at least `1` on `Y` and grow by at most the
factor `g a` across the support of the term `a`. If the terms at every site satisfy
`∑ |S a| w a g a ≤ C₁`, chains of `k` terms from `X` to `Y` have weight at most `C₁^k ∑ x ∈ X, f x`. -/
theorem pathSum_le_of_decay (hw : ∀ a ∈ J, 0 ≤ w a) (hg : ∀ a, 0 ≤ g a) (hf0 : ∀ x, 0 ≤ f x)
    (hfY : ∀ y ∈ Y, 1 ≤ f y) (hfS : ∀ a ∈ J, ∀ x ∈ S a, ∀ z ∈ S a, f z ≤ g a * f x)
    (hC : ∀ y, ∑ a ∈ J with y ∈ S a, (#(S a) : ℝ) * w a * g a ≤ C₁) (k : ℕ) (X : Finset V) :
    pathSum J w S Y k X ≤ C₁ ^ k * ∑ x ∈ X, f x := by
  induction k generalizing X with
  | zero =>
    rw [pathSum_zero, pow_zero, one_mul]
    split_ifs with h
    · obtain ⟨x, hx⟩ := h
      obtain ⟨hxX, hxY⟩ := mem_inter.mp hx
      exact (hfY x hxY).trans (single_le_sum (fun y _ => hf0 y) hxX)
    · exact sum_nonneg fun x _ => hf0 x
  | succ k ih =>
    rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
    · simp [pathSum_empty]
    have hC0 : 0 ≤ C₁ := (sum_nonneg fun a ha => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (hw a (mem_filter.mp ha).1)) (hg a)).trans (hC x₀)
    have hstep : ∀ x ∈ X, ∑ a ∈ J with x ∈ S a, w a * (C₁ ^ k * ∑ z ∈ S a, f z) ≤
        C₁ ^ (k + 1) * f x := fun x _ => by
      calc ∑ a ∈ J with x ∈ S a, w a * (C₁ ^ k * ∑ z ∈ S a, f z)
          ≤ ∑ a ∈ J with x ∈ S a, C₁ ^ k * f x * (#(S a) * w a * g a) := by
            refine sum_le_sum fun a ha => ?_
            obtain ⟨haJ, hxa⟩ := mem_filter.mp ha
            have h1 : ∑ z ∈ S a, f z ≤ #(S a) * (g a * f x) := by
              rw [← nsmul_eq_mul]
              exact sum_le_card_nsmul _ _ _ fun z hz => hfS a haJ x hxa z hz
            have h2 := hw a haJ
            calc w a * (C₁ ^ k * ∑ z ∈ S a, f z)
                ≤ w a * (C₁ ^ k * (#(S a) * (g a * f x))) := by gcongr
              _ = _ := by ring
        _ = C₁ ^ k * f x * ∑ a ∈ J with x ∈ S a, (#(S a) * w a * g a) := (mul_sum _ _ _).symm
        _ ≤ C₁ ^ k * f x * C₁ :=
            mul_le_mul_of_nonneg_left (hC x) (mul_nonneg (pow_nonneg hC0 _) (hf0 x))
        _ = _ := by ring
    rw [pathSum_succ, mul_sum]
    refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (ih _)
      (hw a (mem_filter.mp ha).1)).trans ((sum_touching_le_sum fun a ha => ?_).trans
        (sum_le_sum hstep))
    exact mul_nonneg (hw a ha) (mul_nonneg (pow_nonneg hC0 _) (sum_nonneg fun z _ => hf0 z))

/-- The series in the Lieb-Robinson bound. -/
theorem tsum_pathSum_le {F : ℝ} (hw : ∀ a ∈ J, 0 ≤ w a)
    (h : ∀ k, pathSum J w S Y k X ≤ C₁ ^ k * F) {t : ℝ} (ht : 0 ≤ t) :
    ∑' k : ℕ, (2 * t) ^ k / k.factorial * pathSum J w S Y k X ≤ F * Real.exp (2 * C₁ * t) := by
  have h2 : (0 : ℝ) ≤ 2 * t := by positivity
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
  refine (summable_pathSum hw S X Y h2).tsum_le_tsum (fun k => ?_)
    ((Real.summable_pow_div_factorial _).mul_left _)
  refine (mul_le_mul_of_nonneg_left (h k) (by positivity)).trans_eq ?_
  rw [show 2 * C₁ * t = 2 * t * C₁ by ring, mul_pow (2 * t)]
  ring

/-- The series without the term `k = 0`, which vanishes if `X` and `Y` are disjoint. -/
theorem tsum_pathSum_le_of_disjoint {F : ℝ} (hw : ∀ a ∈ J, 0 ≤ w a)
    (h : ∀ k, pathSum J w S Y k X ≤ C₁ ^ k * F) (hXY : Disjoint X Y) {t : ℝ} (ht : 0 ≤ t) :
    ∑' k : ℕ, (2 * t) ^ k / k.factorial * pathSum J w S Y k X ≤
      F * (Real.exp (2 * C₁ * t) - 1) := by
  have h2 : (0 : ℝ) ≤ 2 * t := by positivity
  have hs := Real.summable_pow_div_factorial (2 * C₁ * t)
  have e : Real.exp (2 * C₁ * t) - 1 =
      ∑' k : ℕ, (2 * C₁ * t) ^ (k + 1) / (k + 1).factorial := by
    have h3 := hs.tsum_eq_zero_add
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h3
    linarith
  have h0 : pathSum J w S Y 0 X = 0 := by
    rw [pathSum_zero, if_neg (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hXY))]
  rw [(summable_pathSum hw S X Y h2).tsum_eq_zero_add, h0, mul_zero, zero_add, e, ← tsum_mul_left]
  refine ((summable_nat_add_iff 1).mpr (summable_pathSum hw S X Y h2)).tsum_le_tsum (fun k => ?_)
    (((summable_nat_add_iff 1).mpr hs).mul_left _)
  refine (mul_le_mul_of_nonneg_left (h (k + 1)) (by positivity)).trans_eq ?_
  rw [show 2 * C₁ * t = 2 * t * C₁ by ring, mul_pow (2 * t)]
  ring

/-- The integrated series. -/
theorem tsum_pathSum_succ_le {F : ℝ} (hw : ∀ a ∈ J, 0 ≤ w a) (hC0 : 0 ≤ C₁) (hF : 0 ≤ F)
    (h : ∀ k, pathSum J w S Y k X ≤ C₁ ^ k * F) {t : ℝ} (ht : 0 ≤ t) :
    ∑' k : ℕ, (2 * t) ^ (k + 1) / (k + 1).factorial * pathSum J w S Y k X ≤
      2 * F * Real.exp ((2 * C₁ + 1) * t) := by
  have h2 : (0 : ℝ) ≤ 2 * t := by positivity
  have hs := Real.summable_pow_div_factorial ((2 * C₁ + 1) * t)
  have e : ∑' k : ℕ, ((2 * C₁ + 1) * t) ^ (k + 1) / (k + 1).factorial ≤
      Real.exp ((2 * C₁ + 1) * t) := by
    have h3 := hs.tsum_eq_zero_add
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h3
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by positivity))
  rw [← tsum_mul_left]
  refine (summable_pathSum_succ hw S X Y h2).tsum_le_tsum (fun k => ?_)
    (((summable_nat_add_iff 1).mpr hs).mul_left _)
  refine (mul_le_mul_of_nonneg_left (h k) (by positivity)).trans ?_
  have h3 : (2 * t) ^ (k + 1) * C₁ ^ k ≤ 2 * ((2 * C₁ + 1) * t) ^ (k + 1) := by
    have h4 : (2 * C₁) ^ k ≤ (2 * C₁ + 1) ^ (k + 1) :=
      (pow_le_pow_left₀ (by positivity) (by linarith) k).trans
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ k))
    calc (2 * t) ^ (k + 1) * C₁ ^ k = 2 * t ^ (k + 1) * (2 * C₁) ^ k := by
          rw [mul_pow, mul_pow, pow_succ (2 : ℝ)]; ring
      _ ≤ 2 * t ^ (k + 1) * (2 * C₁ + 1) ^ (k + 1) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  calc (2 * t) ^ (k + 1) / (k + 1).factorial * (C₁ ^ k * F)
      = (2 * t) ^ (k + 1) * C₁ ^ k * (F / (k + 1).factorial) := by ring
    _ ≤ 2 * ((2 * C₁ + 1) * t) ^ (k + 1) * (F / (k + 1).factorial) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

end Paths

end LocalProjection

section DecayLR
variable {V I : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {J : Finset I} {h : I → Op V q}
  {S : I → Finset V} {X Y : Finset V} {A B : Op V q} {C₁ μ : ℝ} {δ : I → ℝ}

/-- **Lieb-Robinson bound for terms with tails, general form.** The function `f` is at least `1` on the
support of `B` and changes by at most the factor `e^{μ δ a}` across the support of the term `a`. -/
theorem lieb_robinson_weight {f : V → ℝ} (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hS : ∀ a ∈ J, SupportedOn (S a) (h a)) (hA : SupportedOn X A) (hB : SupportedOn Y B)
    (hC : ∀ y, ∑ a ∈ J with y ∈ S a, (#(S a) : ℝ) * ‖h a‖ * Real.exp (μ * δ a) ≤ C₁)
    (hf0 : ∀ x, 0 ≤ f x) (hfY : ∀ y ∈ Y, 1 ≤ f y)
    (hfS : ∀ a ∈ J, ∀ x ∈ S a, ∀ z ∈ S a, f z ≤ Real.exp (μ * δ a) * f x) (t : ℝ) :
    ‖evo (∑ a ∈ J, h a) t A * B - B * evo (∑ a ∈ J, h a) t A‖ ≤
      2 * ‖A‖ * ‖B‖ * ((∑ x ∈ X, f x) * Real.exp (2 * C₁ * |t|)) :=
  (lieb_robinson hh hS hA hB t).trans <| mul_le_mul_of_nonneg_left
    (LocalProjection.tsum_pathSum_le (fun a _ => norm_nonneg (h a))
      (fun k => LocalProjection.pathSum_le_of_decay (fun a _ => norm_nonneg (h a))
        (fun a => (Real.exp_pos (μ * δ a)).le) hf0 hfY hfS hC k X) (abs_nonneg t)) (by positivity)

/-- **Eq. (525).** Terms `h a` with supports `S a` of diameter at most `δ a` satisfy the weighted bound
`∑_{a : y ∈ S a} |S a| ‖h a‖ e^{μ δ a} ≤ C₁` of Eq. (518) at every site. If `X` and `Y` are disjoint and
have distance at least `l`, an operator on `X` evolved for a time `t` almost commutes with operators on
`Y`, with the error `2 ‖A‖ ‖B‖ |X| e^{-μ l} (e^{2 C₁ |t|} - 1)`. For `l > 0` the sets are disjoint by
`IsDist.disjoint`. -/
theorem lieb_robinson_exp_tails {dist : V → V → ℕ} (hd : IsDist dist) (hμ : 0 ≤ μ)
    (hh : ∀ a ∈ J, (h a).IsHermitian) (hS : ∀ a ∈ J, SupportedOn (S a) (h a))
    (hδ : ∀ a ∈ J, ∀ x ∈ S a, ∀ y ∈ S a, (dist x y : ℝ) ≤ δ a)
    (hC : ∀ y, ∑ a ∈ J with y ∈ S a, (#(S a) : ℝ) * ‖h a‖ * Real.exp (μ * δ a) ≤ C₁)
    (hA : SupportedOn X A) (hB : SupportedOn Y B) (hXY : Disjoint X Y) {l : ℕ}
    (hl : ∀ x ∈ X, ∀ y ∈ Y, l ≤ dist x y) (t : ℝ) :
    ‖evo (∑ a ∈ J, h a) t A * B - B * evo (∑ a ∈ J, h a) t A‖ ≤
      2 * ‖A‖ * ‖B‖ * (#X * (Real.exp (-(μ * l)) * (Real.exp (2 * C₁ * |t|) - 1))) := by
  refine (lieb_robinson hh hS hA hB t).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (LocalProjection.tsum_pathSum_le_of_disjoint (fun a _ => norm_nonneg (h a))
    (fun k => LocalProjection.pathSum_le_of_decay (f := LocalProjection.decayTo dist μ Y)
      (fun a _ => norm_nonneg (h a)) (fun a => (Real.exp_pos (μ * δ a)).le)
      (fun x => LocalProjection.decayTo_nonneg) (fun y hy => LocalProjection.one_le_decayTo hd hy)
      (fun a ha x hx z hz => (LocalProjection.decayTo_le hd hμ z x).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (hδ a ha z hz x hx) hμ)) LocalProjection.decayTo_nonneg)) hC k X) hXY (abs_nonneg t)).trans ?_
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  have hC0 : 0 ≤ C₁ := (sum_nonneg fun a _ => by positivity).trans (hC x₀)
  have h1 : 0 ≤ Real.exp (2 * C₁ * |t|) - 1 := by
    have := Real.one_le_exp (x := 2 * C₁ * |t|) (by positivity)
    linarith
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ h1
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x hx => LocalProjection.decayTo_le_exp hμ (hl x hx)

end DecayLR

/-! ### The projection onto the kernel of a Hermitian matrix -/

section KerProj
variable {n : Type*} [Fintype n] [DecidableEq n] {H P : Matrix n n ℂ}

/-- The orthogonal projection onto the kernel of a Hermitian matrix. -/
def kerProj (hH : H.IsHermitian) : Matrix n n ℂ := hermFn hH fun x => if x = 0 then 1 else 0

theorem kerProj_isProj (hH : H.IsHermitian) : IsProj (kerProj hH) where
  sq := by
    rw [kerProj, hermFn_mul]
    congr 1
    funext x
    split_ifs <;> norm_num
  adj := (hermFn_isHermitian hH _).eq

theorem mul_kerProj (hH : H.IsHermitian) : H * kerProj hH = 0 := by
  have h1 : H * kerProj hH = hermFn hH id * kerProj hH := by rw [hermFn_eq_spectral hH]
  rw [h1, kerProj, hermFn_mul]
  have h2 : (fun x : ℝ => id x * if x = 0 then (1 : ℝ) else 0) = fun _ => 0 := by
    funext x
    split_ifs with h
    · rw [id, h, zero_mul]
    · rw [mul_zero]
  rw [h2, hermFn]
  simp

theorem kerProj_mulVec_eq_self_iff (hH : H.IsHermitian) {v : n → ℂ} :
    kerProj hH *ᵥ v = v ↔ H *ᵥ v = 0 := by
  constructor
  · intro h
    rw [← h, mulVec_mulVec, mul_kerProj, zero_mulVec]
  · intro h
    -- `1 - P = G H` for a function `G` of `H`
    have h1 : (1 : Matrix n n ℂ) - kerProj hH = hermFn hH (fun x => x⁻¹) * H := by
      have h2 : hermFn hH (fun x => x⁻¹) * H = hermFn hH (fun x => x⁻¹) * hermFn hH id := by
        rw [hermFn_eq_spectral hH]
      rw [h2, hermFn_mul, ← hermFn_one hH, kerProj, ← hermFn_sub]
      congr 1
      funext x
      by_cases hx : x = 0
      · simp [hx]
      · simp [hx]
    have h3 : ((1 : Matrix n n ℂ) - kerProj hH) *ᵥ v = 0 := by
      rw [h1, ← mulVec_mulVec, h, mulVec_zero]
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at h3
    exact h3.symm

/-- The projection is determined by its range. -/
theorem IsProj.eq_of_range {P P' : Matrix n n ℂ} (hP : IsProj P) (hP' : IsProj P')
    (h : ∀ v, P *ᵥ v = v ↔ P' *ᵥ v = v) : P = P' := by
  have h1 : P * P' = P' := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec]
    exact (h _).mpr (by rw [mulVec_mulVec, hP'.sq])
  have h2 : P' * P = P := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec]
    exact (h _).mp (by rw [mulVec_mulVec, hP.sq])
  have h3 := congrArg conjTranspose h2
  rw [conjTranspose_mul, hP.adj, hP'.adj] at h3
  exact h3.symm.trans h1

theorem IsProj.eq_kerProj (hP : IsProj P) (hH : H.IsHermitian)
    (h : ∀ v, P *ᵥ v = v ↔ H *ᵥ v = 0) : P = kerProj hH :=
  hP.eq_of_range (kerProj_isProj hH) fun v => (h v).trans (kerProj_mulVec_eq_self_iff hH).symm

theorem IsProj.norm_le_one (hP : IsProj P) : ‖P‖ ≤ 1 := by
  have h1 : ‖P‖ * ‖P‖ = ‖P‖ := by
    have := l2_opNorm_conjTranspose_mul_self P
    rwa [hP.adj, hP.sq, eq_comm] at this
  by_contra h
  push Not at h
  nlinarith

/-- If a unit vector spans the kernel, the projection is `|ψ⟩⟨ψ|`. -/
theorem kerProj_eq_ket (hH : H.IsHermitian) {ψ : n → ℂ} (h1 : vnorm ψ = 1) (h0 : H *ᵥ ψ = 0)
    (hs : ∀ v, H *ᵥ v = 0 → ∃ c : ℂ, v = c • ψ) : kerProj hH = ket ψ := by
  refine ((ket_isProj h1).eq_kerProj hH fun v => ⟨fun h => ?_, fun h => ?_⟩).symm
  · rw [← h, ket_mulVec, mulVec_smul, h0, smul_zero]
  · obtain ⟨c, rfl⟩ := hs v h
    rw [ket_mulVec, dotProduct_smul, star_dotProduct_self, h1]
    simp

end KerProj

/-! ### Gaussian averages, Eq. (527) -/

namespace LocalProjection

section Gauss
variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-- `e^{-s H²}`. -/
def gauss (hH : H.IsHermitian) (s : ℝ) : Matrix n n ℂ := hermFn hH fun x => Real.exp (-(s * x ^ 2))

/-- **Eq. (527), first part.** With a gap `γ` above the kernel, `e^{-s H²}` is within `e^{-s γ²}` of the
projection onto the kernel. -/
theorem norm_kerProj_sub_gauss_le (hH : H.IsHermitian) {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (hgap : ∀ k, hH.eigenvalues k = 0 ∨ γ ≤ hH.eigenvalues k) :
    ‖kerProj hH - gauss hH s‖ ≤ Real.exp (-(s * γ ^ 2)) := by
  rw [kerProj, gauss, ← hermFn_sub]
  refine norm_hermFn_le hH (Real.exp_pos _).le fun k => ?_
  rcases hgap k with h | h
  · rw [h, if_pos rfl]
    simp [(Real.exp_pos _).le]
  · by_cases h0 : hH.eigenvalues k = 0
    · rw [h0, if_pos rfl]
      simp [(Real.exp_pos _).le]
    · rw [if_neg h0, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hs))
      exact pow_le_pow_left₀ hγ h 2

theorem integrable_gauss {s : ℝ} (hs : 0 < s) :
    Integrable fun t : ℝ => Real.exp (-(t ^ 2 / (4 * s))) := by
  have h := integrable_exp_neg_mul_sq (b := (4 * s)⁻¹) (by positivity)
  refine h.congr (.of_forall fun t => ?_)
  simp only
  congr 1
  field_simp

/-- The Fourier transform of a Gaussian. -/
theorem integral_gauss_mul_exp {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∫ t : ℝ, (Real.exp (-(t ^ 2 / (4 * s))) : ℂ) * Complex.exp (Complex.I * t * x) =
      (√(4 * Real.pi * s) * Real.exp (-(s * x ^ 2)) : ℝ) := by
  have hb : 0 < ((4 * s : ℂ)⁻¹).re := by
    rw [show (4 * s : ℂ)⁻¹ = (((4 * s)⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    positivity
  have h := fourierIntegral_gaussian hb (x : ℂ)
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  calc ∫ t : ℝ, (Real.exp (-(t ^ 2 / (4 * s))) : ℂ) * Complex.exp (Complex.I * t * x)
      = ∫ t : ℝ, Complex.exp (Complex.I * x * t) * Complex.exp (-(4 * s : ℂ)⁻¹ * t ^ 2) := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only
        rw [mul_comm]
        congr 1
        · congr 1; ring
        · push_cast
          congr 1
          field_simp
    _ = _ := by
        rw [h]
        push_cast
        congr 1
        · rw [show (Real.pi : ℂ) / (4 * s : ℂ)⁻¹ = ((4 * Real.pi * s : ℝ) : ℂ) by
            push_cast; field_simp, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
          push_cast
          rfl
        · congr 1
          field_simp

theorem norm_unitary_le_one {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) : ‖U‖ ≤ 1 := by
  rw [← mul_one U, CStarRing.norm_mem_unitary_mul (1 : Matrix n n ℂ) hU]
  have h := norm_one_submatrix_le (m := n) Function.injective_id
  rwa [submatrix_id_id] at h

/-- The kernel of the average is integrable against bounded continuous functions. -/
theorem integrable_gauss_smul {s : ℝ} (hs : 0 < s) {Z : ℝ → Matrix n n ℂ} (hZ : Continuous Z) {b : ℝ}
    (hb : ∀ t, ‖Z t‖ ≤ b) :
    Integrable fun t : ℝ => (Real.exp (-(t ^ 2 / (4 * s))) : ℂ) • Z t := by
  refine ((integrable_gauss hs).mul_const b).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun t => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (hb t) (Real.exp_pos _).le

theorem continuous_exp_time (H : Matrix n n ℂ) :
    Continuous fun t : ℝ => NormedSpace.exp ((Complex.I * t) • H) :=
  continuous_exp_smul H (by fun_prop)

theorem eigEntry_hermFn (hH : H.IsHermitian) (f : ℝ → ℝ) (j k : n) :
    eigEntry hH j k (hermFn hH f) = if j = k then (f (hH.eigenvalues j) : ℂ) else 0 := by
  have h1 : (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  rw [eigEntry_apply, hermFn]
  change ((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * ((hH.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *
      (hH.eigenvectorUnitary : Matrix n n ℂ)) j k = _
  simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [Matrix.mul_assoc, h1, Matrix.mul_one, diagonal_apply]

theorem eigEntry_exp (hH : H.IsHermitian) (c : ℂ) (j k : n) :
    eigEntry hH j k (NormedSpace.exp (c • H)) =
      if j = k then Complex.exp (c * hH.eigenvalues j) else 0 := by
  have h1 : (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have h := eigEntry_exp_mul_exp hH c 0 1 j k
  rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.mul_one, zero_mul, add_zero] at h
  rw [h, eigEntry_apply, Matrix.mul_one, h1, one_apply]
  split_ifs <;> simp

/-- **Eq. (527), second part.** `e^{-s H²}` is the Gaussian average of the unitaries `e^{itH}`. -/
theorem gauss_eq_integral (hH : H.IsHermitian) {s : ℝ} (hs : 0 < s) :
    gauss hH s = (((√(4 * Real.pi * s))⁻¹ : ℝ) : ℂ) •
      ∫ t : ℝ, (Real.exp (-(t ^ 2 / (4 * s))) : ℂ) • NormedSpace.exp ((Complex.I * t) • H) := by
  have hi := integrable_gauss_smul hs (continuous_exp_time H)
    fun t => norm_unitary_le_one (exp_I_smul_mem_unitary hH t)
  have h0 : √(4 * Real.pi * s) ≠ 0 := by positivity
  refine eigEntry_ext hH fun j k => ?_
  rw [map_smul, ← ContinuousLinearMap.integral_comp_comm _ hi, gauss, eigEntry_hermFn]
  simp only [map_smul, eigEntry_exp, smul_eq_mul]
  by_cases hjk : j = k
  · simp only [if_pos hjk]
    rw [integral_gauss_mul_exp hs, ← Complex.ofReal_mul, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  · simp [hjk]

theorem gauss_mul_exp_eq {s : ℝ} (hs : 0 < s) (a t : ℝ) :
    Real.exp (-(t ^ 2 / (4 * s))) * Real.exp (a * t) =
      Real.exp (a ^ 2 * s) * Real.exp (-((t - 2 * a * s) ^ 2 / (4 * s))) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

theorem integrable_gauss_mul_exp {s : ℝ} (hs : 0 < s) (a : ℝ) :
    Integrable fun t : ℝ => Real.exp (-(t ^ 2 / (4 * s))) * Real.exp (a * t) := by
  simp only [gauss_mul_exp_eq hs]
  exact ((integrable_gauss hs).comp_sub_right (2 * a * s)).const_mul _

theorem integral_gauss_mul_exp_real {s : ℝ} (hs : 0 < s) (a : ℝ) :
    ∫ t : ℝ, Real.exp (-(t ^ 2 / (4 * s))) * Real.exp (a * t) =
      √(4 * Real.pi * s) * Real.exp (a ^ 2 * s) := by
  simp only [gauss_mul_exp_eq hs]
  rw [integral_const_mul, integral_sub_right_eq_self (fun t => Real.exp (-(t ^ 2 / (4 * s)))),
    mul_comm]
  congr 1
  have h := integral_gaussian (4 * s)⁻¹
  rw [show Real.pi / (4 * s)⁻¹ = 4 * Real.pi * s by field_simp] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  congr 1
  field_simp

/-- Gaussian averages of functions of exponential growth. -/
theorem integral_gauss_mul_le {s a b : ℝ} (hs : 0 < s) {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ t, 0 ≤ f t) (hb : ∀ t, f t ≤ b * Real.exp (a * |t|)) :
    Integrable (fun t : ℝ => Real.exp (-(t ^ 2 / (4 * s))) * f t) ∧
    (√(4 * Real.pi * s))⁻¹ * ∫ t : ℝ, Real.exp (-(t ^ 2 / (4 * s))) * f t ≤
      2 * b * Real.exp (a ^ 2 * s) := by
  have hb0 : 0 ≤ b := by simpa using (hf0 0).trans (hb 0)
  have h0 : 0 < √(4 * Real.pi * s) := by positivity
  have hi : Integrable fun t : ℝ => b * (Real.exp (-(t ^ 2 / (4 * s))) * Real.exp (a * t) +
      Real.exp (-(t ^ 2 / (4 * s))) * Real.exp (-a * t)) :=
    ((integrable_gauss_mul_exp hs a).add (integrable_gauss_mul_exp hs (-a))).const_mul b
  have hle : ∀ t : ℝ, Real.exp (-(t ^ 2 / (4 * s))) * f t ≤
      b * (Real.exp (-(t ^ 2 / (4 * s))) * Real.exp (a * t) +
        Real.exp (-(t ^ 2 / (4 * s))) * Real.exp (-a * t)) := fun t => by
    have h1 : Real.exp (a * |t|) ≤ Real.exp (a * t) + Real.exp (-a * t) := by
      rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [h, show a * -t = -a * t by ring]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    calc Real.exp (-(t ^ 2 / (4 * s))) * f t
        ≤ Real.exp (-(t ^ 2 / (4 * s))) * (b * (Real.exp (a * t) + Real.exp (-a * t))) := by
          have := (hb t).trans (mul_le_mul_of_nonneg_left h1 hb0)
          gcongr
      _ = _ := by ring
  have hi' : Integrable fun t : ℝ => Real.exp (-(t ^ 2 / (4 * s))) * f t :=
    hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun t => by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf0 t))]
      exact hle t)
  refine ⟨hi', ?_⟩
  calc (√(4 * Real.pi * s))⁻¹ * ∫ t : ℝ, Real.exp (-(t ^ 2 / (4 * s))) * f t
      ≤ (√(4 * Real.pi * s))⁻¹ * ∫ t : ℝ, b * (Real.exp (-(t ^ 2 / (4 * s))) * Real.exp (a * t) +
          Real.exp (-(t ^ 2 / (4 * s))) * Real.exp (-a * t)) :=
        mul_le_mul_of_nonneg_left (integral_mono hi' hi hle) (by positivity)
    _ = _ := by
        rw [integral_const_mul, integral_add (integrable_gauss_mul_exp hs a)
          (integrable_gauss_mul_exp hs (-a)), integral_gauss_mul_exp_real hs,
          integral_gauss_mul_exp_real hs, neg_sq]
        field_simp
        ring

/-- The exponential fixes what its generator annihilates. -/
theorem exp_mul_of_mul_eq_zero {X K : Matrix n n ℂ} (h : X * K = 0) :
    NormedSpace.exp X * K = K := by
  have h1 := NormedSpace.expSeries_summable' (𝕂 := ℂ) X
  rw [NormedSpace.exp_eq_tsum ℂ]
  simp only
  rw [← h1.tsum_mul_right, tsum_eq_single 0 fun m hm => ?_]
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [pow_succ, Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_zero, smul_zero]

/-- On a projection annihilated by `H`, the evolution of `A` is the action of `e^{itH}` on `A`. -/
theorem exp_mul_mul_eq_evo {A K : Matrix n n ℂ} (h : H * K = 0) (t : ℝ) :
    NormedSpace.exp ((Complex.I * t) • H) * (A * K) = evo H t A * K := by
  have h1 : NormedSpace.exp (-(Complex.I * t) • H) * K = K :=
    exp_mul_of_mul_eq_zero (by rw [Matrix.smul_mul, h, smul_zero])
  rw [evo, Matrix.mul_assoc _ _ K, h1, Matrix.mul_assoc]

theorem gauss_mul_eq_integral (hH : H.IsHermitian) {A K : Matrix n n ℂ} (h : H * K = 0) {s : ℝ}
    (hs : 0 < s) : gauss hH s * (A * K) = (((√(4 * Real.pi * s))⁻¹ : ℝ) : ℂ) •
      ∫ t : ℝ, (Real.exp (-(t ^ 2 / (4 * s))) : ℂ) • (evo H t A * K) := by
  have hi := integrable_gauss_smul hs (continuous_exp_time H)
    fun t => norm_unitary_le_one (exp_I_smul_mem_unitary hH t)
  rw [gauss_eq_integral hH hs, Matrix.smul_mul, ← integral_mul_const_of_integrable hi]
  simp only [Matrix.smul_mul, exp_mul_mul_eq_evo h]

/-- **The Gaussian average on a vector annihilated by both Hamiltonians.** On `A ψ` the averages for `H`
and `H'` differ by the average of the difference of the two evolutions of `A`. -/
theorem vnorm_gauss_sub_gauss_le {H' A : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    {ψ : n → ℂ} (h1 : vnorm ψ = 1) (h0 : H *ᵥ ψ = 0) (h0' : H' *ᵥ ψ = 0) {s a b : ℝ} (hs : 0 < s)
    (hb : ∀ t, ‖evo H t A - evo H' t A‖ ≤ b * Real.exp (a * |t|)) :
    vnorm ((gauss hH s - gauss hH' s) *ᵥ (A *ᵥ ψ)) ≤ 2 * b * Real.exp (a ^ 2 * s) := by
  set K := ket ψ with hK
  have hKψ : K *ᵥ ψ = ψ := by
    rw [hK, ket_mulVec, star_dotProduct_self, h1]; simp
  have hK1 : ‖K‖ ≤ 1 := (ket_isProj h1).norm_le_one
  have hHK : ∀ {M : Matrix n n ℂ}, M *ᵥ ψ = 0 → M * K = 0 := fun {M} h => by
    rw [hK, ket, mul_vecMulVec, h, zero_vecMulVec]
  have hc : ∀ {M : Matrix n n ℂ}, Continuous fun t => evo M t A * K := fun {M} => by
    have := continuous_evo M A
    fun_prop
  have hbd : ∀ {M : Matrix n n ℂ}, M.IsHermitian → ∀ t, ‖evo M t A * K‖ ≤ ‖A‖ := fun {M} hM t =>
    (norm_mul_le _ _).trans (by
      rw [norm_evo hM]
      exact mul_le_of_le_one_right (norm_nonneg _) hK1)
  have hcd : Continuous fun t => ‖evo H t A - evo H' t A‖ := by
    have h2 := continuous_evo H A
    have h3 := continuous_evo H' A
    fun_prop
  obtain ⟨hint, hle⟩ := integral_gauss_mul_le hs hcd (fun t => norm_nonneg _) hb
  have e : (gauss hH s - gauss hH' s) * (A * K) = (((√(4 * Real.pi * s))⁻¹ : ℝ) : ℂ) •
      ∫ t : ℝ, (Real.exp (-(t ^ 2 / (4 * s))) : ℂ) • ((evo H t A - evo H' t A) * K) := by
    rw [Matrix.sub_mul, gauss_mul_eq_integral hH (hHK h0) hs, gauss_mul_eq_integral hH' (hHK h0') hs,
      ← smul_sub, ← integral_sub (integrable_gauss_smul hs hc (hbd hH))
        (integrable_gauss_smul hs hc (hbd hH'))]
    simp only [← smul_sub, ← Matrix.sub_mul]
  calc vnorm ((gauss hH s - gauss hH' s) *ᵥ (A *ᵥ ψ))
      = vnorm (((gauss hH s - gauss hH' s) * (A * K)) *ᵥ ψ) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hKψ]
    _ ≤ ‖(gauss hH s - gauss hH' s) * (A * K)‖ := by
        have := vnorm_mulVec_le ((gauss hH s - gauss hH' s) * (A * K)) ψ
        rwa [h1, mul_one] at this
    _ ≤ (√(4 * Real.pi * s))⁻¹ *
          ∫ t : ℝ, Real.exp (-(t ^ 2 / (4 * s))) * ‖evo H t A - evo H' t A‖ := by
        rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hint (.of_forall fun t => ?_))
          (by positivity)
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) hK1)) (Real.exp_pos _).le
    _ ≤ _ := hle

end Gauss

end LocalProjection

/-! ### Rows, their auxiliary Hamiltonian and the projection onto the common kernel -/

section RowHam
variable {n ι : Type*} [Fintype n] [DecidableEq n] {Q : ι → Matrix n n ℂ} {J : Finset ι}
  {v ψ : n → ℂ}

/-- The auxiliary Hamiltonian `H_J = ∑_{i ∈ J} q_i† q_i` of Eq. (517). -/
def rowHam (Q : ι → Matrix n n ℂ) (J : Finset ι) : Matrix n n ℂ := parent fun i : J => Q i

omit [DecidableEq n] in
theorem rowHam_eq_sum (Q : ι → Matrix n n ℂ) (J : Finset ι) :
    rowHam Q J = ∑ i ∈ J, (Q i)ᴴ * Q i :=
  Finset.sum_coe_sort J fun i => (Q i)ᴴ * Q i

theorem rowHam_isHermitian (Q : ι → Matrix n n ℂ) (J : Finset ι) : (rowHam Q J).IsHermitian := by
  classical exact parent_isHermitian _

theorem rowHam_mulVec_eq_zero : rowHam Q J *ᵥ v = 0 ↔ ∀ i ∈ J, Q i *ᵥ v = 0 := by
  classical
  rw [rowHam, parent_mulVec_eq_zero]
  exact Subtype.forall

/-- The orthogonal projection `P_J` onto the kernel of `H_J`, Eq. (517). By `rowProj_mulVec_eq_self_iff`
its range is the common kernel of the rows in `J`. -/
def rowProj (Q : ι → Matrix n n ℂ) (J : Finset ι) : Matrix n n ℂ := kerProj (rowHam_isHermitian Q J)

theorem rowProj_isProj (Q : ι → Matrix n n ℂ) (J : Finset ι) : IsProj (rowProj Q J) :=
  kerProj_isProj _

theorem rowProj_mulVec_eq_self_iff : rowProj Q J *ᵥ v = v ↔ ∀ i ∈ J, Q i *ᵥ v = 0 :=
  (kerProj_mulVec_eq_self_iff _).trans rowHam_mulVec_eq_zero

/-- An orthogonal projection whose range is the common kernel of the rows in `J` equals `P_J`. -/
theorem IsProj.eq_rowProj {P : Matrix n n ℂ} (hP : IsProj P)
    (h : ∀ v, P *ᵥ v = v ↔ ∀ i ∈ J, Q i *ᵥ v = 0) : P = rowProj Q J :=
  hP.eq_kerProj _ fun v => (h v).trans rowHam_mulVec_eq_zero.symm

/-- If a unit vector spans the common kernel of all rows, the full projection is `|ψ⟩⟨ψ|`. -/
theorem rowProj_univ_eq_ket [Fintype ι] (h1 : vnorm ψ = 1) (h0 : ∀ i, Q i *ᵥ ψ = 0)
    (hs : ∀ v, (∀ i, Q i *ᵥ v = 0) → ∃ c : ℂ, v = c • ψ) : rowProj Q univ = ket ψ :=
  kerProj_eq_ket _ h1 (rowHam_mulVec_eq_zero.mpr fun i _ => h0 i) fun v hv =>
    hs v fun i => rowHam_mulVec_eq_zero.mp hv i (mem_univ i)

/-- Unitary conjugation of all rows conjugates the projection. -/
theorem rowProj_unitary_conj {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ))
    (Q : ι → Matrix n n ℂ) (J : Finset ι) :
    rowProj (fun i => U * Q i * Uᴴ) J = U * rowProj Q J * Uᴴ := by
  have h1 : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have h2 : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hP := rowProj_isProj Q J
  refine (IsProj.eq_rowProj ⟨?_, ?_⟩ fun v => ?_).symm
  · calc U * rowProj Q J * Uᴴ * (U * rowProj Q J * Uᴴ)
        = U * rowProj Q J * (Uᴴ * U) * rowProj Q J * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_one, Matrix.mul_assoc U, hP.sq]
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hP.adj, Matrix.mul_assoc]
  · have h3 : ∀ w w' : n → ℂ, U *ᵥ w = w' ↔ w = Uᴴ *ᵥ w' := fun w w' =>
      ⟨fun h => by rw [← h, mulVec_mulVec, h1, one_mulVec],
        fun h => by rw [h, mulVec_mulVec, h2, one_mulVec]⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, h3, rowProj_mulVec_eq_self_iff]
    refine forall₂_congr fun i _ => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, h3, mulVec_zero]

/-- **Lemma 37, gap, for a part of the rows.** -/
theorem rowHam_gap [Fintype ι] [DecidableEq ι] (hQ : ∀ i, Q i * Q i = Q i)
    (hc : ∀ i j, Q i * Q j = Q j * Q i) {χ : ℝ}
    (hχ : ∀ i, ∑ j ∈ univ.erase i, ‖Q i * (Q j)ᴴ - (Q j)ᴴ * Q i‖ ≤ χ) (J : Finset ι) (k : n) :
    (rowHam_isHermitian Q J).eigenvalues k = 0 ∨
      1 - χ ≤ (rowHam_isHermitian Q J).eigenvalues k := by
  refine parent_gap (Q := fun i : J => Q i) (fun i => hQ i) (fun i j => hc i j) (fun i => ?_) k
  refine le_trans ?_ (hχ i)
  refine (sum_map (univ.erase i) (Function.Embedding.subtype _)
    fun j => ‖Q i * (Q j)ᴴ - (Q j)ᴴ * Q i‖).ge.trans ?_
  refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => norm_nonneg _
  obtain ⟨j', hj', rfl⟩ := mem_map.mp hj
  exact mem_erase.mpr ⟨fun h => (mem_erase.mp hj').1 (Subtype.ext h), mem_univ _⟩

end RowHam

/-! ### Lemma 38 -/

/-- **The hypotheses of Lemma 38.** The rows `Q i` are commuting idempotents with small commutators
`[Q i, (Q j)ᴴ]`, Eq. (519). Every square `(Q i)ᴴ * Q i` is the sum of the Hermitian terms `v a`, `a ∈ T`,
with `row a = i`. The term `v a` acts on `S a`, a set of diameter at most `δ a`, and the whole family obeys
the weighted bound (518) with the rate `μ` and the constant `C₁`. -/
structure LocalRows {V ι α : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {q : ℕ}
    (dist : V → V → ℕ) (μ C₁ : ℝ) (Q : ι → Op V q) (T : Finset α) (row : α → ι) (v : α → Op V q)
    (S : α → Finset V) (δ : α → ℝ) : Prop where
  idem : ∀ i, Q i * Q i = Q i
  comm : ∀ i j, Q i * Q j = Q j * Q i
  small : ∀ i, ∑ j ∈ univ.erase i, ‖Q i * (Q j)ᴴ - (Q j)ᴴ * Q i‖ ≤ 1 / 2
  herm : ∀ a ∈ T, (v a).IsHermitian
  supp : ∀ a ∈ T, SupportedOn (S a) (v a)
  sum_eq : ∀ i, (Q i)ᴴ * Q i = ∑ a ∈ T with row a = i, v a
  diam : ∀ a ∈ T, ∀ x ∈ S a, ∀ y ∈ S a, (dist x y : ℝ) ≤ δ a
  weight : ∀ y, ∑ a ∈ T with y ∈ S a, (#(S a) : ℝ) * ‖v a‖ * Real.exp (μ * δ a) ≤ C₁

namespace LocalRows
variable {V ι α : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {q : ℕ}
  {dist : V → V → ℕ} {μ C₁ : ℝ} {Q : ι → Op V q} {T : Finset α} {row : α → ι} {v : α → Op V q}
  {S : α → Finset V} {δ : α → ℝ} {X : Finset V} {A : Op V q} {ψ : Word V q → ℂ} {J : Finset ι}

theorem rowHam_eq (h : LocalRows dist μ C₁ Q T row v S δ) (J : Finset ι) :
    rowHam Q J = ∑ a ∈ T with row a ∈ J, v a := by
  rw [rowHam_eq_sum, ← sum_fiberwise_of_maps_to (t := J) (g := row)
    fun a ha => (mem_filter.mp ha).2]
  refine sum_congr rfl fun i hi => ?_
  rw [h.sum_eq i, filter_filter]
  refine sum_congr (filter_congr fun a _ => ?_) fun _ _ => rfl
  exact ⟨fun h => ⟨h ▸ hi, h⟩, fun h => h.2⟩

theorem constant_nonneg (h : LocalRows dist μ C₁ Q T row v S δ) (x : V) : 0 ≤ C₁ :=
  (sum_nonneg fun a _ => by positivity).trans (h.weight x)

/-- **Lemma 37, gap.** Every Hamiltonian `H_J` has a gap at least `1/2` above its kernel. -/
theorem gap (h : LocalRows dist μ C₁ Q T row v S δ) (J : Finset ι) (k : Word V q) :
    (rowHam_isHermitian Q J).eigenvalues k = 0 ∨
      1 / 2 ≤ (rowHam_isHermitian Q J).eigenvalues k := by
  have := rowHam_gap h.idem h.comm h.small J k
  norm_num at this ⊢
  exact this

/-- Duhamel's formula and Eq. (525): the change of the evolution of `A` if the rows outside `J` are
omitted. The function `f a` measures the decay away from the omitted term `a`. -/
theorem norm_evo_sub_evo_le (h : LocalRows dist μ C₁ Q T row v S δ) (hμ : 0 ≤ μ)
    (hA : SupportedOn X A) (hA1 : ‖A‖ ≤ 1) (J : Finset ι) {f : α → V → ℝ}
    (hf0 : ∀ a ∈ T, row a ∉ J → ∀ x, 0 ≤ f a x) (hf1 : ∀ a ∈ T, row a ∉ J → ∀ x ∈ S a, 1 ≤ f a x)
    (hf : ∀ a ∈ T, row a ∉ J → ∀ x y, f a x ≤ Real.exp (μ * dist x y) * f a y) (t : ℝ) :
    ‖evo (rowHam Q J) t A - evo (rowHam Q univ) t A‖ ≤
      2 * (∑ a ∈ T with row a ∉ J, ‖v a‖ * ∑ x ∈ X, f a x) * Real.exp ((2 * C₁ + 1) * |t|) := by
  classical
  have e1 : rowHam Q univ = ∑ a ∈ T, v a := by
    rw [h.rowHam_eq, filter_true_of_mem fun a _ => mem_univ _]
  have e2 : T \ (T.filter fun a => row a ∈ J) = T.filter fun a => row a ∉ J := by
    ext a; simp only [mem_sdiff, mem_filter]; tauto
  have h1 := evo_restrict (filter_subset (fun a => row a ∈ J) T) h.herm h.supp hA t
  rw [← h.rowHam_eq, ← e1, e2] at h1
  rw [norm_sub_rev]
  refine h1.trans ((mul_le_of_le_one_left (sum_nonneg fun a _ => mul_nonneg (norm_nonneg _)
    (tsum_nonneg fun k => mul_nonneg (by positivity)
      (pathSum_nonneg (fun a _ => norm_nonneg (v a)) _ _))) hA1).trans ?_)
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨haT, haJ⟩ := mem_filter.mp ha
  have hF : 0 ≤ ∑ x ∈ X, f a x := sum_nonneg fun x _ => hf0 a haT haJ x
  calc ‖v a‖ * ∑' k : ℕ, (2 * |t|) ^ (k + 1) / (k + 1).factorial *
        pathSum (T.filter fun a => row a ∈ J) (fun a => ‖v a‖) S (S a) k X
      ≤ ‖v a‖ * (2 * (∑ x ∈ X, f a x) * Real.exp ((2 * C₁ + 1) * |t|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
        · simp [pathSum_empty]
        refine LocalProjection.tsum_pathSum_succ_le (fun a _ => norm_nonneg (v a))
          (h.constant_nonneg x₀) hF (fun k => ?_) (abs_nonneg t)
        refine LocalProjection.pathSum_le_of_decay (g := fun b => Real.exp (μ * δ b))
          (fun b _ => norm_nonneg (v b)) (fun b => (Real.exp_pos _).le) (hf0 a haT haJ)
          (hf1 a haT haJ) (fun b hb x hx z hz => ?_) (fun y => ?_) k X
        · refine (hf a haT haJ z x).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (h.diam b (mem_filter.mp hb).1 z hz x hx) hμ))
            (hf0 a haT haJ x))
        · exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
            fun b _ _ => by positivity).trans (h.weight y)
    _ = _ := by ring

/-- **Lemma 38, general form.** Let `ψ` be a unit vector that spans the common kernel of all rows, and `A` a
contraction on `X`. For every omitted term `a` let `f a` be at least `1` on the support of the term and
change by at most the factor `e^{μ d}` over a distance `d`. Only the total weight
`W = ∑_a ‖v a‖ ∑_{x ∈ X} f a x` of the omitted terms, seen from `X`, matters: for every `s ≥ 0`,
`‖(P_J - |ψ⟩⟨ψ|) A ψ‖ ≤ 2 e^{-s/4} + 4 W e^{(2 C₁ + 1)² s}`. -/
theorem vnorm_rowProj_sub_ket_le (h : LocalRows dist μ C₁ Q T row v S δ) (hμ : 0 ≤ μ)
    (hψ1 : vnorm ψ = 1) (hψ0 : ∀ i, Q i *ᵥ ψ = 0)
    (hψs : ∀ u, (∀ i, Q i *ᵥ u = 0) → ∃ c : ℂ, u = c • ψ)
    (hA : SupportedOn X A) (hA1 : ‖A‖ ≤ 1) (J : Finset ι) {f : α → V → ℝ}
    (hf0 : ∀ a ∈ T, row a ∉ J → ∀ x, 0 ≤ f a x) (hf1 : ∀ a ∈ T, row a ∉ J → ∀ x ∈ S a, 1 ≤ f a x)
    (hf : ∀ a ∈ T, row a ∉ J → ∀ x y, f a x ≤ Real.exp (μ * dist x y) * f a y) {s : ℝ} (hs : 0 ≤ s) :
    vnorm ((rowProj Q J - ket ψ) *ᵥ (A *ᵥ ψ)) ≤ 2 * Real.exp (-(s / 4)) +
      4 * (∑ a ∈ T with row a ∉ J, ‖v a‖ * ∑ x ∈ X, f a x) * Real.exp ((2 * C₁ + 1) ^ 2 * s) := by
  set W := ∑ a ∈ T with row a ∉ J, ‖v a‖ * ∑ x ∈ X, f a x with hW
  have hW0 : 0 ≤ W := sum_nonneg fun a ha => mul_nonneg (norm_nonneg _) (sum_nonneg fun x _ =>
    hf0 a (mem_filter.mp ha).1 (mem_filter.mp ha).2 x)
  have hAψ : vnorm (A *ᵥ ψ) ≤ 1 := by
    refine (vnorm_mulVec_le A ψ).trans ?_
    rwa [hψ1, mul_one]
  have hop : ∀ B : Op V q, vnorm (B *ᵥ (A *ᵥ ψ)) ≤ ‖B‖ := fun B =>
    (vnorm_mulVec_le B _).trans (mul_le_of_le_one_right (norm_nonneg _) hAψ)
  have hket := rowProj_univ_eq_ket hψ1 hψ0 hψs
  rcases hs.eq_or_lt with rfl | hs
  · have h1 := (norm_sub_le (rowProj Q J) (ket ψ)).trans
      (add_le_add (rowProj_isProj Q J).norm_le_one (ket_isProj hψ1).norm_le_one)
    have h2 := hop (rowProj Q J - ket ψ)
    rw [zero_div, neg_zero, mul_zero, Real.exp_zero]
    linarith
  -- the gap of both Hamiltonians is at least `1/2`
  have hgap : ∀ J' : Finset ι, ‖rowProj Q J' - LocalProjection.gauss (rowHam_isHermitian Q J') s‖ ≤
      Real.exp (-(s / 4)) := fun J' =>
    (LocalProjection.norm_kerProj_sub_gauss_le (rowHam_isHermitian Q J') (γ := 1 / 2)
      (by norm_num) hs.le (h.gap J')).trans_eq (by congr 1; ring)
  have hmid := LocalProjection.vnorm_gauss_sub_gauss_le (rowHam_isHermitian Q J)
    (rowHam_isHermitian Q univ) hψ1 (rowHam_mulVec_eq_zero.mpr fun i _ => hψ0 i)
    (rowHam_mulVec_eq_zero.mpr fun i _ => hψ0 i) hs (h.norm_evo_sub_evo_le hμ hA hA1 J hf0 hf1 hf)
  have e : (rowProj Q J - ket ψ) *ᵥ (A *ᵥ ψ) =
      (rowProj Q J - LocalProjection.gauss (rowHam_isHermitian Q J) s) *ᵥ (A *ᵥ ψ) +
      (LocalProjection.gauss (rowHam_isHermitian Q J) s -
        LocalProjection.gauss (rowHam_isHermitian Q univ) s) *ᵥ (A *ᵥ ψ) -
      (ket ψ - LocalProjection.gauss (rowHam_isHermitian Q univ) s) *ᵥ (A *ᵥ ψ) := by
    simp only [sub_mulVec]
    abel
  have h3 := (hop _).trans (hgap J)
  have h4 := (hop _).trans (hgap univ)
  rw [hket] at h4
  rw [e]
  refine (vnorm_sub_le _ _).trans ((add_le_add_left (vnorm_add_le _ _) _).trans ?_)
  linarith

/-- **Lemma 38**, Eq. (524), with explicit constants. If every term of every omitted row has distance at
least `l` from the support `X` of the contraction `A`, then `(P_J - |ψ⟩⟨ψ|) A ψ` has norm at most
`(2 + 4 |X| ∑_a ‖v a‖) e^{-c μ l}` with `c = 1 / (8 (2 C₁ + 1)²)`, the sum being over the omitted terms. -/
theorem vnorm_rowProj_sub_ket_le_of_far (h : LocalRows dist μ C₁ Q T row v S δ) (hd : IsDist dist)
    (hμ : 0 ≤ μ) (hψ1 : vnorm ψ = 1) (hψ0 : ∀ i, Q i *ᵥ ψ = 0)
    (hψs : ∀ u, (∀ i, Q i *ᵥ u = 0) → ∃ c : ℂ, u = c • ψ)
    (hA : SupportedOn X A) (hA1 : ‖A‖ ≤ 1) (J : Finset ι) {l : ℕ}
    (hl : ∀ a ∈ T, row a ∉ J → ∀ x ∈ X, ∀ y ∈ S a, l ≤ dist x y) :
    vnorm ((rowProj Q J - ket ψ) *ᵥ (A *ᵥ ψ)) ≤
      (2 + 4 * #X * ∑ a ∈ T with row a ∉ J, ‖v a‖) *
        Real.exp (-(μ * l / (8 * (2 * C₁ + 1) ^ 2))) := by
  have hs : 0 ≤ μ * l / (2 * (2 * C₁ + 1) ^ 2) := by positivity
  refine (h.vnorm_rowProj_sub_ket_le hμ hψ1 hψ0 hψs hA hA1 J
    (f := fun a => LocalProjection.decayTo dist μ (S a))
    (fun a _ _ x => LocalProjection.decayTo_nonneg)
    (fun a _ _ x hx => LocalProjection.one_le_decayTo hd hx)
    (fun a _ _ x y => LocalProjection.decayTo_le hd hμ x y) hs).trans ?_
  rw [show μ * l / (2 * (2 * C₁ + 1) ^ 2) / 4 = μ * l / (8 * (2 * C₁ + 1) ^ 2) by
    rw [div_div]; congr 1; ring, add_mul]
  refine add_le_add_right ?_ _
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  have hC := h.constant_nonneg x₀
  have hD : 1 ≤ (2 * C₁ + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hμl : 0 ≤ μ * l := by positivity
  have hW : ∑ a ∈ T with row a ∉ J, ‖v a‖ * ∑ x ∈ X, LocalProjection.decayTo dist μ (S a) x ≤
      #X * (∑ a ∈ T with row a ∉ J, ‖v a‖) * Real.exp (-(μ * l)) := by
    rw [mul_comm (#X : ℝ), mul_assoc, sum_mul]
    refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx => LocalProjection.decayTo_le_exp hμ
      (hl a (mem_filter.mp ha).1 (mem_filter.mp ha).2 x hx)
  calc 4 * (∑ a ∈ T with row a ∉ J, ‖v a‖ * ∑ x ∈ X, LocalProjection.decayTo dist μ (S a) x) *
        Real.exp ((2 * C₁ + 1) ^ 2 * (μ * l / (2 * (2 * C₁ + 1) ^ 2)))
      ≤ 4 * (#X * (∑ a ∈ T with row a ∉ J, ‖v a‖) * Real.exp (-(μ * l))) *
        Real.exp ((2 * C₁ + 1) ^ 2 * (μ * l / (2 * (2 * C₁ + 1) ^ 2))) := by gcongr
    _ = 4 * #X * (∑ a ∈ T with row a ∉ J, ‖v a‖) * Real.exp (-(μ * l / 2)) := by
        rw [show (2 * C₁ + 1) ^ 2 * (μ * l / (2 * (2 * C₁ + 1) ^ 2)) = μ * l / 2 by field_simp,
          show -(μ * l / 2) = -(μ * l) + μ * l / 2 by ring, Real.exp_add]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_))
          (mul_nonneg (by positivity) (sum_nonneg fun a _ => norm_nonneg _))
        exact div_le_div_of_nonneg_left hμl (by norm_num) (by linarith)

/-- The weight of the terms of one row whose supports contain the point `y`. -/
theorem sum_row_le (h : LocalRows dist μ C₁ Q T row v S δ) {y : V} {i : ι}
    (hy : ∀ a ∈ T, row a = i → y ∈ S a) :
    ∑ a ∈ T with row a = i, ‖v a‖ * Real.exp (μ * δ a) ≤ C₁ := by
  refine le_trans ?_ (h.weight y)
  refine le_trans (sum_le_sum fun a ha => ?_) (sum_le_sum_of_subset_of_nonneg (fun a ha => ?_)
    fun a _ _ => by positivity)
  · obtain ⟨haT, hai⟩ := mem_filter.mp ha
    have h1 : (1 : ℝ) ≤ #(S a) := by exact_mod_cast card_pos.mpr ⟨y, hy a haT hai⟩
    calc ‖v a‖ * Real.exp (μ * δ a) ≤ #(S a) * (‖v a‖ * Real.exp (μ * δ a)) :=
          le_mul_of_one_le_left (by positivity) h1
      _ = _ := by ring
  · obtain ⟨haT, hai⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨haT, hy a haT hai⟩

/-- **Lemma 38 for rows with anchors.** As in Lemma 37, every term of the row `i` contains the anchor
`anc i` in its support. Then only the distances of the anchors of the omitted rows from `X` matter. -/
theorem vnorm_rowProj_sub_ket_le_of_anchor (h : LocalRows dist μ C₁ Q T row v S δ) (hd : IsDist dist)
    (hμ : 0 ≤ μ) (hψ1 : vnorm ψ = 1) (hψ0 : ∀ i, Q i *ᵥ ψ = 0)
    (hψs : ∀ u, (∀ i, Q i *ᵥ u = 0) → ∃ c : ℂ, u = c • ψ)
    (hA : SupportedOn X A) (hA1 : ‖A‖ ≤ 1) (J : Finset ι) {anc : ι → V}
    (hanc : ∀ a ∈ T, anc (row a) ∈ S a) {s : ℝ} (hs : 0 ≤ s) :
    vnorm ((rowProj Q J - ket ψ) *ᵥ (A *ᵥ ψ)) ≤ 2 * Real.exp (-(s / 4)) +
      4 * (C₁ * ∑ i ∈ Jᶜ, ∑ x ∈ X, Real.exp (-(μ * dist x (anc i)))) *
        Real.exp ((2 * C₁ + 1) ^ 2 * s) := by
  refine (h.vnorm_rowProj_sub_ket_le hμ hψ1 hψ0 hψs hA hA1 J
    (f := fun a x => Real.exp (μ * δ a) * Real.exp (-(μ * dist x (anc (row a)))))
    (fun a _ _ x => by positivity) (fun a ha _ x hx => ?_) (fun a _ _ x y => ?_) hs).trans ?_
  · beta_reduce
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have := mul_le_mul_of_nonneg_left (h.diam a ha x hx _ (hanc a ha)) hμ
    linarith
  · beta_reduce
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (dist y (anc (row a)) : ℝ) ≤ dist x y + dist x (anc (row a)) := by
      have := hd.triangle y x (anc (row a))
      rw [hd.comm y x] at this
      exact_mod_cast this
    nlinarith
  · refine add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      (Real.exp_pos _).le) _
    rw [mul_sum, ← sum_fiberwise_of_maps_to (t := Jᶜ) (g := row)
      fun a ha => mem_compl.mpr (mem_filter.mp ha).2]
    refine sum_le_sum fun i hi => ?_
    calc ∑ a ∈ (T.filter fun a => row a ∉ J) with row a = i, ‖v a‖ * ∑ x ∈ X,
          Real.exp (μ * δ a) * Real.exp (-(μ * dist x (anc (row a))))
        ≤ ∑ a ∈ T with row a = i, ‖v a‖ * Real.exp (μ * δ a) *
            ∑ x ∈ X, Real.exp (-(μ * dist x (anc i))) := by
          refine le_trans (sum_le_sum fun a ha => ?_) (sum_le_sum_of_subset_of_nonneg
            (filter_subset_filter _ (filter_subset _ _)) fun a _ _ => by positivity)
          rw [(mem_filter.mp ha).2, ← mul_sum, mul_assoc]
      _ = (∑ a ∈ T with row a = i, ‖v a‖ * Real.exp (μ * δ a)) *
            ∑ x ∈ X, Real.exp (-(μ * dist x (anc i))) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.sum_row_le fun a ha hai => hai ▸ hanc a ha)
          (sum_nonneg fun x _ => (Real.exp_pos _).le)

/-- **Lemma 38 for rows with anchors at distance `l`.** The factor in front is linear in the number of
omitted rows. -/
theorem vnorm_rowProj_sub_ket_le_of_anchor_far (h : LocalRows dist μ C₁ Q T row v S δ)
    (hd : IsDist dist) (hμ : 0 ≤ μ) (hψ1 : vnorm ψ = 1) (hψ0 : ∀ i, Q i *ᵥ ψ = 0)
    (hψs : ∀ u, (∀ i, Q i *ᵥ u = 0) → ∃ c : ℂ, u = c • ψ)
    (hA : SupportedOn X A) (hA1 : ‖A‖ ≤ 1) (J : Finset ι) {anc : ι → V}
    (hanc : ∀ a ∈ T, anc (row a) ∈ S a) {l : ℕ} (hl : ∀ i ∉ J, ∀ x ∈ X, l ≤ dist x (anc i)) :
    vnorm ((rowProj Q J - ket ψ) *ᵥ (A *ᵥ ψ)) ≤
      (2 + 4 * C₁ * #X * #Jᶜ) * Real.exp (-(μ * l / (8 * (2 * C₁ + 1) ^ 2))) := by
  have hs : 0 ≤ μ * l / (2 * (2 * C₁ + 1) ^ 2) := by positivity
  refine (h.vnorm_rowProj_sub_ket_le_of_anchor hd hμ hψ1 hψ0 hψs hA hA1 J hanc hs).trans ?_
  rw [show μ * l / (2 * (2 * C₁ + 1) ^ 2) / 4 = μ * l / (8 * (2 * C₁ + 1) ^ 2) by
    rw [div_div]; congr 1; ring, add_mul]
  refine add_le_add_right ?_ _
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  have hC := h.constant_nonneg x₀
  have hD : 1 ≤ (2 * C₁ + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hμl : 0 ≤ μ * l := by positivity
  have hW : ∑ i ∈ Jᶜ, ∑ x ∈ X, Real.exp (-(μ * dist x (anc i))) ≤
      #Jᶜ * (#X * Real.exp (-(μ * l))) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i hi => ?_
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl i (mem_compl.mp hi) x hx) hμ
  calc 4 * (C₁ * ∑ i ∈ Jᶜ, ∑ x ∈ X, Real.exp (-(μ * dist x (anc i)))) *
        Real.exp ((2 * C₁ + 1) ^ 2 * (μ * l / (2 * (2 * C₁ + 1) ^ 2)))
      ≤ 4 * (C₁ * (#Jᶜ * (#X * Real.exp (-(μ * l))))) *
        Real.exp ((2 * C₁ + 1) ^ 2 * (μ * l / (2 * (2 * C₁ + 1) ^ 2))) := by gcongr
    _ = 4 * C₁ * #X * #Jᶜ * Real.exp (-(μ * l / 2)) := by
        rw [show (2 * C₁ + 1) ^ 2 * (μ * l / (2 * (2 * C₁ + 1) ^ 2)) = μ * l / 2 by field_simp,
          show -(μ * l / 2) = -(μ * l) + μ * l / 2 by ring, Real.exp_add]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
        exact div_le_div_of_nonneg_left hμl (by norm_num) (by linarith)

/-- **Lemma 38 for rows with anchors on a lattice.** If the anchors satisfy
`∑_i e^{-(μ/2) dist(x, anc i)} ≤ G`, the bound does not depend on the number of rows. -/
theorem vnorm_rowProj_sub_ket_le_of_growth (h : LocalRows dist μ C₁ Q T row v S δ)
    (hd : IsDist dist) (hμ : 0 ≤ μ) (hψ1 : vnorm ψ = 1) (hψ0 : ∀ i, Q i *ᵥ ψ = 0)
    (hψs : ∀ u, (∀ i, Q i *ᵥ u = 0) → ∃ c : ℂ, u = c • ψ)
    (hA : SupportedOn X A) (hA1 : ‖A‖ ≤ 1) (J : Finset ι) {anc : ι → V}
    (hanc : ∀ a ∈ T, anc (row a) ∈ S a) {l : ℕ} (hl : ∀ i ∉ J, ∀ x ∈ X, l ≤ dist x (anc i)) {G : ℝ}
    (hG : ∀ x ∈ X, ∑ i, Real.exp (-(μ / 2 * dist x (anc i))) ≤ G) :
    vnorm ((rowProj Q J - ket ψ) *ᵥ (A *ᵥ ψ)) ≤
      (2 + 4 * C₁ * G * #X) * Real.exp (-(μ * l / (16 * (2 * C₁ + 1) ^ 2))) := by
  have hs : 0 ≤ μ * l / (4 * (2 * C₁ + 1) ^ 2) := by positivity
  refine (h.vnorm_rowProj_sub_ket_le_of_anchor hd hμ hψ1 hψ0 hψs hA hA1 J hanc hs).trans ?_
  rw [show μ * l / (4 * (2 * C₁ + 1) ^ 2) / 4 = μ * l / (16 * (2 * C₁ + 1) ^ 2) by
    rw [div_div]; congr 1; ring, add_mul]
  refine add_le_add_right ?_ _
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hC := h.constant_nonneg x₀
  have hD : 1 ≤ (2 * C₁ + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hμl : 0 ≤ μ * l := by positivity
  have hG0 : 0 ≤ G := (sum_nonneg fun i _ => (Real.exp_pos _).le).trans (hG x₀ hx₀)
  have hW : ∑ i ∈ Jᶜ, ∑ x ∈ X, Real.exp (-(μ * dist x (anc i))) ≤
      #X * (Real.exp (-(μ * l / 2)) * G) := by
    rw [sum_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hG x hx) (Real.exp_pos _).le)
    rw [mul_sum]
    refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ Jᶜ)
      fun i _ _ => by positivity)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : μ * (l : ℝ) ≤ μ * dist x (anc i) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hl i (mem_compl.mp hi) x hx) hμ
    linarith
  calc 4 * (C₁ * ∑ i ∈ Jᶜ, ∑ x ∈ X, Real.exp (-(μ * dist x (anc i)))) *
        Real.exp ((2 * C₁ + 1) ^ 2 * (μ * l / (4 * (2 * C₁ + 1) ^ 2)))
      ≤ 4 * (C₁ * (#X * (Real.exp (-(μ * l / 2)) * G))) *
        Real.exp ((2 * C₁ + 1) ^ 2 * (μ * l / (4 * (2 * C₁ + 1) ^ 2))) := by gcongr
    _ = 4 * C₁ * G * #X * Real.exp (-(μ * l / 4)) := by
        rw [show (2 * C₁ + 1) ^ 2 * (μ * l / (4 * (2 * C₁ + 1) ^ 2)) = μ * l / 4 by field_simp,
          show -(μ * l / 4) = -(μ * l / 2) + μ * l / 4 by ring, Real.exp_add]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
        exact div_le_div_of_nonneg_left hμl (by norm_num) (by linarith)

end LocalRows

/-! ### Lists of weak gates with radii -/

section Balls
variable {V : Type*} [Fintype V] {dist : V → V → ℕ} {x y : V} {r : ℕ}

/-- The ball of radius `r` about `x`. -/
def distBall (dist : V → V → ℕ) (x : V) (r : ℕ) : Finset V := univ.filter fun y => dist x y ≤ r

theorem mem_distBall : y ∈ distBall dist x r ↔ dist x y ≤ r := by simp [distBall]

end Balls

/-- **The hypotheses of Lemma 37 on the list of gates.** The positions of the list come in layers `ls` of
commuting gates, for example disjoint gates, or disjoint gates conjugated by one unitary. The unitary
frame has been removed. The gate at the position `e` has the radius `rad e ≥ ℓ`. The last gate acts first.

* `cone_subset`: the part of the list with radii at most `r` has cones of radius at most `C r`. A bound
  `C r + ρ₀` with `ρ₀ ≤ C' ℓ` is of this form with `C + C'` in place of `C`.
* `size_le`: the gates of radius `r` that meet a ball of radius `C r` have total size at most
  `e^{-c r log r}`.
* `behind_le`: the gates that act after a gate of radius `r` and have a smaller radius have total size at most
  `1` on every ball of radius `C r`. If the radii increase in the order of the action, there are no such
  gates. -/
structure WeakLayers {V E : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (dist : V → V → ℕ) (C ℓ : ℕ)
    (c : ℝ) (G : E → Gate V q) (rad : E → ℕ) (ls : List (List E)) : Prop where
  comm : ∀ l ∈ ls, l.Pairwise fun e e' => Commute (G e).op (G e').op
  le_rad : ∀ e ∈ ls.flatten, ℓ ≤ rad e
  cone_subset : ∀ r, ℓ ≤ r → ∀ x, ∀ e ∈ (layerReached (fun e => (G e).supp) (fun _ => False)
    (ls.map (List.filter fun e => decide (rad e ≤ r))).reverse {x}).flatten,
      (G e).supp ⊆ distBall dist x (C * r)
  size_le : ∀ r, ℓ ≤ r → ∀ x, ((ls.flatten.filter fun e => decide (rad e = r ∧
    ¬ Disjoint (G e).supp (distBall dist x (C * r)))).map fun e => (G e).size).sum ≤
      Real.exp (-(c * (r * Real.log r)))
  behind_le : ∀ l₁ e l₂, ls.flatten = l₁ ++ e :: l₂ → ∀ x, ((l₁.filter fun e' => decide (rad e' < rad e ∧
    ¬ Disjoint (G e').supp (distBall dist x (C * rad e)))).map fun e' => (G e').size).sum ≤ 1

namespace LocalProjection

section Lists
variable {V E : Type*} [DecidableEq V]

theorem flatten_sublist_of_forall₂ {ls' ls : List (List E)} (h : List.Forall₂ List.Sublist ls' ls) :
    ls'.flatten.Sublist ls.flatten := by
  induction h with
  | nil => exact .refl _
  | cons h _ ih =>
    rw [List.flatten_cons, List.flatten_cons]
    exact h.append ih

theorem nonempty_of_mem_layerReached {S : E → Finset V} {ls : List (List E)} {Z : Finset V} {e : E}
    (h : e ∈ (layerReached S (fun _ => False) ls Z).flatten) : (S e).Nonempty := by
  induction ls generalizing Z with
  | nil => simp [layerReached] at h
  | cons l ls ih =>
    rw [layerReached, List.flatten_cons, List.mem_append] at h
    rcases h with h | h
    · have h1 : ¬ Disjoint (S e) Z := by simpa using (List.mem_filter.mp h).2
      exact nonempty_iff_ne_empty.mpr fun h0 => h1 (by rw [h0]; exact disjoint_empty_left _)
    · exact ih h

/-- A position in a sublist splits the long list at the same place. -/
theorem exists_split_of_sublist {l₁ l₂ l : List E} {e : E} (h : (l₁ ++ e :: l₂).Sublist l) :
    ∃ m₁ m₂, l = m₁ ++ e :: m₂ ∧ l₁.Sublist m₁ := by
  obtain ⟨r₁, r₂, rfl, h1, h2⟩ := List.append_sublist_iff.mp h
  obtain ⟨s₁, s₂, rfl, h3, -⟩ := List.cons_sublist_iff.mp h2
  obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem h3
  exact ⟨r₁ ++ u₁, u₂ ++ s₂, by simp, h1.trans (List.sublist_append_left _ _)⟩

theorem sum_map_le_of_sublist {l l' : List E} (h : l.Sublist l') {b : E → ℝ} (hb : ∀ e, 0 ≤ b e) :
    (l.map b).sum ≤ (l'.map b).sum :=
  (h.map b).sum_le_sum fun x hx => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact hb e

/-- The positions of radius less than `r`. -/
def lower (rad : E → ℕ) (ls : List (List E)) (r : ℕ) : List (List E) :=
  ls.map (List.filter fun e => decide (rad e < r))

theorem lower_flatten (rad : E → ℕ) (ls : List (List E)) (r : ℕ) :
    (lower rad ls r).flatten = ls.flatten.filter fun e => decide (rad e < r) :=
  flatten_map_filter _ _

end Lists

theorem exp_two_le : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

section Telescope
variable {V E : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {C ℓ : ℕ} {c : ℝ}
  {G : E → Gate V q} {rad : E → ℕ} {ls : List (List E)} {x : V} {A : Op V q}

/-- The operator `A` transported through the gates of radius less than `r`. -/
def partialRow (G : E → Gate V q) (rad : E → ℕ) (ls : List (List E)) (r : ℕ) (A : Op V q) : Op V q :=
  gprod ((lower rad ls r).flatten.map G) * A * ginv ((lower rad ls r).flatten.map G)

/-- **Telescoping in a list of commuting layers.** The gates `G` differ from `G₀` at the marked positions,
where they have the additional factor `G'` on the left. Only the positions reached from the support of `A`
matter. This is `norm_conj_reverse_sub_conj_le` for layers with overlapping supports. -/
theorem norm_layers_sub_le {S : E → Finset V} {D : E → Prop} [DecidablePred D] {G₀ G' : E → Gate V q}
    {Z : Finset V} {L : List (List E)} (hA : SupportedOn Z A)
    (hS : ∀ e ∈ L.flatten, (G e).supp ⊆ S e) (hS₀ : ∀ e ∈ L.flatten, (G₀ e).supp ⊆ S e)
    (hc : ∀ l ∈ L, l.Pairwise fun e e' => Commute (G e).op (G e').op)
    (hc₀ : ∀ l ∈ L, l.Pairwise fun e e' => Commute (G₀ e).op (G₀ e').op)
    (h : ∀ e ∈ L.flatten, ¬ D e → (G₀ e).op = (G e).op)
    (hD : ∀ e ∈ L.flatten, D e → (G e).op = (G' e).op * (G₀ e).op) :
    ∃ m : List E, m.Sublist L.flatten ∧
      (∀ e ∈ m, e ∈ (layerReached S (fun _ => False) L.reverse Z).flatten) ∧
      ∀ b : E → ℝ, (∀ l₁ e l₂, m = l₁ ++ e :: l₂ → D e → (Gate.push (l₁.map G₀) (G' e)).size ≤ b e) →
        ‖gprod (L.flatten.map G) * A * ginv (L.flatten.map G) -
            gprod (L.flatten.map G₀) * A * ginv (L.flatten.map G₀)‖ ≤
          ‖gprod (L.flatten.map G₀) * A * ginv (L.flatten.map G₀)‖ *
            (Real.exp ((m.filter fun e => decide (D e)).map b).sum - 1) := by
  have e1 := (conj_eq_layerReached_reverse (D := fun _ => False) hA hS hS (fun _ _ _ => rfl) hc hc).1
  have e0 := (conj_eq_layerReached_reverse (D := fun _ => False) hA hS₀ hS₀ (fun _ _ _ => rfl)
    hc₀ hc₀).1
  have hmL : ((layerReached S (fun _ => False) L.reverse Z).reverse.flatten).Sublist L.flatten := by
    have h1 := List.rel_reverse (layerReached_forall₂_sublist S (fun _ => False) L.reverse Z)
    rw [List.reverse_reverse] at h1
    exact flatten_sublist_of_forall₂ h1
  refine ⟨(layerReached S (fun _ => False) L.reverse Z).reverse.flatten, hmL,
    fun e he => (List.reverse_perm _).flatten.mem_iff.mp he, fun b hb => ?_⟩
  rw [e1, e0]
  generalize (layerReached S (fun _ => False) L.reverse Z).reverse.flatten = m at hmL hb ⊢
  have e2 := gprod_eq_moveLeft_mul (D := D) (G := G₀) (G' := G) (E := G') (l := m)
    (fun e he hDe => hD e (hmL.subset he) hDe) fun e he hDe => h e (hmL.subset he) hDe
  have e3 : ginv (m.map G) = ginv (m.map G₀) * ginv (moveLeft D G₀ G' m) := by
    rw [← ginv_append]; exact ginv_congr (e2.trans (gprod_append _ _).symm)
  have e4 : gprod (m.map G) * A * ginv (m.map G) = gprod (moveLeft D G₀ G' m) *
      (gprod (m.map G₀) * A * ginv (m.map G₀)) * ginv (moveLeft D G₀ G' m) := by
    rw [e2, e3]; simp only [mul_assoc]
  rw [e4]
  exact (norm_conj_reverse_sub_le _ _).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.mpr (sum_size_moveLeft_le hb)) 1) (norm_nonneg _))

/-- The gates of radius `r` replaced by placeholders on the same supports. -/
def idleFrom (G : E → Gate V q) (rad : E → ℕ) (r : ℕ) (e : E) : Gate V q :=
  if rad e < r then G e else Gate.idle (G e).supp

theorem idleFrom_supp (r : ℕ) (e : E) : (idleFrom G rad r e).supp = (G e).supp := by
  unfold idleFrom; split_ifs <;> rfl

theorem idleFrom_of_lt {r : ℕ} {e : E} (h : rad e < r) : idleFrom G rad r e = G e := if_pos h

theorem idleFrom_op_of_le {r : ℕ} {e : E} (h : r ≤ rad e) : (idleFrom G rad r e).op = 1 := by
  rw [idleFrom, if_neg (not_lt.mpr h)]; rfl

theorem size_idleFrom_of_le {r : ℕ} {e : E} (h : r ≤ rad e) : (idleFrom G rad r e).size = 0 := by
  rw [idleFrom, if_neg (not_lt.mpr h)]; exact Gate.size_idle _

theorem partialRow_eq_idleFrom (r : ℕ) (A : Op V q) : partialRow G rad ls r A =
    gprod ((lower rad ls (r + 1)).flatten.map (idleFrom G rad r)) * A *
      ginv ((lower rad ls (r + 1)).flatten.map (idleFrom G rad r)) := by
  have h1 : (lower rad ls (r + 1)).flatten.filter (fun e => decide (rad e < r)) =
      (lower rad ls r).flatten := by
    rw [lower_flatten, lower_flatten, List.filter_filter]
    refine List.filter_congr fun e _ => ?_
    by_cases he : rad e < r
    · simp [he, Nat.lt_succ_of_lt he]
    · simp [he]
  have h2 : gprod ((lower rad ls (r + 1)).flatten.map (idleFrom G rad r)) =
      gprod ((lower rad ls r).flatten.map G) := by
    rw [← h1, ← gprod_map_idle (fun e => decide (rad e < r)) (fun e => (G e).supp) G]
    refine congrArg gprod (List.map_congr_left fun e _ => ?_)
    simp only [idleFrom, decide_eq_true_eq]
  rw [partialRow, h2, ginv_congr h2]

/-- The sizes of the placeholders do not count. -/
theorem sum_size_idleFrom {l : List E} {r : ℕ} {p : E → Prop} [DecidablePred p] (hp : ∀ e ∈ l, p e) :
    ((l.map (idleFrom G rad r)).map Gate.size).sum =
      ((l.filter fun e => decide (rad e < r ∧ p e)).map fun e => (G e).size).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have ih := ih fun e' he' => hp e' (List.mem_cons_of_mem _ he')
    have hpe := hp e List.mem_cons_self
    rw [List.map_cons, List.map_cons, List.sum_cons, ih]
    by_cases hlt : rad e < r
    · rw [List.filter_cons_of_pos (by simp [hlt, hpe]), List.map_cons, List.sum_cons,
        idleFrom_of_lt hlt]
    · rw [List.filter_cons_of_neg (by simp [hlt]), size_idleFrom_of_le (not_lt.mp hlt), zero_add]

theorem commute_idleFrom {r : ℕ} {l : List E} (h : l.Pairwise fun e e' => Commute (G e).op (G e').op) :
    l.Pairwise fun e e' => Commute (idleFrom G rad r e).op (idleFrom G rad r e').op :=
  h.imp fun {e e'} hee => by
    rcases lt_or_ge (rad e) r with h1 | h1
    · rcases lt_or_ge (rad e') r with h2 | h2
      · rwa [idleFrom_of_lt h1, idleFrom_of_lt h2]
      · rw [idleFrom_op_of_le h2]; exact Commute.one_right _
    · rw [idleFrom_op_of_le h1]; exact Commute.one_left _

theorem lower_succ_eq (rad : E → ℕ) (ls : List (List E)) (r : ℕ) :
    lower rad ls (r + 1) = ls.map (List.filter fun e => decide (rad e ≤ r)) := by
  simp only [lower, Nat.lt_succ_iff]

theorem lower_flatten_sublist (rad : E → ℕ) (ls : List (List E)) (r : ℕ) :
    (lower rad ls r).flatten.Sublist ls.flatten := by
  rw [lower_flatten]; exact List.filter_sublist

theorem comm_lower (h : WeakLayers dist C ℓ c G rad ls) (r : ℕ) :
    ∀ l ∈ lower rad ls r, l.Pairwise fun e e' => Commute (G e).op (G e').op := fun l hl => by
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  exact (h.comm l' hl').filter _

/-- The support of a row after the gates of radius at most `r`. -/
theorem supportedOn_partialRow (hd : IsDist dist) (h : WeakLayers dist C ℓ c G rad ls) {r : ℕ}
    (hr : ℓ ≤ r) (hA : SupportedOn {x} A) :
    SupportedOn (distBall dist x (C * r)) (partialRow G rad ls (r + 1) A) := by
  have h1 := (conj_eq_layerReached_reverse (S := fun e => (G e).supp) (D := fun _ => False)
    (G := G) (G' := G) hA (fun _ _ => Subset.rfl) (fun _ _ => Subset.rfl) (fun _ _ _ => rfl)
    (comm_lower h (r + 1)) (comm_lower h (r + 1))).2
  refine h1.mono (union_subset ?_ (suppUnion_subset_iff.mpr ?_))
  · rw [singleton_subset_iff, mem_distBall, hd.self]
    exact Nat.zero_le _
  · rw [lower_succ_eq]; exact h.cone_subset r hr x

/-- **One step of the telescope in Lemma 37.** Including the gates of radius `r` changes the row by a
small relative amount. -/
theorem norm_partialRow_step (h : WeakLayers dist C ℓ c G rad ls) {r : ℕ} (hr : ℓ ≤ r)
    (hA : SupportedOn {x} A) :
    ‖partialRow G rad ls (r + 1) A - partialRow G rad ls r A‖ ≤ ‖partialRow G rad ls r A‖ *
      (Real.exp (8 * Real.exp (-(c * (r * Real.log r)))) - 1) := by
  obtain ⟨m, hmL, hmem, hstep⟩ := norm_layers_sub_le (G := G) (G₀ := idleFrom G rad r) (G' := G)
    (S := fun e => (G e).supp) (D := fun e => rad e = r) (L := lower rad ls (r + 1)) hA
    (fun _ _ => Subset.rfl) (fun e _ => (idleFrom_supp r e).subset) (comm_lower h (r + 1))
    (fun l hl => commute_idleFrom (comm_lower h (r + 1) l hl))
    (fun e he hne => by
      rw [lower_flatten] at he
      have h1 : rad e < r + 1 := by simpa using (List.mem_filter.mp he).2
      rw [idleFrom_of_lt (by omega)])
    (fun e _ he => by rw [idleFrom_op_of_le he.ge, Matrix.mul_one])
  have hmeet : ∀ e ∈ m, ¬ Disjoint (G e).supp (distBall dist x (C * r)) := fun e he hdis => by
    have h1 := hmem e he
    rw [lower_succ_eq] at h1
    obtain ⟨y, hy⟩ := nonempty_of_mem_layerReached h1
    exact Finset.disjoint_left.mp hdis hy (h.cone_subset r hr x e h1 hy)
  have hms := hmL.trans (lower_flatten_sublist rad ls (r + 1))
  have h1 := hstep (fun e => 8 * (G e).size) fun l₁ e l₂ hsplit he => ?_
  · rw [← partialRow_eq_idleFrom] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
      (norm_nonneg _))
    rw [List.sum_map_mul_left]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (h.size_le r hr x)) (by norm_num)
    have h2 : m.filter (fun e => decide (rad e = r)) = m.filter fun e => decide (rad e = r ∧
        ¬ Disjoint (G e).supp (distBall dist x (C * r))) :=
      List.filter_congr fun e he => by
        have := hmeet e he
        simp only [this, not_false_eq_true, and_true]
    rw [h2]
    exact sum_map_le_of_sublist (hms.filter _) fun e' => (G e').size_nonneg
  · refine (Gate.size_push_le (c := Gate.size) fun g' _ => g'.costLE_size).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.mpr ?_) exp_two_le) (G e).size_nonneg
    suffices hle : ((hit (l₁.map (idleFrom G rad r)).reverse (G e).supp).map Gate.size).sum ≤ 1 by
      linarith
    obtain ⟨m₁, m₂, hsp, hsub⟩ := exists_split_of_sublist (hsplit ▸ hms)
    have hb := h.behind_le m₁ e m₂ hsp x
    rw [he] at hb
    refine le_trans (le_trans (sum_map_le_of_sublist (hit_sublist _ _) Gate.size_nonneg) ?_) hb
    rw [List.map_reverse, List.sum_reverse,
      sum_size_idleFrom (p := fun e' => ¬ Disjoint (G e').supp (distBall dist x (C * r)))
        fun e' he' => hmeet e' (hsplit ▸ List.mem_append_left _ he')]
    exact sum_map_le_of_sublist (hsub.filter _) fun e' => (G e').size_nonneg

end Telescope

end LocalProjection

/-! ### One-site projections onto wrong letters -/

section WrongLetter
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (w : Word V q)

/-- The one-site projection `Q_i = 1 - |w_i⟩⟨w_i|` onto the wrong letters at the site `i`, for a prescribed
word `w`. It is diagonal in the computational basis. -/
def wrongLetter (i : V) : Op V q := diagonal fun u => if u i = w i then 0 else 1

theorem wrongLetter_isProj (i : V) : IsProj (wrongLetter w i) where
  sq := by
    rw [wrongLetter, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun u => ?_)
    split_ifs <;> simp
  adj := by
    rw [wrongLetter, diagonal_conjTranspose]
    refine congrArg diagonal (funext fun u => ?_)
    rw [Pi.star_apply]
    split_ifs <;> simp

theorem wrongLetter_comm (i j : V) :
    wrongLetter w i * wrongLetter w j = wrongLetter w j * wrongLetter w i := by
  rw [wrongLetter, wrongLetter, diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun u => mul_comm _ _)

omit [DecidableEq V] in
theorem supportedOn_wrongLetter (i : V) : SupportedOn {i} (wrongLetter w i) where
  zero u u' h := diagonal_apply_ne _ fun he => h (he ▸ AgreeOff.refl _ _)
  same u u' v v' h h' hu hv := by
    have h1 : u i = v i := hu i (mem_singleton_self i)
    have h2 : u' i = v' i := hv i (mem_singleton_self i)
    by_cases he : u = u'
    · have he' : v = v' := h'.eq_of_agreeOn fun x hx => by
        rw [mem_singleton.mp hx, ← h1, ← h2, he]
      rw [← he, ← he', wrongLetter, diagonal_apply_eq, diagonal_apply_eq, h1]
    · have he' : v ≠ v' := fun he' => he (h.eq_of_agreeOn fun x hx => by
        rw [mem_singleton.mp hx, h1, h2, he'])
      rw [wrongLetter, diagonal_apply_ne _ he, diagonal_apply_ne _ he']

/-- The common kernel of the one-site projections is the line of the word `w`. -/
theorem wrongLetter_kernel {v : Word V q → ℂ} :
    (∀ i, wrongLetter w i *ᵥ v = 0) ↔ ∃ c : ℂ, v = c • (Pi.single w 1 : Word V q → ℂ) := by
  constructor
  · intro h
    refine ⟨v w, funext fun u => ?_⟩
    by_cases hu : u = w
    · subst hu; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      have h1 := congrFun (h i) u
      rw [wrongLetter, mulVec_diagonal, if_neg hi, one_mul] at h1
      simpa [hu] using h1
  · rintro ⟨c, rfl⟩ i
    funext u
    rw [wrongLetter, mulVec_diagonal]
    by_cases hu : u = w
    · subst hu; simp
    · simp [hu]

/-- **The common kernel of the transported rows**, for an invertible matrix `F`: the rows `F Q_i F⁻¹`
annihilate exactly the multiples of `F |w⟩`, Eq. (516). -/
theorem conj_wrongLetter_kernel {F Fi : Op V q} (h1 : F * Fi = 1) (h2 : Fi * F = 1)
    {v : Word V q → ℂ} : (∀ i, (F * wrongLetter w i * Fi) *ᵥ v = 0) ↔
      ∃ c : ℂ, v = c • (F *ᵥ Pi.single w 1) := by
  have h3 : ∀ i, (F * wrongLetter w i * Fi) *ᵥ v = 0 ↔ wrongLetter w i *ᵥ (Fi *ᵥ v) = 0 := fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine ⟨fun h => ?_, fun h => by rw [h, mulVec_zero]⟩
    have := congrArg (Fi *ᵥ ·) h
    simpa only [mulVec_mulVec, h2, ← Matrix.mul_assoc, Matrix.one_mul, mulVec_zero] using this
  simp only [h3]
  rw [wrongLetter_kernel]
  refine exists_congr fun c => ?_
  rw [← mulVec_smul]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h, mulVec_mulVec, h1, one_mulVec]
  · rw [h, mulVec_mulVec, h2, one_mulVec]

end WrongLetter

namespace LocalProjection

/-! ### Norms of the partial rows -/

section Bounds
variable {V E : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {C ℓ : ℕ} {c : ℝ}
  {G : E → Gate V q} {rad : E → ℕ} {ls : List (List E)} {x : V} {A : Op V q}

/-- The size `e^{-c r log r}` of the gates of radius `r`. -/
def sz (c : ℝ) (r : ℕ) : ℝ := Real.exp (-(c * (r * Real.log r)))

theorem sz_pos (c : ℝ) (r : ℕ) : 0 < sz c r := Real.exp_pos _

theorem partialRow_start (h : WeakLayers dist C ℓ c G rad ls) (A : Op V q) :
    partialRow G rad ls ℓ A = A := by
  have h1 : (lower rad ls ℓ).flatten = [] := by
    rw [lower_flatten]
    exact List.filter_eq_nil_iff.mpr fun e he => by simpa using h.le_rad e he
  rw [partialRow, h1]
  simp

theorem partialRow_eq_full {N : ℕ} (hN : ∀ e ∈ ls.flatten, rad e < N) (A : Op V q) :
    partialRow G rad ls N A = gprod (ls.flatten.map G) * A * ginv (ls.flatten.map G) := by
  have h1 : (lower rad ls N).flatten = ls.flatten := by
    rw [lower_flatten]
    exact List.filter_eq_self.mpr fun e he => by simpa using hN e he
  rw [partialRow, h1]

theorem exists_radius_bound (rad : E → ℕ) (l : List E) (ℓ : ℕ) : ∃ N, ℓ ≤ N ∧ ∀ e ∈ l, rad e < N := by
  induction l with
  | nil => exact ⟨ℓ, le_rfl, by simp⟩
  | cons e l ih =>
    obtain ⟨N, h1, h2⟩ := ih
    refine ⟨N + rad e + 1, by omega, fun e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · omega
    · have := h2 e' he'; omega

theorem norm_partialRow_le (h : WeakLayers dist C ℓ c G rad ls)
    (hσ : ∀ N, 8 * ∑ r ∈ Ico ℓ N, sz c r ≤ 1 / 2) (hA : SupportedOn {x} A) (hA1 : ‖A‖ ≤ 1) {N : ℕ}
    (hN : ℓ ≤ N) : ‖partialRow G rad ls N A‖ ≤ 2 := by
  have h1 : ‖partialRow G rad ls N A‖ ≤ Real.exp (8 * ∑ r ∈ Ico ℓ N, sz c r) := by
    induction N, hN using Nat.le_induction with
    | base => rw [partialRow_start h]; simpa using hA1
    | succ N hN ih =>
      have h2 := norm_partialRow_step h hN hA
      rw [sum_Ico_succ_top hN, mul_add, Real.exp_add]
      have h3 := norm_sub_norm_le (partialRow G rad ls (N + 1) A) (partialRow G rad ls N A)
      have h4 : ‖partialRow G rad ls (N + 1) A‖ ≤
          ‖partialRow G rad ls N A‖ * Real.exp (8 * sz c N) := by
        unfold sz; linarith
      exact h4.trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
  refine h1.trans ((Real.exp_le_exp.mpr (hσ N)).trans ?_)
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

theorem sz_le (hσ : ∀ N, 8 * ∑ r ∈ Ico ℓ N, sz c r ≤ 1 / 2) {r : ℕ} (hr : ℓ ≤ r) :
    8 * sz c r ≤ 1 / 2 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (hσ (r + 1))
  exact single_le_sum (f := sz c) (fun r _ => (sz_pos c r).le) (mem_Ico.mpr ⟨hr, Nat.lt_succ_self r⟩)

theorem norm_partialRow_sub_le (h : WeakLayers dist C ℓ c G rad ls)
    (hσ : ∀ N, 8 * ∑ r ∈ Ico ℓ N, sz c r ≤ 1 / 2) (hA : SupportedOn {x} A) (hA1 : ‖A‖ ≤ 1) {r : ℕ}
    (hr : ℓ ≤ r) : ‖partialRow G rad ls (r + 1) A - partialRow G rad ls r A‖ ≤ 32 * sz c r := by
  refine (norm_partialRow_step h hr hA).trans ?_
  have h1 := norm_partialRow_le h hσ hA hA1 hr
  have h2 := sz_pos c r
  have h3 := GateCalculus.exp_sub_one_le_two_mul (x := 8 * sz c r) (by positivity)
    ((sz_le hσ hr).trans (by norm_num))
  have h4 : 0 ≤ Real.exp (8 * sz c r) - 1 := by linarith [Real.one_le_exp (x := 8 * sz c r) (by positivity)]
  calc _ ≤ 2 * (2 * (8 * sz c r)) := mul_le_mul h1 h3 h4 (by norm_num)
    _ = _ := by ring

theorem supportedOn_partialRow' (hd : IsDist dist) (h : WeakLayers dist C ℓ c G rad ls) {r : ℕ}
    (hr : ℓ ≤ r) (hA : SupportedOn {x} A) :
    SupportedOn (distBall dist x (C * r)) (partialRow G rad ls r A) := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [partialRow_start h]
    refine hA.mono ?_
    rw [singleton_subset_iff, mem_distBall, hd.self]
    exact Nat.zero_le _
  · obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    refine (supportedOn_partialRow hd h (Nat.lt_succ_iff.mp hr) hA).mono fun y hy => ?_
    rw [mem_distBall] at hy ⊢
    exact hy.trans (Nat.mul_le_mul_left C (Nat.le_succ r))

end Bounds

end LocalProjection

/-! ### The decomposition of the squares of the rows -/

namespace LocalProjection

section Terms
variable {V E : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The square of the row at the site `i` after the gates of radius less than `r`. -/
def partialSq (G : E → Gate V q) (rad : E → ℕ) (ls : List (List E)) (w : Word V q) (i : V) (r : ℕ) :
    Op V q :=
  (partialRow G rad ls r (wrongLetter w i))ᴴ *
    partialRow G rad ls r (wrongLetter w i)

/-- The terms of the squares of the rows. The index `(i, 0)` stands for the one-site projection at `i`, and
`(i, r)` with `r > 0` for the change of the square of the row `i` when the gates of radius `r` are
included. -/
def rowTerm (G : E → Gate V q) (rad : E → ℕ) (ls : List (List E)) (w : Word V q) (a : V × ℕ) : Op V q :=
  if a.2 = 0 then wrongLetter w a.1 else
    partialSq G rad ls w a.1 (a.2 + 1) - partialSq G rad ls w a.1 a.2

/-- The terms of the rows themselves, with the same indices. -/
def rowPart (G : E → Gate V q) (rad : E → ℕ) (ls : List (List E)) (w : Word V q) (a : V × ℕ) : Op V q :=
  if a.2 = 0 then wrongLetter w a.1 else
    partialRow G rad ls (a.2 + 1) (wrongLetter w a.1) - partialRow G rad ls a.2 (wrongLetter w a.1)

/-- The supports of the terms: `{i}` and the balls of radius `C r` about the anchor `i`. -/
def rowSupp (dist : V → V → ℕ) (C : ℕ) (a : V × ℕ) : Finset V :=
  if a.2 = 0 then {a.1} else distBall dist a.1 (C * a.2)

/-- The bound `2 C r` for the diameters of the supports. -/
def rowDiam (C : ℕ) (a : V × ℕ) : ℝ := 2 * C * a.2

/-- The terms with radii from `ℓ` to `N - 1`, and the projections. -/
def rowIndex (V : Type*) [Fintype V] (ℓ N : ℕ) : Finset (V × ℕ) := univ ×ˢ insert 0 (Ico ℓ N)

/-- The summand of the convergent series that bounds all sums over the radii. -/
def radiusTail (C D dim : ℕ) (c : ℝ) (r : ℕ) : ℝ :=
  256 * (D + 1) ^ 2 * (1 + 2 * C * r) ^ (2 * dim) * Real.exp (-(c / 2 * (r * Real.log r)))

end Terms

section Sums
variable {V E : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {C ℓ D dim : ℕ}
  {c μ : ℝ} {G : E → Gate V q} {rad : E → ℕ} {ls : List (List E)} {w : Word V q} {i j : V}

theorem mul_log_nonneg (r : ℕ) : 0 ≤ (r : ℝ) * Real.log r :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg r)

theorem sz_le_half (hc : 0 ≤ c) (r : ℕ) : sz c r ≤ Real.exp (-(c / 2 * (r * Real.log r))) := by
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have := mul_nonneg hc (mul_log_nonneg r)
  linarith

theorem one_le_radius (C r : ℕ) : (1 : ℝ) ≤ 1 + 2 * C * r := by
  have : (0 : ℝ) ≤ 2 * C * r := by positivity
  linarith

theorem sz_le_radiusTail (hc : 0 ≤ c) (r : ℕ) : 8 * sz c r ≤ radiusTail C D dim c r := by
  have h1 := sz_le_half hc r
  have h2 : (1 : ℝ) ≤ (1 + 2 * C * r) ^ (2 * dim) := one_le_pow₀ (one_le_radius C r)
  have h3 : (1 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)])
  have h4 : (8 : ℝ) ≤ 256 * (D + 1) ^ 2 * (1 + 2 * C * r) ^ (2 * dim) := by
    calc (8 : ℝ) ≤ 256 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  exact mul_le_mul h4 h1 (sz_pos c r).le (by linarith)

theorem sum_sz_le (hc : 0 ≤ c) (hθ : ∀ N, ∑ r ∈ Ico ℓ N, radiusTail C D dim c r ≤ 1 / 2) (N : ℕ) :
    8 * ∑ r ∈ Ico ℓ N, sz c r ≤ 1 / 2 := by
  rw [mul_sum]
  exact (sum_le_sum fun r _ => sz_le_radiusTail hc r).trans (hθ N)

theorem norm_wrongLetter_le (w : Word V q) (i : V) : ‖wrongLetter w i‖ ≤ 1 :=
  (wrongLetter_isProj w i).norm_le_one

theorem partialSq_isHermitian (i : V) (r : ℕ) : (partialSq G rad ls w i r).IsHermitian :=
  isHermitian_conjTranspose_mul_self _

/-- The change of the square of a row at the radius `r`. -/
theorem norm_partialSq_sub_le (h : WeakLayers dist C ℓ c G rad ls)
    (hσ : ∀ N, 8 * ∑ r ∈ Ico ℓ N, sz c r ≤ 1 / 2) (i : V) {r : ℕ} (hr : ℓ ≤ r) :
    ‖partialSq G rad ls w i (r + 1) - partialSq G rad ls w i r‖ ≤ 128 * sz c r := by
  have hA := supportedOn_wrongLetter w i
  have hA1 := norm_wrongLetter_le w i
  set X := partialRow G rad ls (r + 1) (wrongLetter w i) with hX
  set Y := partialRow G rad ls r (wrongLetter w i) with hY
  have h1 : ‖X - Y‖ ≤ 32 * sz c r := norm_partialRow_sub_le h hσ hA hA1 hr
  have h2 : ‖X‖ ≤ 2 := norm_partialRow_le h hσ hA hA1 (hr.trans (Nat.le_succ r))
  have h3 : ‖Y‖ ≤ 2 := norm_partialRow_le h hσ hA hA1 hr
  have h0 := sz_pos c r
  have e : partialSq G rad ls w i (r + 1) - partialSq G rad ls w i r =
      (X - Y)ᴴ * X + Yᴴ * (X - Y) := by
    rw [partialSq, partialSq, ← hX, ← hY, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [l2_opNorm_conjTranspose, l2_opNorm_conjTranspose]
  calc ‖X - Y‖ * ‖X‖ + ‖Y‖ * ‖X - Y‖ ≤ 32 * sz c r * 2 + 2 * (32 * sz c r) := by gcongr
    _ = _ := by ring

/-- The commutator of one partial row with the adjoint of another one. -/
def rowComm (G : E → Gate V q) (rad : E → ℕ) (ls : List (List E)) (w : Word V q) (i j : V) (r : ℕ) :
    Op V q :=
  partialRow G rad ls r (wrongLetter w i) * (partialRow G rad ls r (wrongLetter w j))ᴴ -
    (partialRow G rad ls r (wrongLetter w j))ᴴ * partialRow G rad ls r (wrongLetter w i)

omit [DecidableEq V] in
theorem disjoint_distBall (hd : IsDist dist) {a b : ℕ} (h : a + b < dist i j) :
    Disjoint (distBall dist i a) (distBall dist j b) := by
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  rw [mem_distBall] at hx hx'
  have := hd.triangle i x j
  rw [hd.comm x j] at this
  omega

/-- Only partners at distance at most `2 C r` contribute at the radius `r`, Eq. (519). -/
theorem norm_rowComm_step (hd : IsDist dist) (h : WeakLayers dist C ℓ c G rad ls)
    (hσ : ∀ N, 8 * ∑ r ∈ Ico ℓ N, sz c r ≤ 1 / 2) (i j : V) {r : ℕ} (hr : ℓ ≤ r) :
    ‖rowComm G rad ls w i j (r + 1) - rowComm G rad ls w i j r‖ ≤
      if dist i j ≤ 2 * C * r then 256 * sz c r else 0 := by
  have hA := fun i => supportedOn_wrongLetter w i
  have hA1 := norm_wrongLetter_le w
  split_ifs with hij
  · set X := partialRow G rad ls (r + 1) (wrongLetter w i) with hX
    set X' := partialRow G rad ls r (wrongLetter w i) with hX'
    set Y := partialRow G rad ls (r + 1) (wrongLetter w j) with hY
    set Y' := partialRow G rad ls r (wrongLetter w j) with hY'
    have h1 : ‖X - X'‖ ≤ 32 * sz c r := norm_partialRow_sub_le h hσ (hA i) (hA1 i) hr
    have h2 : ‖Y - Y'‖ ≤ 32 * sz c r := norm_partialRow_sub_le h hσ (hA j) (hA1 j) hr
    have h3 : ‖X'‖ ≤ 2 := norm_partialRow_le h hσ (hA i) (hA1 i) hr
    have h4 : ‖Y‖ ≤ 2 := norm_partialRow_le h hσ (hA j) (hA1 j) (hr.trans (Nat.le_succ r))
    have h0 := sz_pos c r
    have e : rowComm G rad ls w i j (r + 1) - rowComm G rad ls w i j r =
        ((X - X') * Yᴴ - Yᴴ * (X - X')) + (X' * (Y - Y')ᴴ - (Y - Y')ᴴ * X') := by
      rw [rowComm, rowComm, ← hX, ← hX', ← hY, ← hY', conjTranspose_sub]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (EvoAux.norm_commutator_le _ _)
      (EvoAux.norm_commutator_le _ _)).trans ?_)
    rw [l2_opNorm_conjTranspose, l2_opNorm_conjTranspose]
    calc 2 * ‖X - X'‖ * ‖Y‖ + 2 * ‖X'‖ * ‖Y - Y'‖
        ≤ 2 * (32 * sz c r) * 2 + 2 * 2 * (32 * sz c r) := by gcongr
      _ = _ := by ring
  · have hdis : Disjoint (distBall dist i (C * r)) (distBall dist j (C * r)) :=
      disjoint_distBall hd (by rw [← two_mul, ← mul_assoc]; exact not_le.mp hij)
    have h1 : rowComm G rad ls w i j (r + 1) = 0 := by
      rw [rowComm, ((supportedOn_partialRow hd h hr (hA i)).commute
        (supportedOn_partialRow hd h hr (hA j)).conjTranspose hdis).eq, sub_self]
    have h2 : rowComm G rad ls w i j r = 0 := by
      rw [rowComm, ((supportedOn_partialRow' hd h hr (hA i)).commute
        (supportedOn_partialRow' hd h hr (hA j)).conjTranspose hdis).eq, sub_self]
    rw [h1, h2, sub_zero, norm_zero]

/-- **Eq. (519).** The commutators of a row with the adjoints of all others add up to at most `1/2`. -/
theorem sum_norm_rowComm_le (hd : IsDist dist) (h : WeakLayers dist C ℓ c G rad ls) (hc : 0 ≤ c)
    (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim)
    (hθ : ∀ N, ∑ r ∈ Ico ℓ N, radiusTail C D dim c r ≤ 1 / 2) {N : ℕ} (hN : ℓ ≤ N) (i : V) :
    ∑ j ∈ univ.erase i, ‖rowComm G rad ls w i j N‖ ≤ 1 / 2 := by
  have hσ := sum_sz_le (C := C) (D := D) (dim := dim) hc hθ
  have h1 : ∀ j ∈ univ.erase i, ‖rowComm G rad ls w i j N‖ ≤
      ∑ r ∈ Ico ℓ N, if dist i j ≤ 2 * C * r then 256 * sz c r else 0 := fun j _ => by
    have h2 : rowComm G rad ls w i j ℓ = 0 := by
      rw [rowComm, partialRow_start h, partialRow_start h, (wrongLetter_isProj w j).adj,
        wrongLetter_comm, sub_self]
    have h3 := sum_Ico_sub (fun r => rowComm G rad ls w i j r) hN
    simp only at h3
    rw [h2, sub_zero] at h3
    rw [← h3]
    exact (norm_sum_le _ _).trans (sum_le_sum fun r hr =>
      norm_rowComm_step hd h hσ i j (mem_Ico.mp hr).1)
  refine (sum_le_sum h1).trans (le_trans ?_ (hθ N))
  rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  have h0 := sz_pos c r
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => by
    split_ifs <;> positivity).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h4 : (#(univ.filter fun j => dist i j ≤ 2 * C * r) : ℝ) ≤ D * (1 + 2 * C * r) ^ dim := by
    exact_mod_cast hball i (2 * C * r)
  have h5 := one_le_radius C r
  have h6 : (D : ℝ) * (1 + 2 * C * r) ^ dim ≤ (D + 1) ^ 2 * (1 + 2 * C * r) ^ (2 * dim) := by
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have h7 : (D : ℝ) ≤ (D + 1) ^ 2 := by nlinarith
    have h8 : (1 + 2 * (C : ℝ) * r) ^ dim ≤ (1 + 2 * C * r) ^ (2 * dim) :=
      pow_le_pow_right₀ h5 (by omega)
    exact mul_le_mul h7 h8 (by positivity) (by positivity)
  calc _ ≤ (D + 1) ^ 2 * (1 + 2 * (C : ℝ) * r) ^ (2 * dim) *
        (256 * Real.exp (-(c / 2 * (r * Real.log r)))) :=
        mul_le_mul (h4.trans h6) (by linarith [sz_le_half hc r]) (by positivity) (by positivity)
    _ = _ := by rw [radiusTail]; ring

/-- **Eq. (518).** The weighted sum at a site is at most `2`, for every family of operators with the norms
of the terms: at most `1` for `(i, 0)` and at most `128 e^{-c r log r}` for `(i, r)`. -/
theorem weight_le (hd : IsDist dist) (hc : 0 ≤ c) (hℓ : 1 ≤ ℓ)
    (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim)
    (hθ : ∀ N, ∑ r ∈ Ico ℓ N, radiusTail C D dim c r ≤ 1 / 2)
    (hμ : 4 * C * μ ≤ c * Real.log ℓ) {v : V × ℕ → Op V q} (hv0 : ∀ i, ‖v (i, 0)‖ ≤ 1)
    (hv : ∀ i r, ℓ ≤ r → ‖v (i, r)‖ ≤ 128 * sz c r) (N : ℕ) (y : V) :
    ∑ a ∈ rowIndex V ℓ N with y ∈ rowSupp dist C a, (#(rowSupp dist C a) : ℝ) *
      ‖v a‖ * Real.exp (μ * rowDiam C a) ≤ 2 := by
  have h0 : (0 : ℕ) ∉ Ico ℓ N := fun h => by have := (mem_Ico.mp h).1; omega
  rw [rowIndex, sum_filter, sum_product_right, sum_insert h0]
  have h1 : ∑ i : V, (if y ∈ rowSupp dist C (i, 0) then (#(rowSupp dist C (i, 0)) : ℝ) *
      ‖v (i, 0)‖ * Real.exp (μ * rowDiam C (i, 0)) else 0) ≤ 1 := by
    simp only [rowSupp, rowDiam, if_true, mem_singleton, sum_ite_eq, mem_univ, card_singleton]
    simpa using hv0 y
  have h2 : ∀ r ∈ Ico ℓ N, ∑ i : V, (if y ∈ rowSupp dist C (i, r) then (#(rowSupp dist C (i, r)) : ℝ) *
      ‖v (i, r)‖ * Real.exp (μ * rowDiam C (i, r)) else 0) ≤
        radiusTail C D dim c r := fun r hr => by
    have hrℓ := (mem_Ico.mp hr).1
    have hr0 : r ≠ 0 := by omega
    have hs := sz_pos c r
    simp only [rowSupp, rowDiam, if_neg hr0]
    have h5 := one_le_radius C r
    have hC0 : (0 : ℝ) ≤ C * r := by positivity
    have hcard : ∀ x, (#(distBall dist x (C * r)) : ℝ) ≤ (D + 1) * (1 + 2 * C * r) ^ dim := fun x => by
      have h3 : (#(distBall dist x (C * r)) : ℝ) ≤ D * (1 + C * r) ^ dim := by
        exact_mod_cast hball x (C * r)
      refine h3.trans (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (by positivity) (by positivity))
    have hexp : sz c r * Real.exp (μ * (2 * C * r)) ≤ Real.exp (-(c / 2 * (r * Real.log r))) := by
      rw [sz, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h6 : Real.log ℓ ≤ Real.log r :=
        Real.log_le_log (by exact_mod_cast hℓ) (by exact_mod_cast hrℓ)
      have h7 : 4 * C * μ * r ≤ c * Real.log r * r :=
        mul_le_mul_of_nonneg_right (hμ.trans (mul_le_mul_of_nonneg_left h6 hc)) (Nat.cast_nonneg r)
      nlinarith
    have hterm : ∀ i : V, (#(distBall dist i (C * r)) : ℝ) * ‖v (i, r)‖ *
        Real.exp (μ * (2 * C * r)) ≤
          (D + 1) * (1 + 2 * C * r) ^ dim * (128 * Real.exp (-(c / 2 * (r * Real.log r)))) := fun i => by
      calc _ ≤ (D + 1) * (1 + 2 * (C : ℝ) * r) ^ dim * (128 * sz c r) * Real.exp (μ * (2 * C * r)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hcard i) (hv i r hrℓ)
              (norm_nonneg _) (by positivity)) (Real.exp_pos _).le
        _ = (D + 1) * (1 + 2 * (C : ℝ) * r) ^ dim * (128 * (sz c r * Real.exp (μ * (2 * C * r)))) := by
            ring
        _ ≤ _ := by gcongr
    rw [← sum_filter]
    refine (sum_le_card_nsmul _ _ _ fun i _ => hterm i).trans ?_
    have hset : (univ.filter fun i => y ∈ distBall dist i (C * r)) = distBall dist y (C * r) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_distBall, hd.comm i y]
    rw [hset, nsmul_eq_mul]
    calc _ ≤ (D + 1) * (1 + 2 * (C : ℝ) * r) ^ dim * ((D + 1) * (1 + 2 * C * r) ^ dim *
          (128 * Real.exp (-(c / 2 * (r * Real.log r))))) :=
          mul_le_mul_of_nonneg_right (hcard y) (by positivity)
      _ = 128 * (D + 1) ^ 2 * (1 + 2 * C * r) ^ (2 * dim) *
            Real.exp (-(c / 2 * (r * Real.log r))) := by rw [two_mul dim, pow_add]; ring
      _ ≤ _ := by
          rw [radiusTail]
          gcongr
          norm_num
  have h3 := (sum_le_sum h2).trans (hθ N)
  linarith

end Sums

end LocalProjection

/-! ### Lemma 37 for layers of weak gates -/

section Rows
open LocalProjection
variable {V E : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The row `q_i = F Q_i F⁻¹` of Eq. (517) for the ordered product `F = gprod l`. -/
def gateRow (l : List (Gate V q)) (w : Word V q) (i : V) : Op V q :=
  gprod l * wrongLetter w i * ginv l

/-- The rows annihilate exactly the multiples of `F |w⟩`, Eq. (516). -/
theorem gateRow_kernel (l : List (Gate V q)) (w : Word V q) {v : Word V q → ℂ} :
    (∀ i, gateRow l w i *ᵥ v = 0) ↔ ∃ c : ℂ, v = c • (gprod l *ᵥ Pi.single w 1) :=
  conj_wrongLetter_kernel w (gprod_mul_ginv l) (ginv_mul_gprod l)

theorem gateRow_mul_self (l : List (Gate V q)) (w : Word V q) (i : V) :
    gateRow l w i * gateRow l w i = gateRow l w i := by
  simp only [gateRow, mul_assoc, ginv_mul_gprod_mul]
  rw [← mul_assoc (wrongLetter w i), (wrongLetter_isProj w i).sq]

theorem gateRow_comm (l : List (Gate V q)) (w : Word V q) (i j : V) :
    gateRow l w i * gateRow l w j = gateRow l w j * gateRow l w i := by
  simp only [gateRow, mul_assoc, ginv_mul_gprod_mul]
  rw [← mul_assoc (wrongLetter w i), wrongLetter_comm, mul_assoc]

/-- The range of `P_J` consists of the vectors whose preimages under `F` have the right letters on `J`. -/
theorem rowProj_gateRow_mulVec_eq_self_iff {l : List (Gate V q)} {w : Word V q} {J : Finset V}
    {v : Word V q → ℂ} : rowProj (gateRow l w) J *ᵥ v = v ↔
      ∀ i ∈ J, wrongLetter w i *ᵥ (ginv l *ᵥ v) = 0 := by
  rw [rowProj_mulVec_eq_self_iff]
  refine forall₂_congr fun i _ => ?_
  rw [gateRow, ← mulVec_mulVec, ← mulVec_mulVec]
  refine ⟨fun h => ?_, fun h => by rw [h, mulVec_zero]⟩
  have := congrArg (ginv l *ᵥ ·) h
  simpa only [mulVec_mulVec, ← Matrix.mul_assoc, ginv_mul_gprod, Matrix.one_mul, mulVec_zero] using this

/-- **Eq. (546).** Only the gates in the cone of `J` act on the rows at the sites `J`. -/
theorem rowProj_gateRow_eq_hit (l : List (Gate V q)) (w : Word V q) (J : Finset V) :
    rowProj (gateRow l w) J = rowProj (gateRow (hit l.reverse J).reverse w) J := by
  refine (rowProj_isProj _ J).eq_rowProj fun v => rowProj_mulVec_eq_self_iff.trans
    (forall₂_congr fun i hi => ?_)
  rw [gateRow, gateRow, conj_eq_hit_reverse l ((supportedOn_wrongLetter w i).mono
    (singleton_subset_iff.mpr hi))]

variable {dist : V → V → ℕ} {C ℓ D dim : ℕ} {c μ : ℝ} {G : E → Gate V q} {rad : E → ℕ}
  {ls : List (List E)}

/-- A sum over the terms of one row. -/
theorem LocalProjection.sum_rowIndex {M : Type*} [AddCommMonoid M] (f : V × ℕ → M) (ℓ N : ℕ) (i : V) :
    ∑ a ∈ rowIndex V ℓ N with a.1 = i, f a = ∑ r ∈ insert 0 (Ico ℓ N), f (i, r) := by
  rw [rowIndex, sum_filter, sum_product, sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

omit [DecidableEq V] in
theorem LocalProjection.mem_rowIndex {ℓ N : ℕ} {a : V × ℕ} (ha : a ∈ rowIndex V ℓ N) :
    a.2 = 0 ∨ ℓ ≤ a.2 := by
  rcases mem_insert.mp (mem_product.mp ha).2 with h | h
  exacts [Or.inl h, Or.inr (mem_Ico.mp h).1]

/-- Telescoping over the radii. -/
theorem LocalProjection.sum_telescope {M : Type*} [AddCommGroup M] {ℓ N : ℕ} (hℓ : 1 ≤ ℓ) (hN : ℓ ≤ N)
    {f : V × ℕ → M} {g : ℕ → M} {i : V} (h0 : f (i, 0) = g ℓ)
    (h : ∀ r, r ≠ 0 → f (i, r) = g (r + 1) - g r) :
    ∑ a ∈ rowIndex V ℓ N with a.1 = i, f a = g N := by
  have h1 : (0 : ℕ) ∉ Ico ℓ N := fun h => by have := (mem_Ico.mp h).1; omega
  rw [sum_rowIndex, sum_insert h1, h0]
  have h2 : ∑ r ∈ Ico ℓ N, f (i, r) = g N - g ℓ := by
    rw [← sum_Ico_sub g hN]
    exact sum_congr rfl fun r hr => h r fun h => h1 (h ▸ hr)
  rw [h2]
  abel

omit [DecidableEq V] in
theorem LocalProjection.anchor_mem_rowSupp (hd : IsDist dist) (a : V × ℕ) : a.1 ∈ rowSupp dist C a := by
  unfold rowSupp
  split_ifs
  · exact mem_singleton_self _
  · rw [mem_distBall, hd.self]; exact Nat.zero_le _

omit [DecidableEq V] in
theorem LocalProjection.dist_le_rowDiam (hd : IsDist dist) (a : V × ℕ) :
    ∀ x ∈ rowSupp dist C a, ∀ y ∈ rowSupp dist C a, (dist x y : ℝ) ≤ rowDiam C a := by
  intro x hx y hy
  unfold rowSupp at hx hy
  unfold rowDiam
  split_ifs at hx hy with h0
  · rw [mem_singleton.mp hx, mem_singleton.mp hy, hd.self, h0]
    simp
  · rw [mem_distBall] at hx hy
    have h1 := hd.triangle x a.1 y
    rw [hd.comm x a.1] at h1
    have h2 : dist x y ≤ 2 * C * a.2 := by
      calc dist x y ≤ C * a.2 + C * a.2 := h1.trans (add_le_add hx hy)
        _ = _ := by ring
    exact_mod_cast h2

theorem LocalProjection.gateRow_eq_partialRow {N : ℕ} (hrad : ∀ e ∈ ls.flatten, rad e < N)
    (w : Word V q) (i : V) :
    gateRow (ls.flatten.map G) w i = partialRow G rad ls N (wrongLetter w i) :=
  (partialRow_eq_full hrad _).symm

/-- **Lemma 37, locality of the rows.** The row `q_i = F Q_i F⁻¹` is the sum of the projection `Q_i` and of
terms on the balls of radius `C r` about `i`, `ℓ ≤ r < N`, with the weighted bound (518). -/
theorem WeakLayers.row_decomposition (h : WeakLayers dist C ℓ c G rad ls) (hd : IsDist dist) (hc : 0 ≤ c)
    (hℓ : 1 ≤ ℓ) (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim)
    (hθ : ∀ N, ∑ r ∈ Ico ℓ N, radiusTail C D dim c r ≤ 1 / 2) (hμ : 4 * C * μ ≤ c * Real.log ℓ)
    (w : Word V q) {N : ℕ} (hN : ℓ ≤ N) (hrad : ∀ e ∈ ls.flatten, rad e < N) :
    (∀ i, gateRow (ls.flatten.map G) w i = ∑ a ∈ rowIndex V ℓ N with a.1 = i, rowPart G rad ls w a) ∧
    (∀ a ∈ rowIndex V ℓ N, SupportedOn (rowSupp dist C a) (rowPart G rad ls w a)) ∧
    ∀ y, ∑ a ∈ rowIndex V ℓ N with y ∈ rowSupp dist C a, (#(rowSupp dist C a) : ℝ) *
      ‖rowPart G rad ls w a‖ * Real.exp (μ * rowDiam C a) ≤ 2 := by
  have hσ := sum_sz_le (C := C) (D := D) (dim := dim) hc hθ
  refine ⟨fun i => ?_, fun a ha => ?_, weight_le hd hc hℓ hball hθ hμ (fun i => ?_) (fun i r hr => ?_) N⟩
  · rw [gateRow_eq_partialRow hrad]
    refine (sum_telescope hℓ hN (g := fun r => partialRow G rad ls r (wrongLetter w i)) ?_
      fun r hr => ?_).symm
    · simp only [rowPart, if_true, partialRow_start h]
    · simp only [rowPart, if_neg hr]
  · unfold rowPart rowSupp
    split_ifs with h0
    · exact supportedOn_wrongLetter w a.1
    · have hr := (mem_rowIndex ha).resolve_left h0
      exact (supportedOn_partialRow hd h hr (supportedOn_wrongLetter w a.1)).sub
        (supportedOn_partialRow' hd h hr (supportedOn_wrongLetter w a.1))
  · simpa only [rowPart, if_true] using norm_wrongLetter_le w i
  · have hr0 : r ≠ 0 := by omega
    simp only [rowPart, if_neg hr0]
    refine (norm_partialRow_sub_le h hσ (supportedOn_wrongLetter w i) (norm_wrongLetter_le w i) hr).trans ?_
    linarith [sz_pos c r]

/-- **Lemma 37.** Let `F` be the ordered product of layers of weak gates with radii at least `ℓ`, and let
the balls have at most `D (1 + r)^dim` points. If `ℓ` is so large that the series `radiusTail` beyond `ℓ`
is at most `1/2`, the rows `q_i = F Q_i F⁻¹` satisfy all hypotheses of Lemma 38 with `C₁ = 2`, for every rate
`μ ≤ c log ℓ / (4 C)`:
* the bound (519), with the sum over `j ≠ i` at most `1/2`, hence the gap `1/2` of every `H_J`;
* the decomposition of `q_i† q_i` into the projection `Q_i` and terms on the balls of radius `C r` about the
  site `i`, with the weighted bound (518). -/
theorem WeakLayers.localRows (h : WeakLayers dist C ℓ c G rad ls) (hd : IsDist dist) (hc : 0 ≤ c)
    (hℓ : 1 ≤ ℓ) (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim)
    (hθ : ∀ N, ∑ r ∈ Ico ℓ N, radiusTail C D dim c r ≤ 1 / 2) (hμ : 4 * C * μ ≤ c * Real.log ℓ)
    (w : Word V q) {N : ℕ} (hN : ℓ ≤ N) (hrad : ∀ e ∈ ls.flatten, rad e < N) :
    LocalRows dist μ 2 (gateRow (ls.flatten.map G) w) (rowIndex V ℓ N) Prod.fst (rowTerm G rad ls w)
      (rowSupp dist C) (rowDiam C) := by
  have hσ := sum_sz_le (C := C) (D := D) (dim := dim) hc hθ
  refine ⟨gateRow_mul_self _ w, gateRow_comm _ w, fun i => ?_, fun a _ => ?_, fun a ha => ?_,
    fun i => ?_, fun a _ => dist_le_rowDiam hd a,
    weight_le hd hc hℓ hball hθ hμ (fun i => ?_) (fun i r hr => ?_) N⟩
  · simp only [gateRow_eq_partialRow hrad]
    exact sum_norm_rowComm_le hd h hc hball hθ hN i
  · unfold rowTerm
    split_ifs
    exacts [(wrongLetter_isProj w a.1).adj, (partialSq_isHermitian _ _).sub (partialSq_isHermitian _ _)]
  · unfold rowTerm rowSupp
    split_ifs with h0
    · exact supportedOn_wrongLetter w a.1
    · have hr := (mem_rowIndex ha).resolve_left h0
      have h1 := supportedOn_partialRow hd h hr (supportedOn_wrongLetter w a.1)
      have h2 := supportedOn_partialRow' hd h hr (supportedOn_wrongLetter w a.1)
      exact (h1.conjTranspose.mul h1).sub (h2.conjTranspose.mul h2)
  · rw [gateRow_eq_partialRow hrad]
    refine (sum_telescope hℓ hN (g := fun r => partialSq G rad ls w i r) ?_ fun r hr => ?_).symm
    · simp only [rowTerm, if_true, partialSq, partialRow_start h, (wrongLetter_isProj w i).adj,
        (wrongLetter_isProj w i).sq]
    · simp only [rowTerm, if_neg hr]
  · simpa only [rowTerm, if_true] using norm_wrongLetter_le w i
  · have hr0 : r ≠ 0 := by omega
    simp only [rowTerm, if_neg hr0]
    exact norm_partialSq_sub_le h hσ i hr

end Rows

/-! ### Large lengths -/

namespace LocalProjection

theorem exp_neg_natCast_le (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (1 / 2) ^ k := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  rw [show -(k : ℝ) = k * (-1) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h1 k

/-- The series over the radii is small beyond a large radius. -/
theorem exists_radiusTail_le (C D dim : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ ℓ, ℓ₀ ≤ ℓ → ∀ N, ∑ r ∈ Ico ℓ N, radiusTail C D dim c r ≤ 1 / 2 := by
  set K : ℝ := 256 * (D + 1) ^ 2 * (1 + 2 * C) ^ (2 * dim) with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 : Filter.Tendsto (fun r : ℕ => K * ((r : ℝ) ^ (2 * dim) * Real.exp (-(r : ℝ))))
      Filter.atTop (nhds 0) := by
    have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * dim)).comp
      tendsto_natCast_atTop_atTop).const_mul K
    simpa using this
  have h2 : Filter.Tendsto (fun r : ℕ => c / 2 * Real.log r) Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  obtain ⟨r₁, hr₁⟩ := Filter.eventually_atTop.mp
    ((h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)).and (h2.eventually_ge_atTop 2))
  refine ⟨max r₁ 1, le_max_right _ _, fun ℓ hℓ N => ?_⟩
  have h3 : ∀ r ∈ Ico ℓ N, radiusTail C D dim c r ≤ 1 / 4 * (1 / 2) ^ r := fun r hr => by
    have hrℓ := (mem_Ico.mp hr).1
    have hr1 : 1 ≤ r := (le_max_right r₁ 1).trans (hℓ.trans hrℓ)
    obtain ⟨h4, h5⟩ := hr₁ r ((le_max_left r₁ 1).trans (hℓ.trans hrℓ))
    have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have h6 : (1 + 2 * (C : ℝ) * r) ^ (2 * dim) ≤ (1 + 2 * C) ^ (2 * dim) * (r : ℝ) ^ (2 * dim) := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have : (0 : ℝ) ≤ C := Nat.cast_nonneg C
      nlinarith
    have h7 : Real.exp (-(c / 2 * (r * Real.log r))) ≤ Real.exp (-(r : ℝ)) * Real.exp (-(r : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
      nlinarith
    calc radiusTail C D dim c r
        ≤ 256 * (D + 1) ^ 2 * ((1 + 2 * C) ^ (2 * dim) * (r : ℝ) ^ (2 * dim)) *
            (Real.exp (-(r : ℝ)) * Real.exp (-(r : ℝ))) := by rw [radiusTail]; gcongr
      _ = K * ((r : ℝ) ^ (2 * dim) * Real.exp (-(r : ℝ))) * Real.exp (-(r : ℝ)) := by rw [hK]; ring
      _ ≤ 1 / 4 * (1 / 2) ^ r := mul_le_mul h4 (exp_neg_natCast_le r) (Real.exp_pos _).le (by norm_num)
  refine (sum_le_sum h3).trans ?_
  rw [← mul_sum]
  have h8 : ∑ r ∈ Ico ℓ N, (1 / 2 : ℝ) ^ r ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (fun r hr => mem_range.mpr (mem_Ico.mp hr).2)
      fun r _ _ => by positivity).trans (sum_geometric_two_le N)
  linarith

/-- On a lattice with polynomial growth the exponential weights are summable, uniformly in the size. -/
theorem sum_exp_dist_le {V : Type*} [Fintype V] {dist : V → V → ℕ} {D dim : ℕ}
    (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) {ν : ℝ} (hν : dim + 1 ≤ ν) (x : V) :
    ∑ i, Real.exp (-(ν * dist x i)) ≤ 2 * D := by
  classical
  set M := univ.sup (dist x) + 1 with hM
  rw [← sum_fiberwise_of_maps_to (t := range M) (g := dist x)
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := dist x) (mem_univ i)))]
  have h1 : ∀ k ∈ range M, ∑ i with dist x i = k, Real.exp (-(ν * dist x i)) ≤ D * (1 / 2) ^ k :=
    fun k _ => by
      have h2 : ∑ i with dist x i = k, Real.exp (-(ν * dist x i)) =
          #(univ.filter fun i => dist x i = k) * Real.exp (-(ν * k)) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      have h3 : (#(univ.filter fun i => dist x i = k) : ℝ) ≤ D * (1 + k) ^ dim := by
        have h5 : #(univ.filter fun i => dist x i = k) ≤ #(distBall dist x k) :=
          card_le_card fun i hi => mem_distBall.mpr (le_of_eq (mem_filter.mp hi).2)
        exact_mod_cast h5.trans (hball x k)
      have h4 : (1 + (k : ℝ)) ^ dim ≤ Real.exp (dim * k) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) _
      rw [h2]
      calc (#(univ.filter fun i => dist x i = k) : ℝ) * Real.exp (-(ν * k))
          ≤ D * Real.exp (dim * k) * Real.exp (-(ν * k)) := by
            refine mul_le_mul_of_nonneg_right (h3.trans ?_) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg D)
        _ ≤ D * Real.exp (-(k : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg D)
            have := mul_le_mul_of_nonneg_right hν (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_neg_natCast_le k) (Nat.cast_nonneg D)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_geometric_two_le M) (Nat.cast_nonneg D)

end LocalProjection

/-! ### Lemmas 37 and 38 for large lengths -/

/-- The rate `μ = c₁ log ℓ` of Lemma 37 with `c₁ = c / (4 C)`. -/
def rowRate (C : ℕ) (c : ℝ) (ℓ : ℕ) : ℝ := c / (4 * C) * Real.log ℓ

theorem rowRate_nonneg (C : ℕ) {c : ℝ} (hc : 0 ≤ c) (ℓ : ℕ) : 0 ≤ rowRate C c ℓ :=
  mul_nonneg (by positivity) (Real.log_natCast_nonneg ℓ)

/-- **Lemma 37.** The constants `c`, `C` of the list and `D`, `dim` of the lattice determine a length `ℓ₀`.
For layers of weak gates with radii at least `ℓ ≥ ℓ₀` the rows `q_i = F Q_i F⁻¹` satisfy the hypotheses of
Lemma 38 with the rate `μ = (c / 4 C) log ℓ` and the absolute constant `C₁ = 2`: the commutator sums (519)
are at most `1/2`, and the squares `q_i† q_i` decompose into terms on balls about `i` with (518). -/
theorem exists_localRows (C D dim : ℕ) {c : ℝ} (hc : 0 < c) : ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧
    ∀ {V E : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {ℓ : ℕ} {G : E → Gate V q}
      {rad : E → ℕ} {ls : List (List E)}, ℓ₀ ≤ ℓ → IsDist dist →
      (∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) → WeakLayers dist C ℓ c G rad ls →
      ∀ w : Word V q, ∃ N : ℕ, LocalRows dist (rowRate C c ℓ) 2 (gateRow (ls.flatten.map G) w)
        (LocalProjection.rowIndex V ℓ N) Prod.fst (LocalProjection.rowTerm G rad ls w)
        (LocalProjection.rowSupp dist C) (LocalProjection.rowDiam C) := by
  obtain ⟨ℓ₀, h1, h2⟩ := LocalProjection.exists_radiusTail_le C D dim hc
  refine ⟨ℓ₀, h1, fun {V E} _ _ {q dist ℓ G rad ls} hℓ hd hball h w => ?_⟩
  obtain ⟨N, hN, hrad⟩ := LocalProjection.exists_radius_bound rad ls.flatten ℓ
  refine ⟨N, h.localRows hd hc.le (h1.trans hℓ) hball (h2 ℓ hℓ) ?_ w hN hrad⟩
  rw [rowRate]
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simpa using mul_nonneg hc.le (Real.log_natCast_nonneg ℓ)
  · have : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
    refine le_of_eq ?_
    field_simp

/-- **Lemma 38 for lists of gates.** Under the hypotheses of Lemma 37 let `ψ` be a unit vector in the
direction of `F |w⟩`, and let `A` be a contraction on `X`. Keep the rows at the sites `J`. If all other
sites have distance at least `l` from `X`, then
`‖(P_J - |ψ⟩⟨ψ|) A ψ‖ ≤ (2 + 16 D |X|) e^{-c₂ l log ℓ}` with `c₂ = c / (1600 C)`.
The bound does not depend on the number of sites. The supports of the omitted rows may come close to `X`,
since only the sites `i` themselves have to be far away. -/
theorem exists_line_projection (C D dim : ℕ) (hC : 1 ≤ C) {c : ℝ} (hc : 0 < c) : ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧
    ∀ {V E : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {ℓ : ℕ} {G : E → Gate V q}
      {rad : E → ℕ} {ls : List (List E)}, ℓ₀ ≤ ℓ → IsDist dist →
      (∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) → WeakLayers dist C ℓ c G rad ls →
      ∀ (w : Word V q) {ψ : Word V q → ℂ}, vnorm ψ = 1 →
        (∃ a : ℂ, ψ = a • (gprod (ls.flatten.map G) *ᵥ Pi.single w 1)) →
      ∀ (J X : Finset V) {A : Op V q} {l : ℕ}, SupportedOn X A → ‖A‖ ≤ 1 →
        (∀ i ∉ J, ∀ x ∈ X, l ≤ dist x i) →
        vnorm ((rowProj (gateRow (ls.flatten.map G) w) J - ket ψ) *ᵥ (A *ᵥ ψ)) ≤
          (2 + 16 * D * #X) * Real.exp (-(c / (1600 * C) * (l * Real.log ℓ))) := by
  obtain ⟨ℓ₀, h1, h2⟩ := exists_localRows C D dim hc
  refine ⟨max ℓ₀ ⌈Real.exp (8 * C * (dim + 1) / c)⌉₊, h1.trans (le_max_left _ _),
    fun {V E} _ _ {q dist ℓ G rad ls} hℓ hd hball h w {ψ} hψ1 hψ J X {A l} hA hA1 hl => ?_⟩
  obtain ⟨N, hrows⟩ := h2 ((le_max_left _ _).trans hℓ) hd hball h w
  obtain ⟨a, ha⟩ := hψ
  have hψ0 : ∀ i, gateRow (ls.flatten.map G) w i *ᵥ ψ = 0 := (gateRow_kernel _ w).mpr ⟨a, ha⟩
  have ha0 : a ≠ 0 := fun h0 => by
    rw [ha, h0, zero_smul, vnorm_zero] at hψ1
    exact zero_ne_one hψ1
  have hspan : ∀ u, (∀ i, gateRow (ls.flatten.map G) w i *ᵥ u = 0) → ∃ b : ℂ, u = b • ψ :=
    fun u hu => by
      obtain ⟨b, hb⟩ := (gateRow_kernel _ w).mp hu
      exact ⟨b * a⁻¹, by rw [ha, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one, hb]⟩
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  -- the rate exceeds the growth of the lattice
  have hlog : 8 * C * (dim + 1) / c ≤ Real.log ℓ := by
    have h3 : Real.exp (8 * C * (dim + 1) / c) ≤ ℓ :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hℓ)
    rwa [Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h3)]
  have hrate : (dim : ℝ) + 1 ≤ rowRate C c ℓ / 2 := by
    rw [rowRate]
    rw [div_le_iff₀ hc] at hlog
    rw [show c / (4 * C) * Real.log ℓ / 2 = Real.log ℓ * c / (8 * C) by field_simp; ring,
      le_div_iff₀ (by positivity)]
    linarith
  refine (hrows.vnorm_rowProj_sub_ket_le_of_growth hd (rowRate_nonneg C hc.le ℓ) hψ1 hψ0 hspan hA hA1 J
    (anc := id) (fun a _ => LocalProjection.anchor_mem_rowSupp hd a) hl
    (fun x _ => LocalProjection.sum_exp_dist_le hball hrate x)).trans_eq ?_
  congr 1
  · ring
  · congr 2
    rw [rowRate]
    field_simp
    ring

/-! ### The unitary frame -/

section Frame
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

theorem gateRow_append {us l : List (Gate V q)} (w : Word V q) (i : V) :
    gateRow (us ++ l) w i = gprod us * gateRow l w i * ginv us := by
  simp only [gateRow, gprod_append, ginv_append, mul_assoc]

/-- **Physical coordinates.** A unitary frame `us` in front of the list conjugates the projection and the
line. The operator `A` is replaced by its conjugate, supported on the cone of `X` in the frame. -/
theorem vnorm_rowProj_frame {us l : List (Gate V q)} (hus : ∀ g ∈ us, g.IsUnitary) (w : Word V q)
    (J : Finset V) (A : Op V q) (ψ : Word V q → ℂ) :
    vnorm ((rowProj (gateRow (us ++ l) w) J - ket (gprod us *ᵥ ψ)) *ᵥ (A *ᵥ (gprod us *ᵥ ψ))) =
      vnorm ((rowProj (gateRow l w) J - ket ψ) *ᵥ ((ginv us * A * gprod us) *ᵥ ψ)) := by
  have hU := gprod_mem_unitary hus
  have hi := ginv_eq_conjTranspose hus
  have h1 : rowProj (gateRow (us ++ l) w) J = gprod us * rowProj (gateRow l w) J * ginv us := by
    rw [hi, ← rowProj_unitary_conj hU]
    congr 1
    funext i
    rw [gateRow_append, hi]
  have h2 : ket (gprod us *ᵥ ψ) = gprod us * ket ψ * ginv us := by rw [hi, mul_ket_mul]
  have h3 : (rowProj (gateRow (us ++ l) w) J - ket (gprod us *ᵥ ψ)) *ᵥ (A *ᵥ (gprod us *ᵥ ψ)) =
      gprod us *ᵥ ((rowProj (gateRow l w) J - ket ψ) *ᵥ ((ginv us * A * gprod us) *ᵥ ψ)) := by
    rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [h3, vnorm_unitary_mulVec hU]

end Frame

/-- **Lemma 38 in physical coordinates.** The preparation is `U₀ F` with a product `U₀ = gprod us` of
unitary gates on the left, as in Section 20.2. The distances are measured from the cone of `X` in the
unitary frame. -/
theorem exists_line_projection_frame (C D dim : ℕ) (hC : 1 ≤ C) {c : ℝ} (hc : 0 < c) :
    ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧
    ∀ {V E : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {ℓ : ℕ} {G : E → Gate V q}
      {rad : E → ℕ} {ls : List (List E)} {us : List (Gate V q)}, ℓ₀ ≤ ℓ → IsDist dist →
      (∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) → WeakLayers dist C ℓ c G rad ls →
      (∀ g ∈ us, g.IsUnitary) →
      ∀ (w : Word V q) {ψ : Word V q → ℂ}, vnorm ψ = 1 →
        (∃ a : ℂ, ψ = a • (gprod (us ++ ls.flatten.map G) *ᵥ Pi.single w 1)) →
      ∀ (J X : Finset V) {A : Op V q} {l : ℕ}, SupportedOn X A → ‖A‖ ≤ 1 →
        (∀ i ∉ J, ∀ x ∈ cone us X, l ≤ dist x i) →
        vnorm ((rowProj (gateRow (us ++ ls.flatten.map G) w) J - ket ψ) *ᵥ (A *ᵥ ψ)) ≤
          (2 + 16 * D * #(cone us X)) * Real.exp (-(c / (1600 * C) * (l * Real.log ℓ))) := by
  obtain ⟨ℓ₀, h1, h2⟩ := exists_line_projection C D dim hC hc
  refine ⟨ℓ₀, h1, fun {V E} _ _ {q dist ℓ G rad ls us} hℓ hd hball h hus w {ψ} hψ1 hψ J X {A l}
    hA hA1 hl => ?_⟩
  obtain ⟨a, ha⟩ := hψ
  have hU := gprod_mem_unitary hus
  -- the vector in the coordinates without the frame
  have h3 : ψ = gprod us *ᵥ (ginv us *ᵥ ψ) := by rw [mulVec_mulVec, gprod_mul_ginv, one_mulVec]
  have h4 : ginv us *ᵥ ψ = a • (gprod (ls.flatten.map G) *ᵥ Pi.single w 1) := by
    rw [ha, mulVec_smul, gprod_append, ← mulVec_mulVec, mulVec_mulVec _ (ginv us), ginv_mul_gprod,
      one_mulVec]
  have h5 : vnorm (ginv us *ᵥ ψ) = 1 := by rw [vnorm_unitary_mulVec (ginv_mem_unitary hus), hψ1]
  rw [h3, vnorm_rowProj_frame hus]
  refine h2 hℓ hd hball h w h5 ⟨a, h4⟩ J (cone us X) (supportedOn_conj us hA) ?_ hl
  rwa [norm_conj_of_isUnitary hus]

/-! ### Ways to verify the hypotheses on the list -/

namespace LocalProjection

section Mono
variable {V E : Type*} [DecidableEq V] {S : E → Finset V}

theorem layerReached_mono {ls' ls : List (List E)} (h : List.Forall₂ List.Sublist ls' ls)
    {Z' Z : Finset V} (hZ : Z' ⊆ Z) :
    (layerReached S (fun _ => False) ls' Z').flatten.Sublist
      (layerReached S (fun _ => False) ls Z).flatten := by
  induction h generalizing Z' Z with
  | nil => exact .refl _
  | @cons l' l ls' ls h _ ih =>
    rw [layerReached, layerReached, List.flatten_cons, List.flatten_cons]
    have h1 : (l'.filter fun i => decide (False ∨ ¬ Disjoint (S i) Z')).Sublist
        (l.filter fun i => decide (False ∨ ¬ Disjoint (S i) Z)) :=
      (h.filter _).trans (List.monotone_filter_right _ fun i hi => by
        simp only [false_or, decide_eq_true_eq] at hi ⊢
        exact fun hd => hi (disjoint_of_subset_right hZ hd))
    exact h1.append (ih (union_subset_union hZ (suppUnion_mono h1.subset)))

/-- **Cones of layers with bounded diameters.** If the supports in the layers have diameters at most `ds`,
the supports reached from `Z` stay within the sum of the diameters. -/
theorem exists_dist_le_of_layerReached {dist : V → V → ℕ} (hd : IsDist dist) {ls : List (List E)}
    {ds : List ℕ} (h : List.Forall₂ (fun l d => ∀ e ∈ l, ∀ x ∈ S e, ∀ y ∈ S e, dist x y ≤ d) ls ds)
    {Z : Finset V} {e : E} (he : e ∈ (layerReached S (fun _ => False) ls Z).flatten) {y : V}
    (hy : y ∈ S e) : ∃ z ∈ Z, dist z y ≤ ds.sum := by
  induction h generalizing Z with
  | nil => simp [layerReached] at he
  | @cons l d ls ds h _ ih =>
    rw [layerReached, List.flatten_cons, List.mem_append] at he
    have hfirst : ∀ e' ∈ l.filter (fun i => decide (False ∨ ¬ Disjoint (S i) Z)), ∀ y ∈ S e',
        ∃ z ∈ Z, dist z y ≤ d := fun e' he' y hy => by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp he'
      obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp (by simpa using h2)
      exact ⟨z, hz2, h e' h1 z hz1 y hy⟩
    rw [List.sum_cons]
    rcases he with he | he
    · obtain ⟨z, hz, h1⟩ := hfirst e he y hy
      exact ⟨z, hz, h1.trans (Nat.le_add_right _ _)⟩
    · obtain ⟨z', hz', h1⟩ := ih he
      rcases mem_union.mp hz' with hz' | hz'
      · exact ⟨z', hz', h1.trans (Nat.le_add_left _ _)⟩
      · obtain ⟨e', he', hz'⟩ := mem_suppUnion.mp hz'
        obtain ⟨z, hz, h2⟩ := hfirst e' he' z' hz'
        exact ⟨z, hz, (hd.triangle z z' y).trans (add_le_add h2 h1)⟩

end Mono

end LocalProjection

section Constructors
variable {V E : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {C ℓ : ℕ} {c : ℝ}
  {G : E → Gate V q} {rad : E → ℕ} {ls : List (List E)}

/-- The condition `behind_le` holds if the radii do not increase along the list. The last gate acts first, so
the lengths increase in the order of the action, as in Eq. (10). -/
theorem WeakLayers.behind_of_sorted (h : ls.flatten.Pairwise fun e e' => rad e' ≤ rad e) :
    ∀ l₁ e l₂, ls.flatten = l₁ ++ e :: l₂ → ∀ x, ((l₁.filter fun e' => decide (rad e' < rad e ∧
      ¬ Disjoint (G e').supp (distBall dist x (C * rad e)))).map fun e' => (G e').size).sum ≤ 1 := by
  intro l₁ e l₂ hl x
  rw [hl, List.pairwise_append] at h
  have h1 : l₁.filter (fun e' => decide (rad e' < rad e ∧
      ¬ Disjoint (G e').supp (distBall dist x (C * rad e)))) = [] := by
    refine List.filter_eq_nil_iff.mpr fun e' he' => ?_
    have := h.2.2 e' he' e List.mem_cons_self
    simp only [decide_eq_true_eq, not_and]
    omega
  rw [h1]
  simp

/-- The condition `behind_le` holds in any order if the gates of radius less than `r` have total size at most
`1` on every ball of radius `C r`, for all radii `r` in the list. -/
theorem WeakLayers.behind_of_total (h : ∀ e ∈ ls.flatten, ∀ x, ((ls.flatten.filter fun e' =>
      decide (rad e' < rad e ∧ ¬ Disjoint (G e').supp (distBall dist x (C * rad e)))).map
        fun e' => (G e').size).sum ≤ 1) :
    ∀ l₁ e l₂, ls.flatten = l₁ ++ e :: l₂ → ∀ x, ((l₁.filter fun e' => decide (rad e' < rad e ∧
      ¬ Disjoint (G e').supp (distBall dist x (C * rad e)))).map fun e' => (G e').size).sum ≤ 1 := by
  intro l₁ e l₂ hl x
  have he : e ∈ ls.flatten := by rw [hl]; simp
  have hs : l₁.Sublist ls.flatten := by rw [hl]; exact List.sublist_append_left _ _
  exact (LocalProjection.sum_map_le_of_sublist (hs.filter _) fun e' => (G e').size_nonneg).trans (h e he x)

/-- **Sublists.** The hypotheses pass to every sublist in its inherited order, with the same constants. -/
theorem WeakLayers.sublist (h : WeakLayers dist C ℓ c G rad ls) {ls' : List (List E)}
    (hs : List.Forall₂ List.Sublist ls' ls) : WeakLayers dist C ℓ c G rad ls' := by
  have hf := LocalProjection.flatten_sublist_of_forall₂ hs
  refine ⟨?_, fun e he => h.le_rad e (hf.subset he), fun r hr x e he => ?_, fun r hr x => ?_,
    fun l₁ e l₂ hl x => ?_⟩
  · have hc := h.comm
    clear h hf
    induction hs with
    | nil => simp
    | @cons l' l ls' ls h1 _ ih =>
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (hc l List.mem_cons_self).sublist h1
      · exact ih (fun l hl => hc l (List.mem_cons_of_mem _ hl)) m hm
  · refine h.cone_subset r hr x e ((LocalProjection.layerReached_mono (List.rel_reverse ?_)
      Finset.Subset.rfl).subset he)
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hs.imp fun _ _ h => h.filter _
  · exact (LocalProjection.sum_map_le_of_sublist (hf.filter _) fun e => (G e).size_nonneg).trans
      (h.size_le r hr x)
  · obtain ⟨m₁, m₂, h1, h2⟩ := LocalProjection.exists_split_of_sublist (hl ▸ hf)
    exact (LocalProjection.sum_map_le_of_sublist (h2.filter _) fun e => (G e).size_nonneg).trans
      (h.behind_le m₁ e m₂ h1 x)

/-- **Lists without layers.** For a plain list of positions the cones of `GateCalculus` can be used. -/
theorem WeakLayers.of_cone {l : List E} (hrad : ∀ e ∈ l, ℓ ≤ rad e)
    (hcone : ∀ r, ℓ ≤ r → ∀ x, cone ((l.filter fun e => decide (rad e ≤ r)).map G).reverse {x} ⊆
      distBall dist x (C * r))
    (hsize : ∀ r, ℓ ≤ r → ∀ x, ((l.filter fun e => decide (rad e = r ∧
      ¬ Disjoint (G e).supp (distBall dist x (C * r)))).map fun e => (G e).size).sum ≤
        Real.exp (-(c * (r * Real.log r))))
    (hbehind : ∀ l₁ e l₂, l = l₁ ++ e :: l₂ → ∀ x, ((l₁.filter fun e' => decide (rad e' < rad e ∧
      ¬ Disjoint (G e').supp (distBall dist x (C * rad e)))).map fun e' => (G e').size).sum ≤ 1) :
    WeakLayers dist C ℓ c G rad (l.map fun e => [e]) := by
  have hf : ∀ l : List E, (l.map fun e => [e]).flatten = l := fun l => by
    induction l with
    | nil => rfl
    | cons e l ih => rw [List.map_cons, List.flatten_cons, ih]; rfl
  refine ⟨fun m hm => ?_, by rwa [hf], fun r hr x e he => ?_, by rwa [hf], by rwa [hf]⟩
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hm
    exact List.pairwise_singleton _ _
  · refine (?_ : (G e).supp ⊆ _).trans (hcone r hr x)
    rw [layerReached_flatten_eq fun m hm => ?_] at he
    · have h1 : ((l.map fun e => [e]).map (List.filter fun e => decide (rad e ≤ r))).reverse.flatten =
          (l.filter fun e => decide (rad e ≤ r)).reverse := by
        rw [← List.map_reverse, ← List.map_reverse, flatten_map_filter, hf, List.filter_reverse]
      rw [h1] at he
      refine supp_subset_cone ?_
      rw [← List.map_reverse, hit_map]
      exact List.mem_map_of_mem he
    · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hm'
      exact (List.pairwise_singleton _ _).filter _

omit [Fintype V] [DecidableEq V] in
theorem LocalProjection.sum_radii_eq {W : Type*} (Ls : List (ℕ × W)) (K r : ℕ) :
    (Ls.map fun p => if p.1 ≤ r then K * p.1 else 0).sum =
      K * ((Ls.map Prod.fst).filter fun s => decide (s ≤ r)).sum := by
  induction Ls with
  | nil => simp
  | cons p Ls ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons]
    by_cases hp : p.1 ≤ r
    · rw [if_pos hp, List.filter_cons_of_pos (by simpa using hp), List.sum_cons, mul_add]
    · rw [if_neg hp, List.filter_cons_of_neg (by simpa using hp), zero_add]

/-- The positions of a list of layers with radii: a gate together with the radius of its layer. -/
def radiusLayers (Ls : List (ℕ × List (Gate V q))) : List (List (ℕ × Gate V q)) :=
  Ls.map fun p => p.2.map fun g => (p.1, g)

omit [Fintype V] [DecidableEq V] in
theorem map_snd_flatten_radiusLayers {W : Type*} (Ls : List (ℕ × List W)) :
    ((Ls.map fun p => p.2.map fun g => (p.1, g)).flatten).map Prod.snd = (Ls.map Prod.snd).flatten := by
  induction Ls with
  | nil => rfl
  | cons p Ls ih =>
    rw [List.map_cons, List.flatten_cons, List.map_append, ih, List.map_cons, List.flatten_cons,
      List.map_map]
    congr 1
    exact List.map_id _

/-- **Layers with common radii.** A list of layers of commuting gates, given with one radius `p.1` per layer
`p.2`, satisfies the hypotheses of Lemma 37 if the radii increase in the order of the action, the supports
have diameters at most `K p.1`, the radii up to `r` add up to at most `C r / K`, and the gates of radius
`r` that meet a ball of radius `C r` have total size at most `e^{-c r log r}`. -/
theorem WeakLayers.of_radii (hd : IsDist dist) {Ls : List (ℕ × List (Gate V q))} {K : ℕ}
    (hcomm : ∀ p ∈ Ls, p.2.Pairwise fun g h => Commute g.op h.op) (hrad : ∀ p ∈ Ls, ℓ ≤ p.1)
    (hdiam : ∀ p ∈ Ls, ∀ g ∈ p.2, ∀ x ∈ g.supp, ∀ y ∈ g.supp, dist x y ≤ K * p.1)
    (hsort : Ls.Pairwise fun p p' => p'.1 ≤ p.1)
    (hsum : ∀ r, ℓ ≤ r → K * ((Ls.map Prod.fst).filter fun s => decide (s ≤ r)).sum ≤ C * r)
    (hsize : ∀ r, ℓ ≤ r → ∀ x, ((((Ls.filter fun p => decide (p.1 = r)).map Prod.snd).flatten.filter
      fun g => decide (¬ Disjoint g.supp (distBall dist x (C * r)))).map Gate.size).sum ≤
        Real.exp (-(c * (r * Real.log r)))) :
    WeakLayers dist C ℓ c Prod.snd Prod.fst (radiusLayers Ls) := by
  have hmem : ∀ e ∈ (radiusLayers Ls).flatten, ∃ p ∈ Ls, e.1 = p.1 ∧ e.2 ∈ p.2 := fun e he => by
    obtain ⟨m, hm, he⟩ := List.mem_flatten.mp he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
    exact ⟨p, hp, rfl, hg⟩
  refine ⟨fun m hm => ?_, fun e he => ?_, fun r hr x e he y hy => ?_, fun r hr x => ?_,
    WeakLayers.behind_of_sorted ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact List.pairwise_map.mpr (hcomm p hp)
  · obtain ⟨p, hp, h1, -⟩ := hmem e he
    exact h1 ▸ hrad p hp
  · -- the diameters of the layers that remain at the radius `r`
    have h1 : List.Forall₂ (fun l d => ∀ e ∈ l, ∀ x ∈ e.2.supp, ∀ y ∈ e.2.supp, dist x y ≤ d)
        ((radiusLayers Ls).map (List.filter fun e => decide (e.1 ≤ r)))
        (Ls.map fun p => if p.1 ≤ r then K * p.1 else 0) := by
      rw [radiusLayers, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
        List.forall₂_same]
      intro p hp e he
      obtain ⟨he1, he2⟩ := List.mem_filter.mp he
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he1
      rw [if_pos (by simpa using he2)]
      exact hdiam p hp g hg
    obtain ⟨z, hz, h3⟩ := LocalProjection.exists_dist_le_of_layerReached hd (List.rel_reverse h1) he hy
    rw [mem_singleton] at hz
    subst hz
    rw [List.sum_reverse, LocalProjection.sum_radii_eq] at h3
    exact mem_distBall.mpr (h3.trans (hsum r hr))
  · refine le_of_eq_of_le ?_ (hsize r hr x)
    clear hsort hsum hsize hcomm hrad hdiam hmem
    induction Ls with
    | nil => simp [radiusLayers]
    | cons p Ls ih =>
      have e1 : radiusLayers (p :: Ls) = (p.2.map fun g => (p.1, g)) :: radiusLayers Ls := rfl
      rw [e1, List.flatten_cons, List.filter_append, List.map_append, List.sum_append, ih]
      by_cases hp : p.1 = r
      · rw [List.filter_cons_of_pos (by simpa using hp), List.map_cons, List.flatten_cons,
          List.filter_append, List.map_append, List.sum_append, List.filter_map, List.map_map]
        congr 3
        refine List.filter_congr fun g _ => ?_
        simp [hp]
      · rw [List.filter_cons_of_neg (by simpa using hp), List.filter_map]
        have h1 : p.2.filter ((fun e : ℕ × Gate V q => decide (e.1 = r ∧
            ¬ Disjoint e.2.supp (distBall dist x (C * r)))) ∘ fun g => (p.1, g)) = [] :=
          List.filter_eq_nil_iff.mpr fun g _ => by simp [hp]
        rw [h1]
        simp
  · rw [radiusLayers, List.pairwise_flatten]
    refine ⟨fun m hm => ?_, List.pairwise_map.mpr (hsort.imp fun {p p'} hpp e he e' he' => ?_)⟩
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
      exact List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => le_rfl)
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp he
      obtain ⟨g', _, rfl⟩ := List.mem_map.mp he'
      exact hpp

end Constructors

/-! ### The torus -/

section Torus
variable {L : ℕ}

theorem Site.isDist : IsDist (Site.dist (L := L)) :=
  ⟨EvoAux.site_dist_self, EvoAux.site_dist_comm, EvoAux.site_dist_triangle⟩

theorem distBall_site_eq_nbhd [NeZero L] (x : Site L) (r : ℕ) : distBall Site.dist x r = nbhd {x} r := by
  ext y; rw [mem_distBall, mem_nbhd_singleton]

/-- The growth of the balls on the torus, with `D = 4` and `dim = 2`. -/
theorem card_distBall_site_le [NeZero L] (x : Site L) (r : ℕ) :
    #(distBall Site.dist x r) ≤ 4 * (1 + r) ^ 2 := by
  rw [distBall_site_eq_nbhd]
  calc #(nbhd {x} r) ≤ (2 * r + 1) ^ 2 := card_nbhd_singleton_le x r
    _ ≤ (2 * (1 + r)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 4 * (1 + r) ^ 2 := by ring

end Torus

/-! ### The list of gates of Section 20.1 -/

/-- **The list of gates of Section 20.1.** An entry `(r, l)` of `Ls` is a layer `l` of the length `r`. Its
gates have disjoint supports of diameter at most `K r`. The first layer of the list acts last.

* The lengths are at least `ℓ`, and they increase in the order of the action.
* `sum_len`: the lengths up to `r` add up to at most `M r`. This holds for a bounded number of layers at every
  length of a geometric sequence.
* `gates`: at the first length `ℓ` a gate is unitary or weak. All other gates are weak, Eq. (11). -/
structure PreparationList {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (dist : V → V → ℕ) (K M ℓ : ℕ)
    (c : ℝ) (Ls : List (ℕ × List (Gate V q))) : Prop where
  disjoint : ∀ p ∈ Ls, DisjointLayer p.2
  le_len : ∀ p ∈ Ls, ℓ ≤ p.1
  diam : ∀ p ∈ Ls, ∀ g ∈ p.2, ∀ x ∈ g.supp, ∀ y ∈ g.supp, dist x y ≤ K * p.1
  sorted : Ls.Pairwise fun p p' => p'.1 ≤ p.1
  sum_len : ∀ r, ℓ ≤ r → ((Ls.map Prod.fst).filter fun s => decide (s ≤ r)).sum ≤ M * r
  gates : ∀ p ∈ Ls, ∀ g ∈ p.2, (p.1 = ℓ ∧ g.IsUnitary) ∨
    g.size ≤ Real.exp (-(c * (p.1 * Real.log p.1)))

namespace LocalProjection

section Frame
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {K M ℓ C D dim : ℕ} {c : ℝ}
  {Ls : List (ℕ × List (Gate V q))} {Z : Finset V}

open Classical in
/-- The unitary gates of the first length `ℓ`, in their order. -/
def frameGates (ℓ : ℕ) (Ls : List (ℕ × List (Gate V q))) : List (Gate V q) :=
  (Ls.map fun p => p.2.filter fun g => decide (p.1 = ℓ ∧ g.IsUnitary)).flatten

open Classical in
/-- The other gates, conjugated by the unitary gates that act before them. -/
def framedLayers (ℓ : ℕ) : List (ℕ × List (Gate V q)) → List (ℕ × List (Gate V q))
  | [] => []
  | p :: Ls => (p.1, (p.2.filter fun g => !decide (p.1 = ℓ ∧ g.IsUnitary)).map
      (Gate.conj (frameGates ℓ Ls))) :: framedLayers ℓ Ls

theorem isUnitary_of_mem_frameGates {g : Gate V q} (h : g ∈ frameGates ℓ Ls) : g.IsUnitary := by
  obtain ⟨l, hl, hg⟩ := List.mem_flatten.mp h
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
  exact (by simpa using (List.mem_filter.mp hg).2 : p.1 = ℓ ∧ g.IsUnitary).2

/-- **Moving the frame to the left.** -/
theorem gprod_eq_frame_mul (h : ∀ p ∈ Ls, DisjointLayer p.2) : gprod (Ls.map Prod.snd).flatten =
    gprod (frameGates ℓ Ls ++ ((framedLayers ℓ Ls).map Prod.snd).flatten) := by
  classical
  induction Ls with
  | nil => rfl
  | cons p Ls ih =>
    have ih := ih fun p' hp' => h p' (List.mem_cons_of_mem _ hp')
    have h1 := gprod_eq_filter_mul_filter (fun g => decide (p.1 = ℓ ∧ g.IsUnitary)) id p.2
      ((h p List.mem_cons_self).imp fun hd _ _ => Gate.commute hd)
    simp only [List.map_id] at h1
    have e1 : frameGates ℓ (p :: Ls) =
        (p.2.filter fun g => decide (p.1 = ℓ ∧ g.IsUnitary)) ++ frameGates ℓ Ls := by
      simp only [frameGates, List.map_cons, List.flatten_cons]
    rw [List.map_cons, List.flatten_cons, gprod_append, ih, h1, e1, framedLayers, List.map_cons,
      List.flatten_cons, gprod_append, gprod_append, gprod_append, gprod_append, gprod_map_conj]
    simp only [mul_assoc, gprod_mul_ginv_mul]

theorem map_fst_framedLayers (ℓ : ℕ) (Ls : List (ℕ × List (Gate V q))) :
    (framedLayers ℓ Ls).map Prod.fst = Ls.map Prod.fst := by
  induction Ls with
  | nil => rfl
  | cons p Ls ih => rw [framedLayers, List.map_cons, List.map_cons, ih]

/-- The cone of the unitary frame. -/
theorem exists_dist_le_of_mem_cone_frame (hd : IsDist dist) (h : ∀ p ∈ Ls, DisjointLayer p.2)
    (hdiam : ∀ p ∈ Ls, ∀ g ∈ p.2, ∀ x ∈ g.supp, ∀ y ∈ g.supp, dist x y ≤ K * p.1) {y : V}
    (hy : y ∈ cone (frameGates ℓ Ls) Z) :
    ∃ z ∈ Z, dist z y ≤ K * ((Ls.map Prod.fst).filter fun s => decide (s ≤ ℓ)).sum := by
  classical
  rw [cone_eq_union, mem_union] at hy
  rcases hy with hy | hy
  · exact ⟨y, hy, by rw [hd.self]; exact Nat.zero_le _⟩
  · obtain ⟨g, hg, hy⟩ := mem_suppUnion.mp hy
    rw [hit_eq_reached, frameGates, ← layerReached_flatten_eq fun l hl => ?_] at hg
    · have h1 : List.Forall₂ (fun l d => ∀ g ∈ l, ∀ x ∈ g.supp, ∀ y ∈ g.supp, dist x y ≤ d)
          (Ls.map fun p => p.2.filter fun g => decide (p.1 = ℓ ∧ g.IsUnitary))
          (Ls.map fun p => if p.1 ≤ ℓ then K * p.1 else 0) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        intro p hp g hg
        obtain ⟨hg1, hg2⟩ := List.mem_filter.mp hg
        have hg3 : p.1 = ℓ ∧ g.IsUnitary := by simpa using hg2
        rw [if_pos hg3.1.le]
        exact hdiam p hp g hg1
      rw [← sum_radii_eq]
      exact exists_dist_le_of_layerReached (S := Gate.supp) hd h1 hg hy
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      exact (h p hp).filter _

theorem mem_framedLayers {p' : ℕ × List (Gate V q)} (h : p' ∈ framedLayers ℓ Ls) :
    ∃ p ∈ Ls, ∃ Ls₂ : List (ℕ × List (Gate V q)), Ls₂.Sublist Ls ∧ p'.1 = p.1 ∧
      ∃ m : List (Gate V q), m.Sublist p.2 ∧ (∀ g ∈ m, ¬ (p.1 = ℓ ∧ g.IsUnitary)) ∧
        p'.2 = m.map (Gate.conj (frameGates ℓ Ls₂)) := by
  classical
  induction Ls with
  | nil => simp [framedLayers] at h
  | cons p Ls ih =>
    rw [framedLayers] at h
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨p, List.mem_cons_self, Ls, List.sublist_cons_self _ _, rfl, _, List.filter_sublist,
        fun g hg => ?_, rfl⟩
      have h1 := (List.mem_filter.mp hg).2
      rwa [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    · obtain ⟨p₁, h1, Ls₂, h2, h3⟩ := ih h
      exact ⟨p₁, List.mem_cons_of_mem _ h1, Ls₂, h2.cons _, h3⟩

/-- At most `M` layers have the same length. -/
theorem count_len_le {l : List ℕ} {M r : ℕ} (hr : 1 ≤ r)
    (h : (l.filter fun s => decide (s ≤ r)).sum ≤ M * r) :
    (l.filter fun s => decide (s = r)).length ≤ M := by
  have h1 : (l.filter fun s => decide (s = r)).sum = (l.filter fun s => decide (s = r)).length * r := by
    rw [List.sum_eq_card_nsmul _ r fun s hs => by simpa using (List.mem_filter.mp hs).2, smul_eq_mul]
  have h2 : (l.filter fun s => decide (s = r)).sum ≤ (l.filter fun s => decide (s ≤ r)).sum := by
    refine List.Sublist.sum_le_sum (List.monotone_filter_right _ fun s hs => ?_) fun _ _ => Nat.zero_le _
    have : s = r := by simpa using hs
    simp [this]
  rw [h1] at h2
  exact Nat.le_of_mul_le_mul_right (h2.trans h) hr

/-- The radius of the frame of a sublist. -/
theorem frame_radius_le (h : PreparationList dist K M ℓ c Ls) {Ls₂ : List (ℕ × List (Gate V q))}
    (hs : Ls₂.Sublist Ls) :
    K * ((Ls₂.map Prod.fst).filter fun s => decide (s ≤ ℓ)).sum ≤ K * M * ℓ := by
  rw [mul_assoc]
  refine Nat.mul_le_mul_left K (le_trans ?_ (h.sum_len ℓ le_rfl))
  exact List.Sublist.sum_le_sum ((hs.map _).filter _) fun _ _ => Nat.zero_le _

theorem exists_dist_le_of_mem_cone (hd : IsDist dist) (h : PreparationList dist K M ℓ c Ls)
    {Ls₂ : List (ℕ × List (Gate V q))} (hs : Ls₂.Sublist Ls) {y : V}
    (hy : y ∈ cone (frameGates ℓ Ls₂) Z) : ∃ z ∈ Z, dist z y ≤ K * M * ℓ := by
  obtain ⟨z, hz, h1⟩ := exists_dist_le_of_mem_cone_frame hd (fun p hp => h.disjoint p (hs.subset hp))
    (fun p hp => h.diam p (hs.subset hp)) hy
  exact ⟨z, hz, h1.trans (frame_radius_le h hs)⟩

/-- The total size of the conjugated gates of one layer that meet a ball. -/
theorem sum_size_framed_layer_le (hd : IsDist dist) (h : PreparationList dist K M ℓ c Ls)
    (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim)
    {p' : ℕ × List (Gate V q)} (hp' : p' ∈ framedLayers ℓ Ls) (x : V) (R : ℕ) :
    ((p'.2.filter fun g => decide (¬ Disjoint g.supp (distBall dist x R))).map Gate.size).sum ≤
      D * (1 + R + K * M * ℓ) ^ dim * Real.exp (-(c * (p'.1 * Real.log p'.1))) := by
  obtain ⟨p, hp, Ls₂, hs, h1, m, hm, hweak, h2⟩ := mem_framedLayers hp'
  have hU : ∀ g ∈ frameGates ℓ Ls₂, g.IsUnitary := fun g => isUnitary_of_mem_frameGates
  rw [h1, h2, List.filter_map, List.map_map]
  set F := m.filter ((fun g : Gate V q => decide (¬ Disjoint g.supp (distBall dist x R))) ∘
    Gate.conj (frameGates ℓ Ls₂)) with hF
  have h3 : ∀ g ∈ F, (Gate.size ∘ Gate.conj (frameGates ℓ Ls₂)) g ≤
      Real.exp (-(c * (p.1 * Real.log p.1))) := fun g hg => by
    have hgm := (List.mem_filter.mp hg).1
    rw [Function.comp_apply, Gate.size_conj_of_isUnitary hU]
    exact (h.gates p hp g (hm.subset hgm)).resolve_left (hweak g hgm)
  have h4 : F.length ≤ #(distBall dist x (R + K * M * ℓ)) := by
    refine length_le_card_of_pairwise_disjoint (S := Gate.supp)
      (((h.disjoint p hp).sublist hm).filter _) fun g hg => ?_
    have h5 := (List.mem_filter.mp hg).2
    simp only [Function.comp_apply, decide_eq_true_eq] at h5
    obtain ⟨y, hy, hyx⟩ := Finset.not_disjoint_iff.mp h5
    obtain ⟨z, hz, hzy⟩ := exists_dist_le_of_mem_cone hd h hs hy
    refine Finset.not_disjoint_iff.mpr ⟨z, hz, mem_distBall.mpr ?_⟩
    rw [mem_distBall] at hyx
    exact (hd.triangle x y z).trans (add_le_add hyx (by rwa [hd.comm y z]))
  have h6 := List.sum_le_card_nsmul (F.map (Gate.size ∘ Gate.conj (frameGates ℓ Ls₂))) _
    fun s hs => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
      exact h3 g hg
  rw [List.length_map, nsmul_eq_mul] at h6
  refine h6.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have h7 := h4.trans (hball x (R + K * M * ℓ))
  rw [← add_assoc] at h7
  exact_mod_cast h7

theorem sum_filter_flatten_le {W : Type*} (L : List (List W)) (p : W → Bool) (f : W → ℝ) {b : ℝ}
    (h : ∀ l ∈ L, ((l.filter p).map f).sum ≤ b) :
    ((L.flatten.filter p).map f).sum ≤ L.length * b := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.flatten_cons, List.filter_append, List.map_append, List.sum_append, List.length_cons]
    have h1 := h l List.mem_cons_self
    have h2 := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    push_cast
    linarith

/-- The total size of the conjugated gates of the length `r` that meet a ball. -/
theorem sum_size_framed_le (hd : IsDist dist) (h : PreparationList dist K M ℓ c Ls) (hℓ : 1 ≤ ℓ)
    (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) {r : ℕ} (hr : ℓ ≤ r) (x : V) (R : ℕ) :
    ((((((framedLayers ℓ Ls).filter fun p => decide (p.1 = r)).map Prod.snd).flatten.filter
      fun g => decide (¬ Disjoint g.supp (distBall dist x R))).map Gate.size).sum) ≤
      M * (D * (1 + R + K * M * ℓ) ^ dim * Real.exp (-(c * (r * Real.log r)))) := by
  refine (sum_filter_flatten_le _ _ _ (b := D * (1 + R + K * M * ℓ) ^ dim *
    Real.exp (-(c * (r * Real.log r)))) fun l hl => ?_).trans ?_
  · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hl
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hp'
    have h3 : p'.1 = r := by simpa using h2
    have h4 := sum_size_framed_layer_le hd h hball h1 x R
    rwa [h3] at h4
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (((framedLayers ℓ Ls).filter fun p => decide (p.1 = r)).map Prod.snd).length =
        ((Ls.map Prod.fst).filter fun s => decide (s = r)).length := by
      rw [← map_fst_framedLayers ℓ Ls, List.length_map, List.filter_map, List.length_map]
      rfl
    rw [h1]
    exact_mod_cast count_len_le (hℓ.trans hr) (h.sum_len r hr)

/-- **The frame is removed.** The list of Section 20.1, conjugated by its unitary frame, satisfies the
hypotheses of Lemma 37 with the rate `c / 2`, if the length `ℓ` is large. -/
theorem weakLayers_framedLayers (hd : IsDist dist) (h : PreparationList dist K M ℓ c Ls)
    (hℓ : 1 ≤ ℓ) (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim)
    (hC : (K + 2 * (K * M)) * M ≤ C)
    (hθ : ∀ N, ∑ r ∈ Ico ℓ N, radiusTail (C + K * M) (M * D) dim c r ≤ 1 / 2) :
    WeakLayers dist C ℓ (c / 2) Prod.snd Prod.fst (radiusLayers (framedLayers ℓ Ls)) := by
  have hrad : ∀ p' ∈ framedLayers ℓ Ls, ℓ ≤ p'.1 := fun p' hp' => by
    obtain ⟨p, hp, _, _, h1, _⟩ := mem_framedLayers hp'
    exact h1 ▸ h.le_len p hp
  refine WeakLayers.of_radii (K := K + 2 * (K * M)) hd (fun p' hp' => ?_) hrad
    (fun p' hp' g' hg' x hx y hy => ?_) ?_ (fun r hr => ?_) fun r hr x => ?_
  · obtain ⟨p, hp, Ls₂, _, _, m, hm, _, h2⟩ := mem_framedLayers hp'
    rw [h2, List.pairwise_map]
    exact ((h.disjoint p hp).sublist hm).imp fun hd => Gate.commute_conj (Gate.commute hd) _
  · obtain ⟨p, hp, Ls₂, hs, h1, m, hm, _, h2⟩ := mem_framedLayers hp'
    rw [h2] at hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    obtain ⟨z, hz, h3⟩ := exists_dist_le_of_mem_cone hd h hs hx
    obtain ⟨z', hz', h4⟩ := exists_dist_le_of_mem_cone hd h hs hy
    have h5 := h.diam p hp g (hm.subset hg) z hz z' hz'
    have h6 := hd.triangle x z y
    have h7 := hd.triangle z z' y
    have h8 : K * M * ℓ ≤ K * M * p'.1 := Nat.mul_le_mul_left _ (hrad p' hp')
    rw [hd.comm x z] at h6
    rw [← h1] at h5
    calc dist x y ≤ K * M * p'.1 + (K * p'.1 + K * M * p'.1) := by omega
      _ = _ := by ring
  · have h1 : (Ls.map Prod.fst).Pairwise fun s t => t ≤ s := List.pairwise_map.mpr h.sorted
    rw [← map_fst_framedLayers ℓ Ls] at h1
    exact List.pairwise_map.mp h1
  · rw [map_fst_framedLayers]
    calc (K + 2 * (K * M)) * ((Ls.map Prod.fst).filter fun s => decide (s ≤ r)).sum
        ≤ (K + 2 * (K * M)) * (M * r) := Nat.mul_le_mul_left _ (h.sum_len r hr)
      _ = (K + 2 * (K * M)) * M * r := by ring
      _ ≤ C * r := Nat.mul_le_mul_right r hC
  · refine (sum_size_framed_le hd h hℓ hball hr x (C * r)).trans ?_
    -- the polynomial factor is absorbed by half of the exponent
    have h1 : radiusTail (C + K * M) (M * D) dim c r ≤ 1 / 2 := by
      refine le_trans ?_ (hθ (r + 1))
      refine single_le_sum (f := radiusTail (C + K * M) (M * D) dim c) (fun r _ => ?_)
        (mem_Ico.mpr ⟨hr, Nat.lt_succ_self r⟩)
      unfold radiusTail; positivity
    set y := Real.exp (-(c / 2 * (r * Real.log r))) with hy
    have hy0 : 0 < y := Real.exp_pos _
    have h2 : Real.exp (-(c * (r * Real.log r))) = y * y := by
      rw [hy, ← Real.exp_add]; congr 1; ring
    have hb := one_le_radius (C + K * M) r
    have h3 : (M : ℝ) * D * (1 + (C * r : ℕ) + K * M * ℓ) ^ dim * y ≤ 1 := by
      have h4 : (1 + ((C * r : ℕ) : ℝ) + K * M * ℓ) ≤ 1 + 2 * (C + K * M : ℕ) * r := by
        have h5 : (K : ℝ) * M * ℓ ≤ K * M * r := by
          have : (ℓ : ℝ) ≤ r := by exact_mod_cast hr
          gcongr
        have h6 : (0 : ℝ) ≤ C * r := by positivity
        have h7 : (0 : ℝ) ≤ K * M * r := by positivity
        push_cast
        nlinarith
      have h8 : (M : ℝ) * D ≤ 256 * ((M * D : ℕ) + 1) ^ 2 := by
        push_cast
        have : (0 : ℝ) ≤ M * D := by positivity
        nlinarith
      have h9 : (1 + ((C * r : ℕ) : ℝ) + K * M * ℓ) ^ dim ≤
          (1 + 2 * (C + K * M : ℕ) * r) ^ (2 * dim) :=
        (pow_le_pow_left₀ (by positivity) h4 _).trans (pow_le_pow_right₀ hb (by omega))
      calc (M : ℝ) * D * (1 + (C * r : ℕ) + K * M * ℓ) ^ dim * y
          ≤ 256 * ((M * D : ℕ) + 1) ^ 2 * (1 + 2 * (C + K * M : ℕ) * r) ^ (2 * dim) * y := by gcongr
        _ ≤ 1 := by rw [radiusTail] at h1; linarith
    calc (M : ℝ) * (D * (1 + (C * r : ℕ) + K * M * ℓ) ^ dim * Real.exp (-(c * (r * Real.log r))))
        = (M : ℝ) * D * (1 + (C * r : ℕ) + K * M * ℓ) ^ dim * y * y := by rw [h2]; ring
      _ ≤ 1 * y := mul_le_mul_of_nonneg_right h3 hy0.le
      _ = _ := one_mul y

end Frame

end LocalProjection

/-- **Lemma 38 for the list of gates of Section 20.1**, in physical coordinates. For given constants `K`, `M`,
`c` of the list and `D`, `dim` of the lattice there are a length `ℓ₀` and a rate `c₂ > 0` with the following
property. Let `F` be the ordered product of a list with first length `ℓ ≥ ℓ₀`, let `ψ` be a unit vector in the
direction of `F |w⟩`, and let `A` be a contraction on `X`. Keep the rows `F Q_i F⁻¹` at the sites `i ∈ J`. If
all other sites have distance at least `l + K M ℓ` from `X`, then
`‖(P_J - |ψ⟩⟨ψ|) A ψ‖ ≤ (2 + 16 D² (1 + K M ℓ)^dim |X|) e^{-c₂ l log ℓ}`.
The constants are the same for all sublists. -/
theorem exists_line_projection_of_preparation (K M D dim : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (ℓ₀ : ℕ) (c₂ : ℝ), 1 ≤ ℓ₀ ∧ 0 < c₂ ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {ℓ : ℕ}
      {Ls : List (ℕ × List (Gate V q))}, ℓ₀ ≤ ℓ → IsDist dist →
      (∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) → PreparationList dist K M ℓ c Ls →
      ∀ (w : Word V q) {ψ : Word V q → ℂ}, vnorm ψ = 1 →
        (∃ a : ℂ, ψ = a • (gprod (Ls.map Prod.snd).flatten *ᵥ Pi.single w 1)) →
      ∀ (J X : Finset V) {A : Op V q} {l : ℕ}, SupportedOn X A → ‖A‖ ≤ 1 →
        (∀ i ∉ J, ∀ x ∈ X, l + K * M * ℓ ≤ dist x i) →
        vnorm ((rowProj (gateRow (Ls.map Prod.snd).flatten w) J - ket ψ) *ᵥ (A *ᵥ ψ)) ≤
          (2 + 16 * D ^ 2 * (1 + K * M * ℓ) ^ dim * #X) * Real.exp (-(c₂ * (l * Real.log ℓ))) := by
  set C := (K + 2 * (K * M)) * M + 1 with hC
  obtain ⟨ℓ₁, h1, h2⟩ := exists_line_projection_frame C D dim (by omega) (half_pos hc)
  obtain ⟨ℓ₂, -, h4⟩ := LocalProjection.exists_radiusTail_le (C + K * M) (M * D) dim hc
  refine ⟨max ℓ₁ ℓ₂, c / 2 / (1600 * C), h1.trans (le_max_left _ _), by positivity,
    fun {V} _ _ {q dist ℓ Ls} hℓ hd hball h w {ψ} hψ1 hψ J X {A l} hA hA1 hl => ?_⟩
  have hℓ1 := (le_max_left _ _).trans hℓ
  have hW := LocalProjection.weakLayers_framedLayers hd h (h1.trans hℓ1) hball
    (Nat.le_succ _ : _ ≤ C) (h4 ℓ ((le_max_right _ _).trans hℓ))
  set us := LocalProjection.frameGates ℓ Ls with hus
  have e1 : (radiusLayers (LocalProjection.framedLayers ℓ Ls)).flatten.map Prod.snd =
      ((LocalProjection.framedLayers ℓ Ls).map Prod.snd).flatten := map_snd_flatten_radiusLayers _
  have e2 : gprod (Ls.map Prod.snd).flatten = gprod (us ++
      (radiusLayers (LocalProjection.framedLayers ℓ Ls)).flatten.map Prod.snd) := by
    rw [e1]; exact LocalProjection.gprod_eq_frame_mul h.disjoint
  have e3 : gateRow (Ls.map Prod.snd).flatten w = gateRow (us ++
      (radiusLayers (LocalProjection.framedLayers ℓ Ls)).flatten.map Prod.snd) w := by
    funext i
    rw [gateRow, gateRow, e2, ginv_congr e2]
  have hcone : ∀ y ∈ cone us X, ∃ x ∈ X, dist x y ≤ K * M * ℓ := fun y hy =>
    LocalProjection.exists_dist_le_of_mem_cone hd h (List.Sublist.refl Ls) hy
  rw [e2] at hψ
  rw [e3]
  refine (h2 hℓ1 hd hball hW (fun g hg => LocalProjection.isUnitary_of_mem_frameGates hg) w hψ1 hψ J X hA
    hA1 fun i hi y hy => ?_).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  · obtain ⟨x, hx, h5⟩ := hcone y hy
    have h6 := hl i hi x hx
    have h7 := hd.triangle x y i
    omega
  · have h5 : #(cone us X) ≤ #X * (D * (1 + K * M * ℓ) ^ dim) := by
      refine (card_le_card fun y hy => ?_).trans
        (card_biUnion_le_card_mul X (fun x => distBall dist x (K * M * ℓ)) _ fun x _ => hball x _)
      obtain ⟨x, hx, h6⟩ := hcone y hy
      exact mem_biUnion.mpr ⟨x, hx, mem_distBall.mpr h6⟩
    have h6 : (#(cone us X) : ℝ) ≤ #X * (D * (1 + K * M * ℓ) ^ dim) := by exact_mod_cast h5
    calc 2 + 16 * (D : ℝ) * #(cone us X) ≤ 2 + 16 * D * (#X * (D * (1 + K * M * ℓ) ^ dim)) := by gcongr
      _ = _ := by ring

/-- **Lemma 37, gap, for the list of gates of Section 20.1.** For large lengths every Hamiltonian `H_J` of
the rows `F Q_i F⁻¹`, in physical coordinates, has a gap at least `1/2` above its kernel. -/
theorem exists_gap_of_preparation (K M D dim : ℕ) {c : ℝ} (hc : 0 < c) : ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {ℓ : ℕ}
      {Ls : List (ℕ × List (Gate V q))}, ℓ₀ ≤ ℓ → IsDist dist →
      (∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) → PreparationList dist K M ℓ c Ls →
      ∀ (w : Word V q) (J : Finset V) (k : Word V q),
        (rowHam_isHermitian (gateRow (Ls.map Prod.snd).flatten w) J).eigenvalues k = 0 ∨
          1 / 2 ≤ (rowHam_isHermitian (gateRow (Ls.map Prod.snd).flatten w) J).eigenvalues k := by
  set C := (K + 2 * (K * M)) * M + 1 with hC
  obtain ⟨ℓ₁, h1, h2⟩ := exists_localRows C D dim (half_pos hc)
  obtain ⟨ℓ₂, -, h4⟩ := LocalProjection.exists_radiusTail_le (C + K * M) (M * D) dim hc
  refine ⟨max ℓ₁ ℓ₂, h1.trans (le_max_left _ _),
    fun {V} _ _ {q dist ℓ Ls} hℓ hd hball h w J k => ?_⟩
  have hℓ1 := (le_max_left _ _).trans hℓ
  have hW := LocalProjection.weakLayers_framedLayers hd h (h1.trans hℓ1) hball
    (Nat.le_succ _ : _ ≤ C) (h4 ℓ ((le_max_right _ _).trans hℓ))
  obtain ⟨N, hN⟩ := h2 hℓ1 hd hball hW w
  set us := LocalProjection.frameGates ℓ Ls with hus
  have hU : ∀ g ∈ us, g.IsUnitary := fun g hg => LocalProjection.isUnitary_of_mem_frameGates hg
  set l := (radiusLayers (LocalProjection.framedLayers ℓ Ls)).flatten.map Prod.snd with hl
  have e1 : l = ((LocalProjection.framedLayers ℓ Ls).map Prod.snd).flatten :=
    map_snd_flatten_radiusLayers _
  have e2 : gprod (Ls.map Prod.snd).flatten = gprod (us ++ l) := by
    rw [e1]; exact LocalProjection.gprod_eq_frame_mul h.disjoint
  have e3 : ∀ i, gateRow (Ls.map Prod.snd).flatten w i = gprod us * gateRow l w i * (gprod us)ᴴ :=
    fun i => by
      rw [← ginv_eq_conjTranspose hU, ← gateRow_append, gateRow, gateRow, e2, ginv_congr e2]
  have hu := gprod_mem_unitary hU
  have hu1 : (gprod us)ᴴ * gprod us = 1 := Unitary.star_mul_self_of_mem hu
  have h5 := rowHam_gap (gateRow_mul_self (Ls.map Prod.snd).flatten w)
    (gateRow_comm (Ls.map Prod.snd).flatten w) (χ := 1 / 2) (fun i => ?_) J k
  · norm_num at h5 ⊢
    exact h5
  · refine (sum_congr rfl fun j _ => ?_).trans_le (hN.small i)
    have e4 : gateRow (Ls.map Prod.snd).flatten w i * (gateRow (Ls.map Prod.snd).flatten w j)ᴴ -
        (gateRow (Ls.map Prod.snd).flatten w j)ᴴ * gateRow (Ls.map Prod.snd).flatten w i =
        gprod us * (gateRow l w i * (gateRow l w j)ᴴ - (gateRow l w j)ᴴ * gateRow l w i) *
          (gprod us)ᴴ := by
      rw [e3 i, e3 j, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      have e5 : ∀ B : Op V q, (gprod us)ᴴ * (gprod us * B) = B := fun B => by
        rw [← Matrix.mul_assoc, hu1, Matrix.one_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, e5]
    have hu' : (gprod us)ᴴ ∈ unitary (Op V q) := Unitary.star_mem hu
    rw [e4, CStarRing.norm_mul_mem_unitary _ hu', CStarRing.norm_mem_unitary_mul _ hu]

/-- **Sublists.** The hypotheses on the list of gates pass to every sublist in its inherited order, with the
same constants. A removed layer is kept as an empty one. -/
theorem PreparationList.sublist {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ}
    {K M ℓ : ℕ} {c : ℝ} {Ls Ls' : List (ℕ × List (Gate V q))} (h : PreparationList dist K M ℓ c Ls)
    (hs : List.Forall₂ (fun p' p => p'.1 = p.1 ∧ p'.2.Sublist p.2) Ls' Ls) :
    PreparationList dist K M ℓ c Ls' := by
  have h1 : Ls'.map Prod.fst = Ls.map Prod.fst := by
    clear h
    induction hs with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons, List.map_cons, h.1, ih]
  have h2 : ∀ p' ∈ Ls', ∃ p ∈ Ls, p'.1 = p.1 ∧ p'.2.Sublist p.2 := by
    clear h h1
    induction hs with
    | nil => simp
    | @cons p' p _ _ h _ ih =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨p, List.mem_cons_self, h⟩
      · obtain ⟨p₁, h3, h4⟩ := ih r hr
        exact ⟨p₁, List.mem_cons_of_mem _ h3, h4⟩
  refine ⟨fun p' hp' => ?_, fun p' hp' => ?_, fun p' hp' g hg => ?_, ?_, fun r hr => ?_,
    fun p' hp' g hg => ?_⟩
  · obtain ⟨p, hp, -, h4⟩ := h2 p' hp'
    exact (h.disjoint p hp).sublist h4
  · obtain ⟨p, hp, h3, -⟩ := h2 p' hp'
    exact h3 ▸ h.le_len p hp
  · obtain ⟨p, hp, h3, h4⟩ := h2 p' hp'
    exact h3 ▸ h.diam p hp g (h4.subset hg)
  · have h3 : (Ls.map Prod.fst).Pairwise fun s t => t ≤ s := List.pairwise_map.mpr h.sorted
    rw [← h1] at h3
    exact List.pairwise_map.mp h3
  · rw [h1]; exact h.sum_len r hr
  · obtain ⟨p, hp, h3, h4⟩ := h2 p' hp'
    rw [h3]
    exact h.gates p hp g (h4.subset hg)

/-- **Lemma 38 on the torus**, for the list of gates of Section 20.1. -/
theorem exists_line_projection_torus (K M : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (ℓ₀ : ℕ) (c₂ : ℝ), 1 ≤ ℓ₀ ∧ 0 < c₂ ∧
    ∀ {L q ℓ : ℕ} [NeZero L] {Ls : List (ℕ × List (Gate (Site L) q))}, ℓ₀ ≤ ℓ →
      PreparationList Site.dist K M ℓ c Ls →
      ∀ (w : Word (Site L) q) {ψ : Word (Site L) q → ℂ}, vnorm ψ = 1 →
        (∃ a : ℂ, ψ = a • (gprod (Ls.map Prod.snd).flatten *ᵥ Pi.single w 1)) →
      ∀ (J X : Finset (Site L)) {A : Op (Site L) q} {l : ℕ}, SupportedOn X A → ‖A‖ ≤ 1 →
        (∀ i ∉ J, ∀ x ∈ X, l + K * M * ℓ ≤ Site.dist x i) →
        vnorm ((rowProj (gateRow (Ls.map Prod.snd).flatten w) J - ket ψ) *ᵥ (A *ᵥ ψ)) ≤
          (2 + 256 * (1 + K * M * ℓ) ^ 2 * #X) * Real.exp (-(c₂ * (l * Real.log ℓ))) := by
  obtain ⟨ℓ₀, c₂, h1, h2, h3⟩ := exists_line_projection_of_preparation K M 4 2 hc
  refine ⟨ℓ₀, c₂, h1, h2, fun {L q ℓ} _ {Ls} hℓ h w {ψ} hψ1 hψ J X {A l} hA hA1 hl => ?_⟩
  refine (h3 hℓ Site.isDist card_distBall_site_le h w hψ1 hψ J X hA hA1 hl).trans_eq ?_
  norm_num

/-! ### Branches and thermal corrections as lists of gates -/

section Branch
variable {L : ℕ} [NeZero L] {q K M ℓ k : ℕ} {c : ℝ}

/-- **The first layers.** A branch product at the length `ℓ` can be added at the right end of the list, where
it acts first. -/
theorem PreparationList.append_branch {Ts : List (ℕ × List (Gate (Site L) q))}
    (hT : PreparationList Site.dist K M ℓ c Ts) {G : List (List (Gate (Site L) q))}
    (hG : IsBranch k (K * ℓ) (Real.exp (-(c * (ℓ * Real.log ℓ)))) G) :
    PreparationList Site.dist K (M + k) ℓ c (Ts ++ G.map fun l => (ℓ, l)) := by
  have hmem : ∀ p ∈ Ts ++ G.map (fun l => (ℓ, l)), p ∈ Ts ∨ p.1 = ℓ ∧ p.2 ∈ G := fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact Or.inl hp
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
      exact Or.inr ⟨rfl, hl⟩
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp g hg x hx y hy => ?_, ?_, fun r hr => ?_,
    fun p hp g hg => ?_⟩
  · rcases hmem p hp with hp | ⟨-, h2⟩
    exacts [hT.disjoint p hp, (hG.1.2 _ h2).1]
  · rcases hmem p hp with hp | ⟨h1, -⟩
    exacts [hT.le_len p hp, h1.ge]
  · rcases hmem p hp with hp | ⟨h1, h2⟩
    · exact hT.diam p hp g hg x hx y hy
    · rw [h1]; exact (hG.1.2 _ h2).2 g hg x hx y hy
  · refine List.pairwise_append.mpr ⟨hT.sorted, ?_, fun p hp p' hp' => ?_⟩
    · exact List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => le_rfl)
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp'
      exact hT.le_len p hp
  · have h1 : (((G.map fun l => (ℓ, l)).map Prod.fst).filter fun s => decide (s ≤ r)).sum ≤ k * r := by
      rw [List.map_map, List.filter_eq_self.mpr fun s hs => by
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hs
        simpa using hr]
      have h2 : (G.map (Prod.fst ∘ fun l => (ℓ, l))).sum = G.length * ℓ := by
        rw [show (Prod.fst ∘ fun l : List (Gate (Site L) q) => (ℓ, l)) = fun _ => ℓ from rfl,
          List.map_const', List.sum_replicate, smul_eq_mul]
      rw [h2]
      exact Nat.mul_le_mul hG.1.1 hr
    rw [List.map_append, List.filter_append, List.sum_append, add_mul]
    exact add_le_add (hT.sum_len r hr) h1
  · rcases hmem p hp with hp | ⟨h1, h2⟩
    · exact hT.gates p hp g hg
    · rw [h1]
      exact (hG.2 g (List.mem_flatten.mpr ⟨_, h2, hg⟩)).imp (fun h => ⟨rfl, h⟩) id

theorem flatten_append_branch (Ts : List (ℕ × List (Gate (Site L) q)))
    (G : List (List (Gate (Site L) q))) (ℓ : ℕ) :
    ((Ts ++ G.map fun l => (ℓ, l)).map Prod.snd).flatten = (Ts.map Prod.snd).flatten ++ G.flatten := by
  rw [List.map_append, List.flatten_append, List.map_map]
  congr 2
  exact List.map_id _

/-- The layers of the stages `j < n` with the lengths `len j`, the last stage first. -/
def stageList (len : ℕ → ℕ) (T : ℕ → List (List (Gate (Site L) q))) :
    ℕ → List (ℕ × List (Gate (Site L) q))
  | 0 => []
  | n + 1 => ((T n).map fun l => (len n, l)) ++ stageList len T n

theorem gprod_stageList (len : ℕ → ℕ) (T : ℕ → List (List (Gate (Site L) q))) (n : ℕ) :
    gprod ((stageList len T n).map Prod.snd).flatten =
      ((List.range n).reverse.map fun j => gprod (T j).flatten).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stageList, List.map_append, List.flatten_append, gprod_append, ih, List.range_succ,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons,
      List.map_map]
    congr 3
    exact List.map_id _

theorem mem_stageList {len : ℕ → ℕ} {T : ℕ → List (List (Gate (Site L) q))} {n : ℕ}
    {p : ℕ × List (Gate (Site L) q)} (h : p ∈ stageList len T n) : ∃ j < n, p.1 = len j ∧ p.2 ∈ T j := by
  induction n with
  | zero => simp [stageList] at h
  | succ n ih =>
    rw [stageList] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      exact ⟨n, Nat.lt_succ_self n, rfl, hl⟩
    · obtain ⟨j, hj, h⟩ := ih h
      exact ⟨j, hj.trans (Nat.lt_succ_self n), h⟩

/-- The lengths up to `r` in a list of stages with doubling lengths. -/
theorem sum_stageList_le {len : ℕ → ℕ} {T : ℕ → List (List (Gate (Site L) q))} {n : ℕ}
    (hlen : ∀ j, j + 1 < n → 2 * len j ≤ len (j + 1)) (hT : ∀ j < n, (T j).length ≤ k) (r : ℕ) :
    (((stageList len T n).map Prod.fst).filter fun s => decide (s ≤ r)).sum ≤ 2 * k * r ∧
      ∀ m, n = m + 1 →
        (((stageList len T n).map Prod.fst).filter fun s => decide (s ≤ r)).sum ≤ 2 * k * len m := by
  induction n with
  | zero => exact ⟨by simp [stageList], fun m h => absurd h (Nat.succ_ne_zero m).symm⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj => hlen j (by omega)) fun j hj => hT j (by omega)
    have e : ((((T n).map fun l => (len n, l)).map Prod.fst).filter fun s => decide (s ≤ r)).sum =
        if len n ≤ r then (T n).length * len n else 0 := by
      rw [List.map_map, show (Prod.fst ∘ fun l : List (Gate (Site L) q) => (len n, l)) =
        fun _ => len n from rfl, List.map_const']
      split_ifs with h
      · rw [List.filter_eq_self.mpr fun s hs => by simpa [List.eq_of_mem_replicate hs] using h,
          List.sum_replicate, smul_eq_mul]
      · rw [List.filter_eq_nil_iff.mpr fun s hs => by simpa [List.eq_of_mem_replicate hs] using h]
        rfl
    have h1 : (((stageList len T (n + 1)).map Prod.fst).filter fun s => decide (s ≤ r)).sum =
        (if len n ≤ r then (T n).length * len n else 0) +
          (((stageList len T n).map Prod.fst).filter fun s => decide (s ≤ r)).sum := by
      rw [stageList, List.map_append, List.filter_append, List.sum_append, e]
    have h2 : (T n).length * len n ≤ k * len n := Nat.mul_le_mul_right _ (hT n (Nat.lt_succ_self n))
    have h3 : (((stageList len T (n + 1)).map Prod.fst).filter fun s => decide (s ≤ r)).sum ≤
        2 * k * len n := by
      have h4 : (((stageList len T n).map Prod.fst).filter fun s => decide (s ≤ r)).sum ≤ k * len n := by
        rcases n with _ | m
        · simp [stageList]
        · refine (ih2 m rfl).trans ?_
          calc 2 * k * len m = k * (2 * len m) := by ring
            _ ≤ k * len (m + 1) := Nat.mul_le_mul_left k (hlen m (Nat.lt_succ_self _))
      have h5 : (if len n ≤ r then (T n).length * len n else 0) ≤ k * len n := by
        split_ifs
        exacts [h2, Nat.zero_le _]
      rw [h1]
      calc _ ≤ k * len n + k * len n := add_le_add h5 h4
        _ = _ := by ring
    refine ⟨?_, fun m hm => by obtain rfl := Nat.succ_injective hm; exact h3⟩
    by_cases hr : len n ≤ r
    · exact h3.trans (Nat.mul_le_mul_left _ hr)
    · rw [h1, if_neg hr, zero_add]; exact ih1

/-- **The thermal corrections.** Stages of at most `k` layers, whose lengths at least double from one stage
to the next, form a list as in Section 20.1. -/
theorem preparationList_stageList {len : ℕ → ℕ} {T : ℕ → List (List (Gate (Site L) q))} {n : ℕ}
    (hlen : ∀ j, j + 1 < n → 2 * len j ≤ len (j + 1)) (hℓ : ∀ j < n, ℓ ≤ len j)
    (hT : ∀ j < n, Layered k (K * len j) (T j))
    (hsize : ∀ j < n, ∀ g ∈ (T j).flatten, g.size ≤ Real.exp (-(c * (len j * Real.log (len j))))) :
    PreparationList Site.dist K (2 * k) ℓ c (stageList len T n) := by
  have hmono : ∀ i j, i ≤ j → j < n → len i ≤ len j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (by have := hlen j hj; omega)
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp g hg => ?_, ?_,
    fun r _ => (sum_stageList_le hlen (fun j hj => (hT j hj).1) r).1, fun p hp g hg => ?_⟩
  · obtain ⟨j, hj, -, h2⟩ := mem_stageList hp
    exact ((hT j hj).2 _ h2).1
  · obtain ⟨j, hj, h1, -⟩ := mem_stageList hp
    exact h1 ▸ hℓ j hj
  · obtain ⟨j, hj, h1, h2⟩ := mem_stageList hp
    rw [h1]
    exact fun x hx y hy => ((hT j hj).2 _ h2).2 g hg x hx y hy
  · clear hℓ hT hsize hlen
    induction n with
    | zero => exact List.Pairwise.nil
    | succ n ih =>
      rw [stageList]
      refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => le_rfl),
        ih fun i j hij hj => hmono i j hij (by omega), fun p hp p' hp' => ?_⟩
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨j, hj, h1, -⟩ := mem_stageList hp'
      rw [h1]
      exact hmono j n hj.le (Nat.lt_succ_self n)
  · obtain ⟨j, hj, h1, h2⟩ := mem_stageList hp
    rw [h1]
    exact Or.inr (hsize j hj g (List.mem_flatten.mpr ⟨_, h2, hg⟩))

end Branch

end GibbsDepth
