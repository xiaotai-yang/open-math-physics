import GibbsDepth.Spectral
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Sections 6.2 and 11.3: pure ensembles with one prescribed marginal

* `exists_pure_ensemble`: Lemma 4. Every density matrix on `AB` is a finite average of projectors on
  unit vectors whose marginals on `A` are all close to its own, if its marginal on `B` has small
  purity.
* `one_mixed_spin`: Lemma 16. A channel is a finite average of maps `X ↦ W (X ⊗ 1/q) W†` with every
  `W` close to an isometry. `spin_law_reference` is the same identity with a reference system.

The random signs of the paper are functions `s : ι → Bool` with the uniform average `𝔼 s`, so all
expectations below are finite sums. Partial traces are `CkgGap.matPtrace2` (over the second factor)
and `CkgGap.matPtrace1` (over the first factor).
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators Kronecker

namespace GibbsDepth

/-! ### Averages over independent signs -/

namespace Signs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign of a coin: `true` is `1` and `false` is `-1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- Turn over the coin with label `a`. -/
def turn (a : ι) (s : ι → Bool) : ι → Bool := Function.update s a (!(s a))

omit [Fintype ι] in
theorem turn_self (a : ι) (s : ι → Bool) : turn a s a = !(s a) := by simp [turn]

omit [Fintype ι] in
theorem turn_of_ne {a b : ι} (h : b ≠ a) (s : ι → Bool) : turn a s b = s b := by simp [turn, h]

omit [Fintype ι] in
theorem turn_turn (a : ι) (s : ι → Bool) : turn a (turn a s) = s := by
  funext b
  rcases eq_or_ne b a with rfl | h
  · simp [turn_self]
  · simp [turn_of_ne h]

/-- Averaging over the coin with label `a` first. -/
theorem expect_turn (a : ι) {F G : (ι → Bool) → ℝ} (h : ∀ s, F s + F (turn a s) = 2 * G s) :
    𝔼 s, F s = 𝔼 s, G s := by
  have h1 : 𝔼 s, F (turn a s) = 𝔼 s, F s :=
    Fintype.expect_equiv (Function.Involutive.toPerm _ (turn_turn a)) _ _ fun _ => rfl
  have h2 : 𝔼 s, F s + 𝔼 s, F (turn a s) = 2 * 𝔼 s, G s := by
    rw [← expect_add_distrib, mul_expect]
    exact expect_congr rfl fun s _ => h s
  linarith

/-! #### Fourth moments, Eqs. (74)-(75) -/

/-- Second moment after separating one sign. -/
theorem expect_sq_split (a : ι) {g h : (ι → Bool) → ℝ} (hg : ∀ s, g (turn a s) = g s)
    (hh : ∀ s, h (turn a s) = h s) :
    𝔼 s, (g s + sgn (s a) * h s) ^ 2 = 𝔼 s, g s ^ 2 + 𝔼 s, h s ^ 2 := by
  rw [← expect_add_distrib]
  refine expect_turn a fun s => ?_
  rw [hg, hh, turn_self, sgn_not]
  linear_combination 2 * h s ^ 2 * sgn_mul_self (s a)

/-- Fourth moment after separating one sign, the equality in Eq. (74). -/
theorem expect_four_split (a : ι) {g h : (ι → Bool) → ℝ} (hg : ∀ s, g (turn a s) = g s)
    (hh : ∀ s, h (turn a s) = h s) :
    𝔼 s, (g s + sgn (s a) * h s) ^ 4 =
      𝔼 s, g s ^ 4 + 6 * 𝔼 s, g s ^ 2 * h s ^ 2 + 𝔼 s, h s ^ 4 := by
  rw [mul_expect, ← expect_add_distrib, ← expect_add_distrib]
  refine expect_turn a fun s => ?_
  rw [hg, hh, turn_self, sgn_not]
  linear_combination (12 * g s ^ 2 * h s ^ 2 +
    2 * h s ^ 4 * (sgn (s a) * sgn (s a) + 1)) * sgn_mul_self (s a)

/-- One step of the induction on the number of signs. If `‖g‖₄² ≤ K ‖g‖₂²` and `‖h‖₄² ≤ L ‖h‖₂²`
with `3L ≤ K`, then `f = g + s_a h` obeys `‖f‖₄² ≤ K ‖f‖₂²`. -/
theorem four_step (a : ι) {g h : (ι → Bool) → ℝ} (hg : ∀ s, g (turn a s) = g s)
    (hh : ∀ s, h (turn a s) = h s) {K L : ℝ} (hL : 0 ≤ L) (hKL : 3 * L ≤ K)
    (h1 : 𝔼 s, g s ^ 4 ≤ (K * 𝔼 s, g s ^ 2) ^ 2) (h2 : 𝔼 s, h s ^ 4 ≤ (L * 𝔼 s, h s ^ 2) ^ 2) :
    𝔼 s, (g s + sgn (s a) * h s) ^ 4 ≤ (K * 𝔼 s, (g s + sgn (s a) * h s) ^ 2) ^ 2 := by
  rw [expect_sq_split a hg hh, expect_four_split a hg hh]
  have hG : 0 ≤ 𝔼 s, g s ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hH : 0 ≤ 𝔼 s, h s ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hH4 : 0 ≤ 𝔼 s, h s ^ 4 := expect_nonneg fun _ _ => by positivity
  have hC : (𝔼 s, g s ^ 2 * h s ^ 2) ^ 2 ≤ (𝔼 s, g s ^ 4) * 𝔼 s, h s ^ 4 := by
    refine (expect_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
    simp only [← pow_mul]
  have hK : 0 ≤ K := by linarith
  generalize 𝔼 s, g s ^ 2 = G at *
  generalize 𝔼 s, h s ^ 2 = H at *
  generalize 𝔼 s, g s ^ 4 = G4 at *
  generalize 𝔼 s, h s ^ 4 = H4 at *
  generalize 𝔼 s, g s ^ 2 * h s ^ 2 = C at *
  have hC' : C ≤ (K * G) * (L * H) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc C ^ 2 ≤ G4 * H4 := hC
      _ ≤ (K * G) ^ 2 * (L * H) ^ 2 := mul_le_mul h1 h2 hH4 (sq_nonneg _)
      _ = (K * G * (L * H)) ^ 2 := by ring
  have h3 : (3 * L) * (K * (G * H)) ≤ K * (K * (G * H)) :=
    mul_le_mul_of_nonneg_right hKL (by positivity)
  have h4 : (L * H) ^ 2 ≤ (K * H) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hH) 2
  nlinarith

/-- **Eq. (75)** for affine functions of independent signs. -/
theorem four_affine (S : Finset ι) (c : ℝ) (l : ι → ℝ) :
    𝔼 s : ι → Bool, (c + ∑ b ∈ S, l b * sgn (s b)) ^ 4 ≤
      (3 * 𝔼 s : ι → Bool, (c + ∑ b ∈ S, l b * sgn (s b)) ^ 2) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty, add_zero, Fintype.expect_const]
    nlinarith [sq_nonneg (c ^ 2)]
  | insert a S ha ih =>
    have e : ∀ s : ι → Bool, c + ∑ b ∈ insert a S, l b * sgn (s b) =
        (c + ∑ b ∈ S, l b * sgn (s b)) + sgn (s a) * l a := fun s => by
      rw [sum_insert ha]; ring
    simp only [e]
    refine four_step a (h := fun _ => l a) (fun s => ?_) (fun _ => rfl) zero_le_one (by norm_num)
      ih ?_
    · congr 1
      exact sum_congr rfl fun b hb => by rw [turn_of_ne (ne_of_mem_of_not_mem hb ha)]
    · simp only [Fintype.expect_const]
      exact le_of_eq (by ring)

/-- **Eq. (75)** for polynomials of degree at most two in independent signs. -/
theorem four_quadratic (S : Finset ι) (c : ℝ) (l : ι → ℝ) (q : ι → ι → ℝ) :
    𝔼 s : ι → Bool, (c + ∑ b ∈ S, l b * sgn (s b) +
        ∑ a ∈ S, ∑ b ∈ S, q a b * (sgn (s a) * sgn (s b))) ^ 4 ≤
      (9 * 𝔼 s : ι → Bool, (c + ∑ b ∈ S, l b * sgn (s b) +
        ∑ a ∈ S, ∑ b ∈ S, q a b * (sgn (s a) * sgn (s b))) ^ 2) ^ 2 := by
  induction S using Finset.induction_on generalizing c with
  | empty =>
    simp only [sum_empty, add_zero, Fintype.expect_const]
    nlinarith [sq_nonneg (c ^ 2)]
  | insert a S ha ih =>
    have e : ∀ s : ι → Bool, c + ∑ b ∈ insert a S, l b * sgn (s b) +
        ∑ x ∈ insert a S, ∑ y ∈ insert a S, q x y * (sgn (s x) * sgn (s y)) =
        ((c + q a a) + ∑ b ∈ S, l b * sgn (s b) +
          ∑ x ∈ S, ∑ y ∈ S, q x y * (sgn (s x) * sgn (s y))) +
        sgn (s a) * (l a + ∑ b ∈ S, (q a b + q b a) * sgn (s b)) := fun s => by
      simp only [sum_insert ha, sum_add_distrib, add_mul, mul_add, mul_sum]
      have h1 : ∑ i ∈ S, q a i * (sgn (s a) * sgn (s i)) =
          ∑ i ∈ S, sgn (s a) * (q a i * sgn (s i)) := sum_congr rfl fun i _ => by ring
      have h2 : ∑ i ∈ S, q i a * (sgn (s i) * sgn (s a)) =
          ∑ i ∈ S, sgn (s a) * (q i a * sgn (s i)) := sum_congr rfl fun i _ => by ring
      rw [h1, h2, sgn_mul_self]
      ring
    simp only [e]
    refine four_step a (fun s => ?_) (fun s => ?_) (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)
      (ih _) (four_affine S _ _)
    · congr 1
      · congr 1
        exact sum_congr rfl fun b hb => by rw [turn_of_ne (ne_of_mem_of_not_mem hb ha)]
      · exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
          rw [turn_of_ne (ne_of_mem_of_not_mem hx ha), turn_of_ne (ne_of_mem_of_not_mem hy ha)]
    · congr 1
      exact sum_congr rfl fun b hb => by rw [turn_of_ne (ne_of_mem_of_not_mem hb ha)]

/-- Interpolation between the first and the fourth moment: `‖f‖₄² ≤ K ‖f‖₂²` implies
`‖f‖₂ ≤ K ‖f‖₁`. The proof applies Cauchy–Schwarz to `|f|^{1/2} |f|^{3/2}` and to `|f| f²`. -/
theorem second_le_first {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) {K : ℝ}
    (h : 𝔼 s, f s ^ 4 ≤ (K * 𝔼 s, f s ^ 2) ^ 2) : 𝔼 s, f s ^ 2 ≤ (K * 𝔼 s, |f s|) ^ 2 := by
  have h1 : (𝔼 s, f s ^ 2) ^ 2 ≤ (𝔼 s, |f s|) * 𝔼 s, |f s| ^ 3 := by
    have := expect_mul_sq_le_sq_mul_sq univ (fun s => √|f s|) (fun s => √|f s| * |f s|)
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
    · congr 1
      refine expect_congr rfl fun s _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul_abs_self, sq]
    · congr 1 <;> refine expect_congr rfl fun s _ => ?_
      · exact Real.sq_sqrt (abs_nonneg _)
      · rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
  have h2 : (𝔼 s, |f s| ^ 3) ^ 2 ≤ (𝔼 s, f s ^ 2) * 𝔼 s, f s ^ 4 := by
    have := expect_mul_sq_le_sq_mul_sq univ (fun s => |f s|) (fun s => f s ^ 2)
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
    · congr 1
      refine expect_congr rfl fun s _ => ?_
      rw [← sq_abs (f s)]; ring
    · congr 1 <;> refine expect_congr rfl fun s _ => ?_
      · exact sq_abs _
      · ring
  have p1 : 0 ≤ 𝔼 s, |f s| := expect_nonneg fun _ _ => abs_nonneg _
  have p2 : 0 ≤ 𝔼 s, f s ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have p3 : 0 ≤ 𝔼 s, |f s| ^ 3 := expect_nonneg fun _ _ => by positivity
  generalize 𝔼 s, f s ^ 2 = m2 at *
  generalize 𝔼 s, f s ^ 4 = m4 at *
  generalize 𝔼 s, |f s| = m1 at *
  generalize 𝔼 s, |f s| ^ 3 = m3 at *
  rcases p2.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h3 : m2 ^ 3 * m2 ≤ m2 ^ 3 * (K * m1) ^ 2 := by
      calc m2 ^ 3 * m2 = (m2 ^ 2) ^ 2 := by ring
        _ ≤ (m1 * m3) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = m1 ^ 2 * m3 ^ 2 := by ring
        _ ≤ m1 ^ 2 * (m2 * (K * m2) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left h p2
        _ = m2 ^ 3 * (K * m1) ^ 2 := by ring
    exact le_of_mul_le_mul_left h3 (by positivity)

/-! #### Keeping the average exact, Eq. (76) -/

/-- **Eq. (76).** If the bad event has probability at most `2/32² = 1/512`, a function of mean zero
with `‖f‖₂ ≤ 9 ‖f‖₁` is nonpositive at some good point. -/
theorem exists_good_nonpos {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (good : Ω → Prop)
    [DecidablePred good] (h0 : 𝔼 s, f s = 0) (h2 : 𝔼 s, f s ^ 2 ≤ (9 * 𝔼 s, |f s|) ^ 2)
    (hbad : 𝔼 s, (if good s then (0 : ℝ) else 1) ≤ 1 / 512) : ∃ s, good s ∧ f s ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have h3 : 𝔼 s, |f s| ≤ 2 * 𝔼 s, (if good s then (0 : ℝ) else 1) * |f s| := by
    have : 𝔼 s, |f s| = 𝔼 s, (|f s| - f s) := by rw [expect_sub_distrib, h0, sub_zero]
    rw [this, mul_expect]
    refine expect_le_expect fun s _ => ?_
    by_cases hs : good s
    · simp [hs, abs_of_pos (hcon s hs)]
    · simp only [hs, if_false, one_mul]
      linarith [neg_abs_le (f s)]
  have h4 : (𝔼 s, (if good s then (0 : ℝ) else 1) * |f s|) ^ 2 ≤ 1 / 512 * 𝔼 s, f s ^ 2 := by
    refine (expect_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have e1 : 𝔼 s, (if good s then (0 : ℝ) else 1) ^ 2 = 𝔼 s, (if good s then (0 : ℝ) else 1) :=
      expect_congr rfl fun s _ => by split_ifs <;> norm_num
    have e2 : 𝔼 s, |f s| ^ 2 = 𝔼 s, f s ^ 2 := expect_congr rfl fun s _ => sq_abs _
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hbad (expect_nonneg fun _ _ => sq_nonneg _)
  have p1 : 0 ≤ 𝔼 s, |f s| := expect_nonneg fun _ _ => abs_nonneg _
  have h5 : 𝔼 s, |f s| = 0 := by
    have h6 := pow_le_pow_left₀ p1 h3 2
    nlinarith
  have h7 := (Fintype.expect_eq_zero_iff_of_nonneg (fun s => abs_nonneg (f s))).mp h5
  have h8 : ∀ s, ¬ good s := fun s hs => by
    have := congrFun h7 s
    simp only [Pi.zero_apply, abs_eq_zero] at this
    exact absurd (hcon s hs) (by rw [this]; exact lt_irrefl 0)
  simp only [h8, if_false, Fintype.expect_const] at hbad
  norm_num at hbad

/-- The mean of a quadratic form without diagonal terms vanishes. -/
theorem expect_quadratic (q : ι → ι → ℝ) (hq : ∀ a, q a a = 0) :
    𝔼 s : ι → Bool, ∑ a, ∑ b, q a b * (sgn (s a) * sgn (s b)) = 0 := by
  rw [expect_sum_comm]
  refine sum_eq_zero fun a _ => ?_
  rw [expect_sum_comm]
  refine sum_eq_zero fun b _ => ?_
  rcases eq_or_ne a b with rfl | h
  · simp [hq]
  · rw [expect_turn b (G := fun _ => 0) fun s => ?_]
    · simp
    · rw [turn_self, turn_of_ne h, sgn_not]; ring

/-- **Keeping the average exact.** Let `M a b` be points of a real normed space and suppose that the
random point `∑ s_a s_b M a b` is good with probability at least `1 - 1/512`. Then its mean
`∑ M a a` is a convex combination of good points. -/
theorem mean_mem_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : ι → ι → E)
    (good : (ι → Bool) → Prop) [DecidablePred good]
    (hbad : 𝔼 s, (if good s then (0 : ℝ) else 1) ≤ 1 / 512) :
    ∑ a, M a a ∈ convexHull ℝ
      ((fun s : ι → Bool => ∑ a, ∑ b, (sgn (s a) * sgn (s b)) • M a b) '' {s | good s}) := by
  by_contra hout
  -- a separating functional would be a quadratic polynomial of mean zero, as in Eq. (73)
  obtain ⟨φ, u, hu, hφ⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((Set.toFinite _).isClosed_convexHull ℝ) hout
  let q : ι → ι → ℝ := fun a b => if a = b then 0 else φ (M a b)
  have hq : ∀ s : ι → Bool, φ (∑ a, ∑ b, (sgn (s a) * sgn (s b)) • M a b) =
      φ (∑ a, M a a) + ∑ a, ∑ b, q a b * (sgn (s a) * sgn (s b)) := by
    intro s
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase univ (fun b => q a b * _) (mem_univ a),
      sgn_mul_self, one_mul]
    simp only [q, if_true, zero_mul, zero_add]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    rw [if_neg (ne_of_mem_erase hb).symm, mul_comm]
  have h4 := four_quadratic (univ : Finset ι) 0 (fun _ => 0) q
  simp only [zero_mul, sum_const_zero, add_zero, zero_add] at h4
  obtain ⟨s, hs, hs0⟩ := exists_good_nonpos _ good (expect_quadratic q fun a => by simp [q])
    (second_le_first _ h4) hbad
  have h5 := hφ _ (subset_convexHull ℝ _ ⟨s, hs, rfl⟩)
  simp only [hq] at h5
  linarith

/-! #### Second moments of vector-valued forms -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Second moment after separating one sign, for values in a real inner product space. -/
theorem expect_norm_sq_split (a : ι) {g h : (ι → Bool) → F} (hg : ∀ s, g (turn a s) = g s)
    (hh : ∀ s, h (turn a s) = h s) :
    𝔼 s, ‖g s + sgn (s a) • h s‖ ^ 2 = 𝔼 s, ‖g s‖ ^ 2 + 𝔼 s, ‖h s‖ ^ 2 := by
  rw [← expect_add_distrib]
  refine expect_turn a fun s => ?_
  rw [hg, hh, turn_self, sgn_not, neg_smul, ← sub_eq_add_neg]
  have h1 := parallelogram_law_with_norm ℝ (g s) (sgn (s a) • h s)
  have h2 : ‖sgn (s a) • h s‖ = ‖h s‖ := by
    rw [norm_smul]
    cases s a <;> simp [sgn]
  rw [h2] at h1
  linarith

/-- Independent signs are orthonormal in mean square. -/
theorem expect_norm_sq_linear (S : Finset ι) (l : ι → F) :
    𝔼 s : ι → Bool, ‖∑ b ∈ S, sgn (s b) • l b‖ ^ 2 = ∑ b ∈ S, ‖l b‖ ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp only [sum_insert ha, add_comm (sgn _ • l a)]
    rw [expect_norm_sq_split a (h := fun _ => l a) (fun s => ?_) (fun _ => rfl), ih,
      Fintype.expect_const, add_comm]
    exact sum_congr rfl fun b hb => by rw [turn_of_ne (ne_of_mem_of_not_mem hb ha)]

/-- The inequality in **Eq. (71)**: products of two different signs are orthonormal in mean square,
and each such product occurs twice in a quadratic form without diagonal terms. -/
theorem expect_norm_sq_quadratic (S : Finset ι) (q : ι → ι → F) (hq : ∀ a, q a a = 0) :
    𝔼 s : ι → Bool, ‖∑ a ∈ S, ∑ b ∈ S, (sgn (s a) * sgn (s b)) • q a b‖ ^ 2 ≤
      2 * ∑ a ∈ S, ∑ b ∈ S, ‖q a b‖ ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have e : ∀ s : ι → Bool, ∑ x ∈ insert a S, ∑ y ∈ insert a S, (sgn (s x) * sgn (s y)) • q x y =
        ∑ x ∈ S, ∑ y ∈ S, (sgn (s x) * sgn (s y)) • q x y +
        sgn (s a) • ∑ b ∈ S, sgn (s b) • (q a b + q b a) := fun s => by
      simp only [sum_insert ha, hq, smul_zero, zero_add, sum_add_distrib, smul_add, smul_sum,
        smul_smul]
      have h2 : ∑ i ∈ S, (sgn (s i) * sgn (s a)) • q i a =
          ∑ i ∈ S, (sgn (s a) * sgn (s i)) • q i a := sum_congr rfl fun i _ => by rw [mul_comm]
      rw [h2]
      abel
    simp only [e]
    rw [expect_norm_sq_split a (fun s => ?_) (fun s => ?_), expect_norm_sq_linear]
    · have h1 : ∑ b ∈ S, ‖q a b + q b a‖ ^ 2 ≤ ∑ b ∈ S, 2 * (‖q a b‖ ^ 2 + ‖q b a‖ ^ 2) := by
        refine sum_le_sum fun b _ => ?_
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (q a b) (q b a)) 2
        nlinarith [sq_nonneg (‖q a b‖ - ‖q b a‖)]
      rw [← mul_sum, sum_add_distrib] at h1
      simp only [sum_insert ha, hq, norm_zero, sum_add_distrib]
      linarith
    · exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
        rw [turn_of_ne (ne_of_mem_of_not_mem hx ha), turn_of_ne (ne_of_mem_of_not_mem hy ha)]
    · exact sum_congr rfl fun b hb => by rw [turn_of_ne (ne_of_mem_of_not_mem hb ha)]

end Signs

/-! ### Lemma 4 -/

section Marginal

open Signs

variable {ι A B : Type*} [Fintype ι] [Fintype A] [Fintype B]

/-- Passing from the Hilbert–Schmidt norm to the trace norm costs the root of the dimension. -/
theorem trNorm_le_sqrt_card_mul [DecidableEq A] (Y : Matrix A A ℂ) :
    trNorm Y ≤ √(Fintype.card A) * matHsNorm Y := by
  have h := trNorm_mul_le_hsNorm_mul_hsNorm (1 : Matrix A A ℂ) Y
  have h1 : matHsNorm (1 : Matrix A A ℂ) = √(Fintype.card A) := by
    rw [matHsNorm, matHsNormSq, matInner, conjTranspose_one, Matrix.one_mul, trace_one]
    simp
  rwa [Matrix.one_mul, h1] at h

/-- The projector on a signed sum of vectors. -/
theorem ket_signed_sum {n : Type*} (u : ι → n → ℂ) (s : ι → Bool) :
    ket (∑ a, sgn (s a) • u a) =
      ∑ a, ∑ b, (sgn (s a) * sgn (s b)) • vecMulVec (u a) (star (u b)) := by
  ext i j
  simp only [ket, vecMulVec_apply, Finset.sum_apply, Pi.smul_apply, Pi.star_apply, star_sum,
    Matrix.sum_apply, Matrix.smul_apply, sum_mul_sum, Complex.real_smul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- **Eqs. (70)-(72).** For `v = ∑ s_a u_a` and `σ = ∑ |u_a⟩⟨u_a|`, the mean square of the
Hilbert–Schmidt norm of `Tr_B |v⟩⟨v| - σ_A` is at most twice the purity of `σ_B`. -/
theorem expect_marginal_sq [DecidableEq ι] (u : ι → A × B → ℂ) :
    𝔼 s : ι → Bool, matHsNorm (matPtrace2 (ket (∑ a, sgn (s a) • u a)) -
        matPtrace2 (∑ a, ket (u a))) ^ 2 ≤
      2 * (trace (matPtrace1 (∑ a, ket (u a)) * matPtrace1 (∑ a, ket (u a)))).re := by
  -- the entries of `G G†` are those of the matrices `X_ab`, and `G† G` is the transpose of `σ_B`
  let G : Matrix (A × ι) B ℂ := fun x k => u x.2 (x.1, k)
  have hG : (trace (matPtrace1 (∑ a, ket (u a)) * matPtrace1 (∑ a, ket (u a)))).re =
      matHsNormSq (G * Gᴴ) := by
    have e : matPtrace1 (∑ a, ket (u a)) = (Gᴴ * G)ᵀ := by
      ext k l
      simp only [matPtrace1, Matrix.sum_apply, ket, vecMulVec_apply, transpose_apply,
        Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, G, Pi.star_apply]
      exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => mul_comm _ _
    rw [e, ← transpose_mul, trace_transpose, matHsNormSq, matInner, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm G]
    simp only [Matrix.mul_assoc]
  let q : A → A → ι → ι → ℂ := fun i j a b => if a = b then 0 else (G * Gᴴ) (i, a) (j, b)
  have hq : ∀ (s : ι → Bool) (i j : A), (matPtrace2 (ket (∑ a, sgn (s a) • u a)) -
      matPtrace2 (∑ a, ket (u a))) i j = ∑ a, ∑ b, (sgn (s a) * sgn (s b)) • q i j a b := by
    intro s i j
    have h1 : matPtrace2 (ket (∑ a, sgn (s a) • u a)) i j =
        ∑ a, ∑ b, (sgn (s a) * sgn (s b)) • (G * Gᴴ) (i, a) (j, b) := by
      rw [ket_signed_sum]
      simp only [matPtrace2, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
        Matrix.mul_apply, conjTranspose_apply, Pi.star_apply, G]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun b _ => (smul_sum).symm
    have h2 : matPtrace2 (∑ a, ket (u a)) i j = ∑ a, (G * Gᴴ) (i, a) (j, a) := by
      simp only [matPtrace2, Matrix.sum_apply, ket, vecMulVec_apply, Matrix.mul_apply,
        conjTranspose_apply, Pi.star_apply, G]
      exact sum_comm
    rw [Matrix.sub_apply, h1, h2, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← add_sum_erase _ _ (mem_univ a),
      ← add_sum_erase univ (fun b => _ • q i j a b) (mem_univ a), sgn_mul_self]
    simp only [q, if_true, Complex.real_smul, Complex.ofReal_one, one_mul, zero_add,
      add_sub_cancel_left]
    exact sum_congr rfl fun b hb => by rw [if_neg (ne_of_mem_erase hb).symm]
  simp only [matHsNorm_sq, matHsNormSq_eq_sum, hq]
  rw [hG, matHsNormSq_eq_sum]
  calc 𝔼 s : ι → Bool, ∑ i, ∑ j, ‖∑ a, ∑ b, (sgn (s a) * sgn (s b)) • q i j a b‖ ^ 2
      = ∑ i, ∑ j, 𝔼 s : ι → Bool, ‖∑ a, ∑ b, (sgn (s a) * sgn (s b)) • q i j a b‖ ^ 2 := by
        rw [expect_sum_comm]
        exact sum_congr rfl fun i _ => expect_sum_comm _ _ _
    _ ≤ ∑ i, ∑ j, 2 * ∑ a, ∑ b, ‖(G * Gᴴ) (i, a) (j, b)‖ ^ 2 := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        refine (expect_norm_sq_quadratic univ (q i j) fun a => by simp [q]).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        by_cases h : a = b
        · simp only [q, h, if_true, norm_zero, zero_pow two_ne_zero]; positivity
        · simp only [q, h, if_false, le_refl]
    _ = 2 * ∑ x, ∑ y, ‖(G * Gᴴ) x y‖ ^ 2 := by
        simp only [Fintype.sum_prod_type, mul_sum]
        exact sum_congr rfl fun i _ => sum_comm

/-- **Lemma 4 (Preserving a small marginal).** Every density matrix `σ` on `AB` is a finite average
of projectors on unit vectors `v` with `‖Tr_B |v⟩⟨v| - σ_A‖₁ ≤ 32 √(d_A Tr σ_B²)` for every `v`. -/
theorem exists_pure_ensemble {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {σ : Matrix (A × B) (A × B) ℂ} (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (v : Fin n → A × B → ℂ), (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1 ∧
      (∀ z, vnorm (v z) = 1) ∧ σ = ∑ z, (p z : ℂ) • ket (v z) ∧
      ∀ z, trNorm (matPtrace2 (ket (v z)) - matPtrace2 σ) ≤
        32 * √(Fintype.card A * (trace (matPtrace1 σ * matPtrace1 σ)).re) := by
  classical
  -- the eigenvectors, scaled by the square roots of the eigenvalues
  set p : A × B → ℝ := hσ.1.eigenvalues with hp
  have hp0 : ∀ a, 0 ≤ p a := hσ.eigenvalues_nonneg
  have hp1 : ∑ a, p a = 1 := by
    have h : ((∑ a, p a : ℝ) : ℂ) = 1 := by
      rw [← htr, hσ.1.trace_eq_sum_eigenvalues, Complex.ofReal_sum]
      rfl
    exact_mod_cast h
  set U : Matrix (A × B) (A × B) ℂ := (hσ.1.eigenvectorUnitary : Matrix (A × B) (A × B) ℂ) with hU
  have hUu : U ∈ unitary (Matrix (A × B) (A × B) ℂ) := hσ.1.eigenvectorUnitary.2
  let u : A × B → A × B → ℂ := fun a x => U x a * (√(p a) : ℂ)
  have hsum : ∑ a, ket (u a) = σ := by
    conv_rhs => rw [← hermFn_eq_spectral hσ.1]
    ext x y
    simp only [hermFn, Matrix.sum_apply, ket, vecMulVec_apply, Pi.star_apply, u,
      Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, id]
    refine sum_congr rfl fun a _ => ?_
    have h1 : (√(p a) : ℂ) * (√(p a) : ℂ) = (p a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp0 a)]
    have h2 : star (√(p a) : ℂ) = (√(p a) : ℂ) := Complex.conj_ofReal _
    change U x a * (√(p a) : ℂ) * star (U y a * (√(p a) : ℂ)) = U x a * (p a : ℂ) * star (U y a)
    rw [star_mul', h2, ← h1]
    ring
  -- the random unit vector of Eq. (69)
  let v : (A × B → Bool) → A × B → ℂ := fun s => ∑ a, sgn (s a) • u a
  have hv : ∀ s, vnorm (v s) = 1 := by
    intro s
    have h1 : v s = U *ᵥ fun a => ((sgn (s a) * √(p a) : ℝ) : ℂ) := by
      funext x
      simp only [v, u, Finset.sum_apply, Pi.smul_apply, mulVec, dotProduct, Complex.real_smul]
      refine sum_congr rfl fun a _ => ?_
      push_cast; ring
    have h2 : vnorm (v s) ^ 2 = 1 := by
      rw [h1, vnorm_unitary_mulVec hUu, vnorm_sq, ← hp1]
      refine sum_congr rfl fun a _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hp0 a), sq,
        sgn_mul_self, one_mul]
    exact (pow_eq_one_iff_of_nonneg (vnorm_nonneg _) two_ne_zero).mp h2
  -- the purity of the marginal is positive
  set K : ℝ := Fintype.card A * (trace (matPtrace1 σ * matPtrace1 σ)).re with hK
  have hK0 : 0 < K := by
    have hS := posSemidef_matPtrace1 hσ
    have h1 : (trace (matPtrace1 σ * matPtrace1 σ)).re = matHsNormSq (matPtrace1 σ) := by
      rw [matHsNormSq, matInner, hS.1.eq]
    have h2 : 0 < matHsNormSq (matPtrace1 σ) := by
      refine lt_of_le_of_ne (matHsNormSq_nonneg _) fun h0 => ?_
      have h3 : matPtrace1 σ = 0 := by
        rw [matHsNormSq_eq_sum] at h0
        ext i j
        have h4 := (sum_eq_zero_iff_of_nonneg fun i _ =>
          sum_nonneg fun j _ => sq_nonneg ‖matPtrace1 σ i j‖).mp h0.symm i (mem_univ i)
        have h5 := (sum_eq_zero_iff_of_nonneg fun j _ =>
          sq_nonneg ‖matPtrace1 σ i j‖).mp h4 j (mem_univ j)
        simpa using h5
      have h4 := trace_matPtrace1 σ
      rw [h3, htr, trace_zero] at h4
      exact zero_ne_one h4
    have h3 : 0 < Fintype.card A := by
      refine Fintype.card_pos_iff.mpr ?_
      by_contra hA
      rw [not_nonempty_iff] at hA
      rw [trace, Fintype.sum_empty] at htr
      exact zero_ne_one htr
    rw [hK, h1]
    exact mul_pos (by exact_mod_cast h3) h2
  -- Markov's inequality
  let good : (A × B → Bool) → Prop := fun s =>
    trNorm (matPtrace2 (ket (v s)) - matPtrace2 σ) ≤ 32 * √K
  have hbad : 𝔼 s, (if good s then (0 : ℝ) else 1) ≤ 1 / 512 := by
    have h1 := expect_marginal_sq u
    rw [hsum] at h1
    have h2 : 𝔼 s, (512 * (2 * K)) * (if good s then (0 : ℝ) else 1) ≤ 2 * K := by
      calc 𝔼 s, (512 * (2 * K)) * (if good s then (0 : ℝ) else 1)
          ≤ 𝔼 s, Fintype.card A * matHsNorm (matPtrace2 (ket (v s)) - matPtrace2 σ) ^ 2 := by
            refine expect_le_expect fun s _ => ?_
            by_cases hs : good s
            · simp only [hs, if_true, mul_zero]
              positivity
            · simp only [hs, if_false, mul_one]
              have h3 : 32 * √K < trNorm (matPtrace2 (ket (v s)) - matPtrace2 σ) := not_le.mp hs
              have h4 := pow_le_pow_left₀ (by positivity)
                (h3.le.trans (trNorm_le_sqrt_card_mul _)) 2
              rw [mul_pow, mul_pow, Real.sq_sqrt hK0.le, Real.sq_sqrt (Nat.cast_nonneg _)] at h4
              linarith
        _ ≤ 2 * K := by
            rw [← mul_expect, hK]
            have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (Fintype.card A))
            linarith
    rw [← mul_expect] at h2
    nlinarith
  -- `σ` is in the convex hull of the good projectors
  have hmem := mean_mem_convexHull (fun a b => vecMulVec (u a) (star (u b))) good hbad
  obtain ⟨κ, _, w, z, hw0, hw1, hz, hx⟩ := mem_convexHull_iff_exists_fintype.mp hmem
  choose s hs hsz using hz
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, fun k => w (e.symm k), fun k => v (s (e.symm k)), fun k => hw0 _, ?_,
    fun k => hv _, ?_, fun k => hs _⟩
  · rw [← hw1]; exact Equiv.sum_comp e.symm w
  · rw [Equiv.sum_comp e.symm fun k => (w k : ℂ) • ket (v (s k)), ← hsum]
    refine hx.symm.trans (sum_congr rfl fun k _ => ?_)
    have h1 : ket (v (s k)) = z k := (ket_signed_sum u (s k)).trans (hsz k)
    rw [h1, Complex.coe_smul]

end Marginal

/-! ### Lemma 16 -/

section Channel

variable {D P κ : Type*} [Fintype D] [Fintype κ]

/-- The map `X ↦ ∑ K_a X K_a†` with Kraus matrices `K_a`. It is a channel if `∑ K_a† K_a = 1`. -/
def krausMap (K : κ → Matrix P D ℂ) (X : Matrix D D ℂ) : Matrix P P ℂ := ∑ a, K a * X * (K a)ᴴ

theorem mul_mul_conjTranspose_apply (W : Matrix P D ℂ) (X : Matrix D D ℂ) (i j : P) :
    (W * X * Wᴴ) i j = ∑ x, ∑ y, X x y * (W i x * star (W j y)) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem krausMap_apply (K : κ → Matrix P D ℂ) (X : Matrix D D ℂ) (i j : P) :
    krausMap K X i j = ∑ x, ∑ y, X x y * ∑ a, K a i x * star (K a j y) := by
  simp only [krausMap, Matrix.sum_apply, mul_mul_conjTranspose_apply, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

theorem norm_ket_le {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℂ) :
    ‖ket v‖ ≤ vnorm v ^ 2 := by
  refine norm_le_of_quad (ket_posSemidef v).1 (sq_nonneg _) fun x => ?_
  have h : star x ⬝ᵥ (ket v *ᵥ x) = (star x ⬝ᵥ v) * (star v ⬝ᵥ x) := by
    rw [ket, vecMulVec_mulVec, dotProduct_smul]
    simp [mul_comm]
  rw [quad, h]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  refine (mul_le_mul (abs_inner_le x v) (abs_inner_le v x) (norm_nonneg _)
    (mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _))).trans_eq ?_
  ring

/-- The trace norm dominates the operator norm. The transpose is the one in Eq. (233). -/
theorem norm_transpose_le_trNorm {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ}
    (hY : Y.IsHermitian) : ‖Yᵀ‖ ≤ trNorm Y := by
  refine norm_le_of_quad hY.transpose (trNorm_nonneg _) fun w => ?_
  have h : star w ⬝ᵥ (Yᵀ *ᵥ w) = (ket (star w) * Y).trace := by
    rw [trace_mul_comm, ket, star_star, mul_vecMulVec, trace_vecMulVec, mulVec_transpose,
      dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
  rw [quad, h]
  refine (Complex.abs_re_le_norm _).trans ((norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_)
  have h2 : vnorm (star w) = vnorm w := by
    have : vnorm (star w) ^ 2 = vnorm w ^ 2 := by simp [vnorm_sq]
    exact (pow_left_inj₀ (vnorm_nonneg _) (vnorm_nonneg _) two_ne_zero).mp this
  rw [mul_comm, ← h2]
  exact mul_le_mul_of_nonneg_left (norm_ket_le _) (trNorm_nonneg _)

/-- Lemma 16 without a reference. The law comes from Lemma 4 for the normalized Choi state of the
enlarged channel `Y ↦ Ψ(Tr_spin Y)`, whose marginals are `1/(qd)` and `ω = Ψ(1/d)`, Eq. (232). -/
theorem exists_spin_law [Fintype P] [DecidableEq D] [DecidableEq P] [Nonempty D]
    (K : κ → Matrix P D ℂ) (hK : ∑ a, (K a)ᴴ * K a = 1) {q : ℕ} (hq : 1 ≤ q) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (W : Fin n → Matrix P (D × Fin q) ℂ),
      (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1 ∧
      (∀ X : Matrix D D ℂ, krausMap K X =
        ∑ z, (p z : ℂ) • (W z * (X ⊗ₖ ((q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ))) * (W z)ᴴ)) ∧
      ∀ z, ‖(W z)ᴴ * W z - 1‖ ≤ 32 * ((q : ℝ) * Fintype.card D) ^ (3 / 2 : ℝ) *
        √((trace (krausMap K ((Fintype.card D : ℂ)⁻¹ • 1) *
          krausMap K ((Fintype.card D : ℂ)⁻¹ • 1))).re) := by
  classical
  set d : ℕ := Fintype.card D with hd
  have hd0 : 0 < d := Fintype.card_pos
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  set N : ℝ := (q : ℝ) * d with hN
  have hN0 : 0 < N := by positivity
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  -- the normalized Choi state of the enlarged channel, written as a Gram matrix
  let G : Matrix ((D × Fin q) × P) (κ × Fin q) ℂ :=
    fun x a => if x.1.2 = a.2 then K a.1 x.2 x.1.1 else 0
  let σ : Matrix ((D × Fin q) × P) ((D × Fin q) × P) ℂ := (N : ℂ)⁻¹ • (G * Gᴴ)
  have hG : ∀ x y i j, (G * Gᴴ) (x, i) (y, j) =
      if x.2 = y.2 then ∑ a, K a i x.1 * star (K a j y.1) else 0 := by
    intro x y i j
    simp only [G, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, apply_ite star,
      star_zero, mul_ite, ite_mul, zero_mul, mul_zero]
    by_cases h : x.2 = y.2
    · simp [h]
    · rw [if_neg h]
      refine sum_eq_zero fun a _ => sum_eq_zero fun c _ => ?_
      split_ifs with h1 h2
      · exact absurd (h2.trans h1.symm) h
      · rfl
      · rfl
  have he : ∀ x y i j, σ (x, i) (y, j) =
      (N : ℂ)⁻¹ * if x.2 = y.2 then ∑ a, K a i x.1 * star (K a j y.1) else 0 :=
    fun x y i j => by rw [← hG]; rfl
  have hσ : σ.PosSemidef := by
    have h1 : (0 : ℂ) ≤ (N : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (by positivity)
    exact (posSemidef_self_mul_conjTranspose G).smul h1
  -- its marginals and its trace, Eq. (232)
  have hA : matPtrace2 σ = (N : ℂ)⁻¹ • 1 := by
    ext x y
    have h1 := congrFun (congrFun hK y.1) x.1
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply] at h1
    simp only [matPtrace2, he, ← mul_sum, Matrix.smul_apply, smul_eq_mul]
    congr 1
    by_cases h : x.2 = y.2
    · simp only [h, if_true]
      rw [sum_comm]
      simp only [mul_comm (K _ _ _), h1, Matrix.one_apply, Prod.ext_iff, h, and_true, eq_comm]
    · simp [h, Prod.ext_iff]
  have htr : σ.trace = 1 := by
    have h1 : ((d * q : ℕ) : ℂ) = (N : ℂ) := by rw [hN]; push_cast; ring
    rw [← trace_matPtrace2, hA, trace_smul, trace_one, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, h1]
    exact inv_mul_cancel₀ hNc
  have hP : matPtrace1 σ = krausMap K ((d : ℂ)⁻¹ • 1) := by
    ext i j
    rw [krausMap_apply]
    simp only [matPtrace1, he, if_true, Fintype.sum_prod_type, sum_const, card_univ,
      Fintype.card_fin, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, nsmul_eq_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_assoc]
    congr 1
    rw [hN]
    push_cast
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
  -- each vector of the ensemble is a column `W`, Eq. (233)
  obtain ⟨n, p, v, hp0, hp1, -, hv, hb⟩ := exists_pure_ensemble hσ htr
  let W : Fin n → Matrix P (D × Fin q) ℂ := fun z i x => (√N : ℂ) * v z (x, i)
  have hs : star (√N : ℂ) = (√N : ℂ) := Complex.conj_ofReal _
  have hss : (√N : ℂ) * (√N : ℂ) = (N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN0.le]
  refine ⟨n, p, W, hp0, hp1, fun X => ?_, fun z => ?_⟩
  · -- read the exact average in blocks, Eq. (234)
    have h1 : ∀ x y i j, ∑ z, (p z : ℂ) * (W z i x * star (W z j y)) =
        if x.2 = y.2 then ∑ a, K a i x.1 * star (K a j y.1) else 0 := by
      intro x y i j
      have h2 : ∑ z, (p z : ℂ) * (v z (x, i) * star (v z (y, j))) = σ (x, i) (y, j) := by
        conv_rhs => rw [hv]
        simp only [Matrix.sum_apply, Matrix.smul_apply, ket, vecMulVec_apply, Pi.star_apply,
          smul_eq_mul]
      calc ∑ z, (p z : ℂ) * (W z i x * star (W z j y))
          = (N : ℂ) * ∑ z, (p z : ℂ) * (v z (x, i) * star (v z (y, j))) := by
            rw [mul_sum]
            refine sum_congr rfl fun z _ => ?_
            simp only [W]
            rw [star_mul', hs, ← hss]; ring
        _ = _ := by rw [h2, he, mul_inv_cancel_left₀ hNc]
    ext i j
    rw [krausMap_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, mul_mul_conjTranspose_apply, smul_eq_mul]
    calc ∑ x, ∑ y, X x y * ∑ a, K a i x * star (K a j y)
        = ∑ x, ∑ y, (X ⊗ₖ ((q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ))) x y *
            if x.2 = y.2 then ∑ a, K a i x.1 * star (K a j y.1) else 0 := by
          simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
            sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [mul_right_comm, mul_comm _ (q : ℂ)⁻¹, mul_inv_cancel_left₀ hq0]
      _ = _ := by
          simp only [← h1, mul_sum]
          symm
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  · -- the bound on the marginal is the Gram bound, Eq. (231)
    have h1 : (W z)ᴴ * W z - 1 = (N : ℂ) • (matPtrace2 (ket (v z)) - matPtrace2 σ)ᵀ := by
      rw [hA]
      ext y x
      simp only [Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply,
        transpose_apply, matPtrace2, ket, vecMulVec_apply, Pi.star_apply, smul_eq_mul, mul_sub,
        mul_inv_cancel_left₀ hNc, mul_sum, W]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [star_mul', hs, ← hss]; ring
      · simp only [Matrix.one_apply, eq_comm]
    have hY : (matPtrace2 (ket (v z)) - matPtrace2 σ).IsHermitian :=
      (posSemidef_matPtrace2 (ket_posSemidef _)).1.sub (posSemidef_matPtrace2 hσ).1
    have h2 := (norm_transpose_le_trNorm hY).trans (hb z)
    have h3 : ((Fintype.card (D × Fin q) : ℕ) : ℝ) = N := by
      rw [Fintype.card_prod, Fintype.card_fin, hN]; push_cast; ring
    rw [hP, h3, Real.sqrt_mul hN0.le] at h2
    rw [h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg hN0.le]
    have h4 : N ^ (3 / 2 : ℝ) = N * √N := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hN0,
        Real.rpow_one]
    rw [h4]
    refine (mul_le_mul_of_nonneg_left h2 hN0.le).trans_eq ?_
    ring

/-- A matrix that acts as the identity on a reference `R` acts on each block of `R` separately. -/
theorem one_kronecker_conj_apply {R : Type*} [Fintype R] [DecidableEq R] (W : Matrix P D ℂ)
    (X : Matrix (R × D) (R × D) ℂ) (r r' : R) (i j : P) :
    (((1 : Matrix R R ℂ) ⊗ₖ W) * X * ((1 : Matrix R R ℂ) ⊗ₖ W)ᴴ) (r, i) (r', j) =
      (W * X.submatrix (Prod.mk r) (Prod.mk r') * Wᴴ) i j := by
  rw [mul_mul_conjTranspose_apply, mul_mul_conjTranspose_apply]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, apply_ite star, star_zero, mul_ite, mul_zero, submatrix_apply]
  simp

/-- **Eq. (230) with a reference.** If a law of matrices `W` obeys Eq. (230), it also obeys it with
all maps extended by the identity on a reference system `R`. The input is then a matrix on `R D`,
and `Equiv.prodAssoc` moves the brackets from `(R D) spin` to `R (D spin)`. -/
theorem spin_law_reference {n q : ℕ} {p : Fin n → ℝ} {W : Fin n → Matrix P (D × Fin q) ℂ}
    {K : κ → Matrix P D ℂ} (h : ∀ X : Matrix D D ℂ, krausMap K X =
      ∑ z, (p z : ℂ) • (W z * (X ⊗ₖ ((q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ))) * (W z)ᴴ))
    {R : Type*} [Fintype R] [DecidableEq R] (X : Matrix (R × D) (R × D) ℂ) :
    krausMap (fun a => (1 : Matrix R R ℂ) ⊗ₖ K a) X =
      ∑ z, (p z : ℂ) • (((1 : Matrix R R ℂ) ⊗ₖ W z) *
        reindex (Equiv.prodAssoc R D (Fin q)) (Equiv.prodAssoc R D (Fin q))
          (X ⊗ₖ ((q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ))) *
        ((1 : Matrix R R ℂ) ⊗ₖ W z)ᴴ) := by
  ext ⟨r, i⟩ ⟨r', j⟩
  have h1 := congrFun (congrFun (h (X.submatrix (Prod.mk r) (Prod.mk r'))) i) j
  simp only [krausMap, Matrix.sum_apply, Matrix.smul_apply, one_kronecker_conj_apply] at h1 ⊢
  exact h1

/-- **Lemma 16 (One mixed spin from a channel).** Let `Ψ = krausMap K` be a channel from matrices on
`D` to matrices on `P`, let `ω = Ψ(1/d)` with `d = |D|`, and let `q ≥ 1`. There is a finite law of
matrices `W` from `D` and one more spin of dimension `q` to `P` such that

* `Ψ(X) = 𝔼 W (X ⊗ 1/q) W†` for all `X`, Eq. (230),
* the same identity holds with every map acting as the identity on any reference `R`,
* `‖W† W - 1‖ ≤ 32 (qd)^{3/2} √(Tr ω²)` for every `W`, Eq. (231). -/
theorem one_mixed_spin [Fintype P] [DecidableEq D] [DecidableEq P] [Nonempty D]
    (K : κ → Matrix P D ℂ) (hK : ∑ a, (K a)ᴴ * K a = 1) {q : ℕ} (hq : 1 ≤ q) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (W : Fin n → Matrix P (D × Fin q) ℂ),
      (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1 ∧
      (∀ X : Matrix D D ℂ, krausMap K X =
        ∑ z, (p z : ℂ) • (W z * (X ⊗ₖ ((q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ))) * (W z)ᴴ)) ∧
      (∀ (R : Type*) [Fintype R] [DecidableEq R] (X : Matrix (R × D) (R × D) ℂ),
        krausMap (fun a => (1 : Matrix R R ℂ) ⊗ₖ K a) X =
          ∑ z, (p z : ℂ) • (((1 : Matrix R R ℂ) ⊗ₖ W z) *
            reindex (Equiv.prodAssoc R D (Fin q)) (Equiv.prodAssoc R D (Fin q))
              (X ⊗ₖ ((q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ))) *
            ((1 : Matrix R R ℂ) ⊗ₖ W z)ᴴ)) ∧
      ∀ z, ‖(W z)ᴴ * W z - 1‖ ≤ 32 * ((q : ℝ) * Fintype.card D) ^ (3 / 2 : ℝ) *
        √((trace (krausMap K ((Fintype.card D : ℂ)⁻¹ • 1) *
          krausMap K ((Fintype.card D : ℂ)⁻¹ • 1))).re) := by
  obtain ⟨n, p, W, hp0, hp1, h1, h2⟩ := exists_spin_law K hK hq
  exact ⟨n, p, W, hp0, hp1, h1, fun R _ _ X => spin_law_reference h1 X, h2⟩

end Channel

end GibbsDepth
