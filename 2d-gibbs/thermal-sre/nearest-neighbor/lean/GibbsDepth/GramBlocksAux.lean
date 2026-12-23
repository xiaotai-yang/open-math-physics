import GibbsDepth.ColumnEncoders
import Mathlib.RingTheory.Binomial

/-!
# Tools for `GramBlocks.lean`

* **Binomial series.** `bc a k` is the binomial coefficient `choose(a, k)` (Mathlib's `Ring.choose`),
  `ser c X` the series `∑ c_k X^k` in a complete normed algebra, `tser c n X` its partial sum. For
  `|a| ≤ 1` the coefficients are bounded by one (`bdd_bc`), the products obey
  `ser (bc a) X * ser (bc b) X = ser (bc (a + b)) X` (Vandermonde, `ser_bc_mul`), and `ser (bc 0) X = 1`,
  `ser (bc 1) X = 1 + X`. The partial sums are within `2 · 2^(-n)` of the series and Lipschitz with
  constant `4` on the ball of radius `1/2` (`norm_ser_sub_tser_le'`).
* **Lemma 33 with a projection.** `extP A C Ki = 1 - (A - C) Ki (A - C)†` is unitary and maps `A` to `C`
  if `A† A = C† C = P` and `Ki` inverts `P - C† A` on the range of `P` (`extP_mul`,
  `extP_mem_unitary`); the inverse is `P (1 - Y)⁻¹` (`inv_proj`). This is `ColumnEncoders.extU` for
  partial isometries.
* **Compression.** `cmp S Y` is the matrix element of `Y` between blank letters on `S`, extended by the
  identity on `S` (`cmp_mul`, `cmp_mul_proj`, `hasBlock_cmp`: the spins of `S` become work).
* **Costs.** `Gd d w s l j α A`: a block of `A` at scale at most `α` with depth `s ^ (16 + j c) (d + 1)`
  and work `w + (1 + 2 j) l`, where `c = cst q` and `j` is the level. Products, sums and partial sums of
  power series raise the level by one (`Gd.mul`, `Gd.add`, `Gd.sub`, `Gd.powerSum`). `AB` adds an error
  in norm (`AB.mul`, `AB.ser`).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
namespace GramBlocks

/-! ### Binomial series -/

section Coefficients

/-- The binomial coefficients `choose(a, k)` of `(1 + x)^a`. -/
def bc (a : ℂ) (k : ℕ) : ℂ := Ring.choose a k

/-- Coefficients of absolute value at most one. -/
def Bdd (c : ℕ → ℂ) : Prop := ∀ k, ‖c k‖ ≤ 1

theorem bc_succ_mul (a : ℂ) (k : ℕ) : ((k : ℂ) + 1) * bc a (k + 1) = bc a k * (a - k) := by
  have h := Ring.choose_smul_choose a (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, Nat.succ_sub (le_refl k), Nat.sub_self, Ring.choose_one_right] at h
  rw [bc, bc, ← h, nsmul_eq_mul]
  push_cast
  ring

theorem bdd_bc {a : ℂ} (ha : ‖a‖ ≤ 1) : Bdd (bc a) := by
  intro k
  induction k with
  | zero => rw [bc, Ring.choose_zero_right, norm_one]
  | succ k ih =>
    have h := bc_succ_mul a k
    have h1 : ‖a - k‖ ≤ (k : ℝ) + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_natCast]; linarith
    have h2 : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
      rw [show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]; push_cast; ring
    have h3 := congrArg norm h
    rw [norm_mul, norm_mul, h2] at h3
    have hk : (0 : ℝ) < k + 1 := by positivity
    have : ((k : ℝ) + 1) * ‖bc a (k + 1)‖ ≤ ((k : ℝ) + 1) * 1 := by
      rw [h3, mul_comm ((k:ℝ) + 1)]
      exact mul_le_mul ih h1 (norm_nonneg _) zero_le_one
    exact le_of_mul_le_mul_left this hk

theorem bc_zero (a : ℂ) : bc a 0 = 1 := Ring.choose_zero_right a

theorem bdd_neg {c : ℕ → ℂ} (hc : Bdd c) : Bdd fun k => c k * (-1) ^ k := fun k => by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]; exact hc k

/-- The coefficients without the constant term. -/
def drop0 (c : ℕ → ℂ) (k : ℕ) : ℂ := if k = 0 then 0 else c k

theorem bdd_drop0 {c : ℕ → ℂ} (hc : Bdd c) : Bdd (drop0 c) := fun k => by
  unfold drop0; split_ifs
  · rw [norm_zero]; exact zero_le_one
  · exact hc k

end Coefficients

section Series
variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- The series `∑ c_k X^k`. -/
def ser (c : ℕ → ℂ) (X : R) : R := ∑' k, c k • X ^ k

/-- The partial sum `∑_{k<n} c_k X^k`. -/
def tser (c : ℕ → ℂ) (n : ℕ) (X : R) : R := ∑ k ∈ range n, c k • X ^ k

theorem ser_bc_zero (X : R) : ser (bc 0) X = 1 := by
  rw [ser, tsum_eq_single 0 fun k hk => by rw [bc, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hk), zero_smul]]
  rw [bc, Ring.choose_zero_right, pow_zero, one_smul]

theorem ser_bc_one (X : R) : ser (bc 1) X = 1 + X := by
  rw [ser, tsum_eq_sum (s := range 2) fun k hk => ?_]
  · rw [sum_range_succ, sum_range_one, bc, bc, Ring.choose_zero_right, Ring.choose_one_right, pow_zero,
      pow_one, one_smul, one_smul]
  · have hk2 : 2 ≤ k := by simpa using hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk2
    have h := Ring.choose_natCast (R := ℂ) 1 (2 + j)
    rw [Nat.cast_one, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero] at h
    rw [bc, h, zero_smul]

theorem commute_ser {Y X : R} (h : Commute Y X) (c : ℕ → ℂ) : Commute Y (ser c X) := by
  by_cases hs : Summable fun k => c k • X ^ k
  · change Y * ser c X = ser c X * Y
    rw [ser, ← hs.tsum_mul_left, ← hs.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [mul_smul_comm, smul_mul_assoc, (h.pow_right k).eq]
  · rw [ser, tsum_eq_zero_of_not_summable hs]
    exact Commute.zero_right Y

theorem neg_pow_smul (c : ℂ) (X : R) (k : ℕ) : c • (-X) ^ k = (c * (-1) ^ k) • X ^ k := by
  rw [← neg_one_smul ℂ X, smul_pow, smul_smul]

theorem ser_neg (c : ℕ → ℂ) (X : R) : ser c (-X) = ser (fun k => c k * (-1) ^ k) X :=
  tsum_congr fun k => neg_pow_smul (c k) X k

theorem tser_neg (c : ℕ → ℂ) (n : ℕ) (X : R) : tser c n (-X) = tser (fun k => c k * (-1) ^ k) n X :=
  sum_congr rfl fun k _ => neg_pow_smul (c k) X k

variable [NormOneClass R]

theorem norm_term_le {c : ℕ → ℂ} (hc : Bdd c) (X : R) (k : ℕ) : ‖c k • X ^ k‖ ≤ ‖X‖ ^ k := by
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc k)).trans (norm_pow_le X k)

theorem summable_norm_term {c : ℕ → ℂ} (hc : Bdd c) {X : R} (hX : ‖X‖ < 1) :
    Summable fun k => ‖c k • X ^ k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le hc X)
    (summable_geometric_of_lt_one (norm_nonneg _) hX)

variable [CompleteSpace R]

theorem summable_term {c : ℕ → ℂ} (hc : Bdd c) {X : R} (hX : ‖X‖ < 1) :
    Summable fun k => c k • X ^ k :=
  (summable_norm_term hc hX).of_norm

/-- **The tail of the series.** -/
theorem norm_ser_sub_tser_le {c : ℕ → ℂ} (hc : Bdd c) {X : R} {r : ℝ} (hX : ‖X‖ ≤ r) (hr : r ≤ 1 / 2)
    (n : ℕ) : ‖ser c X - tser c n X‖ ≤ 2 * r ^ n := by
  have hs := summable_term hc (show ‖X‖ < 1 by linarith)
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hX
  rw [ser, tser, ← hs.sum_add_tsum_nat_add n, add_sub_cancel_left]
  have hg : HasSum (fun k : ℕ => r ^ (k + n)) (r ^ n * (1 - r)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left (r ^ n)
    convert this using 1
    funext k; rw [pow_add, mul_comm]
  refine (tsum_of_norm_bounded hg fun k =>
    (norm_term_le hc X (k + n)).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)).trans ?_
  have h1 : (1 - r)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have := pow_nonneg hr0 n
  nlinarith

omit [NormedAlgebra ℂ R] [CompleteSpace R] in
theorem norm_pow_sub_pow_le {X Y : R} {r : ℝ} (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) (k : ℕ) :
    ‖X ^ k - Y ^ k‖ ≤ k * r ^ (k - 1) * ‖X - Y‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hX
  induction k with
  | zero => simp
  | succ k ih =>
    have e : X ^ (k + 1) - Y ^ (k + 1) = X ^ k * (X - Y) + (X ^ k - Y ^ k) * Y := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul]; abel
    rw [e]
    have h1 : ‖X ^ k * (X - Y)‖ ≤ r ^ k * ‖X - Y‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_pow_le X k).trans
        (pow_le_pow_left₀ (norm_nonneg _) hX k)) (norm_nonneg _))
    have h2 : ‖(X ^ k - Y ^ k) * Y‖ ≤ k * r ^ (k - 1) * ‖X - Y‖ * r :=
      (norm_mul_le _ _).trans (mul_le_mul ih hY (norm_nonneg _) (by positivity))
    have h3 : (k : ℝ) * r ^ (k - 1) * r = k * r ^ k := by
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
    refine (norm_add_le _ _).trans ?_
    rw [Nat.add_sub_cancel]
    push_cast
    nlinarith [norm_nonneg (X - Y)]

theorem sum_mul_half_pow_le (n : ℕ) : ∑ k ∈ range n, (k : ℝ) * (1 / 2) ^ (k - 1) ≤ 4 := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2) (by norm_num)
  have e : ∀ k : ℕ, (k : ℝ) * (1 / 2) ^ (k - 1) = 2 * ((k : ℝ) * (1 / 2) ^ k) := by
    intro k
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  rw [sum_congr rfl fun k _ => e k, ← mul_sum]
  have h2 := sum_le_hasSum (range n) (fun i _ => by positivity) h
  norm_num at h2
  linarith

omit [CompleteSpace R] in
/-- **The partial sums are Lipschitz** on the ball of radius `1/2`. -/
theorem norm_tser_sub_tser_le {c : ℕ → ℂ} (hc : Bdd c) {X Y : R} (hX : ‖X‖ ≤ 1 / 2) (hY : ‖Y‖ ≤ 1 / 2)
    (n : ℕ) : ‖tser c n X - tser c n Y‖ ≤ 4 * ‖X - Y‖ := by
  rw [tser, tser, ← sum_sub_distrib]
  simp only [← smul_sub]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ k ∈ range n, ‖c k • (X ^ k - Y ^ k)‖ ≤ (k * (1 / 2) ^ (k - 1)) * ‖X - Y‖ := fun k _ => by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc k)).trans (norm_pow_sub_pow_le hX hY k)
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_mul_half_pow_le n) (norm_nonneg _)

/-- The series and its partial sums at a nearby point. -/
theorem norm_ser_sub_tser_le' {c : ℕ → ℂ} (hc : Bdd c) {X Y : R} (hX : ‖X‖ ≤ 1 / 2) (hY : ‖Y‖ ≤ 1 / 2)
    (n : ℕ) : ‖ser c X - tser c n Y‖ ≤ 2 * (1 / 2) ^ n + 4 * ‖X - Y‖ := by
  have h1 := norm_ser_sub_tser_le hc hX le_rfl n
  have h2 := norm_tser_sub_tser_le hc hX hY n
  calc ‖ser c X - tser c n Y‖ = ‖(ser c X - tser c n X) + (tser c n X - tser c n Y)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)

/-- The scale of the partial sums. -/
theorem sum_norm_mul_pow_le {c : ℕ → ℂ} (hc : Bdd c) {α : ℝ} (h0 : 0 ≤ α) (hα : α ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ range n, ‖c k‖ * α ^ k ≤ 2 := by
  have h := hasSum_geometric_of_lt_one h0 (by linarith : α < 1)
  refine (sum_le_sum fun k _ => mul_le_of_le_one_left (by positivity) (hc k)).trans
    ((sum_le_hasSum (range n) (fun i _ => by positivity) h).trans ?_)
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

/-- The scale of the partial sums without the constant term. -/
theorem sum_norm_mul_pow_le' {c : ℕ → ℂ} (hc : Bdd c) (hc0 : c 0 = 0) {α : ℝ} (h0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (n : ℕ) : ∑ k ∈ range n, ‖c k‖ * α ^ k ≤ 2 * α := by
  rcases n with _ | n
  · simp; linarith
  rw [sum_range_succ', hc0, norm_zero, zero_mul, add_zero]
  have h1 : ∀ k ∈ range n, ‖c (k + 1)‖ * α ^ (k + 1) ≤ α * α ^ k := fun k _ => by
    rw [pow_succ, mul_comm (α ^ k)]
    exact mul_le_of_le_one_left (by positivity) (hc _)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  have h := hasSum_geometric_of_lt_one h0 (by linarith : α < 1)
  have h2 := sum_le_hasSum (range n) (fun i _ => by positivity) h
  have h3 : (1 - α)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  nlinarith

omit [CompleteSpace R] in
/-- The norm of the series. -/
theorem norm_ser_le {c : ℕ → ℂ} (hc : Bdd c) {X : R} (hX : ‖X‖ ≤ 1 / 2) : ‖ser c X‖ ≤ 2 := by
  have h := hasSum_geometric_of_lt_one (norm_nonneg X) (by linarith : ‖X‖ < 1)
  refine (tsum_of_norm_bounded h (norm_term_le hc X)).trans ?_
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

/-- The norm of the series without the constant term. -/
theorem norm_ser_le' {c : ℕ → ℂ} (hc : Bdd c) (hc0 : c 0 = 0) {X : R} (hX : ‖X‖ ≤ 1 / 2) :
    ‖ser c X‖ ≤ 2 * ‖X‖ := by
  have hs := summable_term hc (show ‖X‖ < 1 by linarith)
  rw [ser, hs.tsum_eq_zero_add, hc0, zero_smul, zero_add]
  have h := (hasSum_geometric_of_lt_one (norm_nonneg X) (by linarith : ‖X‖ < 1)).mul_left ‖X‖
  refine (tsum_of_norm_bounded h fun k =>
    (norm_term_le hc X (k + 1)).trans (le_of_eq (pow_succ' _ _))).trans ?_
  have h3 : (1 - ‖X‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  nlinarith [norm_nonneg X]

/-- **Products of binomial series** (Vandermonde). -/
theorem ser_bc_mul {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {X : R} (hX : ‖X‖ < 1) :
    ser (bc a) X * ser (bc b) X = ser (bc (a + b)) X := by
  rw [ser, ser, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_term (bdd_bc ha) hX)
    (summable_norm_term (bdd_bc hb) hX), ser]
  refine tsum_congr fun k => ?_
  rw [bc, Ring.add_choose_eq k (Commute.all a b), sum_smul]
  refine sum_congr rfl fun ij hij => ?_
  rw [smul_mul_smul_comm, ← pow_add, mem_antidiagonal.mp hij]
  rfl

theorem ser_drop0 {c : ℕ → ℂ} (hc : Bdd c) {X : R} (hX : ‖X‖ < 1) : ser (drop0 c) X = ser c X - c 0 • 1 := by
  have hs := summable_term hc hX
  have hs' := summable_term (bdd_drop0 hc) hX
  rw [ser, ser, hs.tsum_eq_zero_add, hs'.tsum_eq_zero_add, drop0, if_pos rfl, zero_smul, zero_add, pow_zero,
    add_sub_cancel_left]
  refine tsum_congr fun k => ?_
  rw [drop0, if_neg (Nat.succ_ne_zero k)]

end Series

/-! ### Adjoints, the inverse on a range, and Lemma 33 with a projection -/

section Matrices
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem ser_conjTranspose (c : ℕ → ℂ) (X : Matrix n n ℂ) :
    (ser c X)ᴴ = ser (fun k => star (c k)) Xᴴ := by
  rw [ser, ser, Matrix.conjTranspose_tsum]
  refine tsum_congr fun k => ?_
  rw [conjTranspose_smul, conjTranspose_pow]

theorem star_bc (a : ℝ) (k : ℕ) : star (bc a k) = bc a k := by
  have h := Ring.map_choose (starRingEnd ℂ) (a : ℂ) k
  rw [Complex.conj_ofReal] at h
  exact h

/-- The binomial series of a real exponent commutes with the adjoint. -/
theorem ser_bc_conjTranspose (a : ℝ) (X : Matrix n n ℂ) : (ser (bc a) X)ᴴ = ser (bc a) Xᴴ := by
  rw [ser_conjTranspose]
  simp only [star_bc]

theorem ser_bc_hermitian (a : ℝ) {X : Matrix n n ℂ} (hX : Xᴴ = X) : (ser (bc a) X)ᴴ = ser (bc a) X := by
  rw [ser_bc_conjTranspose, hX]

/-- **The inverse on the range of a projection.** If `Y` lives on the range of `P` and is small, then
`P (1 - Y)⁻¹` inverts `P - Y` there. -/
theorem inv_proj [Nonempty n] {P Y : Matrix n n ℂ} (hPP : P * P = P) (hPY : P * Y = Y) (hYP : Y * P = Y)
    (hY : ‖Y‖ < 1) :
    P * ser (bc (-1)) (-Y) * (P - Y) = P ∧ P * ser (bc (-1)) (-Y) * P = P * ser (bc (-1)) (-Y) := by
  have hn : ‖(-1 : ℂ)‖ ≤ 1 := by rw [norm_neg, norm_one]
  have hY' : ‖-Y‖ < 1 := by rwa [norm_neg]
  have h1 : ser (bc (-1)) (-Y) * (1 - Y) = 1 := by
    have := ser_bc_mul hn (le_of_eq norm_one) hY'
    rw [ser_bc_one, neg_add_cancel, ser_bc_zero, ← sub_eq_add_neg] at this
    exact this
  have hc : Commute P (ser (bc (-1)) (-Y)) :=
    commute_ser (show Commute P (-Y) by
      change P * -Y = -Y * P
      rw [Matrix.mul_neg, Matrix.neg_mul, hPY, hYP]) _
  have e : P - Y = (1 - Y) * P := by rw [Matrix.sub_mul, Matrix.one_mul, hYP]
  constructor
  · rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc (ser _ _), h1, Matrix.one_mul, hPP]
  · rw [Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc, hPP]

/-- The operator of Lemma 33, with the inverse `Ki` of `P - C† A` on the range of `P`. -/
def extP (A C Ki : Matrix n n ℂ) : Matrix n n ℂ := 1 - (A - C) * Ki * (A - C)ᴴ

variable {A C P Ki : Matrix n n ℂ}

/-- **Lemma 33 with a projection, the extension.** -/
theorem extP_mul (hA : Aᴴ * A = P) (hAP : A * P = A) (hCP : C * P = C) (hK : Ki * (P - Cᴴ * A) = P) :
    extP A C Ki * A = C := by
  have h1 : (A - C)ᴴ * A = P - Cᴴ * A := by rw [conjTranspose_sub, Matrix.sub_mul, hA]
  rw [extP, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_assoc, hK, Matrix.sub_mul, hAP,
    hCP, sub_sub_cancel]

/-- **Lemma 33 with a projection, unitarity.** -/
theorem extP_mem_unitary (hP : Pᴴ = P) (hA : Aᴴ * A = P) (hC : Cᴴ * C = P) (hK : Ki * (P - Cᴴ * A) = P)
    (hKP : Ki * P = Ki) : extP A C Ki ∈ unitary (Matrix n n ℂ) := by
  set K := P - Cᴴ * A with hKdef
  set D := A - C with hD
  have hKh : Kᴴ = P - Aᴴ * C := by
    rw [hKdef, conjTranspose_sub, hP, conjTranspose_mul, conjTranspose_conjTranspose]
  have hDD : Dᴴ * D = K + Kᴴ := by
    rw [hKh, hD, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hA, hC, hKdef]
    abel
  have e1 : P * Kiᴴ = Kiᴴ := by
    calc P * Kiᴴ = Pᴴ * Kiᴴ := by rw [hP]
      _ = (Ki * P)ᴴ := (conjTranspose_mul _ _).symm
      _ = Kiᴴ := by rw [hKP]
  have h1 : Ki * (K + Kᴴ) * Kiᴴ = Kiᴴ + Ki := by
    calc Ki * (K + Kᴴ) * Kiᴴ = Ki * K * Kiᴴ + Ki * (Ki * K)ᴴ := by
          rw [conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc Ki Kᴴ]
      _ = Kiᴴ + Ki := by rw [hK, e1, hP, hKP]
  have h2 : extP A C Ki * (extP A C Ki)ᴴ = 1 := by
    have e1 : (extP A C Ki)ᴴ = 1 - D * Kiᴴ * Dᴴ := by
      rw [extP, ← hD, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
    have e2 : D * Ki * Dᴴ * (D * Kiᴴ * Dᴴ) = D * Kiᴴ * Dᴴ + D * Ki * Dᴴ := by
      calc D * Ki * Dᴴ * (D * Kiᴴ * Dᴴ) = D * (Ki * (Dᴴ * D) * Kiᴴ) * Dᴴ := by
            simp only [Matrix.mul_assoc]
        _ = D * (Kiᴴ + Ki) * Dᴴ := by rw [hDD, h1]
        _ = _ := by rw [Matrix.mul_add, Matrix.add_mul]
    rw [e1, extP, ← hD, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, e2]
    abel
  rw [Unitary.mem_iff]
  exact ⟨mul_eq_one_comm.mp h2, h2⟩

end Matrices

/-! ### Compression to blank letters on a register -/

section Compress
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- The spins off `S`. -/
abbrev offEmb (S : Finset V) : (Sᶜ : Finset V) ↪ V := Function.Embedding.subtype _

/-- The isometry that puts blank letters on `S`. -/
abbrev blankOn (S : Finset V) : Matrix (Word V q) (Word (Sᶜ : Finset V) q) ℂ := addWord (offEmb S) 0

/-- **Compression** to blank letters on `S`, extended by the identity on `S`. -/
def cmp (S : Finset V) (Y : Op V q) : Op V q :=
  extendOp (offEmb S) ((blankOn S)ᴴ * Y * blankOn S)

theorem univ_map_offEmb (S : Finset V) : univ.map (offEmb S) = Sᶜ := by
  ext x
  simp

theorem blankOn_mul_star (S : Finset V) : blankOn (q := q) S * (blankOn S)ᴴ = letterProj S 0 := by
  rw [blankOn, Blocks.addWord_mul_star, univ_map_offEmb, compl_compl]

theorem blankOn_star_mul (S : Finset V) : (blankOn (q := q) S)ᴴ * blankOn (q := q) S = 1 :=
  addWord_star_mul_self _ _

theorem cmp_mul_proj (S : Finset V) (Y : Op V q) :
    cmp S Y * letterProj S 0 = letterProj S 0 * Y * letterProj S 0 := by
  rw [← blankOn_mul_star, cmp, ← Matrix.mul_assoc, extendOp_mul_addWord]
  simp only [Matrix.mul_assoc]

theorem proj_mul_cmp (S : Finset V) (Y : Op V q) :
    letterProj S 0 * cmp S Y = letterProj S 0 * Y * letterProj S 0 := by
  rw [← blankOn_mul_star, cmp, Matrix.mul_assoc, addWord_star_mul_extendOp]
  simp only [Matrix.mul_assoc]

theorem cmp_mul (S : Finset V) (Y₁ Y₂ : Op V q) :
    cmp S Y₁ * cmp S Y₂ = cmp S (Y₁ * letterProj S 0 * Y₂) := by
  rw [cmp, cmp, cmp, ← map_mul, ← blankOn_mul_star]
  simp only [Matrix.mul_assoc]

theorem cmp_proj (S : Finset V) : cmp S (letterProj S 0 : Op V q) = 1 := by
  rw [cmp, ← blankOn_mul_star, ← Matrix.mul_assoc, blankOn_star_mul, Matrix.one_mul, blankOn_star_mul,
    map_one]

theorem cmp_one (S : Finset V) : cmp S (1 : Op V q) = 1 := by
  rw [cmp, Matrix.mul_one, blankOn_star_mul, map_one]

theorem cmp_conjTranspose (S : Finset V) (Y : Op V q) : (cmp S Y)ᴴ = cmp S Yᴴ := by
  rw [cmp, cmp, ← extendOp_star, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem cmp_sub (S : Finset V) (Y₁ Y₂ : Op V q) : cmp S (Y₁ - Y₂) = cmp S Y₁ - cmp S Y₂ := by
  rw [cmp, cmp, cmp, Matrix.mul_sub, Matrix.sub_mul, map_sub]

theorem norm_cmp_le (S : Finset V) (Y : Op V q) : ‖cmp S Y‖ ≤ ‖Y‖ := by
  rw [cmp, norm_extendOp]
  have h1 : ‖blankOn (q := q) S‖ ≤ 1 := norm_addWord_le _ _
  have h2 : ‖(blankOn (q := q) S)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact h1
  calc ‖(blankOn S)ᴴ * Y * blankOn S‖ ≤ ‖(blankOn S)ᴴ‖ * ‖Y‖ * ‖blankOn S‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖Y‖ * 1 := by gcongr
    _ = ‖Y‖ := by ring

theorem supportedOn_cmp (S : Finset V) (Y : Op V q) : SupportedOn Sᶜ (cmp S Y) := by
  have := supportedOn_extendOp (offEmb S) (SupportedOn.univ ((blankOn (q := q) S)ᴴ * Y * blankOn S))
  rwa [univ_map_offEmb] at this

/-- The block of a compression: the spins of `S` become work. -/
theorem hasBlock_cmp {d w : ℕ} {α : ℝ} {Y : Op V q} (h : HasBlock d w α Y) (S : Finset V) :
    HasBlock d (#S + w) α (cmp S Y) := by
  have h1 := h.compress (b := #S) (offEmb S) (by
    rw [Fintype.card_coe, card_compl]
    have := card_le_univ S
    omega)
  exact h1.extend (offEmb S)

end Compress

/-! ### Costs -/

section Cost

/-- The exponent `a` with `144 q² ≤ 2 ^ a`. -/
def lg (q : ℕ) : ℕ := Nat.clog 2 (144 * q ^ 2)

/-- The growth of the depth exponent per level. -/
def cst (q : ℕ) : ℕ := 21 + 8 * lg q

variable {V : Type*} [Fintype V] {q : ℕ}

/-- The standing assumptions on the sizes: `s` bounds the spins, the work and `l`, and `2 ^ l ≤ 8 s`. -/
structure Ctx (V : Type*) [Fintype V] (q w s l : ℕ) : Prop where
  two_le_q : 2 ≤ q
  two_le_s : 2 ≤ s
  card_le : Fintype.card V + w + l ≤ s
  one_le_l : 1 ≤ l
  pow_le : 2 ^ l ≤ 8 * s

namespace Ctx
variable {w s l : ℕ} (hc : Ctx V q w s l)
include hc

theorem one_le_s : 1 ≤ s := le_trans (by norm_num) hc.two_le_s

theorem pow_mono {a b : ℕ} (h : a ≤ b) : s ^ a ≤ s ^ b := Nat.pow_le_pow_right hc.one_le_s h

theorem two_pow_le (k : ℕ) : 2 ^ k ≤ s ^ k := Nat.pow_le_pow_left hc.two_le_s k

theorem mul_pow_le {c k : ℕ} (h : c ≤ 2 ^ k) (m : ℕ) : c * s ^ m ≤ s ^ (k + m) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (h.trans (hc.two_pow_le k))

theorem two_pow_l_le : 2 ^ l ≤ s ^ 4 := by
  have := hc.mul_pow_le (c := 8) (k := 3) (by norm_num) 1
  rw [pow_one] at this
  exact hc.pow_le.trans this

theorem work_le {j : ℕ} (hj : j ≤ 30) : Fintype.card V + (w + (1 + 2 * j) * l) + l + 1 ≤ s ^ 7 := by
  have h1 : (1 + 2 * j) * l ≤ 61 * l := Nat.mul_le_mul_right _ (by omega)
  have h2 : 64 * s ≤ s ^ 7 := by
    have := hc.mul_pow_le (c := 64) (k := 6) (by norm_num) 1
    rwa [pow_one] at this
  have h3 := hc.card_le
  have h4 := hc.two_le_s
  have h5 : l ≤ s := by omega
  omega

theorem synth_le {m : ℕ} (hm : m ≤ l + 4) : WordPhase.synthDepth q m ≤ s ^ (8 * lg q) := by
  have h1 : 144 * q ^ 2 ≤ 2 ^ lg q := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ m ≤ s ^ 8 := by
    calc 2 ^ m ≤ 2 ^ (l + 4) := Nat.pow_le_pow_right (by norm_num) hm
      _ = 16 * 2 ^ l := by ring
      _ ≤ 16 * (8 * s) := Nat.mul_le_mul_left _ hc.pow_le
      _ = 128 * s ^ 1 := by ring
      _ ≤ s ^ (7 + 1) := hc.mul_pow_le (by norm_num) 1
  calc WordPhase.synthDepth q m = (144 * q ^ 2) ^ m := rfl
    _ ≤ (2 ^ lg q) ^ m := Nat.pow_le_pow_left h1 m
    _ = (2 ^ m) ^ lg q := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (s ^ 8) ^ lg q := Nat.pow_le_pow_left h2 _
    _ = s ^ (8 * lg q) := by rw [← pow_mul]

/-- One level costs the factor `s ^ c` in the depth. -/
theorem step {d j X : ℕ} (hX : X ≤ s ^ 18 * s ^ (8 * lg q) * (s ^ (16 + j * cst q) * (d + 1))) :
    X ≤ s ^ (16 + (j + 1) * cst q) * (d + 1) := by
  refine hX.trans ?_
  rw [← mul_assoc, ← pow_add, ← pow_add]
  refine Nat.mul_le_mul_right _ (hc.pow_mono ?_)
  rw [cst, add_mul, one_mul]
  omega

theorem budget_ge (d j : ℕ) : s ^ 16 ≤ s ^ (16 + j * cst q) * (d + 1) :=
  (hc.pow_mono (Nat.le_add_right 16 _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))

theorem mul_depth {d j : ℕ} (hj : j ≤ 29) :
    s ^ (16 + j * cst q) * (d + 1) + s ^ (16 + j * cst q) * (d + 1) +
      (2 * (w + (1 + 2 * j) * l) ^ 2 + 2) ≤ s ^ (16 + (j + 1) * cst q) * (d + 1) := by
  refine hc.step ?_
  set T := s ^ (16 + j * cst q) * (d + 1)
  have hT := hc.budget_ge d j
  have hW : (w + (1 + 2 * j) * l) ^ 2 ≤ s ^ 14 := by
    have := hc.work_le (j := j) (by omega)
    calc (w + (1 + 2 * j) * l) ^ 2 ≤ (s ^ 7) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = s ^ 14 := by rw [← pow_mul]
  have h14 : s ^ 14 ≤ T := (hc.pow_mono (by norm_num : 14 ≤ 16)).trans hT
  have h2 : 2 ≤ T := (hc.two_pow_le 16).trans' (by norm_num) |>.trans hT
  have h8 : 8 ≤ s ^ 18 * s ^ (8 * lg q) := by
    have := hc.two_pow_le 18
    have h1 : 1 ≤ s ^ (8 * lg q) := Nat.one_le_pow _ _ hc.one_le_s
    calc 8 ≤ 2 ^ 18 * 1 := by norm_num
      _ ≤ s ^ 18 * s ^ (8 * lg q) := Nat.mul_le_mul this h1
  calc T + T + (2 * (w + (1 + 2 * j) * l) ^ 2 + 2) ≤ 8 * T := by omega
    _ ≤ s ^ 18 * s ^ (8 * lg q) * T := Nat.mul_le_mul_right _ h8

theorem add_depth {d j : ℕ} (hj : j ≤ 29) :
    sumDepth q 2 (Fintype.card V + max (w + (1 + 2 * j) * l) (w + (1 + 2 * j) * l))
      (s ^ (16 + j * cst q) * (d + 1) + s ^ (16 + j * cst q) * (d + 1)) ≤
      s ^ (16 + (j + 1) * cst q) * (d + 1) := by
  refine hc.step ?_
  set T := s ^ (16 + j * cst q) * (d + 1)
  set S := s ^ (8 * lg q)
  have hT := hc.budget_ge d j
  have hT1 : 1 ≤ T := (Nat.one_le_pow _ _ hc.one_le_s).trans hT
  have hW : Fintype.card V + max (w + (1 + 2 * j) * l) (w + (1 + 2 * j) * l) + 1 ≤ s ^ 7 := by
    have := hc.work_le (j := j) (by omega)
    rw [max_self]; omega
  have hs2 : WordPhase.synthDepth q 2 ≤ S := hc.synth_le (by omega)
  have hs4 : WordPhase.synthDepth q (2 + 2) ≤ S := hc.synth_le (by omega)
  have h9 : 4 * s ^ 7 ≤ s ^ 18 := by
    have := hc.mul_pow_le (c := 4) (k := 2) (by norm_num) 7
    exact this.trans (hc.pow_mono (by norm_num))
  unfold sumDepth
  calc 2 * WordPhase.synthDepth q 2 + (T + T) * ((Fintype.card V +
        max (w + (1 + 2 * j) * l) (w + (1 + 2 * j) * l) + 1) * WordPhase.synthDepth q (2 + 2))
      ≤ 2 * (S * T) + (T + T) * (s ^ 7 * S) := Nat.add_le_add (Nat.mul_le_mul_left _
        (Nat.le_mul_of_pos_right _ hT1 |>.trans' hs2)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hW hs4))
    _ ≤ 4 * s ^ 7 * S * T := by
        have : 2 * (S * T) ≤ 2 * (s ^ 7 * S * T) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hc.one_le_s)))
        nlinarith
    _ ≤ s ^ 18 * S * T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h9)

theorem powerSum_depth {d j n : ℕ} (hj : j ≤ 29) (hn : n + 2 ≤ 2 ^ l) :
    sumDepth q l (Fintype.card V + (w + (1 + 2 * j) * l + l))
      (n * prodDepth (w + (1 + 2 * j) * l) l (n * (s ^ (16 + j * cst q) * (d + 1)))) ≤
      s ^ (16 + (j + 1) * cst q) * (d + 1) := by
  refine hc.step ?_
  set T := s ^ (16 + j * cst q) * (d + 1)
  set S := s ^ (8 * lg q)
  set W := w + (1 + 2 * j) * l
  have hT := hc.budget_ge d j
  have hT1 : 1 ≤ T := (Nat.one_le_pow _ _ hc.one_le_s).trans hT
  have hsl := hc.two_pow_l_le
  have hn4 : n ≤ s ^ 4 := by omega
  have hWl : Fintype.card V + (W + l) + 1 ≤ s ^ 7 := by
    have := hc.work_le (j := j) (by omega); omega
  have hsy1 : WordPhase.synthDepth q l ≤ S := hc.synth_le (by omega)
  have hsy2 : WordPhase.synthDepth q (l + 2) ≤ S := hc.synth_le (by omega)
  have hprod : prodDepth W l (n * T) ≤ 4 * s ^ 4 * T := by
    unfold prodDepth
    have e1 : n * T ≤ s ^ 4 * T := Nat.mul_le_mul_right _ hn4
    have e2 : 2 ^ l - 1 ≤ s ^ 4 := (Nat.sub_le _ _).trans hsl
    have e3 : (W + l) ^ 2 ≤ s ^ 14 := by
      calc (W + l) ^ 2 ≤ (s ^ 7) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = s ^ 14 := by rw [← pow_mul]
    have e4 : 2 * (W + l) ^ 2 + 2 ≤ 3 * T := by
      have h14 : s ^ 14 ≤ T := (hc.pow_mono (by norm_num : 14 ≤ 16)).trans hT
      have h2 : 2 ≤ T := (hc.two_pow_le 16).trans' (by norm_num) |>.trans hT
      omega
    calc n * T + (2 ^ l - 1) * (2 * (W + l) ^ 2 + 2) ≤ s ^ 4 * T + s ^ 4 * (3 * T) :=
          Nat.add_le_add e1 (Nat.mul_le_mul e2 e4)
      _ = 4 * s ^ 4 * T := by ring
  have hsum : n * prodDepth W l (n * T) ≤ 4 * s ^ 8 * T := by
    calc n * prodDepth W l (n * T) ≤ s ^ 4 * (4 * s ^ 4 * T) := Nat.mul_le_mul hn4 hprod
      _ = 4 * s ^ 8 * T := by ring
  have h18 : 8 * s ^ 15 ≤ s ^ 18 := by
    have := hc.mul_pow_le (c := 8) (k := 3) (by norm_num) 15
    exact this.trans (hc.pow_mono (by norm_num))
  have hS1 : 1 ≤ S := Nat.one_le_pow _ _ hc.one_le_s
  have hs15 : 1 ≤ s ^ 15 := Nat.one_le_pow _ _ hc.one_le_s
  unfold sumDepth
  calc 2 * WordPhase.synthDepth q l + n * prodDepth W l (n * T) *
        ((Fintype.card V + (W + l) + 1) * WordPhase.synthDepth q (l + 2))
      ≤ 2 * S + 4 * s ^ 8 * T * (s ^ 7 * S) := Nat.add_le_add (Nat.mul_le_mul_left _ hsy1)
        (Nat.mul_le_mul hsum (Nat.mul_le_mul hWl hsy2))
    _ ≤ 2 * (4 * s ^ 15 * S * T) := by
        have e1 : 4 * s ^ 8 * T * (s ^ 7 * S) = 4 * s ^ 15 * S * T := by ring
        have e2 : 2 * S ≤ 4 * s ^ 15 * S * T := by
          calc 2 * S = 2 * 1 * S * 1 := by ring
            _ ≤ 4 * s ^ 15 * S * T := Nat.mul_le_mul (Nat.mul_le_mul_right _
              (Nat.mul_le_mul (by norm_num) hs15)) hT1
        rw [e1]
        omega
    _ = 8 * s ^ 15 * S * T := by ring
    _ ≤ s ^ 18 * S * T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h18)


end Ctx

variable [DecidableEq V] [NeZero q]

/-- **A block at level `j`**: depth `s ^ (16 + j c) (d + 1)`, work `w + (1 + 2 j) l`, scale at most `α`. -/
def Gd (d w s l j : ℕ) (α : ℝ) (A : Op V q) : Prop :=
  ∃ α' ≤ α, HasBlock (s ^ (16 + j * cst q) * (d + 1)) (w + (1 + 2 * j) * l) α' A

/-- An operator within `e` of an operator with a block at level `j`. -/
def AB (d w s l j : ℕ) (α e : ℝ) (Z : Op V q) : Prop :=
  ∃ Z', Gd d w s l j α Z' ∧ ‖Z - Z'‖ ≤ e



namespace Gd
variable {d w s l j : ℕ} {α α₁ α₂ β : ℝ} {A A₁ A₂ : Op V q}

theorem pos (h : Gd d w s l j α A) : 0 < α := by
  obtain ⟨a, ha, hA⟩ := h
  exact hA.pos.trans_le ha

theorem norm_le (h : Gd d w s l j α A) : ‖A‖ ≤ α := by
  obtain ⟨a, ha, hA⟩ := h
  exact hA.norm_le.trans ha

theorem mono (h : Gd d w s l j α A) (hc : Ctx V q w s l) {j' : ℕ} {α' : ℝ} (hj : j ≤ j') (hα : α ≤ α') :
    Gd d w s l j' α' A := by
  obtain ⟨a, ha, hA⟩ := h
  refine ⟨a, ha.trans hα, hA.mono (Nat.mul_le_mul_right _ (hc.pow_mono ?_))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _

theorem of_hasBlock (hc : Ctx V q w s l) (h : HasBlock d w α A) : Gd d w s l 0 α A := by
  refine ⟨α, le_rfl, h.mono ?_ (by omega)⟩
  rw [zero_mul, add_zero]
  calc d ≤ 1 * (d + 1) := by omega
    _ ≤ s ^ 16 * (d + 1) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hc.one_le_s)

theorem one : Gd d w s l 0 1 (1 : Op V q) :=
  ⟨1, le_rfl, HasBlock.one.mono (Nat.zero_le _) (Nat.zero_le _)⟩

theorem letterProj (hc : Ctx V q w s l) (S : Finset V) (c : Word V q) :
    Gd d w s l 0 1 (letterProj S c) := by
  refine ⟨1, le_rfl, (HasBlock.of_letterProj hc.two_le_q S c).mono ?_ (by have := hc.one_le_l; omega)⟩
  have h1 : #S ≤ s := (card_le_univ S).trans (by have := hc.card_le; omega)
  have h2 : 2 * #S ^ 2 + 2 ≤ s ^ 4 := by
    have e1 : #S ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left h1 2
    have e2 : 4 ≤ s ^ 2 := by have := hc.two_pow_le 2; simpa using this
    calc 2 * #S ^ 2 + 2 ≤ 4 * s ^ 2 := by omega
      _ ≤ s ^ 2 * s ^ 2 := Nat.mul_le_mul_right _ e2
      _ = s ^ 4 := by ring
  rw [zero_mul, add_zero]
  exact h2.trans ((hc.pow_mono (by norm_num)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos d)))

theorem conjTranspose (h : Gd d w s l j α A) : Gd d w s l j α Aᴴ := by
  obtain ⟨a, ha, hA⟩ := h
  exact ⟨a, ha, hA.conjTranspose⟩

theorem mul (hc : Ctx V q w s l) (hj : j ≤ 29) (h₁ : Gd d w s l j α₁ A₁) (h₂ : Gd d w s l j α₂ A₂) :
    Gd d w s l (j + 1) (α₁ * α₂) (A₁ * A₂) := by
  obtain ⟨a₁, ha₁, h₁⟩ := h₁
  obtain ⟨a₂, ha₂, h₂⟩ := h₂
  refine ⟨a₁ * a₂, mul_le_mul ha₁ ha₂ h₂.pos.le (h₁.pos.le.trans ha₁),
    (h₁.mul_reuse hc.two_le_q h₂).mono (hc.mul_depth hj) ?_⟩
  have := hc.one_le_l
  nlinarith

theorem add (hc : Ctx V q w s l) (hj : j ≤ 29) (h₁ : Gd d w s l j α₁ A₁) (h₂ : Gd d w s l j α₂ A₂) :
    Gd d w s l (j + 1) (α₁ + α₂) (A₁ + A₂) := by
  obtain ⟨a₁, ha₁, h₁⟩ := h₁
  obtain ⟨a₂, ha₂, h₂⟩ := h₂
  refine ⟨a₁ + a₂, add_le_add ha₁ ha₂, (h₁.add hc.two_le_q h₂).mono (hc.add_depth hj) ?_⟩
  have := hc.one_le_l
  rw [max_self]
  nlinarith

theorem sub (hc : Ctx V q w s l) (hj : j ≤ 29) (h₁ : Gd d w s l j α₁ A₁) (h₂ : Gd d w s l j α₂ A₂) :
    Gd d w s l (j + 1) (α₁ + α₂) (A₁ - A₂) := by
  obtain ⟨a₁, ha₁, h₁⟩ := h₁
  obtain ⟨a₂, ha₂, h₂⟩ := h₂
  refine ⟨a₁ + a₂, add_le_add ha₁ ha₂, (h₁.sub hc.two_le_q h₂).mono (hc.add_depth hj) ?_⟩
  have := hc.one_le_l
  rw [max_self]
  nlinarith

theorem powerSum (hc : Ctx V q w s l) (hj : j ≤ 29) (h : Gd d w s l j α A) {n : ℕ} (hn : n + 2 ≤ 2 ^ l)
    (c : ℕ → ℂ) (hβ : 0 < β) (hcβ : ∑ k ∈ range n, ‖c k‖ * α ^ k ≤ β) :
    Gd d w s l (j + 1) β (tser c n A) := by
  obtain ⟨a, ha, hA⟩ := h
  have hc' : ∑ k ∈ range n, ‖c k‖ * a ^ k ≤ β := (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hA.pos.le ha k) (norm_nonneg _)).trans hcβ
  have h1 := hA.powerSum hc.two_le_q (k := l) (m := l) (by omega) hn c hβ hc'
  refine ⟨β, le_rfl, h1.mono (hc.powerSum_depth hj hn) ?_⟩
  rw [add_assoc, add_assoc]
  nlinarith

end Gd

namespace AB
variable {d w s l j : ℕ} {α α₁ α₂ β e e₁ e₂ : ℝ} {Z Z₁ Z₂ : Op V q}

theorem of_gd (h : Gd d w s l j α Z) : AB d w s l j α 0 Z := ⟨Z, h, by rw [sub_self, norm_zero]⟩

theorem mono (h : AB d w s l j α e Z) (hc : Ctx V q w s l) {j' : ℕ} {α' e' : ℝ} (hj : j ≤ j') (hα : α ≤ α')
    (he : e ≤ e') : AB d w s l j' α' e' Z := by
  obtain ⟨Z', g, h⟩ := h
  exact ⟨Z', g.mono hc hj hα, h.trans he⟩

theorem norm_le (h : AB d w s l j α e Z) : ‖Z‖ ≤ α + e := by
  obtain ⟨Z', g, h⟩ := h
  calc ‖Z‖ = ‖Z' + (Z - Z')‖ := by rw [add_sub_cancel]
    _ ≤ ‖Z'‖ + ‖Z - Z'‖ := norm_add_le _ _
    _ ≤ α + e := add_le_add g.norm_le h

theorem conjTranspose (h : AB d w s l j α e Z) : AB d w s l j α e Zᴴ := by
  obtain ⟨Z', g, h⟩ := h
  refine ⟨Z'ᴴ, g.conjTranspose, ?_⟩
  rwa [← conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]

theorem mul (hc : Ctx V q w s l) (hj : j ≤ 29) (h₁ : AB d w s l j α₁ e₁ Z₁) (h₂ : AB d w s l j α₂ e₂ Z₂)
    {ν : ℝ} (hν : ‖Z₂‖ ≤ ν) : AB d w s l (j + 1) (α₁ * α₂) (e₁ * ν + α₁ * e₂) (Z₁ * Z₂) := by
  obtain ⟨Z₁', g₁, h₁⟩ := h₁
  obtain ⟨Z₂', g₂, h₂⟩ := h₂
  refine ⟨Z₁' * Z₂', g₁.mul hc hj g₂, ?_⟩
  have e : Z₁ * Z₂ - Z₁' * Z₂' = (Z₁ - Z₁') * Z₂ + Z₁' * (Z₂ - Z₂') := by
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul h₁ hν (norm_nonneg _) ((norm_nonneg _).trans h₁))
  · exact (norm_mul_le _ _).trans (mul_le_mul g₁.norm_le h₂ (norm_nonneg _) g₁.pos.le)

theorem add (hc : Ctx V q w s l) (hj : j ≤ 29) (h₁ : AB d w s l j α₁ e₁ Z₁) (h₂ : AB d w s l j α₂ e₂ Z₂) :
    AB d w s l (j + 1) (α₁ + α₂) (e₁ + e₂) (Z₁ + Z₂) := by
  obtain ⟨Z₁', g₁, h₁⟩ := h₁
  obtain ⟨Z₂', g₂, h₂⟩ := h₂
  refine ⟨Z₁' + Z₂', g₁.add hc hj g₂, ?_⟩
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem sub (hc : Ctx V q w s l) (hj : j ≤ 29) (h₁ : AB d w s l j α₁ e₁ Z₁) (h₂ : AB d w s l j α₂ e₂ Z₂) :
    AB d w s l (j + 1) (α₁ + α₂) (e₁ + e₂) (Z₁ - Z₂) := by
  obtain ⟨Z₁', g₁, h₁⟩ := h₁
  obtain ⟨Z₂', g₂, h₂⟩ := h₂
  refine ⟨Z₁' - Z₂', g₁.sub hc hj g₂, ?_⟩
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

/-- **A series in an approximated operator.** -/
theorem ser (hc : Ctx V q w s l) (hj : j ≤ 29) (h : AB d w s l j α e Z) (hZ : ‖Z‖ ≤ 1 / 2) (hα : α ≤ 1 / 2)
    {c : ℕ → ℂ} (hcb : Bdd c) {n : ℕ} (hn : n + 2 ≤ 2 ^ l) (hβ : 0 < β)
    (hcβ : ∑ k ∈ range n, ‖c k‖ * α ^ k ≤ β) :
    AB d w s l (j + 1) β (2 * (1 / 2) ^ n + 4 * e) (GramBlocks.ser c Z) := by
  obtain ⟨Z', g, h⟩ := h
  refine ⟨tser c n Z', g.powerSum hc hj hn c hβ hcβ, ?_⟩
  exact (norm_ser_sub_tser_le' hcb hZ (g.norm_le.trans hα) n).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num)))

end AB

end Cost

end GramBlocks
end GibbsDepth
