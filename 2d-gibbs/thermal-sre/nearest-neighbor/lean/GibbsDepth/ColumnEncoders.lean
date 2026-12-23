import GibbsDepth.Blocks
import GibbsDepth.WordPhase

/-!
# Unitary extensions and small blocks for the change of scale

Tools for the circuit version of one change of scale (Sections 18.7 and 18.8).

* `ColumnEncoders.extU`, `extU_mem_unitary`, `extU_mul`: **Lemma 33.** For isometries `A` and `C` with `K = 1
  - C† A` invertible, `U = 1 - D K⁻¹ D†` with `D = A - C` is unitary and `U A = C`, Eqs. (484), (485).
* `ColumnEncoders.tail_eq`, `HasBlock.of_order`: **a small block from the order of vanishing.** Let `F t = ∑
  tⁿ A_n` have blocks at the scale `a` for `|t| = τ`, and let `A_n = 0` for `n < n₀`. Then `F 1` has a block
  at the scale `2 a τ^(-n₀)`, as a linear combination of the operators `F (τ ζʲ)` at roots of unity `ζʲ`. This
  replaces the selection of the terms of large degree in the paper.
* `GramBlocksStatement q` (statement only, for another helper): **Lemma 23 with explicit blocks.** The weak
  factor `B = (1 + D Δ D†)^(-1/2)`, `D = M (M†M)⁻¹`, and the unitary `W` of Lemma 33 (two steps through a flag
  isometry), with a block of `B - 1` at the scale of the Gram difference and circuits for `W` whose work grows
  only like the logarithm of the accuracy.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
namespace ColumnEncoders

/-! ### Lemma 33: an explicit unitary extension -/

section Extension
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {A C : Matrix n m ℂ}

/-- The matrix `K = 1 - C† A` of Eq. (484). -/
def extK (A C : Matrix n m ℂ) : Matrix m m ℂ := 1 - Cᴴ * A

/-- The operator `U = 1 - D K⁻¹ D†`, `D = A - C`, of Eq. (484). -/
def extU (A C : Matrix n m ℂ) : Matrix n n ℂ := 1 - (A - C) * (extK A C)⁻¹ * (A - C)ᴴ

/-- `D† A = K`. -/
theorem sub_conjTranspose_mul (hA : Aᴴ * A = 1) : (A - C)ᴴ * A = extK A C := by
  rw [conjTranspose_sub, Matrix.sub_mul, hA, extK]

/-- `D† D = K + K†`. -/
theorem sub_conjTranspose_mul_sub (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1) :
    (A - C)ᴴ * (A - C) = extK A C + (extK A C)ᴴ := by
  rw [Matrix.mul_sub, sub_conjTranspose_mul hA, conjTranspose_sub, Matrix.sub_mul, hC, extK,
    conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  abel

/-- **Lemma 33, the extension.** `U A = C`. -/
theorem extU_mul (hA : Aᴴ * A = 1) (hK : IsUnit (extK A C).det) : extU A C * A = C := by
  rw [extU, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, sub_conjTranspose_mul hA, Matrix.mul_assoc,
    nonsing_inv_mul _ hK, Matrix.mul_one, sub_sub_cancel]

/-- **Lemma 33, unitarity**, Eq. (485). -/
theorem extU_mem_unitary (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1) (hK : IsUnit (extK A C).det) :
    extU A C ∈ unitary (Matrix n n ℂ) := by
  set K := extK A C with hKdef
  set D := A - C with hD
  have hK' : IsUnit (Kᴴ).det := by rw [det_conjTranspose]; exact hK.star
  have h1 : K⁻¹ * (K + Kᴴ) * (Kᴴ)⁻¹ = (Kᴴ)⁻¹ + K⁻¹ := by
    rw [Matrix.mul_add, nonsing_inv_mul _ hK, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
      mul_nonsing_inv _ hK', Matrix.mul_one]
  have h2 : extU A C * (extU A C)ᴴ = 1 := by
    have e1 : (extU A C)ᴴ = 1 - D * (Kᴴ)⁻¹ * Dᴴ := by
      rw [extU, ← hKdef, ← hD, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, conjTranspose_nonsing_inv, Matrix.mul_assoc]
    have e2 : D * K⁻¹ * Dᴴ * (D * (Kᴴ)⁻¹ * Dᴴ) = D * (Kᴴ)⁻¹ * Dᴴ + D * K⁻¹ * Dᴴ := by
      calc D * K⁻¹ * Dᴴ * (D * (Kᴴ)⁻¹ * Dᴴ) = D * (K⁻¹ * (Dᴴ * D) * (Kᴴ)⁻¹) * Dᴴ := by
            simp only [Matrix.mul_assoc]
        _ = D * ((Kᴴ)⁻¹ + K⁻¹) * Dᴴ := by rw [hD, sub_conjTranspose_mul_sub hA hC, ← hKdef, h1]
        _ = _ := by rw [Matrix.mul_add, Matrix.add_mul]
    rw [e1, extU, ← hKdef, ← hD, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, e2]
    abel
  rw [Unitary.mem_iff]
  exact ⟨mul_eq_one_comm.mp h2, h2⟩

/-- `K` is invertible if the overlap of the two ranges is small. -/
theorem isUnit_extK (h : ‖Cᴴ * A‖ < 1) : IsUnit (extK A C).det := by
  rw [← isUnit_iff_isUnit_det]
  exact isUnit_one_sub_of_norm_lt_one h

end Extension

/-! ### A small block from the order of vanishing -/

section Order

/-- The coefficients that select the terms with `n₀ ≤ n < n₀ + M` from the values at `τ ζʲ`. -/
def tailCoef (τ : ℝ) (n₀ M : ℕ) (ζ : ℂ) (j : Fin M) : ℂ :=
  (M : ℂ)⁻¹ * ∑ k ∈ range M, ((τ : ℂ) ^ (n₀ + k))⁻¹ * ((ζ ^ (j : ℕ)) ^ (n₀ + k))⁻¹

/-- The absolute sum of the coefficients is at most `2 τ^(-n₀)`. -/
theorem sum_norm_tailCoef_le {τ : ℝ} (hτ : 2 ≤ τ) (n₀ : ℕ) {M : ℕ} (hM : 1 ≤ M) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∑ j, ‖tailCoef τ n₀ M ζ j‖ ≤ 2 * (τ ^ n₀)⁻¹ := by
  have hτ0 : 0 < τ := by linarith
  have h1 : ∀ j, ‖tailCoef τ n₀ M ζ j‖ ≤ (M : ℝ)⁻¹ * (2 * (τ ^ n₀)⁻¹) := fun j => by
    rw [tailCoef, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
    have h2 : ∀ k ∈ range M, ‖((τ : ℂ) ^ (n₀ + k))⁻¹ * ((ζ ^ (j : ℕ)) ^ (n₀ + k))⁻¹‖ ≤
        (τ ^ n₀)⁻¹ * (1 / 2) ^ k := fun k _ => by
      rw [norm_mul, norm_inv, norm_inv, norm_pow, norm_pow, norm_pow, hζ, one_pow, one_pow, inv_one, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hτ0.le, pow_add, mul_inv, one_div, inv_pow]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hτ k))
        (by positivity)
    refine (sum_le_sum h2).trans ?_
    rw [← mul_sum, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) M
    rw [h3, div_le_iff_of_neg (by norm_num)]
    have : (0 : ℝ) < (1 / 2) ^ M := by positivity
    linarith
  refine (sum_le_sum fun j _ => h1 j).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hM)), one_mul]

/-- **The selection of the exponents.** The combination of the values of `tⁿ` at `t = τ ζʲ` is a power of `τ`
that is one for `n₀ ≤ n < n₀ + M`. -/
theorem sum_tailCoef_mul_pow {τ : ℝ} (hτ : 0 < τ) (n₀ : ℕ) {M : ℕ} (hM : 1 ≤ M) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) (r : ℕ) :
    ∑ j : Fin M, tailCoef τ n₀ M ζ j * ((τ : ℂ) * ζ ^ (j : ℕ)) ^ (n₀ + r) = (τ : ℂ) ^ (r - r % M) := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hM
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have key : ∀ k ∈ range M, ∑ j : Fin M, (ζ ^ (j : ℕ)) ^ r * ((ζ ^ (j : ℕ)) ^ k)⁻¹ =
      if k = r % M then (M : ℂ) else 0 := by
    intro k hk
    have e1 : ∀ j : Fin M, (ζ ^ (j : ℕ)) ^ r * ((ζ ^ (j : ℕ)) ^ k)⁻¹ =
        (ζ ^ r * (ζ ^ k)⁻¹) ^ (j : ℕ) := fun j => by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (j : ℕ) r,
        mul_comm (j : ℕ) k]
    simp only [e1]
    rw [Fin.sum_univ_eq_sum_range (fun j => (ζ ^ r * (ζ ^ k)⁻¹) ^ j) M]
    have hr : ζ ^ r = ζ ^ (r % M) := by
      conv_lhs => rw [← Nat.div_add_mod r M, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    split_ifs with h
    · rw [hr, ← h, mul_inv_cancel₀ (pow_ne_zero _ hζ0)]
      simp
    · have h1 : ζ ^ r * (ζ ^ k)⁻¹ ≠ 1 := by
        intro h2
        rw [mul_inv_eq_one₀ (pow_ne_zero _ hζ0), hr] at h2
        exact h (hζ.pow_inj (Nat.mod_lt _ (by omega)) (mem_range.mp hk) h2).symm
      have h3 : (ζ ^ r * (ζ ^ k)⁻¹) ^ M = 1 := by
        rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm r, mul_comm k, pow_mul, pow_mul,
          hζ.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
      rw [geom_sum_eq h1, h3, sub_self, zero_div]
  calc ∑ j : Fin M, tailCoef τ n₀ M ζ j * ((τ : ℂ) * ζ ^ (j : ℕ)) ^ (n₀ + r)
      = (M : ℂ)⁻¹ * ∑ k ∈ range M, ((τ : ℂ) ^ r * ((τ : ℂ) ^ k)⁻¹) *
          ∑ j : Fin M, (ζ ^ (j : ℕ)) ^ r * ((ζ ^ (j : ℕ)) ^ k)⁻¹ := by
        simp only [tailCoef, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
        have h1 : (ζ ^ (j : ℕ)) ≠ 0 := pow_ne_zero _ hζ0
        rw [mul_pow, pow_add, pow_add, pow_add, pow_add]
        field_simp
    _ = (M : ℂ)⁻¹ * ∑ k ∈ range M, ((τ : ℂ) ^ r * ((τ : ℂ) ^ k)⁻¹) *
          (if k = r % M then (M : ℂ) else 0) := by
        rw [sum_congr rfl fun k hk => by rw [key k hk]]
    _ = (τ : ℂ) ^ (r - r % M) := by
        simp only [mul_ite, mul_zero]
        rw [sum_ite_eq' (range M) (r % M), if_pos (mem_range.mpr (Nat.mod_lt _ (by omega))),
          pow_sub₀ _ hτ' (Nat.mod_le _ _)]
        field_simp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The value at one from the values on a circle.** Let `‖A k‖ ≤ a (2 τ)⁻ᵏ`, and `A k = 0` for `k < n₀`. The
combination of the values of the series at the points `τ ζʲ` is the value at one, up to `2 a 2^(-M)`. -/
theorem tail_eq {τ a : ℝ} (hτ : 2 ≤ τ) {n₀ M : ℕ} (hM : 1 ≤ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M)
    {A : ℕ → Matrix n n ℂ} (hA : ∀ k, ‖A k‖ ≤ a * ((2 * τ) ^ k)⁻¹) (h0 : ∀ k < n₀, A k = 0) :
    ‖∑ j : Fin M, tailCoef τ n₀ M ζ j • ∑' k, ((τ : ℂ) * ζ ^ (j : ℕ)) ^ k • A k - ∑' k, A k‖ ≤
      2 * a * (1 / 2) ^ M := by
  have hτ0 : 0 < τ := by linarith
  have ha : 0 ≤ a := by
    have h1 := (norm_nonneg _).trans (hA 0)
    simpa using h1
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hb : ∀ r, ‖A (n₀ + r)‖ ≤ a * ((2 * τ) ^ r)⁻¹ := fun r => by
    refine (hA _).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) ha)
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have hgeo : Summable fun r : ℕ => a * (1 / 2 : ℝ) ^ r :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left a
  have hτpow : ∀ (c : ℂ) (r : ℕ), ‖c‖ ≤ τ ^ r → ‖c • A (n₀ + r)‖ ≤ a * (1 / 2) ^ r := fun c r hc => by
    rw [norm_smul]
    calc ‖c‖ * ‖A (n₀ + r)‖ ≤ τ ^ r * (a * ((2 * τ) ^ r)⁻¹) :=
          mul_le_mul hc (hb r) (norm_nonneg _) (by positivity)
      _ = a * (1 / 2) ^ r := by
          rw [mul_pow, mul_inv, one_div, inv_pow]
          field_simp
  -- the series over the exponents `n₀ + r`
  have hshift : ∀ f : ℕ → ℂ, (∀ r, ‖f (n₀ + r)‖ ≤ τ ^ n₀ * τ ^ r) →
      Summable (fun r => f (n₀ + r) • A (n₀ + r)) ∧
        ∑' k, f k • A k = ∑' r, f (n₀ + r) • A (n₀ + r) := by
    intro f hf
    have h1 : Summable fun r => f (n₀ + r) • A (n₀ + r) := by
      refine Summable.of_norm_bounded (g := fun r => τ ^ n₀ * (a * (1 / 2) ^ r)) (hgeo.mul_left _)
        fun r => ?_
      have h2 := hτpow (((τ : ℂ) ^ n₀)⁻¹ * f (n₀ + r)) r (by
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ0.le,
          inv_mul_le_iff₀ (by positivity)]
        exact hf r)
      rw [SemigroupAction.mul_smul, norm_smul, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hτ0.le,
        inv_mul_le_iff₀ (by positivity)] at h2
      exact h2
    refine ⟨h1, ?_⟩
    have h3 : Summable fun k => f k • A k :=
      (summable_nat_add_iff n₀).mp (by simpa only [add_comm] using h1)
    rw [← h3.sum_add_tsum_nat_add n₀, sum_eq_zero fun k hk => by rw [h0 k (mem_range.mp hk), smul_zero],
      zero_add]
    exact tsum_congr fun r => by rw [add_comm]
  have hv : ∀ j : Fin M, ∀ r, ‖((τ : ℂ) * ζ ^ (j : ℕ)) ^ (n₀ + r)‖ ≤ τ ^ n₀ * τ ^ r := fun j r => by
    rw [norm_pow, norm_mul, norm_pow, hζ1, one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg hτ0.le,
      pow_add]
  have h1 : ∑' k, A k = ∑' r, A (n₀ + r) := by
    have h2 := (hshift (fun _ => 1) fun r => by
      rw [norm_one, ← pow_add]; exact one_le_pow₀ (by linarith)).2
    simpa using h2
  have h2 : ∑ j : Fin M, tailCoef τ n₀ M ζ j • ∑' k, ((τ : ℂ) * ζ ^ (j : ℕ)) ^ k • A k =
      ∑' r, ((τ : ℂ) ^ (r - r % M)) • A (n₀ + r) := by
    calc _ = ∑ j : Fin M, ∑' r, (tailCoef τ n₀ M ζ j * ((τ : ℂ) * ζ ^ (j : ℕ)) ^ (n₀ + r)) •
            A (n₀ + r) := by
          refine sum_congr rfl fun j _ => ?_
          rw [(hshift _ (hv j)).2, ← (hshift _ (hv j)).1.tsum_const_smul]
          exact tsum_congr fun r => smul_smul _ _ _
      _ = ∑' r, ∑ j : Fin M, (tailCoef τ n₀ M ζ j * ((τ : ℂ) * ζ ^ (j : ℕ)) ^ (n₀ + r)) •
            A (n₀ + r) := by
          refine (Summable.tsum_finsetSum fun j _ => ?_).symm
          simpa only [smul_smul] using (hshift _ (hv j)).1.const_smul (tailCoef τ n₀ M ζ j)
      _ = _ := tsum_congr fun r => by rw [← sum_smul, sum_tailCoef_mul_pow hτ0 n₀ hM hζ r]
  -- only the exponents `r ≥ M` differ
  have hs1 : Summable fun r => ((τ : ℂ) ^ (r - r % M)) • A (n₀ + r) :=
    Summable.of_norm_bounded hgeo fun r => hτpow _ r (by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
      exact pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _))
  have hs2 : Summable fun r => A (n₀ + r) :=
    Summable.of_norm_bounded hgeo fun r => by
      simpa using hτpow 1 r (by rw [norm_one]; exact one_le_pow₀ (by linarith))
  rw [h2, h1, ← hs1.tsum_sub hs2]
  have hd : ∀ r, ‖((τ : ℂ) ^ (r - r % M)) • A (n₀ + r) - A (n₀ + r)‖ ≤
      if r < M then 0 else a * (1 / 2) ^ r := fun r => by
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h, Nat.sub_self, pow_zero, one_smul, sub_self, norm_zero]
    · rw [show ((τ : ℂ) ^ (r - r % M)) • A (n₀ + r) - A (n₀ + r) =
          ((τ : ℂ) ^ (r - r % M) - 1) • A (n₀ + r) by rw [sub_smul, one_smul]]
      refine hτpow _ r ?_
      have h3 : (1 : ℝ) ≤ τ ^ (r - r % M) := one_le_pow₀ (by linarith)
      rw [show (τ : ℂ) ^ (r - r % M) - 1 = ((τ ^ (r - r % M) - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h4 : τ ^ (r - r % M) ≤ τ ^ r := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
      linarith
  have hs3 : Summable fun r : ℕ => if r < M then (0 : ℝ) else a * (1 / 2) ^ r :=
    Summable.of_nonneg_of_le (fun r => by split_ifs <;> positivity)
      (fun r => by split_ifs <;> [positivity; exact le_rfl]) hgeo
  refine (tsum_of_norm_bounded hs3.hasSum hd).trans_eq ?_
  rw [← hs3.sum_add_tsum_nat_add M, sum_eq_zero fun r hr => if_pos (mem_range.mp hr), zero_add]
  have h5 : ∀ r, (if r + M < M then (0 : ℝ) else a * (1 / 2) ^ (r + M)) =
      a * (1 / 2) ^ M * (1 / 2) ^ r := fun r => by
    rw [if_neg (by omega), pow_add]
    ring
  simp only [h5]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

end Order

end ColumnEncoders

/-- **A small block from the order of vanishing.** Let `F t = ∑ tᵏ A k` with `‖A k‖ ≤ a (2 τ)⁻ᵏ`, and let the
terms with `k < n₀` vanish. If the values at the `M` points `τ ζʲ` have blocks at the scale `a` up to the
error `δ`, then `F 1` has a block at the scale `2 a τ^(-n₀)`, up to `2 τ^(-n₀) δ + 2 a 2^(-M)`. The work grows
only by the size `m` of the index register. -/
theorem HasBlock.of_order {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {τ a δ : ℝ} (hτ : 2 ≤ τ) (ha : 0 < a) {n₀ M m d w : ℕ} (hM : 1 ≤ M) (hm : M + 2 ≤ 2 ^ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) {A : ℕ → Op V q} (hA : ∀ k, ‖A k‖ ≤ a * ((2 * τ) ^ k)⁻¹)
    (h0 : ∀ k < n₀, A k = 0) {F : Fin M → Op V q} (hF : ∀ j, HasBlock d w a (F j))
    (hFA : ∀ j : Fin M, ‖F j - ∑' k, ((τ : ℂ) * ζ ^ (j : ℕ)) ^ k • A k‖ ≤ δ) :
    ∃ B : Op V q, HasBlock (sumDepth q m (Fintype.card V + w) (M * d)) (w + m) (2 * a * (τ ^ n₀)⁻¹) B ∧
      ‖B - ∑' k, A k‖ ≤ 2 * (τ ^ n₀)⁻¹ * δ + 2 * a * (1 / 2) ^ M := by
  have hτ0 : 0 < τ := by linarith
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hc := ColumnEncoders.sum_norm_tailCoef_le hτ n₀ hM hζ1
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hFA ⟨0, by omega⟩)
  refine ⟨∑ j, ColumnEncoders.tailCoef τ n₀ M ζ j • F j, ?_, ?_⟩
  · have h1 := HasBlock.sum hq (D := fun _ : Fin M => d) (β := fun _ => a) hF
      (c := ColumnEncoders.tailCoef τ n₀ M ζ) (α := 2 * a * (τ ^ n₀)⁻¹) (by positivity) (by
        rw [← sum_mul]
        calc _ ≤ 2 * (τ ^ n₀)⁻¹ * a := mul_le_mul_of_nonneg_right hc ha.le
          _ = _ := by ring) (m := m) (by rwa [Fintype.card_fin])
    simpa using h1
  · have h2 := ColumnEncoders.tail_eq hτ hM hζ hA h0
    have h3 : ‖∑ j, ColumnEncoders.tailCoef τ n₀ M ζ j • F j -
        ∑ j : Fin M, ColumnEncoders.tailCoef τ n₀ M ζ j • ∑' k, ((τ : ℂ) * ζ ^ (j : ℕ)) ^ k • A k‖ ≤
          2 * (τ ^ n₀)⁻¹ * δ := by
      rw [← sum_sub_distrib]
      simp only [← smul_sub]
      refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => ?_).trans
        ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hc hδ)))
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hFA j) (norm_nonneg _)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h3 h2)

/-! ### Lemma 23 with explicit blocks: the statement -/

open WordPhase in
/-- **Lemma 23 and Lemma 33 with blocks (part GMB), statement.** All operators act on the spins `V`. The input
space is `Pin = letterProj Sin 0` (blank on the code region `Sin`), the output space `Pout = letterProj Sout
0` (blank message register `Sout`). The column maps are `L = L₀ + EL` and `M = M₀ + EM` from the input to the
output space: `L₀`, `M₀` are partial isometries (`L₀† L₀ = Pin`), `EL`, `EM` are small. The flag `Cf` is a
partial isometry whose range is orthogonal to those of `L₀` and `M₀`. Then, with `Δ = L†L - M†M`:
* (first, depending only on `L`, `M`, `Cf`) `M = B W L` exactly, with `W` unitary and `B` invertible, both
  acting off the register (`SupportedOn Soutᶜ`), and `‖B - 1‖ + ‖B⁻¹ - 1‖ ≤ C ‖Δ‖`;
* (then) if `L₀`, `M₀`, `Cf` have exact blocks at scale one, `EL`, `EM` are within `δ` of blocks at the small
  scale `ε` (PV: `EM` contains `√C_1`), and `Δ` is within `δ` of an operator with a block at the scale `ζ`,
  then for every `N`, `B - 1` is within `C (δ + 2^(-N))` of an operator with a block at the scale `C ζ`, and
  `W` has an approximate circuit with the error `C (δ + 2^(-N))`. The depth is linear in the depth `d` of the
  given blocks; the work is `C (w + #Sout + log N + 1)` (a fresh copy of the register is needed to compress,
  GMB 23 Dec). `B = Q^(-1/2)` with `Q = 1 + D Δ D†`, `D = M (M†M)⁻¹`, compressed to the spins off the
  register; `W = U₂ U₁` with the unitaries of Lemma 33 from `A = L (L†L)^(-1/2)` to `Cf` and from `Cf` to `B'
  = Q^(1/2) M (L†L)^(-1/2)`. -/
def GramBlocksStatement (q : ℕ) [NeZero q] : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (Sin Sout : Finset V) (L₀ M₀ EL EM Cf : Op V q),
    Disjoint Sin Sout →
    L₀ = letterProj Sout 0 * L₀ * letterProj Sin 0 → M₀ = letterProj Sout 0 * M₀ * letterProj Sin 0 →
    EL = letterProj Sout 0 * EL * letterProj Sin 0 → EM = letterProj Sout 0 * EM * letterProj Sin 0 →
    Cf = letterProj Sout 0 * Cf * letterProj Sin 0 →
    L₀ᴴ * L₀ = letterProj Sin 0 → M₀ᴴ * M₀ = letterProj Sin 0 → Cfᴴ * Cf = letterProj Sin 0 →
    Cfᴴ * L₀ = 0 → Cfᴴ * M₀ = 0 →
    (C : ℝ) * ‖EL‖ ≤ 1 → (C : ℝ) * ‖EM‖ ≤ 1 →
    (C : ℝ) * ‖(L₀ + EL)ᴴ * (L₀ + EL) - (M₀ + EM)ᴴ * (M₀ + EM)‖ ≤ 1 →
    ∃ B Bi W : Op V q, SupportedOn Soutᶜ B ∧ SupportedOn Soutᶜ Bi ∧ SupportedOn Soutᶜ W ∧
      W ∈ unitary (Op V q) ∧ B * Bi = 1 ∧ M₀ + EM = B * W * (L₀ + EL) ∧
      ‖B - 1‖ + ‖Bi - 1‖ ≤ C * ‖(L₀ + EL)ᴴ * (L₀ + EL) - (M₀ + EM)ᴴ * (M₀ + EM)‖ ∧
      ∀ {d w : ℕ} {ε ζ δ : ℝ} (EL' EM' Δ' : Op V q),
        HasBlock d w 1 L₀ → HasBlock d w 1 M₀ → HasBlock d w 1 Cf →
        HasBlock d w ε EL' → ‖EL' - EL‖ ≤ δ → HasBlock d w ε EM' → ‖EM' - EM‖ ≤ δ →
        0 < ε → (C : ℝ) * ε ≤ 1 → HasBlock d w ζ Δ' →
        ‖Δ' - ((L₀ + EL)ᴴ * (L₀ + EL) - (M₀ + EM)ᴴ * (M₀ + EM))‖ ≤ δ → (C : ℝ) * ζ ≤ 1 → 0 ≤ δ → δ ≤ ζ →
        ∀ N : ℕ,
          (∃ B' : Op V q, HasBlock (C * (w + N + Fintype.card V + 1) ^ C * (d + 1))
            (C * (w + #Sout + Nat.log 2 (N + 2) + 1)) (C * ζ) B' ∧ ‖B' - (B - 1)‖ ≤ C * (δ + (1 / 2) ^ N)) ∧
          ApproxOn (C * (w + N + Fintype.card V + 1) ^ C * (d + 1)) (C * (w + #Sout + Nat.log 2 (N + 2) + 1))
            (C * (δ + (1 / 2) ^ N)) W

end GibbsDepth
