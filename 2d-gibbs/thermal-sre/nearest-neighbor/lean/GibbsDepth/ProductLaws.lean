import GibbsDepth.Transport

/-!
# Section 17.6: positive weights by a small change of basis

Lemma 27. At each site `x` of `I` the inputs are `ξ_z = τ + σ H_z`, where the `q²` matrices `H_z` form a
simplex in the traceless Hermitian matrices, Eq. (438).

* `simplex` is an explicit choice of the matrices `H_z`, for labels `z : Fin q × Fin q`. They are
  Hermitian and traceless, have norm at most one, and sum to zero.
* `coord τ σ z` are the dual functionals of the basis `ξ_z`: see `sum_coord_smul` and `coord_input`.
  `norm_coord_le` is the bound (439).
* `exists_expansion` is the tensor product estimate (440).
* `exists_nonneg_solution` solves the linear system for the weights.
* `GibbsDepth.product_laws` is Lemma 27, for abstract corrections. `GibbsDepth.transport_product_laws`
  applies it to the matrices `Ω z` of Lemma 26.

The paper first inverts the coordinate matrix `1 + B` of the columns `Ω z`, and then the smoothing map
`P` whose columns are the product laws. Here `(1 + B) P` is inverted in one step. Its distance from
the identity in the `ℓ∞` operator norm is at most `1/2`, and this makes all the weights nonnegative.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace ProductLaws
open Transport

section Simplex
/-! ### A simplex of traceless Hermitian matrices -/

/-- `(1 + i) / 2`. It satisfies `ω + ω̄ = 1`, `ω² + ω̄² = 0` and `2 ω ω̄ = 1`. -/
def unitPhase : ℂ := ⟨1 / 2, 1 / 2⟩

theorem unitPhase_add : unitPhase + star unitPhase = 1 := by
  apply Complex.ext <;> simp [unitPhase]; norm_num

theorem unitPhase_sq : unitPhase * unitPhase + star unitPhase * star unitPhase = 0 := by
  apply Complex.ext <;> simp [unitPhase]

theorem unitPhase_mul : unitPhase * star unitPhase = 1 / 2 := by
  apply Complex.ext <;> simp [unitPhase]; norm_num

theorem norm_unitPhase_le : ‖unitPhase‖ ≤ 1 := by
  have h : ‖unitPhase‖ ^ 2 = 1 / 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num [unitPhase]
  nlinarith [norm_nonneg unitPhase]

variable {q : ℕ}

/-- The Hermitian matrix units `ω E_jk + ω̄ E_kj`. They form an orthonormal basis for the trace
pairing, and their sum is the matrix with all entries one. -/
def hermUnit (z : Fin q × Fin q) : Matrix (Fin q) (Fin q) ℂ := of fun s t =>
  unitPhase * (if s = z.1 ∧ t = z.2 then 1 else 0) + star unitPhase * (if s = z.2 ∧ t = z.1 then 1 else 0)

/-- `Tr (hermUnit z * M)`. -/
def unitCoord (z : Fin q × Fin q) (M : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  unitPhase * M z.2 z.1 + star unitPhase * M z.1 z.2

/-- The sum of all entries. -/
def total (M : Matrix (Fin q) (Fin q) ℂ) : ℂ := ∑ s, ∑ t, M s t

theorem hermUnit_apply (z : Fin q × Fin q) (s t : Fin q) : hermUnit z s t =
    unitPhase * (if s = z.1 ∧ t = z.2 then 1 else 0) +
      star unitPhase * (if s = z.2 ∧ t = z.1 then 1 else 0) := rfl

theorem hermUnit_isHermitian (z : Fin q × Fin q) : (hermUnit z).IsHermitian := by
  ext s t
  rw [conjTranspose_apply, hermUnit_apply, hermUnit_apply, star_add, star_mul', star_mul', star_star,
    add_comm]
  congr 2 <;> split_ifs <;> simp_all

theorem sum_unitCoord (M : Matrix (Fin q) (Fin q) ℂ) : ∑ z, unitCoord z M = total M := by
  simp only [unitCoord, Fintype.sum_prod_type, sum_add_distrib, ← mul_sum]
  rw [sum_comm (f := fun a b => M b a), ← add_mul, unitPhase_add, one_mul]
  rfl

theorem sum_unitCoord_diag (M : Matrix (Fin q) (Fin q) ℂ) :
    ∑ z : Fin q × Fin q, (if z.1 = z.2 then unitCoord z M else 0) = trace M := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq, if_pos (mem_univ _), unitCoord, ← add_mul, unitPhase_add, one_mul]
  rfl

theorem sum_diag_const (c : ℂ) :
    ∑ z : Fin q × Fin q, (if z.1 = z.2 then c else 0) = q * c := by
  rw [Fintype.sum_prod_type, sum_congr rfl fun j _ => by rw [sum_ite_eq, if_pos (mem_univ _)],
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The matrices `hermUnit z` are complete. -/
theorem sum_unitCoord_mul (M : Matrix (Fin q) (Fin q) ℂ) (s t : Fin q) :
    ∑ z, unitCoord z M * hermUnit z s t = M s t := by
  have h : ∀ c : Fin q → Fin q → ℂ, ∑ j, ∑ k, c j k * hermUnit (j, k) s t =
      unitPhase * c s t + star unitPhase * c t s := fun c => by
    simp only [hermUnit_apply, mul_add, sum_add_distrib, ite_and, mul_ite, mul_one, mul_zero]
    congr 1
    · rw [sum_eq_single s (fun j _ hj => sum_eq_zero fun k _ => if_neg hj.symm) (by simp)]
      simp [mul_comm]
    · rw [sum_eq_single t (fun j _ hj => sum_eq_zero fun k _ => by simp [hj.symm]) (by simp)]
      simp [mul_comm]
  rw [Fintype.sum_prod_type, h fun j k => unitCoord (j, k) M]
  simp only [unitCoord]
  linear_combination M t s * unitPhase_sq + 2 * M s t * unitPhase_mul

theorem sum_hermUnit (s t : Fin q) : ∑ z, hermUnit z s t = 1 := by
  have h : ∀ z : Fin q × Fin q, hermUnit z s t = unitCoord z (Matrix.single t s (1 : ℂ)) := fun z => by
    simp only [hermUnit_apply, unitCoord, Matrix.single_apply]
    congr 2 <;> congr 1 <;> simp only [eq_iff_iff] <;> constructor <;> rintro ⟨rfl, rfl⟩ <;> simp
  rw [sum_congr rfl fun z _ => h z, sum_unitCoord, total]
  simp [Matrix.single_apply, ite_and]

theorem total_hermUnit (z : Fin q × Fin q) : total (hermUnit z) = 1 := by
  rw [total, ← unitPhase_add]
  simp only [hermUnit_apply, sum_add_distrib, ← mul_sum, ite_and]
  simp

/-- The matrices `hermUnit z` are orthonormal. -/
theorem unitCoord_hermUnit (z w : Fin q × Fin q) :
    unitCoord z (hermUnit w) = if z = w then 1 else 0 := by
  obtain ⟨j, k⟩ := z
  obtain ⟨j', k'⟩ := w
  simp only [unitCoord, hermUnit_apply, Prod.mk.injEq]
  have h1 : (if k = j' ∧ j = k' then (1 : ℂ) else 0) = if j = k' ∧ k = j' then 1 else 0 := by
    simp only [and_comm]
  have h2 : (if k = k' ∧ j = j' then (1 : ℂ) else 0) = if j = j' ∧ k = k' then 1 else 0 := by
    simp only [and_comm]
  rw [h1, h2]
  linear_combination (if j = k' ∧ k = j' then (1 : ℂ) else 0) * unitPhase_sq +
    2 * (if j = j' ∧ k = k' then (1 : ℂ) else 0) * unitPhase_mul

/-- The simplex of Eq. (438): `q²` traceless Hermitian matrices of norm at most one with sum zero. -/
def simplex (z : Fin q × Fin q) : Matrix (Fin q) (Fin q) ℂ := of fun s t =>
  (1 / 3 : ℂ) * (hermUnit z s t - if z.1 = z.2 then (q : ℂ)⁻¹ else 0)

theorem simplex_apply (z : Fin q × Fin q) (s t : Fin q) : simplex z s t =
    (1 / 3 : ℂ) * (hermUnit z s t - if z.1 = z.2 then (q : ℂ)⁻¹ else 0) := rfl

theorem simplex_isHermitian (z : Fin q × Fin q) : (simplex z).IsHermitian := by
  ext s t
  have h := congrFun (congrFun (hermUnit_isHermitian z) s) t
  rw [conjTranspose_apply] at h
  rw [conjTranspose_apply, simplex_apply, simplex_apply, star_mul', star_sub, h]
  congr 2
  · simp
  · split_ifs <;> simp

theorem trace_simplex [NeZero q] (z : Fin q × Fin q) : trace (simplex z) = 0 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h : trace (hermUnit z) = if z.1 = z.2 then 1 else 0 := by
    rw [trace, ← unitPhase_add]
    simp only [diag_apply, hermUnit_apply, sum_add_distrib, ← mul_sum, ite_and]
    rw [sum_ite_eq' univ z.1, sum_ite_eq' univ z.2, if_pos (mem_univ _), if_pos (mem_univ _)]
    by_cases hz : z.1 = z.2
    · simp [hz]
    · simp [hz, Ne.symm hz]
  have h1 : trace (simplex z) =
      (1 / 3 : ℂ) * (trace (hermUnit z) - q * if z.1 = z.2 then (q : ℂ)⁻¹ else 0) := by
    simp only [trace, diag_apply, simplex_apply, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [h1, h]
  split_ifs
  · rw [mul_inv_cancel₀ hq, sub_self, mul_zero]
  · simp

theorem sum_simplex [NeZero q] : ∑ z : Fin q × Fin q, simplex z = 0 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  ext s t
  rw [Matrix.sum_apply]
  simp only [simplex_apply, ← mul_sum, sum_sub_distrib, sum_hermUnit, sum_diag_const]
  rw [mul_inv_cancel₀ hq, sub_self, mul_zero, Matrix.zero_apply]

theorem norm_entry_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ)
    (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  have h1 := vnorm_mulVec_le A (Pi.single j 1)
  have h2 : vnorm (Pi.single j (1 : ℂ)) = 1 := by
    have h : vnorm (Pi.single j (1 : ℂ)) ^ 2 = 1 := by
      rw [vnorm_sq, sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
      simp
    nlinarith [vnorm_nonneg (Pi.single j (1 : ℂ))]
  rw [h2, mul_one, mulVec_single_one] at h1
  refine le_trans ?_ h1
  refine le_of_sq_le_sq ?_ (vnorm_nonneg _)
  rw [vnorm_sq]
  exact single_le_sum (f := fun k => ‖A.col j k‖ ^ 2) (fun k _ => sq_nonneg _) (mem_univ i)

theorem norm_single_le (j k : Fin q) : ‖Matrix.single j k (1 : ℂ)‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (Matrix.single j k (1 : ℂ))
  have h1 : (Matrix.single j k (1 : ℂ))ᴴ * Matrix.single j k (1 : ℂ) =
      diagonal (Pi.single k (1 : ℂ)) := by
    rw [conjTranspose_single, star_one, single_mul_single_same, one_mul, diagonal_single]
  have h2 : ‖(diagonal (Pi.single k (1 : ℂ)) : Matrix (Fin q) (Fin q) ℂ)‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Pi.single_apply]
    split_ifs <;> simp
  rw [h1] at h
  nlinarith [norm_nonneg (Matrix.single j k (1 : ℂ))]

theorem norm_simplex_le [NeZero q] (z : Fin q × Fin q) : ‖simplex z‖ ≤ 1 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  -- the matrix with all entries one has norm at most `q`
  let J : Matrix (Fin q) (Fin q) ℂ := of fun _ _ => 1
  have hJ : ‖J‖ ≤ q := by
    have h := l2_opNorm_conjTranspose_mul_self J
    have h1 : Jᴴ * J = (q : ℂ) • J := by
      ext s t
      simp [J, mul_apply]
    rw [h1, norm_smul, Complex.norm_natCast] at h
    rcases (norm_nonneg J).eq_or_lt with h0 | h0
    · rw [← h0]; exact hq.le
    · exact (mul_right_cancel₀ h0.ne' h).ge
  have e : simplex z = (1 / 3 : ℂ) • (unitPhase • Matrix.single z.1 z.2 (1 : ℂ) +
      star unitPhase • Matrix.single z.2 z.1 (1 : ℂ) - (if z.1 = z.2 then (q : ℂ)⁻¹ else 0) • J) := by
    ext s t
    simp only [simplex_apply, hermUnit_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.single_apply, smul_eq_mul, J, of_apply, mul_one, eq_comm (a := s), eq_comm (a := t)]
  have h1 : ‖unitPhase • Matrix.single z.1 z.2 (1 : ℂ)‖ ≤ 1 := by
    rw [norm_smul]
    exact mul_le_one₀ norm_unitPhase_le (norm_nonneg _) (norm_single_le _ _)
  have h2 : ‖star unitPhase • Matrix.single z.2 z.1 (1 : ℂ)‖ ≤ 1 := by
    rw [norm_smul, norm_star]
    exact mul_le_one₀ norm_unitPhase_le (norm_nonneg _) (norm_single_le _ _)
  have h3 : ‖(if z.1 = z.2 then (q : ℂ)⁻¹ else 0) • J‖ ≤ 1 := by
    rw [norm_smul]
    split_ifs
    · rw [norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hq, mul_one]
      exact hJ
    · simp
  rw [e, norm_smul]
  have h4 := norm_sub_le (unitPhase • Matrix.single z.1 z.2 (1 : ℂ) +
    star unitPhase • Matrix.single z.2 z.1 (1 : ℂ)) ((if z.1 = z.2 then (q : ℂ)⁻¹ else 0) • J)
  have h5 := norm_add_le (unitPhase • Matrix.single z.1 z.2 (1 : ℂ))
    (star unitPhase • Matrix.single z.2 z.1 (1 : ℂ))
  have h6 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
  rw [h6]
  linarith

end Simplex

section Dual
variable {q : ℕ}

/-! ### The dual functionals -/

/-- The dual functionals `l_z` of the basis `τ + σ H_z`, Eq. (439). -/
def coord (τ : Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (z : Fin q × Fin q) :
    Matrix (Fin q) (Fin q) ℂ →ₗ[ℂ] ℂ where
  toFun M := trace M / q ^ 2 +
    3 / σ * (unitCoord z (M - trace M • τ) - total (M - trace M • τ) / q ^ 2)
  map_add' M N := by
    have h1 : M + N - trace (M + N) • τ = (M - trace M • τ) + (N - trace N • τ) := by
      rw [trace_add, add_smul]; abel
    have h2 : ∀ S T : Matrix (Fin q) (Fin q) ℂ,
        unitCoord z (S + T) = unitCoord z S + unitCoord z T := fun S T => by
      simp only [unitCoord, Matrix.add_apply]; ring
    have h3 : ∀ S T : Matrix (Fin q) (Fin q) ℂ, total (S + T) = total S + total T := fun S T => by
      simp only [total, Matrix.add_apply, sum_add_distrib]
    rw [h1, h2, h3, trace_add]
    ring
  map_smul' c M := by
    have h1 : c • M - trace (c • M) • τ = c • (M - trace M • τ) := by
      rw [trace_smul, smul_sub, smul_smul, smul_eq_mul]
    have h2 : ∀ T : Matrix (Fin q) (Fin q) ℂ, unitCoord z (c • T) = c * unitCoord z T :=
      fun T => by simp only [unitCoord, Matrix.smul_apply, smul_eq_mul]; ring
    have h3 : ∀ T : Matrix (Fin q) (Fin q) ℂ, total (c • T) = c * total T := fun T => by
      simp only [total, Matrix.smul_apply, smul_eq_mul, mul_sum]
    rw [h1, h2, h3, trace_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
    ring

theorem coord_apply (τ : Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (z : Fin q × Fin q)
    (M : Matrix (Fin q) (Fin q) ℂ) : coord τ σ z M = trace M / q ^ 2 +
      3 / σ * (unitCoord z (M - trace M • τ) - total (M - trace M • τ) / q ^ 2) := rfl

section Coord
variable [NeZero q] {τ : Matrix (Fin q) (Fin q) ℂ} {σ : ℝ} {M : Matrix (Fin q) (Fin q) ℂ}

omit [NeZero q] in
theorem sum_const_letters (c : ℂ) : ∑ _z : Fin q × Fin q, c = q ^ 2 * c := by
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The matrices `τ + σ H_z` form a basis, and the functionals `coord τ σ z` are its coordinates. -/
theorem sum_coord_smul (hτ : trace τ = 1) (hσ : σ ≠ 0) (M : Matrix (Fin q) (Fin q) ℂ) :
    ∑ z, coord τ σ z M • (τ + (σ : ℂ) • simplex z) = M := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hσ' : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  set T := M - trace M • τ with hT
  have hT0 : trace T = 0 := by
    rw [hT, trace_sub, trace_smul, hτ, smul_eq_mul, mul_one, sub_self]
  have h1 : ∑ z : Fin q × Fin q, (unitCoord z T - total T / q ^ 2) = 0 := by
    rw [sum_sub_distrib, sum_unitCoord, sum_const_letters, mul_div_cancel₀ _ (pow_ne_zero 2 hq),
      sub_self]
  have h2 : ∑ z : Fin q × Fin q, (if z.1 = z.2 then unitCoord z T - total T / q ^ 2 else 0) =
      -(total T / q) := by
    have : ∀ z : Fin q × Fin q, (if z.1 = z.2 then unitCoord z T - total T / q ^ 2 else 0) =
        (if z.1 = z.2 then unitCoord z T else 0) - if z.1 = z.2 then total T / q ^ 2 else 0 :=
      fun z => by split_ifs <;> simp
    rw [sum_congr rfl fun z _ => this z, sum_sub_distrib, sum_unitCoord_diag, hT0, sum_diag_const]
    field_simp
    ring
  ext s t
  have h3 : ∑ z : Fin q × Fin q, (unitCoord z T - total T / q ^ 2) * simplex z s t =
      1 / 3 * T s t := by
    have : ∀ z : Fin q × Fin q, (unitCoord z T - total T / q ^ 2) * simplex z s t =
        1 / 3 * (unitCoord z T * hermUnit z s t - total T / q ^ 2 * hermUnit z s t -
          (q : ℂ)⁻¹ * if z.1 = z.2 then unitCoord z T - total T / q ^ 2 else 0) := fun z => by
      rw [simplex_apply]
      split_ifs <;> ring
    rw [sum_congr rfl fun z _ => this z, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
      sum_unitCoord_mul, ← mul_sum, sum_hermUnit, ← mul_sum, h2]
    field_simp
    ring
  have h4 : ∑ z : Fin q × Fin q, simplex z s t = 0 := by
    have := congrFun (congrFun (sum_simplex (q := q)) s) t
    rwa [Matrix.sum_apply] at this
  have h5 : ∀ z : Fin q × Fin q, (coord τ σ z M • (τ + (σ : ℂ) • simplex z)) s t =
      trace M / q ^ 2 * τ s t + 3 / σ * τ s t * (unitCoord z T - total T / q ^ 2) +
        trace M / q ^ 2 * σ * simplex z s t +
        3 * ((unitCoord z T - total T / q ^ 2) * simplex z s t) := fun z => by
    rw [coord_apply, ← hT, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [Matrix.sum_apply, sum_congr rfl fun z _ => h5 z, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, sum_const_letters, ← mul_sum, h1, ← mul_sum, h4, ← mul_sum, h3, hT]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The functionals are dual to the basis. -/
theorem coord_input (hτ : trace τ = 1) (hσ : σ ≠ 0) (z w : Fin q × Fin q) :
    coord τ σ z (τ + (σ : ℂ) • simplex w) = if z = w then 1 else 0 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hσ' : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have h1 : trace (τ + (σ : ℂ) • simplex w) = 1 := by
    rw [trace_add, trace_smul, trace_simplex, hτ, smul_zero, add_zero]
  have h2 : τ + (σ : ℂ) • simplex w - (1 : ℂ) • τ = (σ : ℂ) • simplex w := by
    rw [one_smul, add_sub_cancel_left]
  have h3 : unitCoord z ((σ : ℂ) • simplex w) = σ / 3 *
      ((if z = w then 1 else 0) - if w.1 = w.2 then (q : ℂ)⁻¹ else 0) := by
    rw [← unitCoord_hermUnit z w, unitCoord, unitCoord, Matrix.smul_apply, Matrix.smul_apply,
      simplex_apply, simplex_apply, smul_eq_mul, smul_eq_mul]
    linear_combination -(σ / 3 * if w.1 = w.2 then (q : ℂ)⁻¹ else 0) * unitPhase_add
  have h4 : total ((σ : ℂ) • simplex w) =
      σ / 3 * (1 - q ^ 2 * if w.1 = w.2 then (q : ℂ)⁻¹ else 0) := by
    rw [← total_hermUnit w]
    simp only [total, Matrix.smul_apply, simplex_apply, smul_eq_mul, ← mul_sum, sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [coord_apply, h1, h2, h3, h4]
  field_simp
  ring

theorem sum_coord (M : Matrix (Fin q) (Fin q) ℂ) : ∑ z, coord τ σ z M = trace M := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp only [coord_apply]
  rw [sum_add_distrib, sum_const_letters, ← mul_sum, sum_sub_distrib, sum_unitCoord, sum_const_letters,
    mul_div_cancel₀ _ (pow_ne_zero 2 hq), mul_div_cancel₀ _ (pow_ne_zero 2 hq), sub_self, mul_zero,
    add_zero]

omit [NeZero q] in
/-- The functionals are real on Hermitian matrices. -/
theorem coord_conjTranspose (hτ : τ.IsHermitian) (z : Fin q × Fin q) (M : Matrix (Fin q) (Fin q) ℂ) :
    coord τ σ z Mᴴ = star (coord τ σ z M) := by
  have h1 : Mᴴ - trace Mᴴ • τ = (M - trace M • τ)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_smul, trace_conjTranspose, hτ.eq]
  have h2 : ∀ T : Matrix (Fin q) (Fin q) ℂ, unitCoord z Tᴴ = star (unitCoord z T) := fun T => by
    simp only [unitCoord, conjTranspose_apply, star_add, star_mul', star_star]
    ring
  have h3 : ∀ T : Matrix (Fin q) (Fin q) ℂ, total Tᴴ = star (total T) := fun T => by
    simp only [total, conjTranspose_apply, star_sum]
    exact sum_comm
  rw [coord_apply, coord_apply, h1, h2, h3, trace_conjTranspose]
  simp

/-- **The bound (439)** on the dual functionals, with `C_q = 9 q + 10`. -/
theorem norm_coord_le (hτ : ‖τ‖ ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (z : Fin q × Fin q)
    (M : Matrix (Fin q) (Fin q) ℂ) : ‖coord τ σ z M‖ ≤ (9 * q + 10) / σ * ‖M‖ := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hq0 : (0 : ℝ) < q := by linarith
  have hM := norm_nonneg M
  have htr : ‖trace M‖ ≤ q * ‖M‖ := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => norm_entry_le M i i).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  set T := M - trace M • τ with hT
  have hT1 : ‖T‖ ≤ (1 + q) * ‖M‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have := mul_le_mul htr hτ (norm_nonneg _) (by positivity)
    linarith
  have h1 : ‖unitCoord z T‖ ≤ 2 * ‖T‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_star]
    have h2 := mul_le_mul norm_unitPhase_le (norm_entry_le T z.2 z.1) (norm_nonneg _) zero_le_one
    have h3 := mul_le_mul norm_unitPhase_le (norm_entry_le T z.1 z.2) (norm_nonneg _) zero_le_one
    linarith
  have h2 : ‖total T / (q : ℂ) ^ 2‖ ≤ ‖T‖ := by
    rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun s _ => (norm_sum_le _ _).trans
      (sum_le_sum fun t _ => norm_entry_le T s t)).trans_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h3 : ‖trace M / (q : ℂ) ^ 2‖ ≤ ‖M‖ / σ := by
    rw [norm_div, norm_pow, Complex.norm_natCast, div_le_div_iff₀ (by positivity) hσ]
    calc ‖trace M‖ * σ ≤ (q * ‖M‖) * 1 := mul_le_mul htr hσ1 hσ.le (by positivity)
      _ ≤ ‖M‖ * q ^ 2 := by nlinarith [mul_nonneg hM (by linarith : (0 : ℝ) ≤ q - 1)]
  have h4 : ‖(3 : ℂ) / σ‖ = 3 / σ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hσ.le]
    norm_num
  rw [coord_apply, ← hT]
  calc _ ≤ ‖M‖ / σ + 3 / σ * (3 * ((1 + q) * ‖M‖)) := by
        refine (norm_add_le _ _).trans (add_le_add h3 ?_)
        rw [norm_mul, h4]
        have := norm_sub_le (unitCoord z T) (total T / (q : ℂ) ^ 2)
        gcongr
        linarith
    _ = _ := by ring

end Coord

end Dual

section Inputs
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-! ### Product inputs -/

/-- The one-site inputs `ξ_x(z_x) = τ_x + σ H_(z_x)` of Eq. (438), with a label at each site of `I`. -/
def siteInput (τ : V → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (I : Finset V) (z : I → Fin q × Fin q)
    (x : V) : Matrix (Fin q) (Fin q) ℂ :=
  if h : x ∈ I then τ x + (σ : ℂ) • simplex (z ⟨x, h⟩) else τ x

omit [Fintype V] in
theorem siteInput_of_mem {τ : V → Matrix (Fin q) (Fin q) ℂ} {σ : ℝ} {I : Finset V}
    (z : I → Fin q × Fin q) {x : V} (h : x ∈ I) :
    siteInput τ σ I z x = τ x + (σ : ℂ) • simplex (z ⟨x, h⟩) := dif_pos h

omit [Fintype V] in
theorem siteInput_isHermitian {τ : V → Matrix (Fin q) (Fin q) ℂ} {σ : ℝ} {I : Finset V}
    (hτ : ∀ x ∈ I, (τ x).IsHermitian) (z : I → Fin q × Fin q) {x : V} (h : x ∈ I) :
    (siteInput τ σ I z x).IsHermitian := by
  rw [siteInput_of_mem z h]
  refine (hτ x h).add ?_
  rw [IsHermitian, conjTranspose_smul, (simplex_isHermitian _).eq, Complex.star_def,
    Complex.conj_ofReal]

omit [Fintype V] in
theorem trace_siteInput [NeZero q] {τ : V → Matrix (Fin q) (Fin q) ℂ} {σ : ℝ} {I : Finset V}
    (hτ : ∀ x ∈ I, trace (τ x) = 1) (z : I → Fin q × Fin q) {x : V} (h : x ∈ I) :
    trace (siteInput τ σ I z x) = 1 := by
  rw [siteInput_of_mem z h, trace_add, trace_smul, trace_simplex, smul_zero, add_zero, hτ x h]

omit [Fintype V] in
/-- The inputs are positive if the center is at least `σ`, since the matrices `H_z` have norm at most
one. -/
theorem siteInput_posSemidef [NeZero q] {τ : V → Matrix (Fin q) (Fin q) ℂ} {σ : ℝ} {I : Finset V}
    (hσ : 0 ≤ σ) (z : I → Fin q × Fin q) {x : V} (h : x ∈ I)
    (hτ : (τ x - (σ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ)).PosSemidef) :
    (siteInput τ σ I z x).PosSemidef := by
  have h1 : (1 + simplex (z ⟨x, h⟩)).IsHermitian := isHermitian_one.add (simplex_isHermitian _)
  have h2 : (1 + simplex (z ⟨x, h⟩)).PosSemidef := h1.posSemidef_iff_eigenvalues_nonneg.mpr fun i => by
    have h3 := abs_eigenvalue_sub_one_le h1 i
    rw [add_sub_cancel_left] at h3
    have h4 := (abs_le.mp (h3.trans (norm_simplex_le (z ⟨x, h⟩)))).1
    rw [Pi.zero_apply]
    linarith
  have h5 := hτ.add (h2.smul (by exact_mod_cast hσ : (0 : ℂ) ≤ (σ : ℂ)))
  rw [siteInput_of_mem z h]
  convert h5 using 1
  rw [smul_add]
  abel

theorem prodDens_siteInput_apply (τ : V → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (I : Finset V)
    (z : I → Fin q × Fin q) (i j : Word V q) : prodDens I (siteInput τ σ I z) i j =
      if AgreeOff I i j then ∏ x : I, (τ x + (σ : ℂ) • simplex (z x)) (i x) (j x) else 0 := by
  rw [prodDens_apply]
  congr 1
  rw [← prod_coe_sort]
  exact prod_congr rfl fun x _ => by rw [siteInput_of_mem z x.2]

/-- The uniform average of the product inputs is the product of the centers. -/
theorem sum_prodDens_siteInput [NeZero q] (τ : V → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (I : Finset V) :
    ∑ z : I → Fin q × Fin q, prodDens I (siteInput τ σ I z) = ((q : ℂ) ^ 2) ^ #I • prodDens I τ := by
  ext i j
  rw [Matrix.sum_apply, Matrix.smul_apply, prodDens_apply]
  simp only [prodDens_siteInput_apply]
  split_ifs with h
  · rw [← Fintype.prod_sum fun (x : I) (z : Fin q × Fin q) =>
      (τ x + (σ : ℂ) • simplex z) (i x) (j x)]
    have h1 : ∀ x : I, ∑ z : Fin q × Fin q, (τ x + (σ : ℂ) • simplex z) (i x) (j x) =
        (q : ℂ) ^ 2 * τ x (i x) (j x) := fun x => by
      have h2 := congrFun (congrFun (sum_simplex (q := q)) (i x)) (j x)
      rw [Matrix.sum_apply] at h2
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_add_distrib,
        sum_const_letters, ← mul_sum, h2]
      simp
    rw [prod_congr rfl fun x _ => h1 x, prod_mul_distrib, prod_const, card_univ, Fintype.card_coe,
      smul_eq_mul, prod_coe_sort I fun x => τ x (i x) (j x)]
  · simp

/-- **The bound (440).** An operator supported on `S` is a combination of the product inputs, with
coefficients bounded by the tensor product of the dual functionals. -/
theorem exists_expansion [NeZero q] {S : Finset V} {A : Op V q} (hA : SupportedOn S A)
    {τ : V → Matrix (Fin q) (Fin q) ℂ} (hτ : ∀ x ∈ S, trace (τ x) = 1 ∧ ‖τ x‖ ≤ 1) {σ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) : ∃ c : (S → Fin q × Fin q) → ℂ,
      (∀ u, ‖c u‖ ≤ (q ^ 2 * (9 * q + 10) / σ) ^ #S * ‖A‖) ∧
        A = ∑ u, c u • prodDens S (siteInput τ σ S u) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  set M := restrict S A with hM
  refine ⟨fun u => ∑ k : S → Fin q, ∑ l : S → Fin q, M k l *
    ∏ x : S, coord (τ x) σ (u x) (Matrix.single (k x) (l x) 1), fun u => ?_, ?_⟩
  · -- expand in matrix units
    have h1 : ∀ k l : S → Fin q, ‖M k l * ∏ x : S, coord (τ x) σ (u x)
        (Matrix.single (k x) (l x) 1)‖ ≤ ‖A‖ * ((9 * q + 10) / σ) ^ #S := fun k l => by
      rw [norm_mul, norm_prod]
      refine mul_le_mul ((norm_entry_le M k l).trans (norm_restrict_le S A)) ?_
        (prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
      refine (prod_le_prod (g := fun _ => (9 * (q : ℝ) + 10) / σ) (fun _ _ => norm_nonneg _)
        fun x _ => ?_).trans_eq ?_
      · refine (norm_coord_le (hτ x x.2).2 hσ hσ1 _ _).trans ?_
        exact mul_le_of_le_one_right (by positivity) (norm_single_le _ _)
      · rw [prod_const, card_univ, Fintype.card_coe]
    refine (norm_sum_le_of_le _ fun k _ => norm_sum_le_of_le _ fun l _ => h1 k l).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    rw [mul_div_assoc, mul_pow, ← pow_mul, mul_comm 2, pow_mul]
    ring
  · ext i j
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, prodDens_siteInput_apply, smul_eq_mul]
    by_cases hij : AgreeOff S i j
    · simp only [if_pos hij]
      have h1 : A i j = M (S.restrict i) (S.restrict j) := by
        rw [← embed_restrict hA, embed_apply, if_pos hij]
      -- sum over the labels at each site
      have h2 : ∀ k l : S → Fin q, ∑ u : S → Fin q × Fin q,
          (∏ x : S, coord (τ x) σ (u x) (Matrix.single (k x) (l x) 1)) *
            ∏ x : S, (τ x + (σ : ℂ) • simplex (u x)) (i x) (j x) =
          if k = S.restrict i ∧ l = S.restrict j then 1 else 0 := fun k l => by
        simp only [← prod_mul_distrib]
        rw [← Fintype.prod_sum fun (x : S) (z : Fin q × Fin q) =>
          coord (τ x) σ z (Matrix.single (k x) (l x) 1) * (τ x + (σ : ℂ) • simplex z) (i x) (j x)]
        have h3 : ∀ x : S, ∑ z, coord (τ x) σ z (Matrix.single (k x) (l x) 1) *
            (τ x + (σ : ℂ) • simplex z) (i x) (j x) =
            if k x = i x ∧ l x = j x then 1 else 0 := fun x => by
          have h4 := congrFun (congrFun (sum_coord_smul (hτ x x.2).1 hσ.ne'
            (Matrix.single (k x) (l x) 1)) (i x)) (j x)
          rw [Matrix.sum_apply, Matrix.single_apply] at h4
          simpa only [Matrix.smul_apply, smul_eq_mul] using h4
        rw [prod_congr rfl fun x _ => h3 x, Fintype.prod_ite_zero]
        simp only [prod_const_one, forall_and, funext_iff]
        rfl
      rw [h1]
      simp only [sum_mul, mul_assoc]
      rw [sum_comm, sum_congr rfl fun k _ => sum_comm]
      simp only [← mul_sum, h2]
      simp [ite_and]
    · simp only [if_neg hij, mul_zero, sum_const_zero, hA.zero i j hij]

/-- For Hermitian operators the coefficients can be taken real. -/
theorem exists_real_expansion [NeZero q] {S : Finset V} {A : Op V q} (hA : SupportedOn S A)
    (hAH : A.IsHermitian) {τ : V → Matrix (Fin q) (Fin q) ℂ}
    (hτ : ∀ x ∈ S, (τ x).PosSemidef ∧ trace (τ x) = 1) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ c : (S → Fin q × Fin q) → ℝ, (∀ u, |c u| ≤ (q ^ 2 * (9 * q + 10) / σ) ^ #S * ‖A‖) ∧
      A = ∑ u, (c u : ℂ) • prodDens S (siteInput τ σ S u) := by
  obtain ⟨c, h1, h2⟩ := exists_expansion hA
    (fun x hx => ⟨(hτ x hx).2, norm_le_one_of_density (hτ x hx).1 (hτ x hx).2⟩) hσ hσ1
  refine ⟨fun u => (c u).re, fun u => (Complex.abs_re_le_norm _).trans (h1 u), ?_⟩
  have h3 : ∀ u, (prodDens S (siteInput τ σ S u)).IsHermitian := fun u => by
    rw [IsHermitian, prodDens_conjTranspose]
    exact prodDens_congr fun x hx => siteInput_isHermitian (fun y hy => (hτ y hy).1.isHermitian) u hx
  rw [← hermPart_eq_self hAH]
  conv_lhs => rw [h2, hermPart_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [hermPart, conjTranspose_smul, (h3 u).eq, ← add_smul, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.add_conj]
  push_cast
  ring

end Inputs

section System
/-! ### The linear system -/

/-- The solution of `(1 + B) g = c` for a matrix `B` with `ℓ∞` operator norm at most `1/2` and a
constant right side `c ≥ 0`. It is nonnegative. -/
theorem exists_nonneg_solution {T : Type*} [Fintype T] (B : T → T → ℝ)
    (hB : ∀ t, ∑ a, |B t a| ≤ 1 / 2) {c : ℝ} (hc : 0 ≤ c) :
    ∃ g : T → ℝ, (∀ a, 0 ≤ g a ∧ g a ≤ 2 * c) ∧ ∀ t, g t + ∑ a, B t a * g a = c := by
  -- the action of `B` halves the sup norm
  have h1 : ∀ (g : T → ℝ) (t : T), |∑ a, B t a * g a| ≤ 1 / 2 * ‖g‖ := fun g t => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a, |B t a * g a| ≤ ∑ a, |B t a| * ‖g‖ := sum_le_sum fun a _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm g a) (abs_nonneg _)
      _ = (∑ a, |B t a|) * ‖g‖ := (sum_mul _ _ _).symm
      _ ≤ 1 / 2 * ‖g‖ := mul_le_mul_of_nonneg_right (hB t) (norm_nonneg g)
  let L : (T → ℝ) →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun g t => g t + ∑ a, B t a * g a
      map_add' := fun g g' => by
        funext t
        simp only [Pi.add_apply, mul_add, sum_add_distrib]
        ring
      map_smul' := fun r g => by
        funext t
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
        exact congrArg _ (sum_congr rfl fun a _ => by ring) }
  have hL : ∀ g t, L g t = g t + ∑ a, B t a * g a := fun _ _ => rfl
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun g hg => by
    have h2 : ‖g‖ ≤ 1 / 2 * ‖g‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun t => by
      have h3 := congrFun hg t
      rw [hL, Pi.zero_apply] at h3
      rw [eq_neg_of_add_eq_zero_left h3, norm_neg]
      exact h1 g t
    exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg g))
  obtain ⟨g, hg⟩ := LinearMap.injective_iff_surjective.mp hinj fun _ => c
  have hg' : ∀ t, g t + ∑ a, B t a * g a = c := fun t => congrFun hg t
  have h2 : ‖g‖ ≤ 2 * c := by
    have h3 : ‖g‖ ≤ c + 1 / 2 * ‖g‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun t => by
      have h4 := h1 g t
      rw [show g t = c + -∑ a, B t a * g a by linarith [hg' t]]
      refine (norm_add_le _ _).trans (add_le_add (Real.norm_of_nonneg hc).le ?_)
      rwa [norm_neg]
    linarith
  refine ⟨g, fun a => ⟨?_, (Real.le_norm_self _).trans ((norm_le_pi_norm g a).trans h2)⟩, hg'⟩
  linarith [hg' a, (abs_le.mp (h1 g a)).2]

/-! ### The product laws -/

section Law
variable {T ι : Type*} [Fintype ι] [DecidableEq ι] {Z : Type*} [Fintype Z] [DecidableEq Z] {θ : ℝ}

/-- The product law of Eq. (442), with the preferred letters `a`. -/
theorem prodLaw_facts (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hZ : (Fintype.card Z : ℝ) ≠ 0) (z : ι → Z) :
    (∀ a : ι → Z, 0 ≤ ∏ x, ((1 - θ) * (if z x = a x then 1 else 0) + θ / Fintype.card Z)) ∧
      ∑ a : ι → Z, ∏ x, ((1 - θ) * (if z x = a x then 1 else 0) + θ / Fintype.card Z) = 1 ∧
      ∑ a : ι → Z, |∏ x, ((1 - θ) * (if z x = a x then 1 else 0) + θ / Fintype.card Z) -
        if z = a then 1 else 0| ≤ 2 * (θ * Fintype.card ι) := by
  have hZ0 : (0 : ℝ) < Fintype.card Z := lt_of_le_of_ne (Nat.cast_nonneg _) hZ.symm
  have h0 : ∀ a : ι → Z, 0 ≤ ∏ x, ((1 - θ) * (if z x = a x then 1 else 0) + θ / Fintype.card Z) :=
    fun a => prod_nonneg fun x _ => add_nonneg
      (mul_nonneg (by linarith) (by split_ifs <;> norm_num)) (by positivity)
  have h1 : ∑ a : ι → Z, ∏ x, ((1 - θ) * (if z x = a x then 1 else 0) + θ / Fintype.card Z) = 1 := by
    rw [← Fintype.prod_sum fun (x : ι) (a : Z) =>
      (1 - θ) * (if z x = a then 1 else 0) + θ / Fintype.card Z]
    refine prod_eq_one fun x _ => ?_
    rw [sum_add_distrib, ← mul_sum, sum_ite_eq, if_pos (mem_univ _), sum_const, card_univ,
      nsmul_eq_mul, mul_div_cancel₀ _ hZ]
    ring
  refine ⟨h0, h1, ?_⟩
  -- the diagonal entry is at least `(1 - θ) ^ |ι| ≥ 1 - θ |ι|`
  have h2 : 1 - θ * Fintype.card ι ≤
      ∏ x, ((1 - θ) * (if z x = z x then 1 else 0) + θ / Fintype.card Z) := by
    have h3 := one_add_mul_le_pow (a := -θ) (by linarith) (Fintype.card ι)
    calc 1 - θ * Fintype.card ι = 1 + Fintype.card ι * -θ := by ring
      _ ≤ (1 + -θ) ^ Fintype.card ι := h3
      _ = ∏ _x : ι, (1 - θ) := by rw [prod_const, card_univ, ← sub_eq_add_neg]
      _ ≤ _ := prod_le_prod (fun _ _ => by linarith) fun x _ => by
          rw [if_pos rfl, mul_one]
          exact le_add_of_nonneg_right (by positivity)
  set P : (ι → Z) → ℝ := fun a =>
    ∏ x, ((1 - θ) * (if z x = a x then 1 else 0) + θ / Fintype.card Z) with hP
  have h3 : ∑ a, |P a - if z = a then 1 else 0| = |P z - 1| + ∑ a ∈ univ.erase z, P a := by
    rw [← add_sum_erase _ _ (mem_univ z), if_pos rfl]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    rw [if_neg (ne_of_mem_erase ha).symm, sub_zero, abs_of_nonneg (h0 a)]
  have h4 : P z + ∑ a ∈ univ.erase z, P a = 1 := by
    rw [add_sum_erase _ _ (mem_univ z)]
    exact h1
  have h5 : 0 ≤ ∑ a ∈ univ.erase z, P a := sum_nonneg fun a _ => h0 a
  change ∑ a, |P a - if z = a then 1 else 0| ≤ _
  rw [h3, abs_of_nonpos (by linarith)]
  have h6 : 1 - θ * Fintype.card ι ≤ P z := h2
  linarith

end Law

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The labels `z`, changed to `u` on `S`. -/
def relabel {I : Finset V} (S : Finset V) (u : S → Fin q × Fin q) (z : I → Fin q × Fin q)
    (x : I) : Fin q × Fin q := if h : (x : V) ∈ S then u ⟨x, h⟩ else z x

theorem prodDens_relabel {τ : V → Matrix (Fin q) (Fin q) ℂ} {σ : ℝ} {I S : Finset V} (hS : S ⊆ I)
    (u : S → Fin q × Fin q) (z : I → Fin q × Fin q) :
    prodDens S (siteInput τ σ S u) * prodDens (I \ S) (siteInput τ σ I z) =
      prodDens I (siteInput τ σ I (relabel S u z)) := by
  have h1 : prodDens S (siteInput τ σ S u) = prodDens S (siteInput τ σ I (relabel S u z)) :=
    prodDens_congr fun x hx => by
      rw [siteInput_of_mem u hx, siteInput_of_mem _ (hS hx), relabel, dif_pos hx]
  have h2 : prodDens (I \ S) (siteInput τ σ I z) = prodDens (I \ S) (siteInput τ σ I (relabel S u z)) :=
    prodDens_congr fun x hx => by
      rw [siteInput_of_mem z (mem_sdiff.mp hx).1, siteInput_of_mem _ (mem_sdiff.mp hx).1, relabel,
        dif_neg (mem_sdiff.mp hx).2]
  rw [h1, h2, prodDens_mul_sdiff hS]

omit [Fintype V] in
/-- For a correction on `S`, a row of the coordinate matrix has at most `q^(2|S|)` entries. -/
theorem card_relabel_le {I S : Finset V} (hS : S ⊆ I) (t : I → Fin q × Fin q) :
    #{p : (I → Fin q × Fin q) × (S → Fin q × Fin q) | relabel S p.2 p.1 = t} ≤ (q ^ 2) ^ #S := by
  have h1 : Fintype.card (S → Fin q × Fin q) = (q ^ 2) ^ #S := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, sq]
  rw [← h1, ← card_univ]
  refine card_le_card_of_injOn (fun p (x : S) => p.1 ⟨x, hS x.2⟩) (fun _ _ => mem_univ _) ?_
  rintro ⟨z, u⟩ hp ⟨z', u'⟩ hp' h
  have h2 : relabel S u z = t := by simpa using hp
  have h3 : relabel S u' z' = t := by simpa using hp'
  have h4 := h2.trans h3.symm
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · by_cases hx : (x : V) ∈ S
    · exact congrFun h ⟨x, hx⟩
    · have := congrFun h4 x
      simpa only [relabel, dif_neg hx] using this
  · have := congrFun h4 ⟨x, hS x.2⟩
    simpa only [relabel, dif_pos x.2] using this

/-- The constant `C_q` in the hypothesis of Lemma 27. -/
def lawConst (q : ℕ) : ℝ := q ^ 4 * (9 * q + 10)

end System

end ProductLaws

/-! ### Lemma 27 -/

open Transport ProductLaws in
/-- **Lemma 27 (positive product laws).** The inputs are `ξ_z x = τ x + σ H_(z x)` for a label
`z : I → Fin q × Fin q`, with the simplex of Eq. (438). If the corrections in `Ω z` obey
`∑ (C_q / σ)^|S α| b α ≤ 1/10`, then a combination of the matrices `Ω z` with the weights
`f z = ∑ g a ∏ p_x(z x)` is the product of the centers `τ x`. The weights `g a` are nonnegative, and
`p_x` is the law of Eq. (442) with the preferred letter `a x`. The bound `σ ≤ 1` cannot be dropped for
`q = 1`, where all the matrices `H_z` vanish. -/
theorem product_laws {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {I : Finset V}
    {τ : V → Matrix (Fin q) (Fin q) ℂ}
    (hτ : ∀ x ∈ I, (τ x).PosSemidef ∧ (τ x).trace = 1) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    {𝒜 : Type*} [Fintype 𝒜] {S : 𝒜 → Finset V} {b : 𝒜 → ℝ}
    {W : 𝒜 → (I → Fin q × Fin q) → Op V q} (hS : ∀ α, S α ⊆ I)
    (hW : ∀ α z, (W α z).IsHermitian ∧ SupportedOn (S α) (W α z) ∧ ‖W α z‖ ≤ b α)
    (hb : ∑ α, (lawConst q / σ) ^ #(S α) * b α ≤ 1 / 10) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ * #I ≤ 1 / 10) :
    ∃ g : (I → Fin q × Fin q) → ℝ, (∀ a, 0 ≤ g a) ∧ ∑ a, g a ≤ 2 ∧
      ∑ z : I → Fin q × Fin q,
        ((∑ a, g a * ∏ x, ((1 - θ) * (if z x = a x then 1 else 0) + θ / q ^ 2) : ℝ) : ℂ) •
          (prodDens I (siteInput τ σ I z) + ∑ α, W α z * prodDens (I \ S α) (siteInput τ σ I z)) =
        prodDens I τ := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hcard : (Fintype.card (Fin q × Fin q) : ℝ) = q ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  -- the product laws
  set P : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℝ := fun z a =>
    ∏ x, ((1 - θ) * (if z x = a x then 1 else 0) + θ / q ^ 2) with hP
  have hlaw : ∀ z, (∀ a, 0 ≤ P z a) ∧ ∑ a, P z a = 1 ∧
      ∑ a, |P z a - if z = a then 1 else 0| ≤ 1 / 5 := fun z => by
    rcases I.eq_empty_or_nonempty with hI | hI
    · have : IsEmpty I := by rw [hI]; infer_instance
      have h1 : ∀ a, P z a = 1 := fun a => by simp [hP]
      have h2 : ∀ a, z = a := fun a => Subsingleton.elim _ _
      have h3 : Fintype.card (I → Fin q × Fin q) = 1 := Fintype.card_unique
      refine ⟨fun a => by rw [h1 a]; exact zero_le_one, ?_, ?_⟩
      · rw [sum_congr rfl fun a _ => h1 a, sum_const, card_univ, h3, one_smul]
      · rw [sum_congr rfl fun a _ => by rw [h1 a, if_pos (h2 a), sub_self, abs_zero], sum_const_zero]
        norm_num
    · have h1 : (1 : ℝ) ≤ #I := by exact_mod_cast hI.card_pos
      have h2 : θ ≤ 1 := by nlinarith
      have h3 := prodLaw_facts hθ0 h2 (by rw [hcard]; positivity) z
      rw [hcard, Fintype.card_coe] at h3
      exact ⟨h3.1, h3.2.1, h3.2.2.trans (by linarith)⟩
  -- the coordinates of the corrections
  have hexp : ∀ α z, ∃ c : (S α → Fin q × Fin q) → ℝ,
      (∀ u, |c u| ≤ (q ^ 2 * (9 * q + 10) / σ) ^ #(S α) * b α) ∧
        W α z = ∑ u, (c u : ℂ) • prodDens (S α) (siteInput τ σ (S α) u) := fun α z => by
    obtain ⟨c, h1, h2⟩ := exists_real_expansion (hW α z).2.1 (hW α z).1
      (fun x hx => hτ x (hS α hx)) hσ hσ1
    exact ⟨c, fun u => (h1 u).trans (mul_le_mul_of_nonneg_left (hW α z).2.2 (by positivity)), h2⟩
  choose c hc1 hc2 using hexp
  set B : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℝ := fun t z =>
    ∑ α, ∑ u, if relabel (S α) u z = t then c α z u else 0 with hBdef
  -- Eq. (443)
  have hB : ∀ t, ∑ z, |B t z| ≤ 1 / 10 := fun t => by
    refine le_trans ?_ hb
    have h1 : ∀ z, |B t z| ≤ ∑ α, ∑ u, if relabel (S α) u z = t then |c α z u| else 0 := fun z => by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_))
      split_ifs
      exacts [le_rfl, abs_zero.le]
    refine (sum_le_sum fun z _ => h1 z).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun α _ => ?_
    rw [← Fintype.sum_prod_type', ← sum_filter]
    have hbα : 0 ≤ b α := (norm_nonneg _).trans (hW α t).2.2
    refine (sum_le_card_nsmul _ _ _ fun p _ => hc1 α p.1 p.2).trans ?_
    rw [nsmul_eq_mul]
    have h2 : (#{p : (I → Fin q × Fin q) × (S α → Fin q × Fin q) | relabel (S α) p.2 p.1 = t} : ℝ) ≤
        ((q : ℝ) ^ 2) ^ #(S α) := by exact_mod_cast card_relabel_le (hS α) t
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
    rw [← mul_assoc, ← mul_pow, lawConst]
    congr 2
    ring
  have hΩ : ∀ z, prodDens I (siteInput τ σ I z) + ∑ α, W α z * prodDens (I \ S α) (siteInput τ σ I z) =
      ∑ t, (((if t = z then 1 else 0) + B t z : ℝ) : ℂ) • prodDens I (siteInput τ σ I t) := fun z => by
    have h1 : ∑ t, (((if t = z then 1 else 0 : ℝ)) : ℂ) • prodDens I (siteInput τ σ I t) =
        prodDens I (siteInput τ σ I z) := by
      rw [sum_eq_single z (fun t _ ht => by rw [if_neg ht, Complex.ofReal_zero, zero_smul])
        (by simp), if_pos rfl, Complex.ofReal_one, one_smul]
    have h2 : ∑ t, ((B t z : ℝ) : ℂ) • prodDens I (siteInput τ σ I t) =
        ∑ α, W α z * prodDens (I \ S α) (siteInput τ σ I z) := by
      simp only [hBdef, Complex.ofReal_sum, sum_smul]
      rw [sum_comm]
      refine sum_congr rfl fun α _ => ?_
      rw [sum_comm, hc2 α z, Matrix.sum_mul]
      refine sum_congr rfl fun u _ => ?_
      rw [Matrix.smul_mul, prodDens_relabel (hS α),
        sum_eq_single (relabel (S α) u z) (fun t _ ht => by
          rw [if_neg ht.symm, Complex.ofReal_zero, zero_smul]) (by simp), if_pos rfl]
    simp only [Complex.ofReal_add, add_smul, sum_add_distrib]
    rw [h1, h2]
  -- solve for the weights of the product laws
  set N : ℝ := ((q : ℝ) ^ 2) ^ #I with hN
  have hN0 : 0 < N := by positivity
  obtain ⟨g, hg1, hg2⟩ := exists_nonneg_solution
    (fun t a => (P t a - if t = a then 1 else 0) + ∑ z, B t z * P z a) (fun t => by
      have h1 : ∑ a, |∑ z, B t z * P z a| ≤ 1 / 10 := by
        calc ∑ a, |∑ z, B t z * P z a| ≤ ∑ a, ∑ z, |B t z| * P z a :=
              sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun z _ => by
                rw [abs_mul, abs_of_nonneg ((hlaw z).1 a)])
          _ = ∑ z, |B t z| := by
              rw [sum_comm]
              exact sum_congr rfl fun z _ => by rw [← mul_sum, (hlaw z).2.1, mul_one]
          _ ≤ 1 / 10 := hB t
      refine (sum_le_sum fun a _ => abs_add_le _ _).trans ?_
      rw [sum_add_distrib]
      linarith [(hlaw t).2.2]) (c := N⁻¹) (by positivity)
  refine ⟨g, fun a => (hg1 a).1, ?_, ?_⟩
  · refine (sum_le_card_nsmul _ _ _ fun a _ => (hg1 a).2).trans ?_
    have h1 : ((Fintype.card (I → Fin q × Fin q) : ℕ) : ℝ) = N := by
      rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, hcard]
    rw [nsmul_eq_mul, card_univ, h1]
    exact le_of_eq (by field_simp)
  · -- the coordinates of the sum are uniform
    have h1 : ∀ t, ∑ z, (∑ a, g a * P z a) * ((if t = z then 1 else 0) + B t z) = N⁻¹ := fun t => by
      rw [← hg2 t]
      have h2 : ∑ z, (∑ a, g a * P z a) * (if t = z then 1 else 0) = ∑ a, g a * P t a := by
        simp
      have h3 : ∑ z, (∑ a, g a * P z a) * B t z = ∑ a, (∑ z, B t z * P z a) * g a := by
        simp only [sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun z _ => by ring
      have h4 : ∑ a, (P t a - if t = a then 1 else 0) * g a = ∑ a, g a * P t a - g t := by
        simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
        exact congrArg (· - g t) (sum_congr rfl fun a _ => mul_comm _ _)
      simp only [mul_add, add_mul, sum_add_distrib]
      rw [h2, h3, h4]
      ring
    calc _ = ∑ z, ((∑ a, g a * P z a : ℝ) : ℂ) •
          ∑ t, (((if t = z then 1 else 0) + B t z : ℝ) : ℂ) • prodDens I (siteInput τ σ I t) :=
          sum_congr rfl fun z _ => by rw [hΩ z]
      _ = ∑ t, ((∑ z, (∑ a, g a * P z a) * ((if t = z then 1 else 0) + B t z) : ℝ) : ℂ) •
            prodDens I (siteInput τ σ I t) := by
          simp only [smul_sum, smul_smul]
          rw [sum_comm]
          refine sum_congr rfl fun t _ => ?_
          rw [← sum_smul, Complex.ofReal_sum]
          congr 1
          exact sum_congr rfl fun z _ => (Complex.ofReal_mul _ _).symm
      _ = ((N⁻¹ : ℝ) : ℂ) • ∑ t, prodDens I (siteInput τ σ I t) := by
          rw [smul_sum]
          exact sum_congr rfl fun t _ => by rw [h1 t]
      _ = prodDens I τ := by
          rw [sum_prodDens_siteInput, smul_smul, hN]
          have : ((((q : ℝ) ^ 2) ^ #I)⁻¹ : ℝ) * ((q : ℂ) ^ 2) ^ #I = 1 := by
            push_cast
            exact inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))))
          rw [this, one_smul]

open Transport ProductLaws in
/-- **Lemma 27 for the inputs of Lemma 26.** If `C_q / σ ≤ exp (X^(1/8))`, as in Eq. (439), then
Eq. (428) is the hypothesis of `product_laws`. The matrices `Ω z` of Lemma 26 at the inputs (438)
satisfy Eq. (429) for each label `z`, and a positive combination of product laws gives Eq. (441). -/
theorem transport_product_laws {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ (X₀ : ℕ) (c' : ℝ), 0 < c' ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {E : Type*} {dist : V → V → ℕ}
      {X : ℕ} {gate : E → Gate V q} {len : E → ℕ} {l : List E} {mark : E → Prop}
      [DecidablePred mark] {D I : Finset V} {τ : V → Matrix (Fin q) (Fin q) ℂ} {σ θ : ℝ}, X₀ ≤ X →
      (∀ x y z, dist x z ≤ dist x y + dist y z) →
      (∀ x (r : ℕ), (#{y | dist x y ≤ r} : ℝ) ≤ C * (1 + r) ^ 2) →
      WeakList dist C c X gate len l →
      (∀ e ∈ l, mark e → (gate e).supp ⊆ near dist D (C * len e)) →
      (#D : ℝ) ≤ C * X ^ 2 → near dist D X ⊆ I →
      (∀ x ∈ I, (τ x).PosSemidef ∧ (τ x).trace = 1) → 0 < σ → σ ≤ 1 →
      (∀ z : I → Fin q × Fin q, ∀ x ∈ I, (siteInput τ σ I z x).PosSemidef) →
      lawConst q / σ ≤ Real.exp ((X : ℝ) ^ (1 / 8 : ℝ)) → 0 ≤ θ → θ * #I ≤ 1 / 10 →
      ∃ (𝒜 : Type) (_ : Fintype 𝒜) (S : 𝒜 → Finset V) (b : 𝒜 → ℝ)
        (W : 𝒜 → (I → Fin q × Fin q) → Op V q) (g : (I → Fin q × Fin q) → ℝ),
        (∀ α, S α ⊆ I ∧ (#(S α) : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) ∧ 0 ≤ b α) ∧
        ∑ α, Real.exp ((X : ℝ) ^ (1 / 8 : ℝ) * #(S α)) * b α ≤ (X : ℝ) ^ (-10 : ℝ) ∧
        (∀ z, (∀ α, (W α z).IsHermitian ∧ SupportedOn (S α) (W α z) ∧ ‖W α z‖ ≤ b α) ∧
          ‖ptrace I ((prodDens I (siteInput τ σ I z) +
                ∑ α, W α z * prodDens (I \ S α) (siteInput τ σ I z)) *
                ((gprod (l.map gate))ᴴ * gprod (l.map gate))) -
              ptrace I (prodDens I (siteInput τ σ I z) *
                ((gprod ((l.filter fun e => ¬ mark e).map gate))ᴴ *
                  gprod ((l.filter fun e => ¬ mark e).map gate)))‖ ≤
            Real.exp (-c' * X * Real.log X)) ∧
        (∀ a, 0 ≤ g a) ∧ ∑ a, g a ≤ 2 ∧
        ∑ z : I → Fin q × Fin q,
          ((∑ a, g a * ∏ x, ((1 - θ) * (if z x = a x then 1 else 0) + θ / q ^ 2) : ℝ) : ℂ) •
            (prodDens I (siteInput τ σ I z) + ∑ α, W α z * prodDens (I \ S α) (siteInput τ σ I z)) =
          prodDens I τ := by
  obtain ⟨X₀, c', hc', h⟩ := transport hC hc
  refine ⟨max X₀ 2, c', hc', ?_⟩
  intro V _ _ q _ E dist X gate len l mark _ D I τ σ θ hX tri grow H hm hD hI hτ hσ hσ1 hpos hσq hθ0 hθ
  obtain ⟨𝒜, _, S, b, W, h1, h2, h3⟩ := h ((le_max_left _ _).trans hX) tri grow H hm hD hI
  have hdens : ∀ z, ∀ x ∈ I, (siteInput τ σ I z x).PosSemidef ∧ (siteInput τ σ I z x).trace = 1 :=
    fun z x hx => ⟨hpos z x hx, trace_siteInput (fun y hy => (hτ y hy).2) z hx⟩
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast (le_max_right X₀ 2).trans hX
  have h10 : (X : ℝ) ^ (-10 : ℝ) ≤ 1 / 10 := by
    calc (X : ℝ) ^ (-10 : ℝ) ≤ (2 : ℝ) ^ (-10 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos two_pos hX2 (by norm_num)
      _ = ((2 : ℝ) ^ 10)⁻¹ := by
          rw [Real.rpow_neg zero_le_two, ← Real.rpow_natCast]
          norm_num
      _ ≤ 1 / 10 := by norm_num
  have hb : ∑ α, (lawConst q / σ) ^ #(S α) * b α ≤ 1 / 10 := by
    refine (sum_le_sum fun α _ => mul_le_mul_of_nonneg_right ?_ (h1 α).2.2).trans (h2.trans h10)
    have h0 : 0 ≤ lawConst q / σ := by
      rw [lawConst]
      positivity
    rw [mul_comm ((X : ℝ) ^ (1 / 8 : ℝ)), Real.exp_nat_mul]
    exact pow_le_pow_left₀ h0 hσq _
  obtain ⟨g, g1, g2, g3⟩ := product_laws hτ hσ hσ1 (S := S) (b := b)
    (W := fun α z => W α (siteInput τ σ I z)) (fun α => (h1 α).1)
    (fun α z => (h3 _ (hdens z)).1 α) hb hθ0 hθ
  exact ⟨𝒜, inferInstance, S, b, fun α z => W α (siteInput τ σ I z), g, h1, h2,
    fun z => h3 _ (hdens z), g1, g2, g3⟩

end GibbsDepth
