import GibbsDepth.Support
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Weyl operators and localization by averaging

* `weyl w` is a tensor product of shifts and clocks over the sites of `Z`. These unitaries span the
  operators supported on `Z`, with coefficients bounded by the operator norm.
* `average_weyl`: the average over the conjugations with all `weyl w` is `expect Z`.
* `norm_sub_expect_le`: an operator that almost commutes with the unitaries on `Z` is close to its
  partial trace over `Z`. `norm_commutator_expect` is the converse bound.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### One site -/

section Site
variable {q : ℕ}

/-- The primitive `q`-th root of unity `exp(2πi/q)`. -/
def clockRoot (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

/-- The one-site shift `|l⟩ ↦ |l + a⟩`. -/
def siteShift (a : Fin q) : Matrix (Fin q) (Fin q) ℂ := of fun k l => if k = l + a then 1 else 0

/-- The one-site clock `|l⟩ ↦ exp(2πi b l / q) |l⟩`. -/
def siteClock (b : Fin q) : Matrix (Fin q) (Fin q) ℂ := diagonal fun l => clockRoot q ^ (b * l : ℕ)

/-- The one-site Weyl operator: the clock of frequency `p.2`, followed by the shift by `p.1`. -/
def siteWeyl (p : Fin q × Fin q) : Matrix (Fin q) (Fin q) ℂ := siteShift p.1 * siteClock p.2

theorem siteWeyl_apply (p : Fin q × Fin q) (k l : Fin q) :
    siteWeyl p k l = if k = l + p.1 then clockRoot q ^ (p.2 * l : ℕ) else 0 := by
  simp [siteWeyl, siteClock, siteShift, mul_diagonal]

theorem norm_clockRoot (q : ℕ) : ‖clockRoot q‖ = 1 := by
  rw [clockRoot, show (2 * Real.pi * Complex.I / q : ℂ) = ((2 * Real.pi / q : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem clockRoot_pow_mul_star (n : ℕ) : clockRoot q ^ n * star (clockRoot q ^ n) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', norm_pow, norm_clockRoot]
  simp

theorem siteShift_mem_unitary (a : Fin q) : siteShift a ∈ unitary (Matrix (Fin q) (Fin q) ℂ) := by
  refine mem_unitaryGroup_iff.mpr ?_
  ext k m
  haveI : NeZero q := ⟨fun h => (h ▸ k).elim0⟩
  rw [mul_apply, sum_eq_single (k - a), one_apply]
  · simp [siteShift, star_apply, eq_comm]
  · intro l _ hl
    have : k ≠ l + a := fun h => hl (by rw [h, add_sub_cancel_right])
    simp [siteShift, this]
  · simp

theorem siteClock_mem_unitary (b : Fin q) : siteClock b ∈ unitary (Matrix (Fin q) (Fin q) ℂ) := by
  refine mem_unitaryGroup_iff.mpr ?_
  rw [siteClock, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  exact congrArg diagonal (funext fun l => clockRoot_pow_mul_star _)

theorem siteWeyl_mem_unitary (p : Fin q × Fin q) :
    siteWeyl p ∈ unitary (Matrix (Fin q) (Fin q) ℂ) :=
  mul_mem (siteShift_mem_unitary _) (siteClock_mem_unitary _)

/-- Orthogonality of the characters of `ℤ/q`. -/
theorem sum_clockRoot (k l : Fin q) :
    ∑ b : Fin q, clockRoot q ^ (b * k : ℕ) * star (clockRoot q ^ (b * l : ℕ)) =
      if k = l then (q : ℂ) else 0 := by
  have hr : IsPrimitiveRoot (clockRoot q) q :=
    Complex.isPrimitiveRoot_exp q fun h => (h ▸ k).elim0
  split_ifs with h
  · subst h
    rw [sum_congr rfl fun b _ => clockRoot_pow_mul_star _]
    simp
  · -- a geometric series with ratio `r ≠ 1` and `r ^ q = 1`
    set r : ℂ := clockRoot q ^ (k : ℕ) * star (clockRoot q ^ (l : ℕ)) with hrdef
    have h1 : r ≠ 1 := fun h1 => h <| Fin.ext <| hr.pow_inj k.2 l.2 <| by
      calc clockRoot q ^ (k : ℕ)
          = clockRoot q ^ (k : ℕ) * (clockRoot q ^ (l : ℕ) * star (clockRoot q ^ (l : ℕ))) := by
            rw [clockRoot_pow_mul_star, mul_one]
        _ = r * clockRoot q ^ (l : ℕ) := by rw [hrdef]; ring
        _ = clockRoot q ^ (l : ℕ) := by rw [h1, one_mul]
    have hpow : ∀ b : ℕ, r ^ b = clockRoot q ^ (b * k : ℕ) * star (clockRoot q ^ (b * l : ℕ)) :=
      fun b => by rw [hrdef, mul_pow, ← star_pow, ← pow_mul, ← pow_mul, mul_comm (k : ℕ),
        mul_comm (l : ℕ)]
    have h2 : r ^ q = 1 := by rw [hpow, pow_mul, pow_mul, hr.pow_eq_one]; simp
    simp only [← hpow]
    rw [Fin.sum_univ_eq_sum_range fun b => r ^ b, geom_sum_eq h1, h2, sub_self, zero_div]

/-- Completeness of the one-site Weyl operators. -/
theorem sum_siteWeyl (i j k l : Fin q) :
    ∑ p, siteWeyl p i k * star (siteWeyl p j l) = if i = j ∧ k = l then (q : ℂ) else 0 := by
  haveI : NeZero q := ⟨fun h => (h ▸ k).elim0⟩
  rw [Fintype.sum_prod_type, sum_eq_single (i - k)]
  · have hi : i = k + (i - k) := (add_sub_cancel k i).symm
    by_cases hj : j = l + (i - k)
    · simp only [siteWeyl_apply, if_pos hi, if_pos hj, sum_clockRoot]
      exact if_congr ⟨fun h => ⟨by rw [hj, ← h, ← hi], h⟩, And.right⟩ rfl rfl
    · rw [if_neg fun h => hj (by rw [← h.1, ← h.2, ← hi])]
      exact sum_eq_zero fun b _ => by simp [siteWeyl_apply, hj]
  · intro a _ ha
    have hi : i ≠ k + a := fun h => ha (by rw [h, add_sub_cancel_left])
    exact sum_eq_zero fun b _ => by simp [siteWeyl_apply, hi]
  · simp

end Site

/-! ### Tensor products over the sites -/

section Product
variable {V : Type*} [Fintype V] {q : ℕ}

/-- The tensor product of one operator per site. -/
def productOp (M : V → Matrix (Fin q) (Fin q) ℂ) : Op V q := of fun i j => ∏ x, M x (i x) (j x)

theorem productOp_apply (M : V → Matrix (Fin q) (Fin q) ℂ) (i j : Word V q) :
    productOp M i j = ∏ x, M x (i x) (j x) := rfl

theorem productOp_one : productOp (fun _ : V => (1 : Matrix (Fin q) (Fin q) ℂ)) = 1 := by
  ext i j
  simp only [productOp_apply, one_apply, Fintype.prod_ite_zero, prod_const_one, funext_iff]

theorem productOp_conjTranspose (M : V → Matrix (Fin q) (Fin q) ℂ) :
    (productOp M)ᴴ = productOp fun x => (M x)ᴴ := by
  ext i j
  simp [productOp_apply]

variable [DecidableEq V]

theorem productOp_mul (M N : V → Matrix (Fin q) (Fin q) ℂ) :
    productOp M * productOp N = productOp fun x => M x * N x := by
  ext i j
  simp only [mul_apply, productOp_apply, ← prod_mul_distrib, Fintype.prod_sum]

theorem productOp_mem_unitary {M : V → Matrix (Fin q) (Fin q) ℂ}
    (h : ∀ x, M x ∈ unitary (Matrix (Fin q) (Fin q) ℂ)) : productOp M ∈ unitary (Op V q) := by
  refine mem_unitaryGroup_iff.mpr ?_
  rw [star_eq_conjTranspose, productOp_conjTranspose, productOp_mul, ← productOp_one]
  exact congrArg productOp (funext fun x => mem_unitaryGroup_iff.mp (h x))

/-- The Weyl operator with shift `(w x).1` and clock frequency `(w x).2` at every site `x`. -/
def weylAll (w : V → Fin q × Fin q) : Op V q := productOp fun x => siteWeyl (w x)

theorem weylAll_mem_unitary (w : V → Fin q × Fin q) : weylAll w ∈ unitary (Op V q) :=
  productOp_mem_unitary fun x => siteWeyl_mem_unitary (w x)

/-- Completeness of the Weyl operators. -/
theorem sum_weylAll (i j k l : Word V q) :
    ∑ w : V → Fin q × Fin q, weylAll w i k * star (weylAll w j l) =
      if i = j ∧ k = l then (q : ℂ) ^ Fintype.card V else 0 := by
  simp only [weylAll, productOp_apply, star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun x (p : Fin q × Fin q) =>
    siteWeyl p (i x) (k x) * star (siteWeyl p (j x) (l x))]
  simp only [sum_siteWeyl, Fintype.prod_ite_zero, prod_const, forall_and, ← funext_iff, card_univ]

theorem sum_trace_smul_weylAll (A : Op V q) :
    ∑ w : V → Fin q × Fin q, trace ((weylAll w)ᴴ * A) • weylAll w =
      (q : ℂ) ^ Fintype.card V • A := by
  ext i k
  have h : ∀ w : V → Fin q × Fin q, trace ((weylAll w)ᴴ * A) * weylAll w i k =
      ∑ l, ∑ j, weylAll w i k * star (weylAll w j l) * A j l := fun w => by
    rw [trace, mul_comm, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [diag_apply, mul_apply, mul_sum]
    exact sum_congr rfl fun j _ => by rw [conjTranspose_apply, mul_assoc]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, h]
  rw [sum_comm, sum_congr rfl fun a _ => sum_comm]
  simp only [← sum_mul, sum_weylAll]
  simp [ite_and]

end Product

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {Z : Finset V} {A B C : Op V q}

/-! ### Weyl operators on a region -/

/-- The Weyl operator with shift `(w x).1` and clock frequency `(w x).2` at each site `x` of `Z`,
and the identity elsewhere. -/
def weyl (w : Z → Fin q × Fin q) : Op V q := embed Z (weylAll w)

theorem supportedOn_weyl (w : Z → Fin q × Fin q) : SupportedOn Z (weyl w) :=
  supportedOn_embed _ _

theorem weyl_mem_unitary (w : Z → Fin q × Fin q) : weyl w ∈ unitary (Op V q) :=
  Unitary.map_mem (embed Z) (weylAll_mem_unitary w)

/-- Averaging over the conjugations with all Weyl operators on `Z` traces out `Z`. -/
theorem average_weyl (Z : Finset V) (A : Op V q) :
    ((q : ℂ) ^ (2 * #Z))⁻¹ • ∑ w : Z → Fin q × Fin q, weyl w * A * (weyl w)ᴴ = expect Z A := by
  ext i j
  have h : ∀ w : Z → Fin q × Fin q, (weyl w * A * (weyl w)ᴴ) i j = ∑ a : Z → Fin q, ∑ b : Z → Fin q,
      weylAll w (Z.restrict i) a * star (weylAll w (Z.restrict j) b) *
        A (Function.updateFinset i Z a) (Function.updateFinset j Z b) := fun w => by
    rw [weyl, ← embed_conjTranspose, Matrix.mul_assoc, embed_mul_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_embed_apply, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [conjTranspose_apply]
    ring
  rw [Matrix.smul_apply, Matrix.sum_apply, sum_congr rfl fun w _ => h w, sum_comm,
    sum_congr rfl fun a _ => sum_comm]
  simp only [← sum_mul, sum_weylAll, ← agreeOn_iff_restrict, expect_apply, Fintype.card_coe]
  split_ifs with hij
  · simp only [hij, true_and, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, ← mul_sum,
      smul_eq_mul]
    rw [← mul_assoc, two_mul, pow_add, mul_inv, mul_assoc (_)⁻¹,
      inv_mul_cancel₀ (pow_card_ne_zero Z i), mul_one]
  · simp [hij]

/-- The normalized trace is bounded by the operator norm. -/
theorem norm_normalized_trace_le (A : Op V q) :
    ‖((q : ℂ) ^ Fintype.card V)⁻¹ * trace A‖ ≤ ‖A‖ := by
  rcases isEmpty_or_nonempty (Word V q) with h | h
  · simp [trace]
  · have h1 := norm_expect_le univ A
    rwa [expect_univ, norm_smul, CStarRing.norm_one, mul_one] at h1

/-- The coefficient of `weyl w` in the Weyl expansion of `A`. -/
def weylCoeff (A : Op V q) (w : Z → Fin q × Fin q) : ℂ :=
  ((q : ℂ) ^ Fintype.card V)⁻¹ * trace ((weyl w)ᴴ * A)

theorem norm_weylCoeff_le (A : Op V q) (w : Z → Fin q × Fin q) : ‖weylCoeff A w‖ ≤ ‖A‖ :=
  (norm_normalized_trace_le _).trans_eq
    (CStarRing.norm_mem_unitary_mul A (Unitary.star_mem (weyl_mem_unitary w)))

/-- `∑ |c_w| ≤ q ^ (2|Z|) ‖A‖` for the coefficients of the Weyl expansion. -/
theorem sum_norm_weylCoeff_le (Z : Finset V) (A : Op V q) :
    ∑ w : Z → Fin q × Fin q, ‖weylCoeff A w‖ ≤ (q : ℝ) ^ (2 * #Z) * ‖A‖ := by
  refine (sum_le_card_nsmul _ _ _ fun w _ => norm_weylCoeff_le A w).trans_eq ?_
  rw [nsmul_eq_mul, card_univ]
  congr 1
  simp [pow_mul, sq]

/-- The Weyl expansion over `Z` traces out the spins outside `Z`. -/
theorem sum_weylCoeff_smul_weyl (Z : Finset V) (A : Op V q) :
    ∑ w : Z → Fin q × Fin q, weylCoeff A w • weyl w = expect Zᶜ A := by
  rcases isEmpty_or_nonempty (Word V q) with h | ⟨⟨i⟩⟩
  · exact Subsingleton.elim _ _
  have h : ∀ w : Z → Fin q × Fin q,
      weylCoeff A w = ((q : ℂ) ^ #Z)⁻¹ * trace ((weylAll w)ᴴ * restrict Z A) := fun w => by
    have h1 : expect Zᶜ (weyl w)ᴴ = (weyl w)ᴴ :=
      expect_compl_eq_self (supportedOn_weyl w).conjTranspose
    rw [weylCoeff, ← h1, trace_expect_mul, expect_compl, weyl, ← embed_conjTranspose, ← map_mul,
      trace_embed, ← card_add_card_compl Z, pow_add, mul_inv, mul_assoc,
      inv_mul_cancel_left₀ (pow_card_ne_zero _ i)]
  simp only [h, weyl, SemigroupAction.mul_smul, ← smul_sum, ← map_smul, ← map_sum]
  rw [sum_trace_smul_weylAll, Fintype.card_coe, inv_smul_smul₀ (pow_card_ne_zero _ i), expect_compl]

/-- The Weyl operators on `Z` span the operators supported on `Z`. -/
theorem SupportedOn.sum_weyl (hA : SupportedOn Z A) :
    ∑ w : Z → Fin q × Fin q, weylCoeff A w • weyl w = A := by
  rw [sum_weylCoeff_smul_weyl, expect_compl_eq_self hA]

theorem SupportedOn.exists_sum_weyl (hA : SupportedOn Z A) :
    ∃ c : (Z → Fin q × Fin q) → ℂ, A = ∑ w, c w • weyl w ∧ ∀ w, ‖c w‖ ≤ ‖A‖ :=
  ⟨weylCoeff A, hA.sum_weyl.symm, norm_weylCoeff_le A⟩

/-! ### Localization -/

/-- If `A` almost commutes with every Weyl operator on `Z`, then `A` is close to its partial trace
over `Z`. -/
theorem norm_sub_expect_le_of_weyl {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ w : Z → Fin q × Fin q, ‖A * weyl w - weyl w * A‖ ≤ ε) : ‖A - expect Z A‖ ≤ ε := by
  rcases isEmpty_or_nonempty (Word V q) with hV | ⟨⟨i⟩⟩
  · rwa [Subsingleton.elim (A - expect Z A) 0, norm_zero]
  have hq : (q : ℂ) ^ (2 * #Z) ≠ 0 := by
    rw [two_mul, pow_add]
    exact mul_ne_zero (pow_card_ne_zero Z i) (pow_card_ne_zero Z i)
  have hcard : Fintype.card (Z → Fin q × Fin q) = q ^ (2 * #Z) := by simp [pow_mul, sq]
  have e : A - expect Z A = ((q : ℂ) ^ (2 * #Z))⁻¹ •
      ∑ w : Z → Fin q × Fin q, (A * weyl w - weyl w * A) * (weyl w)ᴴ := by
    have h1 : ∀ w : Z → Fin q × Fin q, A * weyl w * (weyl w)ᴴ = A := fun w => by
      rw [Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem
        (weyl_mem_unitary w), Matrix.mul_one]
    simp only [Matrix.sub_mul, sum_sub_distrib, smul_sub, average_weyl, h1]
    rw [sum_const, card_univ, hcard, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, inv_smul_smul₀ hq]
  have h1 : ∀ w : Z → Fin q × Fin q, ‖(A * weyl w - weyl w * A) * (weyl w)ᴴ‖ ≤ ε := fun w =>
    (CStarRing.norm_mul_mem_unitary (A * weyl w - weyl w * A)
      (Unitary.star_mem (weyl_mem_unitary w))).trans_le (h w)
  have h2 := norm_sum_le_of_le univ fun w _ => h1 w
  rw [sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_pow] at h2
  rw [e, norm_smul, norm_inv, norm_pow, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hε inv_mul_le_one

/-- If `A` almost commutes with every unitary supported on `Z`, then `A` is close to its partial
trace over `Z`. -/
theorem norm_sub_expect_le {ε : ℝ}
    (h : ∀ U ∈ unitary (Op V q), SupportedOn Z U → ‖A * U - U * A‖ ≤ ε) : ‖A - expect Z A‖ ≤ ε :=
  norm_sub_expect_le_of_weyl ((norm_nonneg _).trans (h 1 (one_mem _) (SupportedOn.one Z)))
    fun w => h _ (weyl_mem_unitary w) (supportedOn_weyl w)

/-- The commutator with an operator supported on `Z` is bounded by the distance to the partial trace
over `Z`. -/
theorem norm_commutator_expect (A : Op V q) (hB : SupportedOn Z B) :
    ‖A * B - B * A‖ ≤ 2 * ‖A - expect Z A‖ * ‖B‖ := by
  have h := (supportedOn_expect Z A).mul_comm hB disjoint_compl_left
  have e : A * B - B * A = (A - expect Z A) * B - B * (A - expect Z A) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, h, sub_sub_sub_cancel_right]
  have h1 := norm_mul_le (A - expect Z A) B
  have h2 := norm_mul_le B (A - expect Z A)
  rw [e]
  linarith [norm_sub_le ((A - expect Z A) * B) (B * (A - expect Z A))]

/-- Up to a factor of two, `expect Z A` is the best approximation of `A` by an operator supported
on `Zᶜ`. -/
theorem norm_sub_expect_le_two_mul (A : Op V q) (hC : SupportedOn Zᶜ C) :
    ‖A - expect Z A‖ ≤ 2 * ‖A - C‖ := by
  have e : A - expect Z A = (A - C) - expect Z (A - C) := by
    rw [map_sub, expect_eq_self hC, sub_sub_sub_cancel_right]
  rw [e]
  linarith [norm_sub_le (A - C) (expect Z (A - C)), norm_expect_le Z (A - C)]

/-- The operators supported on `Zᶜ` are the commutant of the unitaries supported on `Z`. -/
theorem supportedOn_compl_iff_commute :
    SupportedOn Zᶜ A ↔ ∀ U ∈ unitary (Op V q), SupportedOn Z U → Commute A U := by
  refine ⟨fun h U _ hU => h.commute hU disjoint_compl_left, fun h => ?_⟩
  have h0 : ‖A - expect Z A‖ ≤ 0 := norm_sub_expect_le fun U hU hZ => by
    rw [(h U hU hZ).eq, sub_self, norm_zero]
  exact expect_eq_self_iff.mp (sub_eq_zero.mp (norm_le_zero_iff.mp h0)).symm

end GibbsDepth
