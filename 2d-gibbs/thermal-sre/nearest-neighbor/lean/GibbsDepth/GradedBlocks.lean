import GibbsDepth.Blocks
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Graded blocks (Section 18.7 with a formal parameter)

A formal parameter `t` is put into all small quantities of a change of scale. A power series
`φ = ∑ tⁿ φₙ` with coefficients in `Op V q` is represented on the spins of `V` and a counter of `k`
spins: `gr τ k φ = ∑_{n < q^k} τⁿ φₙ ⊗ Sⁿ`, where `S` is the truncated shift of the counter. A
**graded block** of `φ` at the radius `τ` is a block of this operator.

* `cval`, `shift`, `rev`: the counter, its truncated shift (`S^(q^k) = 0`) and its reversal.
* `gr`, `grHom`: the graded operator. It is a ring homomorphism (`gr_mul`), so products, sums,
  powers and polynomials of graded blocks are graded blocks. `gr_C`: degree zero. `gr_X`: the
  multiplication by `t`. `gr_adj`: the coefficientwise adjoint, with the reversal of the counter.
* `low`, `low_mul_gr`: in the column of the counter value `0`, the projection on the counter values
  `≤ θ` is the truncation of the series at the degree `θ`.
* `evalT`, `HasBlock.evalT`: the value at a complex `t` with `|t| ≤ |τ|/2` has a block at twice the
  scale. `HasBlock.evalT_sub`: **the main principle**. If two series agree below the degree `n₀`, the
  difference of their values has a block at the scale `2 (a + a') (|t|/|τ|)^n₀`.
* `hasBlock_of_vanishing`: the same principle for values at points of a circle, by roots of unity.
-/

noncomputable section
open Matrix Finset PowerSeries
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
namespace Graded

/-! ### Double sums by the total degree -/

/-- A double sum over `i, j < N` of terms that vanish for `i + j ≥ N`, ordered by `i + j`. -/
theorem sum_range_sum_range_eq {M : Type*} [AddCommMonoid M] (N : ℕ) (h : ℕ → ℕ → M)
    (hz : ∀ i j, N ≤ i + j → h i j = 0) :
    ∑ i ∈ range N, ∑ j ∈ range N, h i j = ∑ n ∈ range N, ∑ p ∈ antidiagonal n, h p.1 p.2 := by
  have e1 : ∀ n, ∑ p ∈ antidiagonal n, h p.1 p.2 = ∑ i ∈ Ico 0 (n + 1), h i (n - i) := fun n => by
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => h i j), range_eq_Ico]
  have e2 : ∀ i ∈ range N, ∑ j ∈ range N, h i j = ∑ n ∈ Ico i N, h i (n - i) := fun i _ => by
    rw [sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    refine (sum_subset (range_subset_range.mpr (Nat.sub_le N i)) fun j hj hj' => ?_).symm
    refine hz i j ?_
    simp only [mem_range] at hj hj'
    omega
  rw [sum_congr rfl e2, sum_congr rfl fun n _ => e1 n, range_eq_Ico, sum_Ico_Ico_comm]

/-! ### The counter -/

section Counter
variable {q k : ℕ}

/-- The number stored on a counter of `k` spins. -/
def cval (k : ℕ) (w : Word (Fin k) q) : ℕ := finFunctionFinEquiv w

theorem cval_lt (w : Word (Fin k) q) : cval k w < q ^ k := (finFunctionFinEquiv w).2

theorem cval_injective : Function.Injective (cval (q := q) k) := fun _ _ h =>
  finFunctionFinEquiv.injective (Fin.ext h)

/-- The word with the value `n < q ^ k`. -/
def cword (k : ℕ) (n : ℕ) (h : n < q ^ k) : Word (Fin k) q := finFunctionFinEquiv.symm ⟨n, h⟩

theorem cval_cword (n : ℕ) (h : n < q ^ k) : cval k (cword (q := q) k n h) = n := by
  simp [cval, cword]

theorem cval_zero [NeZero q] : cval k (0 : Word (Fin k) q) = 0 := by
  simp [cval]

/-- Sums over the words of the counter are sums over the values. -/
theorem sum_words {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ w : Word (Fin k) q, f (cval k w) = ∑ n ∈ range (q ^ k), f n := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun w => rfl

/-- The truncated shift of the counter: `|n⟩ ↦ |n + 1⟩`, and the top value goes to zero. -/
def shift (k : ℕ) : Op (Fin k) q := of fun i j => if cval k i = cval k j + 1 then 1 else 0

theorem shift_pow_apply (n : ℕ) (i j : Word (Fin k) q) :
    (shift (q := q) k ^ n) i j = if cval k i = cval k j + n then 1 else 0 := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, one_apply, add_zero]
    exact if_congr ⟨fun h => h ▸ rfl, fun h => cval_injective h⟩ rfl rfl
  | succ n ih =>
    rw [pow_succ, mul_apply]
    by_cases hj : cval k j + 1 < q ^ k
    · rw [sum_eq_single (cword k (cval k j + 1) hj)]
      · rw [ih, shift, of_apply, cval_cword, if_pos rfl, mul_one]
        exact if_congr (by omega) rfl rfl
      · intro l _ hl
        rw [shift, of_apply, if_neg, mul_zero]
        intro h
        exact hl (cval_injective (by rw [cval_cword]; exact h))
      · exact fun h => absurd (mem_univ _) h
    · rw [sum_eq_zero, if_neg]
      · have := cval_lt (q := q) i
        omega
      · intro l _
        rw [shift, of_apply, if_neg, mul_zero]
        have := cval_lt (q := q) l
        omega

theorem shift_pow_eq_zero {n : ℕ} (h : q ^ k ≤ n) : shift (q := q) k ^ n = 0 := by
  ext i j
  rw [shift_pow_apply, if_neg, zero_apply]
  have := cval_lt (q := q) i
  omega

theorem norm_shift_pow_le (n : ℕ) : ‖shift (q := q) k ^ n‖ ≤ 1 := by
  have e : shift (q := q) k ^ n = (1 : Matrix (Fin (q ^ k + n)) (Fin (q ^ k + n)) ℂ).submatrix
      (fun i => ⟨cval k i, by have := cval_lt i; omega⟩)
      (fun j => ⟨cval k j + n, by have := cval_lt j; omega⟩) := by
    ext i j
    rw [shift_pow_apply, submatrix_apply, one_apply]
    exact if_congr (by simp [Fin.ext_iff]) rfl rfl
  rw [e]
  refine (norm_submatrix_le _ (fun i i' h => cval_injective (by simpa using h))
    (fun j j' h => cval_injective (by simpa using h))).trans ?_
  have := norm_one_submatrix_le (m := Fin (q ^ k + n)) (f := id) Function.injective_id
  simpa using this

/-- The permutation of the words that reverses the counter. -/
def revPerm (k : ℕ) : Equiv.Perm (Word (Fin k) q) :=
  finFunctionFinEquiv.trans (Fin.revPerm.trans finFunctionFinEquiv.symm)

theorem cval_revPerm (w : Word (Fin k) q) : cval k (revPerm k w) = q ^ k - 1 - cval k w := by
  simp only [cval, revPerm, Equiv.trans_apply, Equiv.apply_symm_apply, Fin.revPerm_apply, Fin.val_rev]
  omega

theorem revPerm_revPerm (w : Word (Fin k) q) : revPerm k (revPerm k w) = w := by
  simp [revPerm]

theorem revPerm_inv : (revPerm (q := q) k)⁻¹ = revPerm k := by
  ext w : 1
  rw [Equiv.Perm.inv_eq_iff_eq, revPerm_revPerm]

/-- The reversal of the counter, `|n⟩ ↦ |q^k - 1 - n⟩`. -/
def rev (k : ℕ) : Op (Fin k) q := wordOp (revPerm k)

theorem rev_mem_unitary : rev (q := q) k ∈ unitary (Op (Fin k) q) := wordOp_unitary _

theorem rev_mul_rev : rev (q := q) k * rev k = 1 := by
  rw [rev, ← wordOp_mul]
  have : revPerm (q := q) k * revPerm k = 1 := by
    ext w : 1
    exact revPerm_revPerm w
  rw [this, wordOp_one]

theorem mul_wordOp_apply (σ : Equiv.Perm (Word (Fin k) q)) (A : Op (Fin k) q) (i j : Word (Fin k) q) :
    (A * wordOp σ) i j = A i (σ j) := by
  rw [mul_apply, sum_eq_single (σ j)]
  · rw [wordOp_apply, if_pos rfl, mul_one]
  · intro l _ hl
    rw [wordOp_apply, if_neg hl, mul_zero]
  · exact fun h => absurd (mem_univ _) h

theorem rev_shift : rev (q := q) k * (shift k)ᴴ * rev k = shift k := by
  ext i j
  rw [rev, mul_wordOp_apply, wordOp_mul_apply, revPerm_inv, conjTranspose_apply, shift, of_apply,
    of_apply, cval_revPerm, cval_revPerm]
  have hi := cval_lt (q := q) i
  have hj := cval_lt (q := q) j
  by_cases h : cval k i = cval k j + 1
  · rw [if_pos (by omega), if_pos h, star_one]
  · rw [if_neg (by omega), if_neg h, star_zero]

theorem rev_shift_pow (n : ℕ) : rev (q := q) k * (shift k ^ n)ᴴ * rev k = shift k ^ n := by
  induction n with
  | zero => rw [pow_zero, conjTranspose_one, Matrix.mul_one, rev_mul_rev]
  | succ n ih =>
    have e : rev (q := q) k * (shift k ^ (n + 1))ᴴ * rev k =
        (rev k * (shift k)ᴴ * rev k) * (rev k * (shift k ^ n)ᴴ * rev k) := by
      rw [pow_succ, conjTranspose_mul]
      calc rev (q := q) k * ((shift k)ᴴ * (shift k ^ n)ᴴ) * rev k =
            rev k * (shift k)ᴴ * (rev k * rev k) * (shift k ^ n)ᴴ * rev k := by
            rw [rev_mul_rev]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e, ih, rev_shift, ← pow_succ']

/-- The projection on the counter values at most `θ`. -/
def low (k θ : ℕ) : Op (Fin k) q := diagonal fun i => if cval k i ≤ θ then 1 else 0

end Counter

/-! ### Graded operators -/

section Graded
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {k : ℕ} {τ : ℂ}

/-- The spins of `V` inside the spins of `V` and the counter. -/
abbrev inV (V : Type*) (k : ℕ) : V ↪ V ⊕ Fin k := Function.Embedding.inl

/-- The counter inside the spins of `V` and the counter. -/
abbrev inC (V : Type*) (k : ℕ) : Fin k ↪ V ⊕ Fin k := Function.Embedding.inr

/-- **The graded operator** of a power series `φ` at the radius `τ`, truncated at the degree
`q ^ k`: `∑_{n < q^k} τⁿ φₙ ⊗ Sⁿ`. -/
def gr (τ : ℂ) (k : ℕ) (φ : (Op V q)⟦X⟧) : Op (V ⊕ Fin k) q :=
  ∑ n ∈ range (q ^ k), τ ^ n • (extendOp (inV V k) (coeff n φ) * extendOp (inC V k) (shift k ^ n))

omit [NeZero q] in
theorem disjoint_inV_inC : Disjoint (univ.map (inV V k)) (univ.map (inC V k)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨a, -, rfl⟩ := mem_map.mp hx
  obtain ⟨b, -, h⟩ := mem_map.mp hx'
  cases h

omit [NeZero q] in
/-- Operators on `V` and on the counter commute. -/
theorem inV_inC_comm (A : Op V q) (B : Op (Fin k) q) :
    extendOp (inV V k) A * extendOp (inC V k) B = extendOp (inC V k) B * extendOp (inV V k) A :=
  (supportedOn_extendOp _ (SupportedOn.univ A)).mul_comm (supportedOn_extendOp _ (SupportedOn.univ B))
    disjoint_inV_inC

theorem gr_add (φ ψ : (Op V q)⟦X⟧) : gr τ k (φ + ψ) = gr τ k φ + gr τ k ψ := by
  simp only [gr, map_add, Matrix.add_mul, smul_add, sum_add_distrib]

theorem gr_smul (c : ℂ) (φ : (Op V q)⟦X⟧) : gr τ k (c • φ) = c • gr τ k φ := by
  simp only [gr, coeff_smul, map_smul, Matrix.smul_mul, smul_sum]
  exact sum_congr rfl fun n _ => smul_comm _ _ _

theorem gr_C (a : Op V q) : gr τ k (C a) = extendOp (inV V k) a := by
  have hN : 0 < q ^ k := pow_pos (NeZero.pos q) k
  rw [gr, sum_eq_single 0]
  · rw [coeff_C, if_pos rfl, pow_zero, pow_zero, one_smul, map_one, Matrix.mul_one]
  · intro n _ hn
    rw [coeff_C, if_neg hn, map_zero, Matrix.zero_mul, smul_zero]
  · exact fun h => absurd (mem_range.mpr hN) h

theorem gr_X : gr τ k (X : (Op V q)⟦X⟧) = τ • extendOp (inC V k) (shift k) := by
  by_cases h1 : 1 < q ^ k
  · rw [gr, sum_eq_single 1]
    · rw [coeff_X, if_pos rfl, map_one, Matrix.one_mul, pow_one, pow_one]
    · intro n _ hn
      rw [coeff_X, if_neg hn, map_zero, Matrix.zero_mul, smul_zero]
    · exact fun h => absurd (mem_range.mpr h1) h
  · have hs : shift (q := q) k = 0 := by
      have := shift_pow_eq_zero (q := q) (k := k) (n := 1) (by omega)
      rwa [pow_one] at this
    rw [hs, map_zero, smul_zero, gr]
    refine sum_eq_zero fun n hn => ?_
    have hn' : n ≠ 1 := fun h => h1 (h ▸ mem_range.mp hn)
    rw [coeff_X, if_neg hn', map_zero, Matrix.zero_mul, smul_zero]

/-- `gr` is multiplicative: the Cauchy product of the coefficients is the product of the graded
operators, because the truncated shift is nilpotent. -/
theorem gr_mul (φ ψ : (Op V q)⟦X⟧) : gr τ k (φ * ψ) = gr τ k φ * gr τ k ψ := by
  have key : ∀ i j, (τ ^ i • (extendOp (inV V k) (coeff i φ) * extendOp (inC V k) (shift k ^ i))) *
      (τ ^ j • (extendOp (inV V k) (coeff j ψ) * extendOp (inC V k) (shift k ^ j))) =
      τ ^ (i + j) • (extendOp (inV V k) (coeff i φ * coeff j ψ) *
        extendOp (inC V k) (shift (q := q) k ^ (i + j))) := fun i j => by
    rw [smul_mul_smul_comm, pow_add τ]
    congr 1
    rw [map_mul (extendOp (inV V k)), pow_add, map_mul (extendOp (inC V k))]
    calc extendOp (inV V k) (coeff i φ) * extendOp (inC V k) (shift k ^ i) *
          (extendOp (inV V k) (coeff j ψ) * extendOp (inC V k) (shift k ^ j)) =
          extendOp (inV V k) (coeff i φ) * (extendOp (inC V k) (shift k ^ i) *
            extendOp (inV V k) (coeff j ψ)) * extendOp (inC V k) (shift k ^ j) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [← inV_inC_comm]; simp only [Matrix.mul_assoc]
  rw [gr, gr, gr, sum_mul_sum]
  simp_rw [key]
  rw [sum_range_sum_range_eq (q ^ k) (fun i j => τ ^ (i + j) • (extendOp (inV V k)
    (coeff i φ * coeff j ψ) * extendOp (inC V k) (shift (q := q) k ^ (i + j)))) fun i j h => by
      dsimp only
      rw [shift_pow_eq_zero h, map_zero, Matrix.mul_zero, smul_zero]]
  refine sum_congr rfl fun n _ => ?_
  rw [coeff_mul, map_sum, sum_mul, smul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal.mp hp]

/-- `gr` as a ring homomorphism. -/
def grHom (τ : ℂ) (k : ℕ) : (Op V q)⟦X⟧ →+* Op (V ⊕ Fin k) q where
  toFun := gr τ k
  map_one' := by rw [← map_one (C (R := Op V q)), gr_C, map_one]
  map_mul' := gr_mul
  map_zero' := by rw [← map_zero (C (R := Op V q)), gr_C, map_zero]
  map_add' := gr_add

/-- Only the coefficients below `q ^ k` matter. -/
theorem gr_congr {φ ψ : (Op V q)⟦X⟧} (h : ∀ n < q ^ k, coeff n φ = coeff n ψ) :
    gr τ k φ = gr τ k ψ :=
  sum_congr rfl fun n hn => by rw [h n (mem_range.mp hn)]

/-- The coefficientwise adjoint of a power series. -/
def adj (φ : (Op V q)⟦X⟧) : (Op V q)⟦X⟧ := mk fun n => (coeff n φ)ᴴ

theorem coeff_adj (n : ℕ) (φ : (Op V q)⟦X⟧) : coeff n (adj φ) = (coeff n φ)ᴴ := coeff_mk _ _

theorem adj_mul (φ ψ : (Op V q)⟦X⟧) : adj (φ * ψ) = adj ψ * adj φ := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_adj, coeff_mul, coeff_mul, conjTranspose_sum]
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => coeff p.1 (adj ψ) * coeff p.2 (adj φ))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjTranspose_mul, coeff_adj, coeff_adj]
  rfl

/-- The adjoint of a graded operator is graded after the reversal of the counter. -/
theorem gr_adj (φ : (Op V q)⟦X⟧) :
    gr (star τ) k (adj φ) = extendOp (inC V k) (rev k) * (gr τ k φ)ᴴ * extendOp (inC V k) (rev k) := by
  rw [gr, gr, conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [conjTranspose_smul, conjTranspose_mul, ← extendOp_star, ← extendOp_star, star_pow,
    Matrix.mul_smul, Matrix.smul_mul, coeff_adj]
  congr 1
  rw [← inV_inC_comm]
  calc extendOp (inV V k) (coeff n φ)ᴴ * extendOp (inC V k) (shift k ^ n) =
      extendOp (inV V k) (coeff n φ)ᴴ * extendOp (inC V k) (rev k * (shift k ^ n)ᴴ * rev k) := by
        rw [rev_shift_pow]
    _ = _ := by
        rw [map_mul, map_mul]
        simp only [← Matrix.mul_assoc]
        rw [inV_inC_comm]

/-- The truncation at the degree `θ`. -/
def truncAt (θ : ℕ) (φ : (Op V q)⟦X⟧) : (Op V q)⟦X⟧ := mk fun n => if n ≤ θ then coeff n φ else 0

/-- An operator on the counter, applied to the counter value `0`, only matters through its column. -/
theorem inC_mul_addWord_congr {M M' : Op (Fin k) q} (h : ∀ c, M c 0 = M' c 0) :
    extendOp (inC V k) M * addWord (inV V k) 0 = extendOp (inC V k) M' * addWord (inV V k) 0 := by
  rw [mul_addWord, mul_addWord]
  ext x b
  simp only [submatrix_apply, id, extendOp_apply]
  have h0 : (fun v : Fin k => fillWord (inV V k) (0 : Word (V ⊕ Fin k) q) b (inC V k v)) = 0 := by
    funext v
    exact fillWord_off _ _ _ (by simp)
  rw [h0, h]

theorem low_mul_shift_col (θ n : ℕ) (c : Word (Fin k) q) :
    (low (q := q) k θ * shift k ^ n : Op (Fin k) q) c 0 =
      (if n ≤ θ then shift (q := q) k ^ n else 0 : Op (Fin k) q) c 0 := by
  rw [low, diagonal_mul, shift_pow_apply, cval_zero, zero_add]
  split_ifs with h1 h2 h3 <;> simp_all [shift_pow_apply, cval_zero]

/-- **Degree projections in the column of the value zero.** The projection of the counter on the
values `≤ θ` after a graded operator, applied to the counter value `0`, is the truncation. -/
theorem low_mul_gr (θ : ℕ) (φ : (Op V q)⟦X⟧) :
    extendOp (inC V k) (low k θ) * gr τ k φ * addWord (inV V k) 0 =
      gr τ k (truncAt θ φ) * addWord (inV V k) 0 := by
  rw [gr, gr, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, truncAt, coeff_mk]
  congr 1
  have e : extendOp (inC V k) (low k θ) * (extendOp (inV V k) (coeff n φ) *
      extendOp (inC V k) (shift k ^ n)) =
      extendOp (inV V k) (coeff n φ) * extendOp (inC V k) (low k θ * shift k ^ n) := by
    rw [map_mul, ← Matrix.mul_assoc, ← inV_inC_comm, Matrix.mul_assoc]
  rw [e, Matrix.mul_assoc, inC_mul_addWord_congr (low_mul_shift_col θ n), ← Matrix.mul_assoc]
  split_ifs with h
  · rfl
  · rw [map_zero, map_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]

/-- The matrix element of a product of an operator on `V` and one on the counter. -/
theorem inV_mul_inC_apply (A : Op V q) (B : Op (Fin k) q) (i j : Word V q) (a b : Word (Fin k) q) :
    (extendOp (inV V k) A * extendOp (inC V k) B) (Sum.elim i a) (Sum.elim j b) = A i j * B a b := by
  rw [mul_apply, sum_eq_single (Sum.elim j a)]
  · rw [extendOp_apply, extendOp_apply, if_pos, if_pos]
    · rfl
    · intro y hy
      rcases y with y | y
      · rfl
      · exact absurd (mem_map_of_mem _ (mem_univ y)) hy
    · intro y hy
      rcases y with y | y
      · exact absurd (mem_map_of_mem _ (mem_univ y)) hy
      · rfl
  · intro z _ hz
    rw [extendOp_apply, extendOp_apply]
    by_cases h1 : AgreeOff (univ.map (inV V k)) (Sum.elim i a) z
    · rw [if_pos h1, if_neg, mul_zero]
      intro h2
      refine hz (funext fun y => ?_)
      rcases y with y | y
      · exact h2 (Sum.inl y) (by simp)
      · exact (h1 (Sum.inr y) (by simp)).symm
    · rw [if_neg h1, zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- The matrix element of a graded operator from the counter value `0` to the value `cval a`. -/
theorem gr_apply_zero (φ : (Op V q)⟦X⟧) (i j : Word V q) (a : Word (Fin k) q) :
    gr τ k φ (Sum.elim i a) (Sum.elim j 0) = τ ^ cval k a * coeff (cval k a) φ i j := by
  rw [gr, Matrix.sum_apply, sum_eq_single (cval k a)]
  · rw [Matrix.smul_apply, inV_mul_inC_apply, shift_pow_apply, cval_zero, zero_add, if_pos rfl,
      mul_one, smul_eq_mul]
  · intro n _ hn
    rw [Matrix.smul_apply, inV_mul_inC_apply, shift_pow_apply, cval_zero, zero_add, if_neg
      (Ne.symm hn), mul_zero, smul_zero]
  · exact fun h => absurd (mem_range.mpr (cval_lt a)) h

/-- The value at `t` of the truncation of a power series at the degree `N`. -/
def evalT (t : ℂ) (N : ℕ) (φ : (Op V q)⟦X⟧) : Op V q := ∑ n ∈ range N, t ^ n • coeff n φ

theorem evalT_sub (t : ℂ) (N : ℕ) (φ ψ : (Op V q)⟦X⟧) :
    evalT t N φ - evalT t N ψ = evalT t N (φ - ψ) := by
  simp only [evalT, map_sub, smul_sub, sum_sub_distrib]

theorem gr_sub (φ ψ : (Op V q)⟦X⟧) : gr τ k (φ - ψ) = gr τ k φ - gr τ k ψ :=
  map_sub (grHom τ k) φ ψ

theorem gr_pow (φ : (Op V q)⟦X⟧) (n : ℕ) : gr τ k (φ ^ n) = gr τ k φ ^ n :=
  map_pow (grHom τ k) φ n

theorem gr_powerSum (φ : (Op V q)⟦X⟧) (n : ℕ) (c : ℕ → ℂ) :
    gr τ k (∑ i ∈ range n, c i • φ ^ i) = ∑ i ∈ range n, c i • gr τ k φ ^ i := by
  rw [show gr τ k (∑ i ∈ range n, c i • φ ^ i) = grHom τ k (∑ i ∈ range n, c i • φ ^ i) from rfl,
    map_sum]
  refine sum_congr rfl fun i _ => ?_
  exact (gr_smul (c i) (φ ^ i)).trans (by rw [gr_pow])

/-! ### Orders of vanishing -/

/-- A series without constant term to the power `i` vanishes below the degree `i`. -/
theorem coeff_pow_eq_zero {ψ : (Op V q)⟦X⟧} (h0 : coeff 0 ψ = 0) {i j : ℕ} (hj : j < i) :
    coeff j (ψ ^ i) = 0 := by
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    rw [pow_succ, coeff_mul]
    refine sum_eq_zero fun p hp => ?_
    rw [mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.2 with h | h
    · rw [h, h0, Matrix.mul_zero]
    · rw [ih (by omega), Matrix.zero_mul]

/-- **Stability of truncated power series.** For a series without constant term, the coefficients below
`n₀` of `∑_{i<n} cᵢ ψⁱ` are the same for all `n ≥ n₀`. -/
theorem coeff_powerSum_stable {ψ : (Op V q)⟦X⟧} (h0 : coeff 0 ψ = 0) (c : ℕ → ℂ) {n₀ n : ℕ}
    (hn : n₀ ≤ n) {j : ℕ} (hj : j < n₀) :
    coeff j (∑ i ∈ range n, c i • ψ ^ i) = coeff j (∑ i ∈ range n₀, c i • ψ ^ i) := by
  rw [← sum_range_add_sum_Ico _ hn, map_add, add_eq_left, map_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [coeff_smul, coeff_pow_eq_zero h0 (by have := (mem_Ico.mp hi).1; omega), smul_zero]

/-- **The geometric series.** `(1 + ψ) ∑_{i<n} (-ψ)ⁱ = 1 - (-ψ)ⁿ`. -/
theorem one_add_mul_geom (ψ : (Op V q)⟦X⟧) (n : ℕ) :
    (1 + ψ) * ∑ i ∈ range n, ((-1 : ℂ) ^ i) • ψ ^ i = 1 - (-ψ) ^ n := by
  have e : ∀ i, ((-1 : ℂ) ^ i) • ψ ^ i = (-ψ) ^ i := fun i => by
    rw [← smul_pow, neg_one_smul]
  simp_rw [e]
  rw [← mul_neg_geom_sum, sub_neg_eq_add]

/-- The geometric series inverts `1 + ψ` below the degree `n` if `ψ` has no constant term. -/
theorem coeff_one_add_mul_geom {ψ : (Op V q)⟦X⟧} (h0 : coeff 0 ψ = 0) {n j : ℕ} (hj : j < n) :
    coeff j ((1 + ψ) * ∑ i ∈ range n, ((-1 : ℂ) ^ i) • ψ ^ i) = coeff j 1 := by
  have h0' : coeff 0 (-ψ) = 0 := by rw [map_neg, h0, neg_zero]
  rw [one_add_mul_geom, map_sub, coeff_pow_eq_zero h0' hj, sub_zero]

end Graded

/-! ### Blocks -/

section Blocks
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {k d d₁ d₂ w w₁ w₂ : ℕ} {a a' : ℝ}
  {τ : ℂ}

/-- The powers of the shift are contractions on `k` spins. -/
theorem hasBlock_shift_pow (hq : 2 ≤ q) (n : ℕ) :
    HasBlock (WordPhase.synthDepth q (k + 1)) 1 1 (extendOp (inC V k) (shift (q := q) k ^ n)) := by
  have h := HasBlock.of_norm_le hq (supportedOn_extendOp (inC V k) (SupportedOn.univ (shift (q := q) k ^ n)))
    one_pos (by rw [norm_extendOp]; exact norm_shift_pow_le n)
  rwa [card_map, card_univ, Fintype.card_fin] at h

/-- The reversal of the counter is a circuit on the counter. -/
theorem freeDepth_rev : FreeDepth (WordPhase.synthDepth q k) (extendOp (inC V k) (rev (q := q) k)) := by
  have h := (freeDepthOn_of_unitary (extendOp_unitary (inC V k) rev_mem_unitary)
    (supportedOn_extendOp (inC V k) (SupportedOn.univ (rev (q := q) k)))).free
  rwa [card_map, card_univ, Fintype.card_fin] at h

/-- **Degree zero.** A block of `A` is a graded block of the constant series. -/
theorem _root_.GibbsDepth.HasBlock.gr_C {A : Op V q} (h : HasBlock d w a A) :
    HasBlock d w a (gr τ k (C A)) := by
  rw [Graded.gr_C]
  exact h.extend _

/-- **Products** (Cauchy product of the coefficients). -/
theorem _root_.GibbsDepth.HasBlock.gr_mul {φ ψ : (Op V q)⟦X⟧} (h₁ : HasBlock d₁ w₁ a (gr τ k φ))
    (h₂ : HasBlock d₂ w₂ a' (gr τ k ψ)) : HasBlock (d₁ + d₂) (w₁ + w₂) (a * a') (gr τ k (φ * ψ)) := by
  rw [Graded.gr_mul]
  exact h₁.mul h₂

/-- **Sums.** -/
theorem _root_.GibbsDepth.HasBlock.gr_add (hq : 2 ≤ q) {φ ψ : (Op V q)⟦X⟧} (h₁ : HasBlock d₁ w₁ a (gr τ k φ))
    (h₂ : HasBlock d₂ w₂ a' (gr τ k ψ)) :
    HasBlock (sumDepth q 2 (Fintype.card V + k + max w₁ w₂) (d₁ + d₂)) (max w₁ w₂ + 2) (a + a')
      (gr τ k (φ + ψ)) := by
  rw [Graded.gr_add]
  have h := h₁.add hq h₂
  rwa [Fintype.card_sum, Fintype.card_fin] at h

/-- **Differences.** -/
theorem _root_.GibbsDepth.HasBlock.gr_sub (hq : 2 ≤ q) {φ ψ : (Op V q)⟦X⟧} (h₁ : HasBlock d₁ w₁ a (gr τ k φ))
    (h₂ : HasBlock d₂ w₂ a' (gr τ k ψ)) :
    HasBlock (sumDepth q 2 (Fintype.card V + k + max w₁ w₂) (d₁ + d₂)) (max w₁ w₂ + 2) (a + a')
      (gr τ k (φ - ψ)) := by
  rw [Graded.gr_sub]
  have h := h₁.sub hq h₂
  rwa [Fintype.card_sum, Fintype.card_fin] at h

/-- **Powers.** -/
theorem _root_.GibbsDepth.HasBlock.gr_pow (hq : 2 ≤ q) {φ : (Op V q)⟦X⟧} (h : HasBlock d w a (gr τ k φ))
    {n m : ℕ} (hn : n ≤ 2 ^ m) : HasBlock (prodDepth w m (n * d)) (w + m) (a ^ n) (gr τ k (φ ^ n)) := by
  rw [Graded.gr_pow]
  exact h.pow hq hn

/-- **Adjoints.** The coefficientwise adjoint at the radius `τ̄`, by the reversal of the counter. -/
theorem _root_.GibbsDepth.HasBlock.gr_adj {φ : (Op V q)⟦X⟧} (h : HasBlock d w a (gr τ k φ)) :
    HasBlock (WordPhase.synthDepth q k + d + WordPhase.synthDepth q k) w a (gr (star τ) k (adj φ)) := by
  rw [Graded.gr_adj]
  exact (h.conjTranspose.circuit_mul freeDepth_rev).mul_circuit freeDepth_rev

theorem gr_X_pow_mul (d : ℕ) (φ : (Op V q)⟦X⟧) :
    gr τ k (X ^ d * φ) = τ ^ d • (extendOp (inC V k) (shift k ^ d) * gr τ k φ) := by
  rw [gr_mul, gr_pow, gr_X, smul_pow, ← map_pow, Matrix.smul_mul]

/-- **Multiplication by `t^d`.** -/
theorem _root_.GibbsDepth.HasBlock.gr_X_pow_mul (hq : 2 ≤ q) {φ : (Op V q)⟦X⟧} (h : HasBlock d w a (gr τ k φ))
    (n : ℕ) (hτ : τ ≠ 0) :
    HasBlock (WordPhase.synthDepth q (k + 1) + d + 1) (1 + w) (‖τ‖ ^ n * a) (gr τ k (X ^ n * φ)) := by
  rw [Graded.gr_X_pow_mul]
  have h1 := ((hasBlock_shift_pow (V := V) (k := k) hq n).mul h).smul (pow_ne_zero n hτ)
  rwa [one_mul, norm_pow] at h1

theorem gr_monomial (n : ℕ) (A : Op V q) :
    gr τ k (monomial n A) = if n < q ^ k then τ ^ n • (extendOp (inV V k) A *
      extendOp (inC V k) (shift k ^ n)) else 0 := by
  rw [gr]
  split_ifs with h
  · rw [sum_eq_single n]
    · rw [coeff_monomial_same]
    · intro m _ hm
      rw [coeff_monomial, if_neg hm, map_zero, Matrix.zero_mul, smul_zero]
    · exact fun h' => absurd (mem_range.mpr h) h'
  · refine sum_eq_zero fun m hm => ?_
    rw [coeff_monomial, if_neg (fun (e : m = n) => h (e ▸ mem_range.mp hm)), map_zero, Matrix.zero_mul,
      smul_zero]

/-- **A monomial** `tⁿ A`. -/
theorem _root_.GibbsDepth.HasBlock.gr_monomial (hq : 2 ≤ q) {A : Op V q} (h : HasBlock d w a A) (n : ℕ)
    (hτ : τ ≠ 0) :
    HasBlock (d + WordPhase.synthDepth q (k + 1) + 1) (w + 1) (‖τ‖ ^ n * a) (gr τ k (monomial n A)) := by
  rw [Graded.gr_monomial]
  have h0 : 0 < ‖τ‖ ^ n * a := mul_pos (pow_pos (norm_pos_iff.mpr hτ) n) h.pos
  split_ifs with hn
  · have h1 := ((h.extend (inV V k)).mul (hasBlock_shift_pow (V := V) (k := k) hq n)).smul
      (pow_ne_zero n hτ)
    rw [mul_one, norm_pow] at h1
    exact h1
  · have h1 := HasBlock.of_norm_le (V := V ⊕ Fin k) hq (supportedOn_zero (∅ : Finset (V ⊕ Fin k))) h0
      (by rw [norm_zero]; exact h0.le)
    refine h1.mono ?_ (by omega)
    rw [card_empty, zero_add]
    have : WordPhase.synthDepth q 1 ≤ WordPhase.synthDepth q (k + 1) :=
      Nat.pow_le_pow_right (by positivity) (by omega)
    omega

/-- **Power series with a margin.** If `ψ` has a graded block at the scale `a ≤ r/2` and `|cᵢ| ≤ r⁻ⁱ`
(radius of convergence `r`), then `∑_{i<n} cᵢ ψⁱ` has a graded block at the scale `2`. For the
geometric series and the inverse square root, `r = 1`. -/
theorem _root_.GibbsDepth.HasBlock.gr_powerSum (hq : 2 ≤ q) {ψ : (Op V q)⟦X⟧} (h : HasBlock d w a (gr τ k ψ))
    {r : ℝ} (hr : 0 < r) (ha : a ≤ r / 2) {c : ℕ → ℂ} (hc : ∀ i, ‖c i‖ ≤ r⁻¹ ^ i) {n kk m : ℕ}
    (hk : n ≤ 2 ^ kk) (hm : n + 2 ≤ 2 ^ m) :
    HasBlock (sumDepth q m (Fintype.card V + k + (w + kk)) (n * prodDepth w kk (n * d))) (w + kk + m) 2
      (gr τ k (∑ i ∈ range n, c i • ψ ^ i)) := by
  rw [Graded.gr_powerSum]
  have h1 := h.powerSum hq hk hm c two_pos ?_
  · rwa [Fintype.card_sum, Fintype.card_fin] at h1
  have ha0 := h.pos.le
  have hx : a * r⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hr]
    linarith
  calc ∑ i ∈ range n, ‖c i‖ * a ^ i ≤ ∑ i ∈ range n, (a * r⁻¹) ^ i :=
        sum_le_sum fun i _ => by
          rw [mul_pow, mul_comm (a ^ i)]
          exact mul_le_mul_of_nonneg_right (hc i) (pow_nonneg ha0 i)
    _ ≤ (a * r⁻¹) ^ 0 / (1 - a * r⁻¹) := by
        rw [← Nat.Ico_zero_eq_range]
        exact geom_sum_Ico_le_of_lt_one (by positivity) (by linarith)
    _ ≤ 2 := by
        rw [pow_zero, div_le_iff₀ (by linarith)]
        linarith

/-- **Power series with a margin, polynomial cost.** The constants depend only on `q`. -/
theorem gr_powerSum_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type) [Fintype V]
    [DecidableEq V] (k T : ℕ) (τ : ℂ) (a r : ℝ) (ψ : (Op V q)⟦X⟧), HasBlock T T a (gr τ k ψ) → 0 < r →
    a ≤ r / 2 → ∀ (c : ℕ → ℂ), (∀ i, ‖c i‖ ≤ r⁻¹ ^ i) → ∀ n : ℕ,
    HasBlock (C * (Fintype.card V + k + T + n + 1) ^ K) (C * (Fintype.card V + k + T + n + 1) ^ K) 2
      (gr τ k (∑ i ∈ range n, c i • ψ ^ i)) := by
  obtain ⟨C, K, key⟩ := HasBlock.powerSum_poly.{0} q hq
  refine ⟨C, K, fun V _ _ k T τ a r ψ h hr ha c hc n => ?_⟩
  rw [Graded.gr_powerSum]
  have ha0 := h.pos.le
  have hx : a * r⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hr]
    linarith
  have h1 := key (V ⊕ Fin k) T a (gr τ k ψ) h n c 2 two_pos (by
    calc ∑ i ∈ range n, ‖c i‖ * a ^ i ≤ ∑ i ∈ range n, (a * r⁻¹) ^ i :=
          sum_le_sum fun i _ => by
            rw [mul_pow, mul_comm (a ^ i)]
            exact mul_le_mul_of_nonneg_right (hc i) (pow_nonneg ha0 i)
      _ ≤ (a * r⁻¹) ^ 0 / (1 - a * r⁻¹) := by
          rw [← Nat.Ico_zero_eq_range]
          exact geom_sum_Ico_le_of_lt_one (by positivity) (by linarith)
      _ ≤ 2 := by
          rw [pow_zero, div_le_iff₀ (by linarith)]
          linarith)
  rwa [Fintype.card_sum, Fintype.card_fin] at h1

/-! ### Values at a point: the main principle -/

/-- The normalized vector of the values `r = t/τ` on the counter, restricted to the values `≥ n₀`. -/
def evalVec (r : ℂ) (n₀ : ℕ) (Z : ℝ) (a : Word (Fin k) q) : ℂ :=
  if n₀ ≤ cval k a then star (r ^ cval k a) / Z else 0

omit [NeZero q] in
theorem sum_norm_evalVec_sq (r : ℂ) (n₀ : ℕ) {Z : ℝ} (hZ : 0 < Z)
    (hZ2 : Z ^ 2 = ∑ n ∈ (range (q ^ k)).filter (n₀ ≤ ·), ‖r‖ ^ (2 * n)) :
    ∑ a : Word (Fin k) q, ‖evalVec r n₀ Z a‖ ^ 2 = 1 := by
  have e : ∀ a : Word (Fin k) q, ‖evalVec r n₀ Z a‖ ^ 2 =
      (if n₀ ≤ cval k a then ‖r‖ ^ (2 * cval k a) else 0) / Z ^ 2 := fun a => by
    rw [evalVec]
    split_ifs
    · rw [norm_div, norm_star, norm_pow, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_pow, ← pow_mul,
        mul_comm]
    · rw [norm_zero, zero_pow two_ne_zero, zero_div]
  rw [sum_congr rfl fun a _ => e a, ← sum_div, sum_words (fun n => if n₀ ≤ n then ‖r‖ ^ (2 * n) else 0),
    ← sum_filter, ← hZ2, div_self (pow_ne_zero 2 hZ.ne')]

/-- **The tail of the value at `t`.** A block of the graded operator gives a block of the part of the
value at `t` from the degrees `≥ n₀`, at the scale `Z a`, where `Z²` is the sum of `|t/τ|^(2n)` over
these degrees. -/
theorem _root_.GibbsDepth.HasBlock.evalTail {φ : (Op V q)⟦X⟧} (h : HasBlock d w a (gr τ k φ)) {t : ℂ}
    (hτ : τ ≠ 0) (n₀ : ℕ) {Z : ℝ} (hZ : 0 < Z)
    (hZ2 : Z ^ 2 = ∑ n ∈ (range (q ^ k)).filter (n₀ ≤ ·), ‖t / τ‖ ^ (2 * n)) :
    HasBlock (d + 2 * WordPhase.synthDepth q k) (k + w) (Z * a)
      (∑ n ∈ (range (q ^ k)).filter (n₀ ≤ ·), t ^ n • coeff n φ) := by
  have hu := sum_norm_evalVec_sq (k := k) (q := q) (t / τ) n₀ hZ hZ2
  have hv : ∑ b : Word (Fin k) q, ‖(Pi.single 0 1 : Word (Fin k) q → ℂ) b‖ ^ 2 = 1 := by
    rw [sum_eq_single 0 (fun b _ hb => by rw [Pi.single_eq_of_ne hb, norm_zero, zero_pow two_ne_zero])
      (by simp), Pi.single_eq_same, norm_one, one_pow]
  have h1 := h.vectorElement hu hv
  rw [Fintype.card_fin] at h1
  have e : (of fun i j => ∑ a, ∑ b, star (evalVec (t / τ) n₀ Z a) * gr τ k φ (Sum.elim i a)
      (Sum.elim j b) * (Pi.single 0 1 : Word (Fin k) q → ℂ) b : Op V q) =
      ((Z : ℂ)⁻¹) • ∑ n ∈ (range (q ^ k)).filter (n₀ ≤ ·), t ^ n • coeff n φ := by
    ext i j
    rw [of_apply, Matrix.smul_apply, Matrix.sum_apply]
    have e1 : ∀ a : Word (Fin k) q, ∑ b, star (evalVec (t / τ) n₀ Z a) * gr τ k φ (Sum.elim i a)
        (Sum.elim j b) * (Pi.single 0 1 : Word (Fin k) q → ℂ) b =
        (Z : ℂ)⁻¹ * (if n₀ ≤ cval k a then t ^ cval k a * coeff (cval k a) φ i j else 0) := fun a => by
      rw [sum_eq_single 0 (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero]) (by simp),
        Pi.single_eq_same, mul_one, gr_apply_zero, evalVec]
      split_ifs with h0
      · rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, div_pow]
        field_simp
      · rw [star_zero, zero_mul, mul_zero]
    rw [sum_congr rfl fun a _ => e1 a, ← mul_sum, smul_eq_mul]
    congr 1
    rw [sum_words (fun n => if n₀ ≤ n then t ^ n * coeff n φ i j else 0), ← sum_filter]
    refine sum_congr rfl fun n _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
  rw [e] at h1
  have h2 := h1.smul_pos hZ
  rwa [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hZ.ne'), one_smul] at h2

theorem filter_le_range (N n₀ : ℕ) : (range N).filter (n₀ ≤ ·) = Ico n₀ N := by
  ext n
  simp only [mem_filter, mem_range, mem_Ico]
  omega

/-- The squared norm of the tail vector at a point inside half the radius. -/
theorem tail_sum_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (N n₀ : ℕ) :
    ∑ n ∈ (range N).filter (n₀ ≤ ·), x ^ (2 * n) ≤ 4 / 3 * x ^ (2 * n₀) := by
  rw [filter_le_range]
  have h1 : ∀ n, x ^ (2 * n) = (x ^ 2) ^ n := fun n => by rw [pow_mul]
  simp only [h1]
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
  refine (geom_sum_Ico_le_of_lt_one (sq_nonneg x) (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have := pow_nonneg (sq_nonneg x) n₀
  nlinarith

/-- **The value at a point** `t` with `|t| ≤ |τ|/2`. -/
theorem _root_.GibbsDepth.HasBlock.evalT (hq : 2 ≤ q) {φ : (Op V q)⟦X⟧} (h : HasBlock d w a (gr τ k φ))
    (hτ : τ ≠ 0) {t : ℂ} (ht : ‖t‖ ≤ ‖τ‖ / 2) :
    HasBlock (d + 2 * WordPhase.synthDepth q k + 1) (k + w + 1) (2 * a) (Graded.evalT t (q ^ k) φ) := by
  have hr : ‖t / τ‖ ≤ 1 / 2 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hτ)]
    linarith
  set S := ∑ n ∈ (range (q ^ k)).filter (0 ≤ ·), ‖t / τ‖ ^ (2 * n) with hS
  have hS1 : 1 ≤ S := by
    rw [hS]
    have h0 : (0 : ℕ) ∈ (range (q ^ k)).filter (0 ≤ ·) := by
      simp [pow_pos (NeZero.pos q) k]
    refine le_trans ?_ (single_le_sum (fun n _ => pow_nonneg (norm_nonneg _) _) h0)
    simp
  have hS4 : S ≤ 4 := (tail_sum_le (norm_nonneg _) hr _ 0).trans (by simp; norm_num)
  have hZ : 0 < Real.sqrt S := Real.sqrt_pos.mpr (by linarith)
  have h1 := h.evalTail (t := t) hτ 0 hZ (Real.sq_sqrt (show (0 : ℝ) ≤ S by linarith))
  have e : ∑ n ∈ (range (q ^ k)).filter (0 ≤ ·), t ^ n • coeff n φ = Graded.evalT t (q ^ k) φ := by
    rw [Graded.evalT, filter_true_of_mem fun n _ => Nat.zero_le n]
  rw [e] at h1
  refine h1.mono_scale hq (mul_le_mul_of_nonneg_right ?_ h.pos.le)
  calc Real.sqrt S ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hS4
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-- **The main principle.** If two series agree below the degree `n₀` and have graded blocks at
the scales `a` and `a'`, then at every point `0 < |t| ≤ |τ|/2` the difference of their values has a
block at the scale `2 (a + a') (|t|/|τ|)^n₀`. -/
theorem _root_.GibbsDepth.HasBlock.evalT_sub (hq : 2 ≤ q) {φ ψ : (Op V q)⟦X⟧}
    (h₁ : HasBlock d w a (gr τ k φ)) (h₂ : HasBlock d w a' (gr τ k ψ)) {n₀ : ℕ}
    (heq : ∀ n < n₀, coeff n φ = coeff n ψ) {t : ℂ} (ht : ‖t‖ ≤ ‖τ‖ / 2) (ht0 : t ≠ 0) :
    HasBlock (sumDepth q 2 (Fintype.card V + k + w) (2 * d) + 2 * WordPhase.synthDepth q k + 1)
      (k + w + 3) (2 * (a + a') * (‖t‖ / ‖τ‖) ^ n₀)
      (Graded.evalT t (q ^ k) φ - Graded.evalT t (q ^ k) ψ) := by
  have hτ : τ ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_div] at ht
    exact ht0 (norm_le_zero_iff.mp ht)
  have hτn : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
  have hr : ‖t / τ‖ ≤ 1 / 2 := by
    rw [norm_div, div_le_iff₀ hτn]
    linarith
  have hr0 : 0 < ‖t / τ‖ := norm_pos_iff.mpr (div_ne_zero ht0 hτ)
  have hα : 0 < 2 * (a + a') * (‖t‖ / ‖τ‖) ^ n₀ :=
    mul_pos (mul_pos two_pos (add_pos h₁.pos h₂.pos)) (pow_pos (div_pos (norm_pos_iff.mpr ht0) hτn) _)
  have hd := h₁.sub hq h₂
  rw [← gr_sub, Fintype.card_sum, Fintype.card_fin, max_self] at hd
  have htarget : Graded.evalT t (q ^ k) φ - Graded.evalT t (q ^ k) ψ =
      ∑ n ∈ (range (q ^ k)).filter (n₀ ≤ ·), t ^ n • coeff n (φ - ψ) := by
    rw [Graded.evalT_sub, Graded.evalT, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs with h
    · rfl
    · rw [map_sub, heq n (by omega), sub_self, smul_zero]
  set S := ∑ n ∈ (range (q ^ k)).filter (n₀ ≤ ·), ‖t / τ‖ ^ (2 * n) with hS
  rcases (sum_nonneg fun n _ => pow_nonneg (norm_nonneg (t / τ)) (2 * n) :
      (0 : ℝ) ≤ S).eq_or_lt with hS0 | hS0
  · -- no degree at least `n₀`: the difference vanishes
    have hempty : (range (q ^ k)).filter (n₀ ≤ ·) = ∅ := by
      by_contra hne
      obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h1 := single_le_sum (fun n _ => pow_nonneg (norm_nonneg (t / τ)) (2 * n)) hn
      linarith [hS, hS0, h1, pow_pos hr0 (2 * n)]
    rw [htarget, hempty, sum_empty]
    have h0 := HasBlock.of_norm_le hq (supportedOn_zero (∅ : Finset V)) hα (by rw [norm_zero]; exact hα.le)
    refine h0.mono ?_ (by omega)
    rw [card_empty, zero_add]
    have : WordPhase.synthDepth q 1 ≤ WordPhase.synthDepth q 2 :=
      Nat.pow_le_pow_right (by positivity) (by omega)
    unfold sumDepth
    omega
  · have hZ : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS0
    have h1 := hd.evalTail (t := t) hτ n₀ hZ (Real.sq_sqrt hS0.le)
    rw [← htarget] at h1
    have hZle : Real.sqrt S ≤ 2 * (‖t‖ / ‖τ‖) ^ n₀ := by
      have h2 := tail_sum_le (norm_nonneg (t / τ)) hr (q ^ k) n₀
      rw [← hS] at h2
      have h3 : S ≤ (2 * ‖t / τ‖ ^ n₀) ^ 2 := by
        have : ‖t / τ‖ ^ (2 * n₀) = (‖t / τ‖ ^ n₀) ^ 2 := by rw [← pow_mul, mul_comm]
        nlinarith [pow_nonneg (norm_nonneg (t / τ)) n₀]
      rw [← norm_div]
      calc Real.sqrt S ≤ Real.sqrt ((2 * ‖t / τ‖ ^ n₀) ^ 2) := Real.sqrt_le_sqrt h3
        _ = 2 * ‖t / τ‖ ^ n₀ := Real.sqrt_sq (by positivity)
    have h4 := h1.mono_scale hq (α' := 2 * (a + a') * (‖t‖ / ‖τ‖) ^ n₀) (by
      have := mul_le_mul_of_nonneg_right hZle (add_pos h₁.pos h₂.pos).le
      linarith)
    refine h4.mono (le_of_eq ?_) (by omega)
    rw [two_mul d]

/-! ### Values on a circle -/

/-- Discrete Fourier orthogonality on the circle of radius `|ρ|`. -/
theorem sum_roots_pow {D : ℕ} (hD : 0 < D) {ρ : ℂ} (hρ : ρ ≠ 0) {n m : ℕ} (hn : n < D) (hm : m < D) :
    ∑ j ∈ range D, (ρ * Complex.exp (2 * Real.pi * Complex.I * j / D)) ^ n *
      ((ρ * Complex.exp (2 * Real.pi * Complex.I * j / D))⁻¹) ^ m = if n = m then (D : ℂ) else 0 := by
  set ω := Complex.exp (2 * Real.pi * Complex.I / D) with hω
  have hprim : IsPrimitiveRoot ω D := Complex.isPrimitiveRoot_exp D hD.ne'
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have e : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * j / D) = ω ^ j := fun j => by
    rw [hω, ← Complex.exp_nat_mul]
    congr 1
    ring
  have e2 : ∀ j : ℕ, (ρ * ω ^ j) ^ n * ((ρ * ω ^ j)⁻¹) ^ m =
      ρ ^ n * ρ⁻¹ ^ m * (ω ^ n * (ω ^ m)⁻¹) ^ j := fun j => by
    rw [mul_inv, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      ← pow_mul, mul_comm j n, mul_comm j m]
    ring
  simp_rw [e, e2, ← mul_sum]
  split_ifs with h
  · subst h
    rw [mul_inv_cancel₀ (pow_ne_zero _ hω0)]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [← mul_pow, mul_inv_cancel₀ hρ, one_pow, one_mul]
  · have hz : ω ^ n * (ω ^ m)⁻¹ ≠ 1 := by
      intro h'
      rw [mul_inv_eq_one₀ (pow_ne_zero _ hω0)] at h'
      exact h (hprim.pow_inj hn hm h')
    have hzD : (ω ^ n * (ω ^ m)⁻¹) ^ D = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm n D, mul_comm m D, pow_mul, pow_mul,
        hprim.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    rw [geom_sum_eq hz, hzD, sub_self, zero_div, mul_zero]

theorem norm_circle_point (ρ : ℝ) (hρ : 0 ≤ ρ) (D j : ℕ) :
    ‖(ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j / D)‖ = ρ := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hρ]
  simp

/-- **The main principle at points of a circle.** Let `P` be a polynomial of degree below `D` with
values in `Op V q` that vanishes to the order `n₀` at zero. If its values at the `D` points
`ρ ωʲ` (`ω = e^{2πi/D}`) have blocks at the scale `s`, then its value at `1` has a block at the scale
`2 s ρ^(-n₀)`, for `ρ ≥ 2`. -/
theorem hasBlock_of_vanishing (hq : 2 ≤ q) {D n₀ m : ℕ} (hD : 0 < D) (hm : D + 2 ≤ 2 ^ m)
    {P : ℕ → Op V q} (hP : ∀ n < n₀, P n = 0) {ρ s : ℝ} (hρ : 2 ≤ ρ) (hs : 0 < s)
    {d' : ℕ} (h : ∀ j < D, HasBlock d' w s
      (∑ n ∈ range D, (((ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j / D)) ^ n) • P n)) :
    HasBlock (sumDepth q m (Fintype.card V + w) (D * d')) (w + m) (2 * s * ρ⁻¹ ^ n₀)
      (∑ n ∈ range D, P n) := by
  set ζ : ℕ → ℂ := fun j => (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j / D) with hζ
  set c : Fin D → ℂ := fun j => (D : ℂ)⁻¹ * ∑ m' ∈ Ico n₀ D, ((ζ j)⁻¹) ^ m' with hc
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hρi : 0 < ρ⁻¹ := inv_pos.mpr (by linarith)
  have hρi2 : ρ⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hρ
  have hB := HasBlock.sum hq (ι := Fin D) (B := fun j => ∑ n ∈ range D, (ζ j) ^ n • P n)
    (D := fun _ => d') (β := fun _ => s) (fun j => h j j.2) (c := c) (α := 2 * s * ρ⁻¹ ^ n₀)
    (by positivity) ?_ (by rw [Fintype.card_fin]; exact hm)
  · rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hB
    convert hB using 1
    have e1 : ∀ n ∈ range D, ∑ j : Fin D, c j * ζ j ^ n = if n₀ ≤ n then 1 else 0 := fun n hn => by
      have hn' := mem_range.mp hn
      have e3 : ∀ j : Fin D, c j * ζ j ^ n = (D : ℂ)⁻¹ * ∑ m' ∈ Ico n₀ D, ζ j ^ n * ((ζ j)⁻¹) ^ m' :=
        fun j => by rw [hc, mul_assoc, sum_mul]; simp only [mul_comm]
      rw [sum_congr rfl fun j _ => e3 j, ← mul_sum, sum_comm]
      have e4 : ∀ y ∈ Ico n₀ D, ∑ x : Fin D, ζ x ^ n * (ζ x)⁻¹ ^ y = if n = y then (D : ℂ) else 0 :=
        fun y hy => by
          rw [Fin.sum_univ_eq_sum_range (fun j => ζ j ^ n * (ζ j)⁻¹ ^ y) D]
          exact sum_roots_pow hD hρ0 hn' (mem_Ico.mp hy).2
      rw [sum_congr rfl e4, sum_ite_eq]
      by_cases h1 : n₀ ≤ n
      · rw [if_pos (mem_Ico.mpr ⟨h1, hn'⟩), if_pos h1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hD.ne')]
      · rw [if_neg (fun h2 => h1 (mem_Ico.mp h2).1), if_neg h1, mul_zero]
    rw [eq_comm]
    calc ∑ j : Fin D, c j • ∑ n ∈ range D, ζ j ^ n • P n =
          ∑ n ∈ range D, (∑ j : Fin D, c j * ζ j ^ n) • P n := by
          simp_rw [smul_sum, smul_smul]
          rw [sum_comm]
          simp_rw [sum_smul]
      _ = ∑ n ∈ range D, P n := by
          refine sum_congr rfl fun n hn => ?_
          rw [e1 n hn]
          split_ifs with h1
          · rw [one_smul]
          · rw [zero_smul, hP n (by omega)]
  · have hcn : ∀ j : Fin D, ‖c j‖ ≤ (D : ℝ)⁻¹ * (2 * ρ⁻¹ ^ n₀) := fun j => by
      rw [hc]
      dsimp only
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_sum_le _ _).trans ?_
      have e5 : ∀ m' ∈ Ico n₀ D, ‖(ζ j)⁻¹ ^ m'‖ = ρ⁻¹ ^ m' := fun m' _ => by
        rw [norm_pow, norm_inv, hζ]
        dsimp only
        rw [norm_circle_point ρ (by linarith)]
      rw [sum_congr rfl e5]
      refine (geom_sum_Ico_le_of_lt_one hρi.le (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      have := pow_pos hρi n₀
      nlinarith [mul_nonneg this.le (by linarith : (0:ℝ) ≤ 1 - 2 * ρ⁻¹)]
    have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    calc ∑ i : Fin D, ‖c i‖ * s ≤ ∑ i : Fin D, (D : ℝ)⁻¹ * (2 * ρ⁻¹ ^ n₀) * s :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcn i) hs.le
      _ = 2 * s * ρ⁻¹ ^ n₀ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

end Blocks

end Graded
end GibbsDepth
