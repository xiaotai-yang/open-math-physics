import GibbsDepth.ScaleForm
import GibbsDepth.GramMatch

/-!
# Tools for the local replacement (Section 18.5)

The local replacement compares two families of columns on a patch. A column is a vector `φ` on the
spins of the input region `I`, tensored with a vector `y` on the spins outside `I` (`col`). Tested
against an operator `A` on all spins, the outside vectors leave the operator `sand y y' A` on `I`.
The Gram matrices of the column families are compared through these forms.

* `norm_le_of_form`: an operator norm bound from a bound on the sesquilinear form.
* `sand`: the operator on `I` left by two outside vectors; `form_sand`, `norm_sand_le`,
  `supportedOn_sand`, `trace_sand` (the partial trace of Section 17).
* `cols`: the matrix of the columns `φ λ ⊗ e_o`; `form_cols` and `cols_mul_cols`.
* `exists_factor`: Lemma 23 for the two families, with the factors supported on a patch `P`.
* `hides_form`, `gram_fiber`, `gram_fewBody`: the Gram forms of combinations of hiding columns
  against a few-body operator, Eqs. (423) and (464).
* `average_seed_eq`: `k`-wise independence of the labels of Lemma 28; `average_seed_sub_le`: the
  tail of a product of one-site factors close to one (Lemma 30).
* `dual`: the tensor product of the dual functionals of Eq. (440); `trace_eq_sum_dual`.
* `dual_omega`: the coordinates of the matrices `Ω z` of Lemma 26 in the old product basis.
* `approx_replacement`, `approx_code`: the comparisons (477)-(480) of Lemma 31.
* `average_columns`, `coords_average`: why averaging is exact, Eq. (481).
* `eventually_rnums`: the numerical facts for large `X`.
* `mean_labelled`, `exists_factor_codes`: the conversion of a product input.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

namespace GibbsDepth
namespace LocalReplacement

/-! ### Norms from sesquilinear forms -/

section Basic
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem norm_form_le (A : Matrix m n ℂ) (y : m → ℂ) (y' : n → ℂ) :
    ‖star y ⬝ᵥ (A *ᵥ y')‖ ≤ ‖A‖ * vnorm y * vnorm y' := by
  calc ‖star y ⬝ᵥ (A *ᵥ y')‖ ≤ vnorm y * vnorm (A *ᵥ y') := abs_inner_le y (A *ᵥ y')
    _ ≤ vnorm y * (‖A‖ * vnorm y') :=
        mul_le_mul_of_nonneg_left (vnorm_mulVec_le A y') (vnorm_nonneg _)
    _ = _ := by ring

omit [DecidableEq m] in
theorem norm_le_of_vnorm {A : Matrix m n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, vnorm (A *ᵥ v) ≤ c * vnorm v) : ‖A‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun v => h v.ofLp

/-- An operator norm bound from a bound on the sesquilinear form. -/
theorem norm_le_of_form {A : Matrix m n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y y', ‖star y ⬝ᵥ (A *ᵥ y')‖ ≤ c * vnorm y * vnorm y') : ‖A‖ ≤ c := by
  refine norm_le_of_vnorm hc fun v => ?_
  have h1 := h (A *ᵥ v) v
  rw [star_dotProduct_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
  rcases (vnorm_nonneg (A *ᵥ v)).eq_or_lt with h2 | h2
  · rw [← h2]
    exact mul_nonneg hc (vnorm_nonneg _)
  · nlinarith

/-- `‖L† L - 1‖ ≤ 1/2` gives the bounds of Lemma 23. -/
theorem gramBounds_of_norm {L : Matrix n m ℂ} (h : ‖Lᴴ * L - 1‖ ≤ 1 / 2) : GramBounds L := by
  intro v
  have h1 := abs_quad_le (Lᴴ * L - 1) v
  rw [quad_sub, quad_gram, quad_one] at h1
  have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg (vnorm v))
  have h3 := abs_le.mp (h1.trans h2)
  constructor <;> nlinarith [sq_nonneg (vnorm v)]

omit [DecidableEq m] [DecidableEq n] in
theorem form_conj {n' : Type*} [Fintype n'] (E : Matrix m n ℂ) (A : Matrix m m ℂ)
    (E' : Matrix m n' ℂ) (Y : n → ℂ) (Y' : n' → ℂ) :
    star Y ⬝ᵥ ((Eᴴ * A * E') *ᵥ Y') = star (E *ᵥ Y) ⬝ᵥ (A *ᵥ (E' *ᵥ Y')) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, star_mulVec, dotProduct_mulVec]

end Basic

/-! ### Vectors on a product index -/

section Blocks
variable {Λ O : Type*} [Fintype Λ] [Fintype O]

/-- The block of `Y` at the index `λ`. -/
def blk (Y : Λ × O → ℂ) (lam : Λ) : O → ℂ := fun o => Y (lam, o)

theorem vnorm_sq_blk (Y : Λ × O → ℂ) : vnorm Y ^ 2 = ∑ lam, vnorm (blk Y lam) ^ 2 := by
  rw [vnorm_sq, Fintype.sum_prod_type]
  exact sum_congr rfl fun lam _ => by rw [vnorm_sq]; rfl

theorem vnorm_blk_le (Y : Λ × O → ℂ) (lam : Λ) : vnorm (blk Y lam) ≤ vnorm Y := by
  have h1 := vnorm_sq_blk Y
  have h2 : vnorm (blk Y lam) ^ 2 ≤ vnorm Y ^ 2 := by
    rw [h1]
    exact single_le_sum (fun l _ => sq_nonneg (vnorm (blk Y l))) (mem_univ lam)
  exact (pow_le_pow_iff_left₀ (vnorm_nonneg _) (vnorm_nonneg _) two_ne_zero).mp h2

/-- Cauchy-Schwarz for the blocks. -/
theorem sum_vnorm_blk_mul_le (Y Y' : Λ × O → ℂ) :
    ∑ lam, vnorm (blk Y lam) * vnorm (blk Y' lam) ≤ vnorm Y * vnorm Y' := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun lam => vnorm (blk Y lam))
    fun lam => vnorm (blk Y' lam)
  rw [← vnorm_sq_blk, ← vnorm_sq_blk, Real.sqrt_sq (vnorm_nonneg _),
    Real.sqrt_sq (vnorm_nonneg _)] at h
  exact h

end Blocks

/-! ### Columns and the forms they leave on `I` -/

section Columns
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (I : Finset V)

/-- Words on the spins outside `I`. -/
abbrev Out (I : Finset V) (q : ℕ) := (Iᶜ : Finset V) → Fin q

theorem sum_word_split {M : Type*} [AddCommMonoid M] (f : Word V q → M) :
    ∑ w, f w = ∑ i : I → Fin q, ∑ o : Out I q, f (split I (i, o)) := by
  rw [← (split I).sum_comp, Fintype.sum_prod_type]

/-- The column `φ ⊗ y`. -/
def col (φ : Word I q → ℂ) (y : Out I q → ℂ) : Word V q → ℂ :=
  fun w => φ (I.restrict w) * y ((Iᶜ : Finset V).restrict w)

@[simp] theorem col_split (φ : Word I q → ℂ) (y : Out I q → ℂ) (i : I → Fin q) (o : Out I q) :
    col I φ y (split I (i, o)) = φ i * y o := by
  simp [col]

theorem vnorm_col (φ : Word I q → ℂ) (y : Out I q → ℂ) :
    vnorm (col I φ y) = vnorm φ * vnorm y := by
  have h : vnorm (col I φ y) ^ 2 = (vnorm φ * vnorm y) ^ 2 := by
    rw [mul_pow, vnorm_sq, vnorm_sq, vnorm_sq, sum_word_split I, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun o _ => by rw [col_split, norm_mul, mul_pow]
  exact (pow_left_inj₀ (vnorm_nonneg _) (mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _))
    two_ne_zero).mp h

/-- The operator on `I` left by testing `A` with the outside vectors `y` and `y'`. -/
def sand (y y' : Out I q → ℂ) : Op V q →ₗ[ℂ] Op I q where
  toFun A := of fun i i' => ∑ o, ∑ o', star (y o) * A (split I (i, o)) (split I (i', o')) * y' o'
  map_add' A B := by
    ext i i'
    simp only [of_apply, Matrix.add_apply, mul_add, add_mul, sum_add_distrib]
  map_smul' c A := by
    ext i i'
    simp only [of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun o _ => sum_congr rfl fun o' _ => by ring

theorem sand_apply (y y' : Out I q → ℂ) (A : Op V q) (i i' : I → Fin q) :
    sand I y y' A i i' =
      ∑ o, ∑ o', star (y o) * A (split I (i, o)) (split I (i', o')) * y' o' := rfl

theorem mulVec_col_split (A : Op V q) (ψ : Word I q → ℂ) (y' : Out I q → ℂ) (i : I → Fin q)
    (o : Out I q) : (A *ᵥ col I ψ y') (split I (i, o)) =
      ∑ i', ∑ o', A (split I (i, o)) (split I (i', o')) * (ψ i' * y' o') := by
  rw [mulVec, dotProduct, sum_word_split I]
  simp only [col_split]

/-- The form of `sand` is the form of `A` between two columns. -/
theorem form_sand (y y' : Out I q → ℂ) (A : Op V q) (φ ψ : Word I q → ℂ) :
    star φ ⬝ᵥ (sand I y y' A *ᵥ ψ) = star (col I φ y) ⬝ᵥ (A *ᵥ col I ψ y') := by
  have h1 : star (col I φ y) ⬝ᵥ (A *ᵥ col I ψ y') = ∑ i, ∑ o, star (φ i * y o) *
      ∑ i', ∑ o', A (split I (i, o)) (split I (i', o')) * (ψ i' * y' o') := by
    rw [dotProduct, sum_word_split I (fun w => star (col I φ y) w * (A *ᵥ col I ψ y') w)]
    simp only [Pi.star_apply, col_split, mulVec_col_split]
  rw [h1, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  simp only [mulVec, dotProduct, sand_apply, Pi.star_apply, star_mul', sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => sum_congr rfl fun i' _ => sum_congr rfl fun o' _ => ?_
  ring

theorem norm_sand_le (y y' : Out I q → ℂ) (A : Op V q) :
    ‖sand I y y' A‖ ≤ ‖A‖ * vnorm y * vnorm y' := by
  refine norm_le_of_form (mul_nonneg (mul_nonneg (norm_nonneg _) (vnorm_nonneg _))
    (vnorm_nonneg _)) fun φ ψ => ?_
  rw [form_sand]
  refine (norm_form_le _ _ _).trans_eq ?_
  rw [vnorm_col, vnorm_col]
  ring

theorem split_apply_of_mem {i : I → Fin q} {o : Out I q} {x : V} (h : x ∈ I) :
    split I (i, o) x = i ⟨x, h⟩ := split_apply_mem h

theorem split_apply_of_notMem {i : I → Fin q} {o : Out I q} {x : V} (h : x ∉ I) :
    split I (i, o) x = o ⟨x, mem_compl.mpr h⟩ := split_apply_notMem h

/-- The operator `sand y y' A` lives on the part of the support of `A` inside `I`. -/
theorem supportedOn_sand {R : Finset V} {A : Op V q} (hA : SupportedOn R A) (y y' : Out I q → ℂ) :
    SupportedOn (R.subtype (· ∈ I)) (sand I y y' A) where
  zero i j hij := by
    rw [AgreeOff] at hij
    push Not at hij
    obtain ⟨x, hx, hne⟩ := hij
    rw [mem_subtype] at hx
    refine sum_eq_zero fun o _ => sum_eq_zero fun o' _ => ?_
    rw [hA.zero _ _ fun h => hne ?_, mul_zero, zero_mul]
    have := h x hx
    rwa [split_apply_of_mem I x.2, split_apply_of_mem I x.2] at this
  same i j i' j' hij hij' hi hj := by
    refine sum_congr rfl fun o _ => sum_congr rfl fun o' _ => ?_
    congr 2
    have hiff : AgreeOff R (split I (i, o)) (split I (j, o')) ↔
        AgreeOff R (split I (i', o)) (split I (j', o')) := by
      refine forall₂_congr fun x hx => ?_
      by_cases hxI : x ∈ I
      · rw [split_apply_of_mem I hxI, split_apply_of_mem I hxI, split_apply_of_mem I hxI,
          split_apply_of_mem I hxI]
        have h1 : (⟨x, hxI⟩ : I) ∉ R.subtype (· ∈ I) := by rw [mem_subtype]; exact hx
        rw [hij _ h1, hij' _ h1]
        exact iff_of_true rfl rfl
      · rw [split_apply_of_notMem I hxI, split_apply_of_notMem I hxI, split_apply_of_notMem I hxI,
          split_apply_of_notMem I hxI]
    have hon : ∀ (a b : I → Fin q) (c : Out I q), AgreeOn (R.subtype (· ∈ I)) a b →
        AgreeOn R (split I (a, c)) (split I (b, c)) := fun a b c hab x hx => by
      by_cases hxI : x ∈ I
      · rw [split_apply_of_mem I hxI, split_apply_of_mem I hxI]
        exact hab _ (by rw [mem_subtype]; exact hx)
      · rw [split_apply_of_notMem I hxI, split_apply_of_notMem I hxI]
    by_cases h1 : AgreeOff R (split I (i, o)) (split I (j, o'))
    · exact hA.same _ _ _ _ h1 (hiff.mp h1) (hon i i' o hi) (hon j j' o' hj)
    · rw [hA.zero _ _ h1, hA.zero _ _ fun h2 => h1 (hiff.mpr h2)]

theorem split_inj {a b : I → Fin q} {c d : Out I q} :
    split I (a, c) = split I (b, d) ↔ a = b ∧ c = d := by
  rw [(split I).injective.eq_iff, Prod.mk.injEq]

theorem sand_one (y y' : Out I q → ℂ) : sand I y y' 1 = (star y ⬝ᵥ y') • (1 : Op I q) := by
  ext i i'
  rw [sand_apply, Matrix.smul_apply, smul_eq_mul]
  have h : ∀ o o' : Out I q, (1 : Op V q) (split I (i, o)) (split I (i', o')) =
      if i = i' ∧ o = o' then 1 else 0 := fun o o' => by
    rw [one_apply]; exact if_congr (split_inj I) rfl rfl
  simp only [h]
  by_cases hii : i = i'
  · subst hii
    simp only [true_and, one_apply_eq, mul_one, dotProduct, Pi.star_apply, mul_ite, mul_zero,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  · simp [hii]

/-- An operator supported on `I` passes through the outside vectors. -/
theorem sand_mul_left {Ω : Op V q} (hΩ : SupportedOn I Ω) (y y' : Out I q → ℂ) (A : Op V q) :
    sand I y y' (Ω * A) = restrict I Ω * sand I y y' A := by
  have h1 : ∀ (i i' : I → Fin q) (o o' : Out I q), (Ω * A) (split I (i, o)) (split I (i', o')) =
      ∑ w, restrict I Ω i w * A (split I (w, o)) (split I (i', o')) := fun i i' o o' => by
    conv_lhs => rw [← embed_restrict hΩ]
    rw [embed_mul_apply, restrict_split]
    simp only [updateFinset_split]
  ext i i'
  rw [mul_apply, sand_apply]
  simp only [h1, sand_apply, mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun o' _ => ?_
  ring

/-- The indicator of one word. -/
def ind (i₀ : I → Fin q) : Word I q → ℂ := fun i => if i = i₀ then 1 else 0

omit [Fintype V] in
theorem vnorm_ind (i₀ : I → Fin q) : vnorm (ind I i₀) = 1 := by
  have h : vnorm (ind I i₀) ^ 2 = 1 ^ 2 := by
    rw [vnorm_sq, sum_eq_single i₀ (fun b _ hb => by simp [ind, hb]) (by simp)]
    simp [ind]
  exact (pow_left_inj₀ (vnorm_nonneg _) zero_le_one two_ne_zero).mp h

theorem form_col (φ ψ : Word I q → ℂ) (y y' : Out I q → ℂ) (A : Op V q) :
    star (col I φ y) ⬝ᵥ (A *ᵥ col I ψ y') = ∑ i, ∑ o, ∑ i', ∑ o',
      star (φ i) * star (y o) * A (split I (i, o)) (split I (i', o')) * ψ i' * y' o' := by
  rw [dotProduct, sum_word_split I (fun w => star (col I φ y) w * (A *ᵥ col I ψ y') w)]
  simp only [Pi.star_apply, col_split, mulVec_col_split, mul_sum, star_mul']
  refine sum_congr rfl fun i _ => sum_congr rfl fun o _ => sum_congr rfl fun i' _ =>
    sum_congr rfl fun o' _ => by ring

/-- **The partial trace of Section 17.** The trace of `sand y y' B` is the form of `Tr_I B` between
the outside vectors. -/
theorem trace_sand [NeZero q] (i₀ : I → Fin q) (y y' : Out I q → ℂ) (B : Op V q) :
    trace (sand I y y' B) =
      star (col I (ind I i₀) y) ⬝ᵥ (Transport.ptrace I B *ᵥ col I (ind I i₀) y') := by
  have hq : (q : ℂ) ^ #I ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have h1 : ∀ o o' : Out I q, Transport.ptrace I B (split I (i₀, o)) (split I (i₀, o')) =
      ∑ x : I → Fin q, B (split I (x, o)) (split I (x, o')) := fun o o' => by
    rw [Transport.ptrace_apply, Matrix.smul_apply, expect_apply, if_pos (agreeOn_split.mpr rfl),
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    simp only [updateFinset_split]
  rw [form_col, sum_eq_single i₀ (fun b _ hb => sum_eq_zero fun o _ => sum_eq_zero fun i' _ =>
    sum_eq_zero fun o' _ => by simp [ind, hb]) (by simp)]
  have h2 : ∀ o, ∑ i', ∑ o', star (ind I i₀ i₀) * star (y o) *
      Transport.ptrace I B (split I (i₀, o)) (split I (i', o')) * ind I i₀ i' * y' o' =
      ∑ o', star (y o) * Transport.ptrace I B (split I (i₀, o)) (split I (i₀, o')) * y' o' :=
    fun o => by
      rw [sum_eq_single i₀ (fun b _ hb => sum_eq_zero fun o' _ => by simp [ind, hb]) (by simp)]
      simp [ind]
  rw [sum_congr rfl fun o _ => h2 o]
  simp only [h1, trace, diag_apply, sand_apply, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm]

/-! ### Families of columns -/

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The matrix of the columns `φ λ ⊗ e_o` for `λ ∈ Λ` and words `o` outside `I`. -/
def cols (φ : Λ → Word I q → ℂ) : Matrix (Word V q) (Λ × Out I q) ℂ :=
  of fun w p => φ p.1 (I.restrict w) * if (Iᶜ : Finset V).restrict w = p.2 then 1 else 0

omit [DecidableEq Λ] in
theorem cols_mulVec (φ : Λ → Word I q → ℂ) (Y : Λ × Out I q → ℂ) :
    cols I φ *ᵥ Y = ∑ lam, col I (φ lam) (blk Y lam) := by
  ext w
  simp only [mulVec, dotProduct, cols, of_apply, Fintype.sum_prod_type, Finset.sum_apply, col, blk]
  refine sum_congr rfl fun lam _ => ?_
  rw [sum_eq_single ((Iᶜ : Finset V).restrict w) (fun b _ hb => by rw [if_neg (Ne.symm hb)]; ring)
    (by simp), if_pos rfl, mul_one]

omit [DecidableEq Λ] in
/-- The form of the Gram matrix of two column families. -/
theorem form_cols (φ ψ : Λ → Word I q → ℂ) (A : Op V q) (Y Y' : Λ × Out I q → ℂ) :
    star Y ⬝ᵥ (((cols I φ)ᴴ * A * cols I ψ) *ᵥ Y') =
      ∑ lam, ∑ lam', star (φ lam) ⬝ᵥ (sand I (blk Y lam) (blk Y' lam') A *ᵥ ψ lam') := by
  rw [form_conj, cols_mulVec, cols_mulVec, mulVec_sum, star_sum, sum_dotProduct]
  refine sum_congr rfl fun lam _ => ?_
  rw [dotProduct_sum]
  exact sum_congr rfl fun lam' _ => (form_sand I _ _ A _ _).symm

theorem cols_mul_cols (φ : Λ → Word I q → ℂ) (ω₀ : Matrix (Out I q) (Out I q) ℂ) :
    cols I φ * ((1 : Matrix Λ Λ ℂ) ⊗ₖ ω₀) * (cols I φ)ᴴ =
      embed I (∑ lam, vecMulVec (φ lam) (star (φ lam))) * embed (Iᶜ) ω₀ := by
  ext w w'
  obtain ⟨⟨i, o⟩, rfl⟩ := (split I).surjective w
  obtain ⟨⟨i', o'⟩, rfl⟩ := (split I).surjective w'
  have h1 : ∀ x : I → Fin q, embed (Iᶜ) ω₀ (split I (x, o)) (split I (i', o')) =
      if x = i' then ω₀ o o' else 0 := fun x => by
    rw [embed_apply]
    exact if_congr (agreeOff_compl.trans agreeOn_split)
      (by rw [restrict_compl_split, restrict_compl_split]) rfl
  rw [embed_mul_apply, restrict_split]
  simp only [updateFinset_split, h1, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  have h2 : ∀ (a : Λ × Out I q) (j : I → Fin q) (c : Out I q), star (cols I φ (split I (j, c)) a) =
      if c = a.2 then star (φ a.1 j) else 0 := fun a j c => by
    simp only [cols, of_apply, restrict_split, restrict_compl_split]
    split_ifs <;> simp
  simp only [mul_apply, conjTranspose_apply, h2]
  simp only [cols, of_apply, kroneckerMap_apply, restrict_split, restrict_compl_split,
    Fintype.sum_prod_type, Matrix.sum_apply, vecMulVec_apply, one_apply]
  simp only [ite_mul, zero_mul, one_mul, mul_ite, mul_zero, mul_one, sum_ite_eq, mem_univ, if_true,
    sum_mul]
  refine sum_congr rfl fun lam _ => ?_
  rw [sum_eq_single lam (fun b _ hb => sum_eq_zero fun c _ => if_neg hb) (by simp),
    sum_eq_single o (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp only [if_true, Pi.star_apply]
  ring

/-- Conjugating the input through a factorization `G V = B W G' U` of the columns. -/
theorem conj_eq_of_factor {G G' B W : Op V q} {φ ψ : Λ → Word I q → ℂ}
    (h : G * cols I φ = B * W * (G' * cols I ψ)) {ω : Op V q} (hω : SupportedOn Iᶜ ω) :
    G * (embed I (∑ lam, vecMulVec (φ lam) (star (φ lam))) * ω) * Gᴴ =
      B * W * G' * (embed I (∑ lam, vecMulVec (ψ lam) (star (ψ lam))) * ω) * G'ᴴ * Wᴴ * Bᴴ := by
  rw [← embed_restrict hω, ← cols_mul_cols, ← cols_mul_cols]
  calc G * (cols I φ * ((1 : Matrix Λ Λ ℂ) ⊗ₖ restrict Iᶜ ω) * (cols I φ)ᴴ) * Gᴴ =
        (G * cols I φ) * ((1 : Matrix Λ Λ ℂ) ⊗ₖ restrict Iᶜ ω) * (G * cols I φ)ᴴ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (B * W * (G' * cols I ψ)) * ((1 : Matrix Λ Λ ℂ) ⊗ₖ restrict Iᶜ ω) *
        (B * W * (G' * cols I ψ))ᴴ := by rw [h]
    _ = _ := by simp only [conjTranspose_mul, Matrix.mul_assoc]

end Columns

/-! ### Lemma 23 on a patch -/

section Patch
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I P : Finset V}
  {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The letters of `o` outside the patch `P ⊇ I`. -/
def outP (hIP : I ⊆ P) (o : Out I q) : Out P q :=
  fun x => o ⟨x, mem_compl.mpr fun h => mem_compl.mp x.2 (hIP h)⟩

/-- `o` with the letters outside `P` replaced by `r`. -/
def rep (o : Out I q) (r : Out P q) : Out I q :=
  fun x => if h : (x : V) ∈ P then o x else r ⟨x, mem_compl.mpr h⟩

theorem outP_rep (hIP : I ⊆ P) (o : Out I q) (r : Out P q) : outP hIP (rep o r) = r := by
  funext x
  have hx : (x : V) ∉ P := mem_compl.mp x.2
  simp only [outP, rep, dif_neg hx]

theorem embed_mul_split {κ : Type*} (M : Matrix (P → Fin q) (P → Fin q) ℂ)
    (A : Matrix (Word V q) κ ℂ) (b : P → Fin q) (c : Out P q) (p : κ) :
    (embed P M * A) (split P (b, c)) p = ∑ a, M b a * A (split P (a, c)) p := by
  rw [mul_apply, sum_word_split P]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single c (fun c' _ hc' => by rw [embed_split, if_neg (Ne.symm hc'), zero_mul])
    (by simp), embed_split, if_pos rfl]

omit [Fintype Λ] [DecidableEq Λ] in
theorem mul_cols_split {K : Op V q} (hK : SupportedOn P K) (φ : Λ → Word I q → ℂ)
    (b : P → Fin q) (c : Out P q) (p : Λ × Out I q) :
    (K * cols I φ) (split P (b, c)) p = ∑ a, restrict P K b a * cols I φ (split P (a, c)) p := by
  conv_lhs => rw [← embed_restrict hK]
  rw [embed_mul_split]

theorem restrict_split_of_subset (hIP : I ⊆ P) (a : P → Fin q) (c : Out P q) :
    I.restrict (split P (a, c)) = fun x : I => a ⟨x.1, hIP x.2⟩ := by
  funext x
  exact split_apply_mem (hIP x.2)

omit [Fintype Λ] [DecidableEq Λ] in
/-- Columns of a product with an operator on `P` vanish unless the letters outside `P` agree. -/
theorem mul_cols_eq_zero (hIP : I ⊆ P) {K : Op V q} (hK : SupportedOn P K) (φ : Λ → Word I q → ℂ)
    (b : P → Fin q) {c : Out P q} {lam : Λ} {o : Out I q} (hc : c ≠ outP hIP o) :
    (K * cols I φ) (split P (b, c)) (lam, o) = 0 := by
  rw [mul_cols_split hK]
  refine sum_eq_zero fun a _ => ?_
  simp only [cols, of_apply]
  split_ifs with h
  swap
  · rw [mul_zero, mul_zero]
  exfalso
  refine hc (funext fun x => ?_)
  have := congrFun h ⟨x, mem_compl.mpr fun h' => mem_compl.mp x.2 (hIP h')⟩
  rw [Finset.restrict_def] at this
  simp only at this
  rw [split_apply_notMem (mem_compl.mp x.2)] at this
  exact this

omit [Fintype Λ] [DecidableEq Λ] in
/-- Columns of a product with an operator on `P` do not see the letters outside `P`. -/
theorem mul_cols_shift (hIP : I ⊆ P) {K : Op V q} (hK : SupportedOn P K) (φ : Λ → Word I q → ℂ)
    (b : P → Fin q) (lam : Λ) (o : Out I q) (r : Out P q) :
    (K * cols I φ) (split P (b, outP hIP o)) (lam, o) =
      (K * cols I φ) (split P (b, r)) (lam, rep o r) := by
  rw [mul_cols_split hK, mul_cols_split hK]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  simp only [cols, of_apply, restrict_split_of_subset hIP]
  have hiff : (Iᶜ : Finset V).restrict (split P (a, outP hIP o)) = o ↔
      (Iᶜ : Finset V).restrict (split P (a, r)) = rep o r := by
    simp only [funext_iff, Finset.restrict_def]
    refine forall_congr' fun x => ?_
    by_cases hx : (x : V) ∈ P
    · rw [split_apply_mem hx, split_apply_mem hx]
      simp [rep, hx]
    · rw [split_apply_notMem hx, split_apply_notMem hx]
      simp [rep, hx, outP]
  congr 1
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

omit [DecidableEq Λ] in
theorem sub_submatrix {κ : Type*} (A B : Matrix κ κ ℂ) {κ' : Type*} (g : κ' → κ) :
    A.submatrix g g - B.submatrix g g = (A - B).submatrix g g := rfl

/-- **Lemma 23 for two families of columns on a patch.** If the Gram matrices of `G (φ ⊗ 1)` and
`G' (ψ ⊗ 1)` are within `1/2` of the identity and within `η` of each other, and `G, G'` act on a
patch `P ⊇ I`, then `G (φ ⊗ 1) = B W G' (ψ ⊗ 1)` with `B`, `W` on `P`. -/
theorem exists_factor [NeZero q] (hIP : I ⊆ P) {G G' : Op V q} (hG : SupportedOn P G)
    (hG' : SupportedOn P G') (φ ψ : Λ → Word I q → ℂ) {η : ℝ}
    (h1 : ‖(G * cols I φ)ᴴ * (G * cols I φ) - (G' * cols I ψ)ᴴ * (G' * cols I ψ)‖ ≤ η)
    (h2 : ‖(G * cols I φ)ᴴ * (G * cols I φ) - 1‖ ≤ 1 / 2)
    (h3 : ‖(G' * cols I ψ)ᴴ * (G' * cols I ψ) - 1‖ ≤ 1 / 2) :
    ∃ B Bi W : Op V q, SupportedOn P B ∧ SupportedOn P Bi ∧ SupportedOn P W ∧
      W ∈ unitary (Op V q) ∧ B * Bi = 1 ∧ ‖B - 1‖ + ‖Bi - 1‖ ≤ 6 * η ∧
      G * cols I φ = B * W * (G' * cols I ψ) := by
  set M := G * cols I φ with hM
  set L := G' * cols I ψ with hL
  set r : Out P q := fun _ => 0 with hr
  let m' := {p : Λ × Out I q // outP hIP p.2 = r}
  let f : (P → Fin q) → Word V q := fun b => split P (b, r)
  let g : m' → Λ × Out I q := Subtype.val
  have hg : Function.Injective g := Subtype.val_injective
  have hf : Function.Injective f := fun b b' h => (Prod.mk.inj ((split P).injective h)).1
  -- the Gram matrices of the restricted columns
  have hsub : ∀ {K : Op V q} (hK : SupportedOn P K) (χ : Λ → Word I q → ℂ),
      ((K * cols I χ).submatrix f g)ᴴ * (K * cols I χ).submatrix f g =
        ((K * cols I χ)ᴴ * (K * cols I χ)).submatrix g g := fun {K} hK χ => by
    set X := K * cols I χ with hX
    ext c c'
    rw [submatrix_apply, mul_apply, mul_apply, sum_word_split P]
    simp only [conjTranspose_apply, submatrix_apply]
    refine (sum_congr rfl fun b _ => ?_)
    rw [sum_eq_single r (fun c₀ _ hc₀ => by
      rw [hX, mul_cols_eq_zero hIP hK χ b (by rw [c.2]; exact hc₀), star_zero, zero_mul]) (by simp)]
  have hM' := hsub hG φ
  have hL' := hsub hG' ψ
  have key : ∀ A : Matrix (Λ × Out I q) (Λ × Out I q) ℂ, ‖A.submatrix g g‖ ≤ ‖A‖ :=
    fun A => norm_submatrix_le A hg hg
  have hb1 : GramBounds (M.submatrix f g) := gramBounds_of_norm (by
    rw [hM', ← submatrix_one g hg, sub_submatrix]
    exact (key _).trans h2)
  have hb2 : GramBounds (L.submatrix f g) := gramBounds_of_norm (by
    rw [hL', ← submatrix_one g hg, sub_submatrix]
    exact (key _).trans h3)
  obtain ⟨B, Bi, W, hW, hBB, -, hfac, hnorm⟩ := gram_match hb2 hb1 (η := η) (by
    rw [hM', hL', sub_submatrix]
    refine (key _).trans ?_
    rw [norm_sub_rev]
    exact h1)
  refine ⟨embed P B, embed P Bi, embed P W, supportedOn_embed _ _, supportedOn_embed _ _,
    supportedOn_embed _ _, embed_mem_unitary_iff.mpr hW, by rw [← map_mul, hBB, map_one], ?_, ?_⟩
  · have e1 : embed P B - 1 = embed P (B - 1) := by rw [map_sub, map_one]
    have e2 : embed P Bi - 1 = embed P (Bi - 1) := by rw [map_sub, map_one]
    rw [e1, e2]
    exact (add_le_add (norm_embed_le _) (norm_embed_le _)).trans hnorm
  · -- compare the entries
    have hBW : embed P B * embed P W * L = embed P (B * W) * L := by rw [map_mul]
    rw [hBW]
    ext w ⟨lam, o⟩
    obtain ⟨⟨b, c⟩, rfl⟩ := (split P).surjective w
    rw [embed_mul_split]
    rw [hM, hL]
    by_cases hc : c = outP hIP o
    · subst hc
      have e1 : (G * cols I φ) (split P (b, r)) (lam, rep o r) =
          ∑ a, (B * W) b a * (G' * cols I ψ) (split P (a, r)) (lam, rep o r) := by
        have := congrFun (congrFun hfac b) ⟨(lam, rep o r), outP_rep hIP o r⟩
        rw [submatrix_apply, mul_apply] at this
        exact this
      rw [mul_cols_shift hIP hG φ b lam o r, e1]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_cols_shift hIP hG' ψ a lam o r]
    · rw [mul_cols_eq_zero hIP hG φ b hc]
      exact (sum_eq_zero fun a _ => by rw [mul_cols_eq_zero hIP hG' ψ a hc, mul_zero]).symm

end Patch

/-! ### Codes that hide product densities -/

section Codes
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (I : Finset V)
  {Msg : Type*} [Fintype Msg] [DecidableEq Msg] {k : ℕ} {δ : ℝ}
  {ξ : Msg → I → Matrix (Fin q) (Fin q) ℂ} {v : Msg → Word I q → ℂ}

omit [Fintype V] in
/-- `Hides`, tested with two combinations of the columns. -/
theorem hides_form (h : Hides k δ ξ v) {T : Finset I} (hT : #T ≤ k) {W : Op I q}
    (hW : SupportedOn T W) (α β : Msg → ℂ) :
    ‖star (∑ L, α L • v L) ⬝ᵥ (W *ᵥ ∑ L, β L • v L) -
        ∑ L, star (α L) * β L * trace (productOp (ξ L) * W)‖ ≤
      δ * ‖W‖ * ((∑ L, ‖α L‖) * ∑ L, ‖β L‖) := by
  have e1 : star (∑ L, α L • v L) ⬝ᵥ (W *ᵥ ∑ L, β L • v L) =
      ∑ L, ∑ L', star (α L) * β L' * (star (v L) ⬝ᵥ (W *ᵥ v L')) := by
    simp only [star_sum, star_smul, sum_dotProduct, mulVec_sum, mulVec_smul, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun L _ => sum_congr rfl fun L' _ => by ring
  have e2 : ∑ L, star (α L) * β L * trace (productOp (ξ L) * W) = ∑ L, ∑ L', star (α L) * β L' *
      (if L = L' then trace (productOp (ξ L) * W) else 0) := by
    simp [mul_ite, sum_ite_eq]
  rw [e1, e2, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul_sum, mul_sum]
  refine sum_le_sum fun L _ => ?_
  rw [← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun L' _ => ?_)
  rw [← mul_sub, norm_mul, norm_mul, norm_star]
  have h1 := h T hT W hW L L'
  have h2 : 0 ≤ ‖α L‖ * ‖β L'‖ := by positivity
  calc ‖α L‖ * ‖β L'‖ * ‖star (v L) ⬝ᵥ (W *ᵥ v L') -
        if L = L' then trace (productOp (ξ L) * W) else 0‖ ≤ ‖α L‖ * ‖β L'‖ * (δ * ‖W‖) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

/-- The columns of a code that collects, for each `λ`, the messages `L` with `π L = λ`, with the
amplitudes `β L`. -/
def fiberCols {Λ : Type*} [DecidableEq Λ] (π : Msg → Λ) (β : Msg → ℂ) (v : Msg → Word I q → ℂ)
    (lam : Λ) : Word I q → ℂ :=
  ∑ L, (if π L = lam then β L else 0) • v L

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- **The Gram form of a code against a few-body operator.** -/
theorem gram_fiber (h : Hides k δ ξ v) (hδ : 0 ≤ δ) (π : Msg → Λ) (β : Msg → ℂ) {b : ℝ}
    (hb : ∀ L, ‖β L‖ ≤ b) {D : Op V q} {R : Finset V} (hD : SupportedOn R D)
    (hR : #(R.subtype (· ∈ I)) ≤ k) (Y Y' : Λ × Out I q → ℂ) :
    ‖∑ lam, ∑ lam', star (fiberCols I π β v lam) ⬝ᵥ
        (sand I (blk Y lam) (blk Y' lam') D *ᵥ fiberCols I π β v lam') -
      ∑ L, star (β L) * β L * trace (productOp (ξ L) * sand I (blk Y (π L)) (blk Y' (π L)) D)‖ ≤
      δ * ‖D‖ * (b * Fintype.card Msg) ^ 2 * vnorm Y * vnorm Y' := by
  set α : Λ → Msg → ℂ := fun lam L => if π L = lam then β L else 0 with hα
  set W : Λ → Λ → Op I q := fun lam lam' => sand I (blk Y lam) (blk Y' lam') D with hW
  have hstar : ∀ lam L, star (α lam L) = if π L = lam then star (β L) else 0 := fun lam L => by
    simp only [hα]
    split_ifs <;> simp
  have hmain : ∑ L, star (β L) * β L * trace (productOp (ξ L) * W (π L) (π L)) =
      ∑ lam, ∑ lam', ∑ L, star (α lam L) * α lam' L * trace (productOp (ξ L) * W lam lam') := by
    rw [(sum_congr rfl fun lam _ => sum_comm).trans sum_comm]
    refine sum_congr rfl fun L _ => ?_
    rw [sum_eq_single (π L) (fun lam _ hlam => sum_eq_zero fun lam' _ => by
      rw [hstar, if_neg (Ne.symm hlam), zero_mul, zero_mul]) (by simp),
      sum_eq_single (π L) (fun lam' _ hlam' => by
        simp only [hα]; rw [if_neg (Ne.symm hlam'), mul_zero, zero_mul]) (by simp), hstar]
    simp [hα]
  have hA : ∀ lam, 0 ≤ ∑ L, ‖α lam L‖ := fun lam => sum_nonneg fun L _ => norm_nonneg _
  have hsum : ∑ lam, ∑ L, ‖α lam L‖ = ∑ L, ‖β L‖ := by
    rw [sum_comm]
    refine sum_congr rfl fun L _ => ?_
    rw [sum_eq_single (π L) (fun lam _ hlam => by simp only [hα]; rw [if_neg (Ne.symm hlam),
      norm_zero]) (by simp)]
    simp [hα]
  have hsum' : ∑ L, ‖β L‖ ≤ b * Fintype.card Msg := by
    refine (sum_le_card_nsmul _ _ b fun L _ => hb L).trans ?_
    rw [nsmul_eq_mul, card_univ, mul_comm]
  have hWn : ∀ lam lam', ‖W lam lam'‖ ≤ ‖D‖ * vnorm Y * vnorm Y' := fun lam lam' =>
    (norm_sand_le I _ _ D).trans (mul_le_mul (mul_le_mul_of_nonneg_left (vnorm_blk_le Y lam)
      (norm_nonneg _)) (vnorm_blk_le Y' lam') (vnorm_nonneg _)
      (mul_nonneg (norm_nonneg _) (vnorm_nonneg _)))
  change ‖∑ lam, ∑ lam', star (∑ L, α lam L • v L) ⬝ᵥ (W lam lam' *ᵥ ∑ L, α lam' L • v L) -
    ∑ L, star (β L) * β L * trace (productOp (ξ L) * W (π L) (π L))‖ ≤ _
  rw [hmain]
  have e : ∑ lam, ∑ lam', star (∑ L, α lam L • v L) ⬝ᵥ (W lam lam' *ᵥ ∑ L, α lam' L • v L) -
      ∑ lam, ∑ lam', ∑ L, star (α lam L) * α lam' L * trace (productOp (ξ L) * W lam lam') =
      ∑ lam, ∑ lam', (star (∑ L, α lam L • v L) ⬝ᵥ (W lam lam' *ᵥ ∑ L, α lam' L • v L) -
        ∑ L, star (α lam L) * α lam' L * trace (productOp (ξ L) * W lam lam')) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun lam _ => (sum_sub_distrib _ _).symm
  rw [e]
  have hT : #(R.subtype (· ∈ I)) ≤ k := hR
  have h1 : ‖∑ lam, ∑ lam', (star (∑ L, α lam L • v L) ⬝ᵥ (W lam lam' *ᵥ ∑ L, α lam' L • v L) -
        ∑ L, star (α lam L) * α lam' L * trace (productOp (ξ L) * W lam lam'))‖ ≤
      ∑ lam, ∑ lam', δ * ‖W lam lam'‖ * ((∑ L, ‖α lam L‖) * ∑ L, ‖α lam' L‖) :=
    (norm_sum_le _ _).trans (sum_le_sum fun lam _ => (norm_sum_le _ _).trans
      (sum_le_sum fun lam' _ => hides_form I h hT (supportedOn_sand I hD _ _) (α lam) (α lam')))
  refine h1.trans ?_
  have hsq : (∑ lam, ∑ L, ‖α lam L‖) ^ 2 ≤ (b * Fintype.card Msg) ^ 2 := by
    rw [hsum]
    exact pow_le_pow_left₀ (sum_nonneg fun L _ => norm_nonneg _) hsum' 2
  calc ∑ lam, ∑ lam', δ * ‖W lam lam'‖ * ((∑ L, ‖α lam L‖) * ∑ L, ‖α lam' L‖)
      ≤ ∑ lam, ∑ lam', δ * (‖D‖ * vnorm Y * vnorm Y') * ((∑ L, ‖α lam L‖) * ∑ L, ‖α lam' L‖) :=
        sum_le_sum fun lam _ => sum_le_sum fun lam' _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hWn lam lam') hδ) (mul_nonneg (hA lam) (hA lam'))
    _ = δ * (‖D‖ * vnorm Y * vnorm Y') * (∑ lam, ∑ L, ‖α lam L‖) ^ 2 := by
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun lam _ => ?_
        rw [mul_sum]
    _ ≤ δ * (‖D‖ * vnorm Y * vnorm Y') * (b * Fintype.card Msg) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg hδ (mul_nonneg (mul_nonneg (norm_nonneg _)
          (vnorm_nonneg _)) (vnorm_nonneg _)))
    _ = _ := by ring

theorem norm_one_op_le : ‖(1 : Op V q)‖ ≤ 1 := norm_one_submatrix_le Function.injective_id

/-- The columns of a code are almost orthogonal: a bound on `‖(φ ⊗ 1) Y‖`. -/
theorem vnorm_cols_sq_le (h : Hides k δ ξ v) (hδ : 0 ≤ δ) (htr : ∀ L, trace (productOp (ξ L)) = 1)
    (π : Msg → Λ) (β : Msg → ℂ) {b B : ℝ} (hb : ∀ L, ‖β L‖ ≤ b)
    (hB : ∀ lam, ∑ L ∈ univ.filter (fun L => π L = lam), ‖β L‖ ^ 2 ≤ B) (Y : Λ × Out I q → ℂ) :
    vnorm (cols I (fiberCols I π β v) *ᵥ Y) ^ 2 ≤
      (B + δ * (b * Fintype.card Msg) ^ 2) * vnorm Y ^ 2 := by
  have e1 : ((vnorm (cols I (fiberCols I π β v) *ᵥ Y) ^ 2 : ℝ) : ℂ) =
      star Y ⬝ᵥ (((cols I (fiberCols I π β v))ᴴ * (1 : Op V q) * cols I (fiberCols I π β v)) *ᵥ
        Y) := by
    rw [form_conj, one_mulVec, star_dotProduct_self]
  have h1 := gram_fiber I h hδ π β hb (SupportedOn.one (∅ : Finset V)) (by simp) Y Y
  rw [← form_cols, ← e1] at h1
  have e2 : ∑ L, star (β L) * β L * trace (productOp (ξ L) * sand I (blk Y (π L)) (blk Y (π L)) 1) =
      ((∑ L, ‖β L‖ ^ 2 * vnorm (blk Y (π L)) ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun L _ => ?_
    rw [sand_one, Matrix.mul_smul, Matrix.mul_one, trace_smul, htr, star_dotProduct_self,
      smul_eq_mul, mul_one, ← Complex.conj_mul', Complex.star_def]
    push_cast
    ring
  rw [e2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 := (abs_le.mp h1).2
  have h3 : ∑ L, ‖β L‖ ^ 2 * vnorm (blk Y (π L)) ^ 2 ≤ B * vnorm Y ^ 2 := by
    rw [← sum_fiberwise univ π, vnorm_sq_blk, mul_sum]
    refine sum_le_sum fun lam _ => ?_
    have e3 : ∑ L ∈ univ.filter (fun L => π L = lam), ‖β L‖ ^ 2 * vnorm (blk Y (π L)) ^ 2 =
        (∑ L ∈ univ.filter (fun L => π L = lam), ‖β L‖ ^ 2) * vnorm (blk Y lam) ^ 2 := by
      rw [sum_mul]
      exact sum_congr rfl fun L hL => by rw [(mem_filter.mp hL).2]
    rw [e3]
    exact mul_le_mul_of_nonneg_right (hB lam) (sq_nonneg _)
  have h4 : δ * ‖(1 : Op V q)‖ * (b * Fintype.card Msg) ^ 2 * vnorm Y * vnorm Y ≤
      δ * (b * Fintype.card Msg) ^ 2 * vnorm Y ^ 2 := by
    have := mul_le_mul_of_nonneg_left (norm_one_op_le (V := V) (q := q)) hδ
    have h5 : 0 ≤ (b * Fintype.card Msg) ^ 2 * vnorm Y ^ 2 := by positivity
    nlinarith
  nlinarith

/-- **The Gram form against a few-body approximation `F ≈ ∑ D S`, Eq. (423).** -/
theorem gram_fewBody (h : Hides k δ ξ v) (hδ : 0 ≤ δ) (π : Msg → Λ) (β : Msg → ℂ) {b c₁ εF : ℝ}
    (hb : ∀ L, ‖β L‖ ≤ b) (hc₁ : 0 ≤ c₁)
    (hcol : ∀ Y, vnorm (cols I (fiberCols I π β v) *ᵥ Y) ≤ c₁ * vnorm Y)
    {F : Op V q} {vs : ℕ} (hvs : vs ≤ k) {D : Finset V → Op V q} (hDs : ∀ S, SupportedOn S (D S))
    (hDz : ∀ S, vs < #S → D S = 0) (hDn : ∑ S, ‖D S‖ ≤ 4) (hFD : ‖F - ∑ S, D S‖ ≤ εF)
    (Y Y' : Λ × Out I q → ℂ) :
    ‖star Y ⬝ᵥ (((cols I (fiberCols I π β v))ᴴ * F * cols I (fiberCols I π β v)) *ᵥ Y') -
      ∑ S, ∑ L, star (β L) * β L *
        trace (productOp (ξ L) * sand I (blk Y (π L)) (blk Y' (π L)) (D S))‖ ≤
      (c₁ ^ 2 * εF + 4 * δ * (b * Fintype.card Msg) ^ 2) * vnorm Y * vnorm Y' := by
  set E := cols I (fiberCols I π β v) with hE
  have e1 : star Y ⬝ᵥ ((Eᴴ * F * E) *ᵥ Y') = star Y ⬝ᵥ ((Eᴴ * (F - ∑ S, D S) * E) *ᵥ Y') +
      ∑ S, star Y ⬝ᵥ ((Eᴴ * D S * E) *ᵥ Y') := by
    simp only [form_conj, sub_mulVec, dotProduct_sub, sum_mulVec, dotProduct_sum]
    ring
  rw [e1, add_sub_assoc, ← sum_sub_distrib]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖star Y ⬝ᵥ ((Eᴴ * (F - ∑ S, D S) * E) *ᵥ Y')‖ ≤ c₁ ^ 2 * εF * vnorm Y * vnorm Y' := by
    rw [form_conj]
    refine (norm_form_le _ _ _).trans ?_
    calc ‖F - ∑ S, D S‖ * vnorm (E *ᵥ Y) * vnorm (E *ᵥ Y') ≤ εF * (c₁ * vnorm Y) * (c₁ * vnorm Y') :=
          mul_le_mul (mul_le_mul hFD (hcol Y) (vnorm_nonneg _) ((norm_nonneg _).trans hFD))
            (hcol Y') (vnorm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hFD)
              (mul_nonneg hc₁ (vnorm_nonneg _)))
      _ = c₁ ^ 2 * εF * vnorm Y * vnorm Y' := by ring
  have h2 : ∀ S, ‖star Y ⬝ᵥ ((Eᴴ * D S * E) *ᵥ Y') - ∑ L, star (β L) * β L *
      trace (productOp (ξ L) * sand I (blk Y (π L)) (blk Y' (π L)) (D S))‖ ≤
      δ * ‖D S‖ * (b * Fintype.card Msg) ^ 2 * vnorm Y * vnorm Y' := fun S => by
    rw [hE, form_cols]
    by_cases hS : vs < #S
    · rw [hDz S hS]
      exact gram_fiber I h hδ π β hb (supportedOn_zero ∅) (by simp) Y Y'
    · refine gram_fiber I h hδ π β hb (hDs S) ?_ Y Y'
      rw [card_subtype]
      exact (card_filter_le _ _).trans ((not_lt.mp hS).trans hvs)
  refine (add_le_add h1 ((norm_sum_le _ _).trans (sum_le_sum fun S _ => h2 S))).trans ?_
  rw [← sum_mul, ← sum_mul, ← sum_mul, ← mul_sum]
  have h3 : δ * (∑ S, ‖D S‖) * (b * Fintype.card Msg) ^ 2 * vnorm Y * vnorm Y' ≤
      δ * 4 * (b * Fintype.card Msg) ^ 2 * vnorm Y * vnorm Y' := by
    have := vnorm_nonneg Y
    have := vnorm_nonneg Y'
    gcongr
  nlinarith [h3]

end Codes

/-! ### Short labels -/

section Labels
variable {n S : Type*} [Fintype n] [DecidableEq n] [Fintype S] [DecidableEq S] {q m k : ℕ}
  [NeZero q]

/-- The product law of the label strings with the preferred letters `a`, Eq. (442). -/
def plaw (q m : ℕ) (a w : n → Fin q × Fin q) : ℝ := ∏ x, labelLaw q m (a x) (w x)

omit [DecidableEq n] in
theorem plaw_pos (a w : n → Fin q × Fin q) : 0 < plaw q m a w :=
  prod_pos fun _ _ => labelLaw_pos _ _

theorem sum_plaw (a : n → Fin q × Fin q) : ∑ w, plaw q m a w = 1 := by
  simp only [plaw]
  rw [← Fintype.prod_sum fun x z => labelLaw q m (a x) z]
  exact prod_eq_one fun x _ => sum_labelLaw _

theorem card_seeds : (Fintype.card (S → ZMod q) : ℝ) = (q : ℝ) ^ Fintype.card S := by
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  ring

/-- **`k`-wise independence of the labels.** A function of at most `k` labels has the same
average over the seeds as under the product law. -/
theorem average_seed_eq {Mg : n → Matrix (Fin (m + 2)) S (ZMod q)} (hM : SmallUniform k Mg)
    (a : n → Fin q × Fin q) (s : n → Fin (m + 2) → ZMod q) {T : Finset n} (hT : #T ≤ k)
    (f : (n → Fin q × Fin q) → ℂ) (hf : ∀ w w', (∀ x ∈ T, w x = w' x) → f w = f w') :
    ((q : ℂ) ^ Fintype.card S)⁻¹ * ∑ l : S → ZMod q, f (shortLabel Mg a l s) =
      ∑ w, (plaw q m a w : ℂ) * f w := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  set g : (T → Fin q × Fin q) → ℂ := fun y => f fun x => if h : x ∈ T then y ⟨x, h⟩ else a x
  have hfg : ∀ w, f w = g (T.restrict w) := fun w => hf _ _ fun x hx => by simp [hx]
  set c : ℂ := ∑ y : T → Fin q × Fin q, ((∏ i : T, labelLaw q m (a i) (y i) : ℝ) : ℂ) * g y
    with hcdef
  have hc : ∀ s', ∑ l : S → ZMod q, f (shortLabel Mg a l s') = (q : ℂ) ^ Fintype.card S * c :=
    fun s' => by
      have h0 := average_shortLabel_seed hM a s' hT g
      have this : ((q : ℝ) ^ Fintype.card S)⁻¹ • ∑ l : S → ZMod q,
          g (T.restrict (shortLabel Mg a l s')) =
          ∑ y : T → Fin q × Fin q, (∏ i : T, labelLaw q m (a i) (y i)) • g y := h0
      simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_natCast] at this
      rw [hcdef, ← this, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq), one_mul]
      exact sum_congr rfl fun l _ => hfg _
  have hs : ∀ l : S → ZMod q, ∑ w, (plaw q m a w : ℂ) * f w =
      (((q : ℂ) ^ (m + 2)) ^ Fintype.card n)⁻¹ * ∑ s', f (shortLabel Mg a l s') := fun l => by
    have h0 := average_shortLabel_shift Mg a l f
    have this : (((q : ℝ) ^ (m + 2)) ^ Fintype.card n)⁻¹ •
        ∑ s' : n → Fin (m + 2) → ZMod q, f (shortLabel Mg a l s') =
        ∑ y : n → Fin q × Fin q, (∏ i, labelLaw q m (a i) (y i)) • f y := h0
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast] at this
    rw [this]
    exact sum_congr rfl fun w _ => by simp [plaw]
  rw [hc s, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq), one_mul]
  have hNs : (Fintype.card (n → Fin (m + 2) → ZMod q) : ℂ) =
      ((q : ℂ) ^ (m + 2)) ^ Fintype.card n := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  have hSd : (Fintype.card (S → ZMod q) : ℂ) = (q : ℂ) ^ Fintype.card S := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    ring
  have key : (q : ℂ) ^ Fintype.card S * ∑ w, (plaw q m a w : ℂ) * f w =
      (q : ℂ) ^ Fintype.card S * c := by
    calc (q : ℂ) ^ Fintype.card S * ∑ w, (plaw q m a w : ℂ) * f w =
          ∑ _l : S → ZMod q, ∑ w, (plaw q m a w : ℂ) * f w := by
          rw [sum_const, card_univ, nsmul_eq_mul, hSd]
      _ = ∑ l : S → ZMod q, (((q : ℂ) ^ (m + 2)) ^ Fintype.card n)⁻¹ *
            ∑ s', f (shortLabel Mg a l s') := sum_congr rfl fun l _ => hs l
      _ = (((q : ℂ) ^ (m + 2)) ^ Fintype.card n)⁻¹ * ∑ s', ∑ l : S → ZMod q,
            f (shortLabel Mg a l s') := by rw [← mul_sum, sum_comm]
      _ = (q : ℂ) ^ Fintype.card S * c := by
          simp_rw [hc]
          rw [sum_const, card_univ, nsmul_eq_mul, hNs, ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hq)), one_mul]
  exact (mul_left_cancel₀ (pow_ne_zero _ hq) key).symm

end Labels

/-! ### The product of the dual functionals -/

section Dual
variable {n : Type*} [Fintype n] [DecidableEq n] {q : ℕ}

open ProductLaws

theorem trace_productOp' (M : n → Matrix (Fin q) (Fin q) ℂ) :
    trace (productOp M) = ∏ x, trace (M x) := by
  simp only [trace, diag_apply, productOp_apply]
  exact (Fintype.prod_sum fun x z => M x z z).symm

theorem sum_productOp' {ζ : Type*} [Fintype ζ] (f : n → ζ → Matrix (Fin q) (Fin q) ℂ) :
    ∑ z : n → ζ, productOp (fun x => f x (z x)) = productOp fun x => ∑ a, f x a := by
  classical
  ext i j
  simp only [Matrix.sum_apply, productOp_apply]
  exact (Fintype.prod_sum fun x a => f x a (i x) (j x)).symm

omit [DecidableEq n] in
theorem productOp_smul' (c : n → ℂ) (M : n → Matrix (Fin q) (Fin q) ℂ) :
    productOp (fun x => c x • M x) = (∏ x, c x) • productOp M := by
  ext i j
  simp only [productOp_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]

/-- The matrix of the dual functional `coord c σ z`. -/
def dualMat (c : Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (z : Fin q × Fin q) :
    Matrix (Fin q) (Fin q) ℂ :=
  of fun i j => coord c σ z (Matrix.single j i 1)

theorem trace_dualMat_mul (c : Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (z : Fin q × Fin q)
    (M : Matrix (Fin q) (Fin q) ℂ) : trace (dualMat c σ z * M) = coord c σ z M := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum, trace, diag_apply, mul_apply, dualMat, of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

/-- The tensor product of the dual functionals at the labels `w`. -/
def dual (c : n → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (w : n → Fin q × Fin q) (Y : Op n q) : ℂ :=
  trace (productOp (fun x => dualMat (c x) σ (w x)) * Y)

theorem dual_productOp (c : n → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (w : n → Fin q × Fin q)
    (Y : n → Matrix (Fin q) (Fin q) ℂ) :
    dual c σ w (productOp Y) = ∏ x, coord (c x) σ (w x) (Y x) := by
  rw [dual, productOp_mul, trace_productOp']
  simp only [trace_dualMat_mul]

theorem dual_add (c : n → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (w : n → Fin q × Fin q)
    (Y Y' : Op n q) : dual c σ w (Y + Y') = dual c σ w Y + dual c σ w Y' := by
  simp only [dual, Matrix.mul_add, trace_add]

theorem dual_smul (c : n → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (w : n → Fin q × Fin q) (a : ℂ)
    (Y : Op n q) : dual c σ w (a • Y) = a * dual c σ w Y := by
  simp only [dual, Matrix.mul_smul, trace_smul, smul_eq_mul]

theorem dual_sum {ι : Type*} (s : Finset ι) (c : n → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ)
    (w : n → Fin q × Fin q) (Y : ι → Op n q) :
    dual c σ w (∑ i ∈ s, Y i) = ∑ i ∈ s, dual c σ w (Y i) := by
  simp only [dual, Matrix.mul_sum, trace_sum]

/-- The expansion of a product in the basis `c + σ H_z`. -/
theorem sum_dual_smul_productOp {c : n → Matrix (Fin q) (Fin q) ℂ} {σ : ℝ}
    (hc : ∀ x, trace (c x) = 1) (hσ : σ ≠ 0) [NeZero q] (Y : n → Matrix (Fin q) (Fin q) ℂ) :
    ∑ w, dual c σ w (productOp Y) • productOp (labelled c σ w) = productOp Y := by
  have e : ∀ w : n → Fin q × Fin q, dual c σ w (productOp Y) • productOp (labelled c σ w) =
      productOp (fun x => coord (c x) σ (w x) (Y x) • (c x + (σ : ℂ) • simplex (w x))) :=
    fun w => by rw [dual_productOp, productOp_smul']; rfl
  rw [sum_congr rfl fun w _ => e w,
    sum_productOp' fun x z => coord (c x) σ z (Y x) • (c x + (σ : ℂ) • simplex z)]
  congr 1
  funext x
  exact sum_coord_smul (hc x) hσ (Y x)

theorem prodDens_univ (X : n → Matrix (Fin q) (Fin q) ℂ) :
    Transport.prodDens univ X = productOp X := by
  simp [Transport.prodDens]

theorem trace_productOp_mul_eq [NeZero q] {c : n → Matrix (Fin q) (Fin q) ℂ} {σ : ℝ}
    (hc : ∀ x, trace (c x) = 1) (hσ : σ ≠ 0) (Y : n → Matrix (Fin q) (Fin q) ℂ) (W : Op n q) :
    trace (productOp Y * W) =
      ∑ w, dual c σ w (productOp Y) * trace (productOp (labelled c σ w) * W) := by
  conv_lhs => rw [← sum_dual_smul_productOp hc hσ Y]
  rw [Matrix.sum_mul, trace_sum]
  exact sum_congr rfl fun w _ => by rw [Matrix.smul_mul, trace_smul, smul_eq_mul]

/-- **The expansion in the product basis**, tested against `W`. -/
theorem trace_eq_sum_dual [NeZero q] {c : n → Matrix (Fin q) (Fin q) ℂ} {σ : ℝ}
    (hc : ∀ x, trace (c x) = 1 ∧ ‖c x‖ ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (Y W : Op n q) :
    trace (Y * W) = ∑ w, dual c σ w Y * trace (productOp (labelled c σ w) * W) := by
  obtain ⟨a, -, hY⟩ := exists_expansion (SupportedOn.univ Y) (fun x _ => hc x) hσ hσ1
  rw [hY]
  simp only [prodDens_univ, trace_sum, dual_sum, Matrix.smul_mul, trace_smul,
    dual_smul, smul_eq_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [trace_productOp_mul_eq (fun x => (hc x).1) hσ.ne', mul_sum]
  exact sum_congr rfl fun w _ => by ring

theorem trace_productOp_mul_prodDens (A B : n → Matrix (Fin q) (Fin q) ℂ) (T : Finset n) :
    trace (productOp A * Transport.prodDens T B) =
      ∏ x, if x ∈ T then trace (A x * B x) else trace (A x) := by
  rw [Transport.prodDens, productOp_mul, trace_productOp']
  refine prod_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- Against an operator on `T`, a product only matters through its factors on `T` and its traces
outside `T`. -/
theorem trace_productOp_mul_congr [NeZero q] {T : Finset n} {W : Op n q} (hW : SupportedOn T W)
    {A A' : n → Matrix (Fin q) (Fin q) ℂ} (hT : ∀ x ∈ T, A x = A' x)
    (hT' : ∀ x ∉ T, trace (A x) = trace (A' x)) :
    trace (productOp A * W) = trace (productOp A' * W) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hτ : ∀ x ∈ T, trace (((q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ))) = 1 ∧
      ‖(q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ)‖ ≤ 1 := fun x _ => by
    refine ⟨by rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q))], ?_⟩
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    refine mul_le_one₀ (inv_le_one_of_one_le₀ hq) (norm_nonneg _) ?_
    exact norm_one_submatrix_le Function.injective_id
  obtain ⟨a, -, hW'⟩ := exists_expansion hW (τ := fun _ => (q : ℂ)⁻¹ • 1) hτ one_pos le_rfl
  rw [hW']
  simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, trace_productOp_mul_prodDens]
  refine sum_congr rfl fun u _ => ?_
  have e : ∀ x, (if x ∈ T then trace (A x * siteInput (fun _ => (q : ℂ)⁻¹ • 1) 1 T u x) else
      trace (A x)) = (if x ∈ T then trace (A' x * siteInput (fun _ => (q : ℂ)⁻¹ • 1) 1 T u x) else
      trace (A' x)) := fun x => by
    split_ifs with hx
    · rw [hT x hx]
    · exact hT' x hx
  rw [prod_congr rfl fun x _ => e x]

end Dual

/-! ### Averages of almost product functions over the seeds -/

section Core
variable {n S : Type*} [Fintype n] [DecidableEq n] [Fintype S] [DecidableEq S] {q m k : ℕ}
  [NeZero q]

omit [Fintype n] [DecidableEq n] in
/-- The subsets of at least `k₁` sites carry little weight. -/
theorem sum_powerset_tail_le (N : Finset n) {ε : ℝ} (hε : 0 ≤ ε) (k₁ : ℕ) :
    ∑ A ∈ N.powerset.filter (fun A => k₁ ≤ #A), ε ^ #A ≤ (1 + 2 * ε) ^ #N / 2 ^ k₁ := by
  have h2 : (0 : ℝ) < 2 ^ k₁ := by positivity
  have h1 : ∀ A ∈ N.powerset.filter (fun A => k₁ ≤ #A), ε ^ #A ≤ (2 * ε) ^ #A / 2 ^ k₁ :=
    fun A hA => by
      rw [le_div_iff₀ h2, mul_pow]
      have h3 : (2 : ℝ) ^ k₁ ≤ 2 ^ #A := pow_le_pow_right₀ one_le_two (mem_filter.mp hA).2
      nlinarith [pow_nonneg hε #A]
  refine (sum_le_sum h1).trans ?_
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ h2.le
  have h4 := sum_pow_mul_eq_add_pow (2 * ε) 1 N
  simp only [one_pow, mul_one] at h4
  rw [add_comm 1, ← h4]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ => by positivity

/-- The average of a function over the seeds, compared with the product law, when the function is a
product of one-site factors close to one, times functions of a few labels. -/
theorem average_seed_sub_le {Mg : n → Matrix (Fin (m + 2)) S (ZMod q)} (hM : SmallUniform k Mg)
    (a : n → Fin q × Fin q) (s : n → Fin (m + 2) → ZMod q) {R T : Finset n}
    (f : (n → Fin q × Fin q) → ℂ) (hf : ∀ w w', (∀ x ∈ R, w x = w' x) → f w = f w') {K : ℝ}
    (hK : ∀ w, ‖f w‖ ≤ K) (e : n → Fin q × Fin q → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ x z, ‖e x z‖ ≤ ε) (t : (n → Fin q × Fin q) → ℂ)
    (ht : ∀ w w', (∀ x ∈ T, w x = w' x) → t w = t w') {τ₀ : ℝ} (htb : ∀ w, ‖t w‖ ≤ τ₀) :
    ‖((q : ℂ) ^ Fintype.card S)⁻¹ * ∑ l : S → ZMod q, f (shortLabel Mg a l s) *
        (∏ x ∈ Rᶜ, (1 + e x (shortLabel Mg a l s x))) * t (shortLabel Mg a l s) -
      ∑ w, (plaw q m a w : ℂ) * (f w * (∏ x ∈ Rᶜ, (1 + e x (w x))) * t w)‖ ≤
      2 * K * τ₀ * (1 + 2 * ε) ^ Fintype.card n / 2 ^ (k + 1 - (#R + #T)) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hw0 : Nonempty (n → Fin q × Fin q) := ⟨fun _ => (0, 0)⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK hw0.some)
  have hτ0 : 0 ≤ τ₀ := (norm_nonneg _).trans (htb hw0.some)
  set z : (S → ZMod q) → n → Fin q × Fin q := fun l => shortLabel Mg a l s with hz
  set φ : Finset n → (n → Fin q × Fin q) → ℂ := fun A w => f w * (∏ x ∈ A, e x (w x)) * t w
    with hφ
  have hexp : ∀ w, f w * (∏ x ∈ Rᶜ, (1 + e x (w x))) * t w = ∑ A ∈ Rᶜ.powerset, φ A w :=
    fun w => by rw [prod_one_add, mul_sum, sum_mul]
  have e1 : ((q : ℂ) ^ Fintype.card S)⁻¹ * ∑ l : S → ZMod q, f (z l) *
        (∏ x ∈ Rᶜ, (1 + e x (z l x))) * t (z l) -
      ∑ w, (plaw q m a w : ℂ) * (f w * (∏ x ∈ Rᶜ, (1 + e x (w x))) * t w) =
      ∑ A ∈ Rᶜ.powerset, (((q : ℂ) ^ Fintype.card S)⁻¹ * ∑ l : S → ZMod q, φ A (z l) -
        ∑ w, (plaw q m a w : ℂ) * φ A w) := by
    simp only [hexp, mul_sum]
    rw [sum_comm, sum_comm (s := univ) (t := Rᶜ.powerset), ← sum_sub_distrib]
  rw [e1]
  -- the bound on one term
  have hφb : ∀ A w, ‖φ A w‖ ≤ K * ε ^ #A * τ₀ := fun A w => by
    simp only [hφ, norm_mul]
    have h1 : ‖∏ x ∈ A, e x (w x)‖ ≤ ε ^ #A := by
      rw [norm_prod]
      exact (prod_le_prod (fun x _ => norm_nonneg _) fun x _ => he x (w x)).trans
        (by rw [prod_const])
    have h2 := mul_le_mul (hK w) h1 (norm_nonneg _) hK0
    exact mul_le_mul h2 (htb w) (norm_nonneg _) (mul_nonneg hK0 (pow_nonneg hε _))
  have hterm : ∀ A, ‖((q : ℂ) ^ Fintype.card S)⁻¹ * ∑ l : S → ZMod q, φ A (z l) -
      ∑ w, (plaw q m a w : ℂ) * φ A w‖ ≤ 2 * (K * ε ^ #A * τ₀) := fun A => by
    have hb := mul_nonneg (mul_nonneg hK0 (pow_nonneg hε #A)) hτ0
    have h1 : ‖((q : ℂ) ^ Fintype.card S)⁻¹ * ∑ l : S → ZMod q, φ A (z l)‖ ≤ K * ε ^ #A * τ₀ := by
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      have h3 : ‖∑ l : S → ZMod q, φ A (z l)‖ ≤ (q : ℝ) ^ Fintype.card S * (K * ε ^ #A * τ₀) := by
        refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun l _ => hφb A (z l)).trans ?_)
        rw [nsmul_eq_mul, card_univ, card_seeds]
      calc ((q : ℝ) ^ Fintype.card S)⁻¹ * ‖∑ l : S → ZMod q, φ A (z l)‖ ≤
            ((q : ℝ) ^ Fintype.card S)⁻¹ * ((q : ℝ) ^ Fintype.card S * (K * ε ^ #A * τ₀)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = K * ε ^ #A * τ₀ := by
            rw [← mul_assoc, inv_mul_cancel₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) _).ne',
              one_mul]
    have h2 : ‖∑ w, (plaw q m a w : ℂ) * φ A w‖ ≤ K * ε ^ #A * τ₀ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ w, ‖(plaw q m a w : ℂ) * φ A w‖ ≤ ∑ w, plaw q m a w * (K * ε ^ #A * τ₀) :=
            sum_le_sum fun w _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (plaw_pos a w).le]
              exact mul_le_mul_of_nonneg_left (hφb A w) (plaw_pos a w).le
        _ = K * ε ^ #A * τ₀ := by rw [← sum_mul, sum_plaw, one_mul]
    exact (norm_sub_le _ _).trans (by linarith)
  -- the terms of few sites cancel
  have hgood : ∀ A, #R + #A + #T ≤ k → ((q : ℂ) ^ Fintype.card S)⁻¹ *
      ∑ l : S → ZMod q, φ A (z l) - ∑ w, (plaw q m a w : ℂ) * φ A w = 0 := fun A hA => by
    rw [sub_eq_zero]
    have hc : #(R ∪ A ∪ T) ≤ k := by
      have h1 := card_union_le (R ∪ A) T
      have h2 := card_union_le R A
      omega
    refine average_seed_eq hM a s hc (φ A) fun w w' hww => ?_
    simp only [hφ]
    rw [hf w w' fun x hx => hww x (mem_union_left _ (mem_union_left _ hx)),
      ht w w' fun x hx => hww x (mem_union_right _ hx),
      prod_congr rfl fun x hx => by rw [hww x (mem_union_left _ (mem_union_right _ hx))]]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ A ∈ Rᶜ.powerset, ‖((q : ℂ) ^ Fintype.card S)⁻¹ * ∑ l : S → ZMod q, φ A (z l) -
      ∑ w, (plaw q m a w : ℂ) * φ A w‖ ≤
      if k + 1 - (#R + #T) ≤ #A then 2 * K * τ₀ * ε ^ #A else 0 := fun A _ => by
    split_ifs with hA
    · exact (hterm A).trans_eq (by ring)
    · rw [hgood A (by omega), norm_zero]
  refine (sum_le_sum h1).trans ?_
  rw [← sum_filter, ← mul_sum]
  have h2 := sum_powerset_tail_le Rᶜ hε (k + 1 - (#R + #T))
  have h3 : (1 + 2 * ε) ^ #Rᶜ ≤ (1 + 2 * ε) ^ Fintype.card n :=
    pow_le_pow_right₀ (by linarith) (card_le_univ _)
  have h4 : (1 + 2 * ε) ^ #Rᶜ / 2 ^ (k + 1 - (#R + #T)) ≤
      (1 + 2 * ε) ^ Fintype.card n / 2 ^ (k + 1 - (#R + #T)) :=
    div_le_div_of_nonneg_right h3 (by positivity)
  calc 2 * K * τ₀ * ∑ A ∈ Rᶜ.powerset.filter (fun A => k + 1 - (#R + #T) ≤ #A), ε ^ #A ≤
        2 * K * τ₀ * ((1 + 2 * ε) ^ Fintype.card n / 2 ^ (k + 1 - (#R + #T))) :=
        mul_le_mul_of_nonneg_left (h2.trans h4) (by positivity)
    _ = _ := by ring

omit [Fintype S] [DecidableEq S] in
/-- A product density tested against `W`. -/
theorem norm_trace_productOp_mul_le {ρ : n → Matrix (Fin q) (Fin q) ℂ}
    (hρ : ∀ x, (ρ x).PosSemidef ∧ trace (ρ x) = 1) (W : Op n q) :
    ‖trace (productOp ρ * W)‖ ≤ ‖W‖ := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h := Transport.norm_ptrace_prodDens_mul_le (Z := univ) (fun x _ => hρ x) W
  rw [prodDens_univ, Transport.ptrace_apply, expect_univ, smul_smul, card_univ, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hq), one_mul] at h
  have i₀ : Word n q := fun _ => 0
  refine le_trans ?_ h
  have := ProductLaws.norm_entry_le (trace (productOp ρ * W) • (1 : Op n q)) i₀ i₀
  rwa [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at this

/-- The labelled densities are densities if the centers are at least `σ`. -/
theorem labelled_dens {c : n → Matrix (Fin q) (Fin q) ℂ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hc : ∀ x, trace (c x) = 1 ∧ (c x - (σ : ℂ) • 1).PosSemidef) (w : n → Fin q × Fin q) (x : n) :
    (labelled c σ w x).PosSemidef ∧ trace (labelled c σ w x) = 1 := by
  have h := ProductLaws.siteInput_posSemidef (τ := c) (I := (univ : Finset n)) hσ
    (fun y => w y) (mem_univ x) (hc x).2
  have h2 := ProductLaws.trace_siteInput (τ := c) (σ := σ) (I := (univ : Finset n))
    (fun y _ => (hc y).1) (fun y => w y) (mem_univ x)
  rw [ProductLaws.siteInput_of_mem _ (mem_univ x)] at h h2
  exact ⟨h, h2⟩

/-- **The average over the seeds of a stored coordinate times a test**, for an operator `Y` whose
coordinates in the basis `ξ(w)` are the product law times a sum of almost product functions. -/
theorem average_dual_sub_le {Mg : n → Matrix (Fin (m + 2)) S (ZMod q)} (hM : SmallUniform k Mg)
    (a : n → Fin q × Fin q) (s : n → Fin (m + 2) → ZMod q) {c₀ : n → Matrix (Fin q) (Fin q) ℂ}
    {σ : ℝ} (hc₀ : ∀ x, trace (c₀ x) = 1 ∧ (c₀ x - (σ : ℂ) • 1).PosSemidef ∧ ‖c₀ x‖ ≤ 1)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) {ι : Type*} [Fintype ι] (R : ι → Finset n)
    (f : ι → (n → Fin q × Fin q) → ℂ) (hf : ∀ i w w', (∀ x ∈ R i, w x = w' x) → f i w = f i w')
    (K : ι → ℝ) (hK : ∀ i w, ‖f i w‖ ≤ K i) (e : n → Fin q × Fin q → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ x z, ‖e x z‖ ≤ ε) {Y : Op n q}
    (hY : ∀ w, dual c₀ σ w Y = (plaw q m a w : ℂ) * ∑ i, f i w * ∏ x ∈ (R i)ᶜ, (1 + e x (w x)))
    {T : Finset n} {W : Op n q} (hW : SupportedOn T W) :
    ‖((q : ℂ) ^ Fintype.card S)⁻¹ * ∑ l : S → ZMod q,
        (∑ i, f i (shortLabel Mg a l s) * ∏ x ∈ (R i)ᶜ, (1 + e x (shortLabel Mg a l s x))) *
          trace (productOp (labelled c₀ σ (shortLabel Mg a l s)) * W) - trace (Y * W)‖ ≤
      ∑ i, 2 * K i * ‖W‖ * (1 + 2 * ε) ^ Fintype.card n / 2 ^ (k + 1 - (#(R i) + #T)) := by
  set t : (n → Fin q × Fin q) → ℂ := fun w => trace (productOp (labelled c₀ σ w) * W) with ht
  have htT : ∀ w w', (∀ x ∈ T, w x = w' x) → t w = t w' := fun w w' hww =>
    trace_productOp_mul_congr hW (fun x hx => by simp [labelled, hww x hx])
      (fun x _ => by rw [(labelled_dens hσ.le (fun y => ⟨(hc₀ y).1, (hc₀ y).2.1⟩) w x).2,
        (labelled_dens hσ.le (fun y => ⟨(hc₀ y).1, (hc₀ y).2.1⟩) w' x).2])
  have htb : ∀ w, ‖t w‖ ≤ ‖W‖ := fun w =>
    norm_trace_productOp_mul_le (labelled_dens hσ.le (fun y => ⟨(hc₀ y).1, (hc₀ y).2.1⟩) w) W
  rw [trace_eq_sum_dual (fun x => ⟨(hc₀ x).1, (hc₀ x).2.2⟩) hσ hσ1]
  simp only [hY]
  have e1 : ((q : ℂ) ^ Fintype.card S)⁻¹ * ∑ l : S → ZMod q,
        (∑ i, f i (shortLabel Mg a l s) * ∏ x ∈ (R i)ᶜ, (1 + e x (shortLabel Mg a l s x))) *
          t (shortLabel Mg a l s) -
      ∑ w, (plaw q m a w : ℂ) * (∑ i, f i w * ∏ x ∈ (R i)ᶜ, (1 + e x (w x))) * t w =
      ∑ i, (((q : ℂ) ^ Fintype.card S)⁻¹ * ∑ l : S → ZMod q, f i (shortLabel Mg a l s) *
        (∏ x ∈ (R i)ᶜ, (1 + e x (shortLabel Mg a l s x))) * t (shortLabel Mg a l s) -
        ∑ w, (plaw q m a w : ℂ) * (f i w * (∏ x ∈ (R i)ᶜ, (1 + e x (w x))) * t w)) := by
    rw [sum_sub_distrib]
    congr 1
    · simp only [sum_mul, mul_sum]
      rw [sum_comm]
    · simp only [sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun w _ => by ring
  rw [e1]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (average_seed_sub_le hM a s (f i) (hf i) (hK i) e hε he t htT htb).trans_eq ?_
  ring

end Core

/-! ### Operators on the input region -/

section Region
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Finset V}

theorem prod_split₂ {M : Type*} [CommMonoid M] (f : V → Fin q → Fin q → M) (a b : I → Fin q)
    (c d : Out I q) : ∏ x, f x (split I (a, c) x) (split I (b, d) x) =
      (∏ x : I, f x (a x) (b x)) * ∏ x : (Iᶜ : Finset V), f x (c x) (d x) := by
  rw [← prod_mul_prod_compl I]
  congr 1
  · rw [← prod_coe_sort]
    exact prod_congr rfl fun x _ => by rw [split_apply_mem x.2, split_apply_mem x.2]
  · rw [← prod_coe_sort]
    exact prod_congr rfl fun x _ => by
      rw [split_apply_notMem (mem_compl.mp x.2), split_apply_notMem (mem_compl.mp x.2)]

/-- A product that is the identity outside `I` is the embedding of a product on `I`. -/
theorem productOp_eq_embed {M : V → Matrix (Fin q) (Fin q) ℂ} (hM : ∀ x ∉ I, M x = 1) :
    productOp M = embed I (productOp fun x : I => M x) := by
  ext w w'
  obtain ⟨⟨a, c⟩, rfl⟩ := (split I).surjective w
  obtain ⟨⟨b, d⟩, rfl⟩ := (split I).surjective w'
  rw [embed_split, productOp_apply, prod_split₂ (fun x i j => M x i j) a b c d, productOp_apply]
  have h1 : ∏ x : (Iᶜ : Finset V), M x (c x) (d x) = if c = d then 1 else 0 := by
    have h2 : ∀ x : (Iᶜ : Finset V), M x (c x) (d x) = if c x = d x then 1 else 0 := fun x => by
      rw [hM x (mem_compl.mp x.2), one_apply]
    rw [prod_congr rfl fun x _ => h2 x, Fintype.prod_ite_zero, prod_const_one]
    simp only [funext_iff]
  rw [h1]
  split_ifs <;> simp

theorem restrict_productOp {M : V → Matrix (Fin q) (Fin q) ℂ} [NeZero q] (hM : ∀ x ∉ I, M x = 1) :
    restrict I (productOp M) = productOp fun x : I => M x := by
  rw [productOp_eq_embed hM, restrict_embed]

theorem restrict_prodDens [NeZero q] {Z : Finset V} (hZ : Z ⊆ I) (Y : V → Matrix (Fin q) (Fin q) ℂ) :
    restrict I (Transport.prodDens Z Y) = productOp fun x : I => if (x : V) ∈ Z then Y x else 1 := by
  rw [Transport.prodDens, restrict_productOp fun x hx => if_neg fun h => hx (hZ h)]

theorem restrict_mul [NeZero q] {A B : Op V q} (hA : SupportedOn I A) (hB : SupportedOn I B) :
    restrict I (A * B) = restrict I A * restrict I B := by
  rw [← embed_restrict hA, ← embed_restrict hB, ← map_mul, restrict_embed, restrict_embed,
    restrict_embed]

/-- The indicator of one outside word. -/
def oind (o : Out I q) : Out I q → ℂ := fun o' => if o' = o then 1 else 0

theorem sand_oind (o : Out I q) (A : Op V q) (i i' : I → Fin q) :
    sand I (oind o) (oind o) A i i' = A (split I (i, o)) (split I (i', o)) := by
  rw [sand_apply, sum_eq_single o (fun b _ hb => sum_eq_zero fun o' _ => by simp [oind, hb])
    (by simp), sum_eq_single o (fun b _ hb => by simp [oind, hb]) (by simp)]
  simp [oind]

theorem restrict_eq_sum_sand (A : Op V q) :
    restrict I A = ((q : ℂ) ^ #Iᶜ)⁻¹ • ∑ o : Out I q, sand I (oind o) (oind o) A := by
  ext i i'
  rw [restrict_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [sand_oind]

/-- The restriction to `I` of an operator on `R` lives on the sites of `R` in `I`. -/
theorem supportedOn_restrict {R : Finset V} {A : Op V q} (hA : SupportedOn R A) :
    SupportedOn (R.subtype (· ∈ I)) (restrict I A) := by
  rw [restrict_eq_sum_sand]
  exact (SupportedOn.sum fun o _ => supportedOn_sand I hA _ _).smul _

end Region

section Replacement
open ProductLaws Transport

/-! ### The coordinates of the transported densities -/

section Pieces
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {I : Finset V} {m : ℕ}

/-- The one-site corrections `σ' l_{x,w}(H_{z_x}) / p_x(w)` of Lemma 30. -/
def corr (m : ℕ) (c₀ : I → Matrix (Fin q) (Fin q) ℂ) (σ σ' : ℝ) (a z : I → Fin q × Fin q) (x : I)
    (w : Fin q × Fin q) : ℂ :=
  (σ' : ℂ) * coord (c₀ x) σ w (simplex (z x)) / labelLaw q m (a x) w

/-- The sites of `S` in `I`, as a set of sites of `I`. -/
abbrev inI (I S : Finset V) : Finset I := S.subtype (· ∈ I)

omit [Fintype V] [DecidableEq V] in
theorem coord_new {c₀ : I → Matrix (Fin q) (Fin q) ℂ} {σ σ' : ℝ} {a z : I → Fin q × Fin q}
    {τ' : V → Matrix (Fin q) (Fin q) ℂ} (hτ' : ∀ (x : I) w, coord (c₀ x) σ w (τ' x) =
      labelLaw q m (a x) w) (x : I) (w : Fin q × Fin q) :
    coord (c₀ x) σ w (τ' x + (σ' : ℂ) • simplex (z x)) =
      labelLaw q m (a x) w * (1 + corr m c₀ σ σ' a z x w) := by
  have h := (labelLaw_pos (q := q) (m := m) (a x) w).ne'
  rw [map_add, map_smul, hτ', corr, smul_eq_mul]
  field_simp

omit [NeZero q] in
theorem prod_dite_eq {n : Type*} [Fintype n] [DecidableEq n] {R : Finset n}
    (w : n → Fin q × Fin q) (u : R → Fin q × Fin q) (B : n → ℂ) :
    ∏ x, (if h : x ∈ R then (if w x = u ⟨x, h⟩ then (1 : ℂ) else 0) else B x) =
      if u = R.restrict w then ∏ x ∈ Rᶜ, B x else 0 := by
  by_cases hu : u = R.restrict w
  · rw [if_pos hu, ← prod_mul_prod_compl R]
    have h1 : ∏ x ∈ R, (if h : x ∈ R then (if w x = u ⟨x, h⟩ then (1 : ℂ) else 0) else B x) = 1 :=
      prod_eq_one fun x hx => by simp [hx, hu]
    rw [h1, one_mul]
    exact prod_congr rfl fun x hx => by rw [dif_neg (mem_compl.mp hx)]
  · rw [if_neg hu]
    obtain ⟨y, hy⟩ : ∃ y : R, u y ≠ w y := by
      by_contra h
      push Not at h
      exact hu (funext fun y => h y)
    refine prod_eq_zero (mem_univ y.1) ?_
    rw [dif_pos y.2, if_neg (Ne.symm hy)]

/-- **The coordinates of `Ω z`.** In the old product basis `c₀ + σ H_w` the matrix
`Ω z = ξ'(z) + ∑ W α ⊗ ξ'(z)` of Lemma 26 has the coordinates `p(w) C(w)`, where `p` is the product
law of the old labels and `C` is a sum of almost product functions. -/
theorem dual_omega {c₀ : I → Matrix (Fin q) (Fin q) ℂ} {σ σ' : ℝ}
    (hc₀ : ∀ x, (c₀ x).PosSemidef ∧ trace (c₀ x) = 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    {a : I → Fin q × Fin q} {τ' : V → Matrix (Fin q) (Fin q) ℂ}
    (hτ' : ∀ (x : I) w, coord (c₀ x) σ w (τ' x) = labelLaw q m (a x) w)
    {𝒜 : Type*} [Fintype 𝒜] {Sα : 𝒜 → Finset V} (hS : ∀ α, Sα α ⊆ I) {Wα : 𝒜 → Op V q}
    (hW : ∀ α, (Wα α).IsHermitian ∧ SupportedOn (Sα α) (Wα α)) (z : I → Fin q × Fin q) :
    ∃ cα : (α : 𝒜) → (inI I (Sα α) → Fin q × Fin q) → ℝ,
      (∀ α u, |cα α u| ≤ (q ^ 2 * (9 * q + 10) / σ) ^ #(inI I (Sα α)) * ‖Wα α‖) ∧
      ∀ w, dual c₀ σ w (restrict I (prodDens I (siteInput τ' σ' I z) +
          ∑ α, Wα α * prodDens (I \ Sα α) (siteInput τ' σ' I z))) =
        (plaw q m a w : ℂ) * ((∏ x, (1 + corr m c₀ σ σ' a z x (w x))) +
          ∑ α, ((cα α ((inI I (Sα α)).restrict w) : ℂ) /
            ∏ x ∈ inI I (Sα α), (labelLaw q m (a x) (w x) : ℂ)) *
            ∏ x ∈ (inI I (Sα α))ᶜ, (1 + corr m c₀ σ σ' a z x (w x))) := by
  -- expand each correction in the old product basis
  have hexp : ∀ α, ∃ c : (inI I (Sα α) → Fin q × Fin q) → ℝ,
      (∀ u, |c u| ≤ (q ^ 2 * (9 * q + 10) / σ) ^ #(inI I (Sα α)) * ‖Wα α‖) ∧
      restrict I (Wα α) = ∑ u, (c u : ℂ) • prodDens (inI I (Sα α)) (siteInput c₀ σ (inI I (Sα α)) u) :=
    fun α => by
      have hH : (restrict I (Wα α)).IsHermitian := by
        rw [IsHermitian, ← restrict_conjTranspose, (hW α).1.eq]
      obtain ⟨c, h1, h2⟩ := exists_real_expansion (supportedOn_restrict (hW α).2) hH
        (fun x _ => hc₀ x) hσ hσ1
      exact ⟨c, fun u => (h1 u).trans (mul_le_mul_of_nonneg_left (norm_restrict_le _ _)
        (by positivity)), h2⟩
  choose cα hcα hWα using hexp
  refine ⟨cα, hcα, fun w => ?_⟩
  set ξ' := siteInput τ' σ' I z with hξ'
  have hξx : ∀ x : I, ξ' x = τ' x + (σ' : ℂ) • simplex (z x) := fun x => siteInput_of_mem z x.2
  have hsupp : ∀ α, SupportedOn I (prodDens (I \ Sα α) ξ') := fun α =>
    (supportedOn_prodDens _ _).mono sdiff_subset
  rw [map_add, map_sum, dual_add, dual_sum, mul_add, mul_sum]
  congr 1
  · -- the product term
    rw [restrict_prodDens (subset_refl I), dual_productOp, plaw, Complex.ofReal_prod,
      ← prod_mul_distrib]
    refine prod_congr rfl fun x _ => ?_
    rw [if_pos x.2, hξx, coord_new hτ']
  · refine sum_congr rfl fun α _ => ?_
    rw [restrict_mul ((hW α).2.mono (hS α)) (hsupp α), restrict_prodDens sdiff_subset, hWα α,
      Matrix.sum_mul, dual_sum]
    have h1 : ∀ u, dual c₀ σ w ((cα α u : ℂ) • prodDens (inI I (Sα α))
        (siteInput c₀ σ (inI I (Sα α)) u) * productOp fun x : I =>
          if (x : V) ∈ I \ Sα α then ξ' x else 1) = (cα α u : ℂ) *
        (if u = (inI I (Sα α)).restrict w then ∏ x ∈ (inI I (Sα α))ᶜ,
          (labelLaw q m (a x) (w x) * (1 + corr m c₀ σ σ' a z x (w x))) else 0) := fun u => by
      rw [Matrix.smul_mul, dual_smul, prodDens, productOp_mul, dual_productOp]
      congr 1
      rw [← prod_dite_eq w u]
      refine prod_congr rfl fun x _ => ?_
      by_cases hx : x ∈ inI I (Sα α)
      · have hx' : (x : V) ∈ Sα α := (mem_subtype.mp hx)
        rw [if_pos hx, dif_pos hx, if_neg (fun h => (mem_sdiff.mp h).2 hx'), Matrix.mul_one,
          siteInput_of_mem u hx, coord_input (hc₀ x).2 hσ.ne']
      · have hx' : (x : V) ∉ Sα α := fun h => hx (mem_subtype.mpr h)
        rw [if_neg hx, dif_neg hx, if_pos (mem_sdiff.mpr ⟨x.2, hx'⟩), Matrix.one_mul, hξx,
          coord_new hτ']
    rw [sum_congr rfl fun u _ => h1 u]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    -- split the product law
    have h2 : (plaw q m a w : ℂ) = (∏ x ∈ inI I (Sα α), (labelLaw q m (a x) (w x) : ℂ)) *
        ∏ x ∈ (inI I (Sα α))ᶜ, (labelLaw q m (a x) (w x) : ℂ) := by
      rw [plaw, Complex.ofReal_prod, prod_mul_prod_compl]
    have h3 : (∏ x ∈ inI I (Sα α), (labelLaw q m (a x) (w x) : ℂ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun x _ => Complex.ofReal_ne_zero.mpr (labelLaw_pos _ _).ne'
    rw [h2, prod_mul_distrib]
    field_simp

end Pieces

/-! ### Gram forms of the codes -/

section Gram
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (I : Finset V)
  {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {k : ℕ} {δ : ℝ}

omit [DecidableEq Λ] in
/-- The form of an operator of the form `sand` summed over the blocks against product densities. -/
theorem norm_sum_trace_sand_le {ρ : Λ → I → Matrix (Fin q) (Fin q) ℂ}
    (hρ : ∀ lam x, (ρ lam x).PosSemidef ∧ trace (ρ lam x) = 1) (A : Op V q) (Y Y' : Λ × Out I q → ℂ) :
    ‖∑ lam, trace (productOp (ρ lam) * sand I (blk Y lam) (blk Y' lam) A)‖ ≤
      ‖A‖ * vnorm Y * vnorm Y' := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ lam, ‖trace (productOp (ρ lam) * sand I (blk Y lam) (blk Y' lam) A)‖ ≤
        ∑ lam, ‖A‖ * (vnorm (blk Y lam) * vnorm (blk Y' lam)) := sum_le_sum fun lam _ =>
          (norm_trace_productOp_mul_le (hρ lam) _).trans ((norm_sand_le I _ _ A).trans_eq (by ring))
    _ ≤ ‖A‖ * (vnorm Y * vnorm Y') := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_vnorm_blk_mul_le Y Y') (norm_nonneg _)
    _ = _ := by ring

omit [Fintype V] [DecidableEq V] [NeZero q] in
theorem fiberCols_id (u : Λ → Word I q → ℂ) :
    fiberCols I (id : Λ → Λ) (fun _ => (1 : ℂ)) u = u := by
  funext lam
  simp [fiberCols]

omit [NeZero q] in
theorem vnorm_cols_code_sq_le {ξ : Λ → I → Matrix (Fin q) (Fin q) ℂ} {u : Λ → Word I q → ℂ}
    (hu : Hides k δ ξ u) (hδ : 0 ≤ δ) (hξ : ∀ lam x, (ξ lam x).PosSemidef ∧ trace (ξ lam x) = 1)
    (Y : Λ × Out I q → ℂ) :
    vnorm (cols I u *ᵥ Y) ^ 2 ≤ (1 + δ * Fintype.card Λ ^ 2) * vnorm Y ^ 2 := by
  have htr : ∀ lam, trace (productOp (ξ lam)) = 1 := fun lam => by
    rw [trace_productOp']
    exact prod_eq_one fun x _ => (hξ lam x).2
  have h := vnorm_cols_sq_le I hu hδ htr id (fun _ => 1) (b := 1) (B := 1) (fun _ => by simp)
    (fun lam => by simp [Finset.filter_eq']) Y
  rw [fiberCols_id] at h
  simpa using h

/-- **The Gram form of a hiding code against `G'† G'`.** -/
theorem approx_code {ξ : Λ → I → Matrix (Fin q) (Fin q) ℂ} {u : Λ → Word I q → ℂ}
    (hu : Hides k δ ξ u) (hδ : 0 ≤ δ) (hξ : ∀ lam x, (ξ lam x).PosSemidef ∧ trace (ξ lam x) = 1)
    (hsmall : δ * Fintype.card Λ ^ 2 ≤ 1) {G' : Op V q} {vs : ℕ} (hvs : vs ≤ k) {εF : ℝ}
    {D : Finset V → Op V q} (hDs : ∀ S, SupportedOn S (D S)) (hDz : ∀ S, vs < #S → D S = 0)
    (hDn : ∑ S, ‖D S‖ ≤ 4) (hFD : ‖G'ᴴ * G' - ∑ S, D S‖ ≤ εF) (Y Y' : Λ × Out I q → ℂ) :
    ‖star Y ⬝ᵥ (((G' * cols I u)ᴴ * (G' * cols I u)) *ᵥ Y') -
      ∑ lam, trace (productOp (ξ lam) * sand I (blk Y lam) (blk Y' lam) (G'ᴴ * G'))‖ ≤
      (3 * εF + 4 * δ * Fintype.card Λ ^ 2) * vnorm Y * vnorm Y' := by
  have hc : ∀ Y, vnorm (cols I (fiberCols I (id : Λ → Λ) (fun _ => (1 : ℂ)) u) *ᵥ Y) ≤
      Real.sqrt 2 * vnorm Y := fun Y => by
    rw [fiberCols_id]
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (vnorm_nonneg _))
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    have := vnorm_cols_code_sq_le I hu hδ hξ Y
    nlinarith [sq_nonneg (vnorm Y)]
  have h1 := gram_fewBody I hu hδ id (fun _ => 1) (b := 1) (fun _ => by simp) (Real.sqrt_nonneg 2)
    hc hvs hDs hDz hDn hFD Y Y'
  rw [fiberCols_id, Real.sq_sqrt zero_le_two] at h1
  have e1 : ((cols I u)ᴴ * (G'ᴴ * G') * cols I u) = (G' * cols I u)ᴴ * (G' * cols I u) := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [e1] at h1
  have e2 : ∑ S, ∑ L : Λ, star ((fun _ => (1 : ℂ)) L) * (fun _ => (1 : ℂ)) L *
      trace (productOp (ξ L) * sand I (blk Y (id L)) (blk Y' (id L)) (D S)) =
      ∑ lam, trace (productOp (ξ lam) * sand I (blk Y lam) (blk Y' lam) (∑ S, D S)) := by
    simp only [star_one, one_mul, id, map_sum, Matrix.mul_sum, trace_sum]
    exact sum_comm
  rw [e2] at h1
  have h2 := norm_sum_trace_sand_le I hξ (∑ S, D S - G'ᴴ * G') Y Y'
  rw [norm_sub_rev] at h2
  have e3 : ∑ lam, trace (productOp (ξ lam) * sand I (blk Y lam) (blk Y' lam)
      (∑ S, D S - G'ᴴ * G')) = ∑ lam, trace (productOp (ξ lam) * sand I (blk Y lam) (blk Y' lam)
        (∑ S, D S)) - ∑ lam, trace (productOp (ξ lam) * sand I (blk Y lam) (blk Y' lam) (G'ᴴ * G')) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun lam _ => by rw [map_sub, Matrix.mul_sub, trace_sub]
  rw [e3] at h2
  have h3 := norm_add_le (star Y ⬝ᵥ (((G' * cols I u)ᴴ * (G' * cols I u)) *ᵥ Y') -
    ∑ lam, trace (productOp (ξ lam) * sand I (blk Y lam) (blk Y' lam) (∑ S, D S)))
    (∑ lam, trace (productOp (ξ lam) * sand I (blk Y lam) (blk Y' lam) (∑ S, D S)) -
      ∑ lam, trace (productOp (ξ lam) * sand I (blk Y lam) (blk Y' lam) (G'ᴴ * G')))
  rw [sub_add_sub_cancel] at h3
  have h4 : ‖G'ᴴ * G' - ∑ S, D S‖ * vnorm Y * vnorm Y' ≤ εF * vnorm Y * vnorm Y' := by
    have := vnorm_nonneg Y
    have := vnorm_nonneg Y'
    gcongr
  nlinarith [h1, h2, h3, h4]

/-- A sign. -/
def sgn (b : Bool) : ℂ := if b then 1 else -1

theorem star_sgn (b : Bool) : star (sgn b) = sgn b := by cases b <;> simp [sgn]

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

theorem norm_sgn (b : Bool) : ‖sgn b‖ = 1 := by cases b <;> simp [sgn]

/-- The amplitudes `±√(C/N)` of the old columns in a new column. -/
def amp {Sd Λ : Type*} (Cw : Sd × Λ → ℝ) (N : ℕ) (ε : Sd → Bool) (L : Sd × Λ) : ℂ :=
  sgn (ε L.1) * (Real.sqrt (Cw L / N) : ℂ)

theorem star_amp_mul {Sd Λ : Type*} {Cw : Sd × Λ → ℝ} (hC : ∀ L, 0 ≤ Cw L) (N : ℕ)
    (ε : Sd → Bool) (L : Sd × Λ) : star (amp Cw N ε L) * amp Cw N ε L = ((Cw L / N : ℝ) : ℂ) := by
  have h : 0 ≤ Cw L / N := div_nonneg (hC L) (Nat.cast_nonneg N)
  rw [amp, star_mul', star_sgn, Complex.star_def, Complex.conj_ofReal]
  calc sgn (ε L.1) * (Real.sqrt (Cw L / N) : ℂ) * (sgn (ε L.1) * (Real.sqrt (Cw L / N) : ℂ)) =
        (sgn (ε L.1) * sgn (ε L.1)) * ((Real.sqrt (Cw L / N) * Real.sqrt (Cw L / N) : ℝ) : ℂ) := by
        push_cast; ring
    _ = _ := by rw [sgn_mul_self, one_mul, Real.mul_self_sqrt h]

theorem norm_amp_le {Sd Λ : Type*} {Cw : Sd × Λ → ℝ} (hC : ∀ L, 0 ≤ Cw L) (hC1 : ∀ L, Cw L ≤ 4)
    {N : ℕ} (hN : 1 ≤ N) (ε : Sd → Bool) (L : Sd × Λ) : ‖amp Cw N ε L‖ ≤ 2 := by
  rw [amp, norm_mul, norm_sgn, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : Cw L / N ≤ 4 := (div_le_self (hC L) hN').trans (hC1 L)
  calc Real.sqrt (Cw L / N) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h1
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

theorem norm_sub_le_of_chain {a b c d e : ℂ} {x y z w : ℝ} (h1 : ‖a - b‖ ≤ x) (h2 : ‖b - c‖ ≤ y)
    (h3 : ‖c - d‖ ≤ z) (h4 : ‖d - e‖ ≤ w) : ‖a - e‖ ≤ x + y + z + w := by
  have := norm_sub_le_norm_sub_add_norm_sub a b c
  have := norm_sub_le_norm_sub_add_norm_sub a c d
  have := norm_sub_le_norm_sub_add_norm_sub a d e
  linarith

/-- The trace of a matrix supported on `I` against `sand` is a form of a partial trace. -/
theorem trace_restrict_mul_sand {Ω : Op V q} (hΩ : SupportedOn I Ω) (A : Op V q)
    (y y' : Out I q → ℂ) :
    trace (restrict I Ω * sand I y y' A) = star (col I (ind I fun _ => 0) y) ⬝ᵥ
      (ptrace I (Ω * A) *ᵥ col I (ind I fun _ => 0) y') := by
  rw [← sand_mul_left I hΩ, trace_sand]

/-- **Lemma 31, the old columns.** The Gram form of the new columns `V λ`, combinations of the old
columns, against `G† G` is the trace of the new densities against `G₋† G₋`. -/
theorem approx_replacement {Sd D' : Type*} [Fintype Sd] [DecidableEq Sd] [Nonempty Sd]
    [Fintype D'] [DecidableEq D'] {ξo : Sd → I → Matrix (Fin q) (Fin q) ℂ}
    {v : Sd × (Sd × D') → Word I q → ℂ} (hv : Hides k δ (fun L => ξo L.1) v) (hδ : 0 ≤ δ)
    (hξo : ∀ l, trace (productOp (ξo l)) = 1) (hsmall : δ * Fintype.card (Sd × (Sd × D')) ^ 2 ≤ 1 / 8)
    {Cw : Sd × (Sd × D') → ℝ} (hC0 : ∀ L, 0 ≤ Cw L) (hC1 : ∀ L, Cw L ≤ 5 / 4) (ε : Sd → Bool)
    {Ω : Sd × D' → Op V q} (hΩ : ∀ lam, SupportedOn I (Ω lam)) {vs : ℕ} (hvs : vs ≤ k) {εc : ℝ}
    (hεc0 : 0 ≤ εc) (hcore : ∀ lam (T : Finset I) (W : Op I q), #T ≤ vs → SupportedOn T W →
      ‖((Fintype.card Sd : ℂ))⁻¹ * ∑ l, (Cw (l, lam) : ℂ) * trace (productOp (ξo l) * W) -
        trace (restrict I (Ω lam) * W)‖ ≤ εc * ‖W‖)
    (hΩn : ∀ lam (W : Op I q), ‖trace (restrict I (Ω lam) * W)‖ ≤ 2 * ‖W‖)
    {ξn : Sd × D' → V → Matrix (Fin q) (Fin q) ℂ} {ξ' : Sd × D' → I → Matrix (Fin q) (Fin q) ℂ}
    (hξ' : ∀ lam, restrict I (prodDens I (ξn lam)) = productOp (ξ' lam))
    {G G' : Op V q} {εtr : ℝ} (hεtr : 0 ≤ εtr)
    (htr : ∀ lam, ‖ptrace I (Ω lam * (Gᴴ * G)) - ptrace I (prodDens I (ξn lam) * (G'ᴴ * G'))‖ ≤
      εtr)
    {εF : ℝ} {D : Finset V → Op V q} (hDs : ∀ S, SupportedOn S (D S))
    (hDz : ∀ S, vs < #S → D S = 0) (hDn : ∑ S, ‖D S‖ ≤ 4) (hFD : ‖Gᴴ * G - ∑ S, D S‖ ≤ εF)
    (Y Y' : (Sd × D') × Out I q → ℂ) :
    ‖star Y ⬝ᵥ (((G * cols I (fiberCols I Prod.snd (amp Cw (Fintype.card Sd) ε) v))ᴴ *
        (G * cols I (fiberCols I Prod.snd (amp Cw (Fintype.card Sd) ε) v))) *ᵥ Y') -
      ∑ lam, trace (productOp (ξ' lam) * sand I (blk Y lam) (blk Y' lam) (G'ᴴ * G'))‖ ≤
      (4 * εF + 16 * δ * Fintype.card (Sd × (Sd × D')) ^ 2 + 4 * εc + εtr) *
        vnorm Y * vnorm Y' := by
  set N := Fintype.card Sd with hNdef
  have hN : 1 ≤ N := Fintype.card_pos
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  set β := amp Cw N ε with hβ
  set Vc := fiberCols I Prod.snd β v with hVc
  have hvY := vnorm_nonneg Y
  have hvY' := vnorm_nonneg Y'
  have hεF : 0 ≤ εF := (norm_nonneg _).trans hFD
  -- the norm of the new columns
  have hb : ∀ L, ‖β L‖ ≤ 2 := norm_amp_le hC0 (fun L => (hC1 L).trans (by norm_num)) hN ε
  have hfib : ∀ lam, ∑ L ∈ univ.filter (fun L : Sd × (Sd × D') => L.2 = lam), ‖β L‖ ^ 2 ≤ 5 / 4 :=
    fun lam => by
      have hsq : ∀ L, ‖β L‖ ^ 2 = Cw L / N := fun L => by
        have h : star (β L) * β L = ((Cw L / N : ℝ) : ℂ) := star_amp_mul hC0 N ε L
        have h2 : ((‖β L‖ ^ 2 : ℝ) : ℂ) = star (β L) * β L := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
        exact_mod_cast h2.trans h
      simp only [hsq]
      rw [sum_filter, Fintype.sum_prod_type]
      calc ∑ l : Sd, ∑ lam' : Sd × D', (if lam' = lam then Cw (l, lam') / N else 0) =
            ∑ _l : Sd, (5 / 4 : ℝ) / N - ∑ l : Sd, ((5 / 4 : ℝ) / N - Cw (l, lam) / N) := by
            rw [← sum_sub_distrib]
            exact sum_congr rfl fun l _ => by simp
        _ ≤ ∑ _l : Sd, (5 / 4 : ℝ) / N := by
            have : 0 ≤ ∑ l : Sd, ((5 / 4 : ℝ) / N - Cw (l, lam) / N) := sum_nonneg fun l _ => by
              rw [sub_nonneg]
              exact div_le_div_of_nonneg_right (hC1 _) (by positivity)
            linarith
        _ = 5 / 4 := by
            rw [sum_const, card_univ, ← hNdef, nsmul_eq_mul]
            field_simp
  have hcol : ∀ Y, vnorm (cols I Vc *ᵥ Y) ≤ Real.sqrt 2 * vnorm Y := fun Y => by
    have h := vnorm_cols_sq_le I hv hδ (fun L => hξo L.1) Prod.snd β (b := 2) hb hfib Y
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (vnorm_nonneg _))
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith
  -- step 1: the few-body approximation and the hiding code
  have h1 := gram_fewBody I hv hδ Prod.snd β (b := 2) hb (Real.sqrt_nonneg 2) hcol hvs hDs hDz hDn
    hFD Y Y'
  rw [Real.sq_sqrt zero_le_two] at h1
  have e1 : (cols I Vc)ᴴ * (Gᴴ * G) * cols I Vc = (G * cols I Vc)ᴴ * (G * cols I Vc) := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [e1] at h1
  set W : Finset V → (Sd × D') → Op I q := fun S lam => sand I (blk Y lam) (blk Y' lam) (D S)
    with hW
  have e2 : ∑ S, ∑ L : Sd × (Sd × D'), star (β L) * β L *
      trace (productOp (ξo L.1) * sand I (blk Y L.2) (blk Y' L.2) (D S)) =
      ∑ S, ∑ lam, ((N : ℂ)⁻¹ * ∑ l, (Cw (l, lam) : ℂ) * trace (productOp (ξo l) * W S lam)) := by
    refine sum_congr rfl fun S _ => ?_
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun lam _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [star_amp_mul hC0 N ε (l, lam)]
    push_cast
    ring
  rw [e2] at h1
  -- step 2: the average over the old seeds
  have h2 : ‖∑ S, ∑ lam, ((N : ℂ)⁻¹ * ∑ l, (Cw (l, lam) : ℂ) * trace (productOp (ξo l) * W S lam)) -
      ∑ S, ∑ lam, trace (restrict I (Ω lam) * W S lam)‖ ≤ 4 * εc * vnorm Y * vnorm Y' := by
    have hεc : ∀ S lam, ‖(N : ℂ)⁻¹ * ∑ l, (Cw (l, lam) : ℂ) * trace (productOp (ξo l) * W S lam) -
        trace (restrict I (Ω lam) * W S lam)‖ ≤ εc * ‖W S lam‖ := fun S lam => by
      by_cases hS : vs < #S
      · have h0 : W S lam = 0 := by simp only [hW, hDz S hS, map_zero]
        rw [h0]
        simp
      · refine hcore lam (S.subtype (· ∈ I)) _ ?_ (supportedOn_sand I (hDs S) _ _)
        rw [card_subtype]
        exact (card_filter_le _ _).trans (not_lt.mp hS)
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h3 : ∀ S, ‖∑ lam, ((N : ℂ)⁻¹ * ∑ l, (Cw (l, lam) : ℂ) * trace (productOp (ξo l) * W S lam)) -
        ∑ lam, trace (restrict I (Ω lam) * W S lam)‖ ≤ εc * ‖D S‖ * (vnorm Y * vnorm Y') := fun S => by
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((sum_le_sum fun lam _ => (hεc S lam).trans
        (mul_le_mul_of_nonneg_left (norm_sand_le I _ _ _) hεc0)).trans ?_)
      calc ∑ lam, εc * (‖D S‖ * vnorm (blk Y lam) * vnorm (blk Y' lam)) =
            εc * ‖D S‖ * ∑ lam, vnorm (blk Y lam) * vnorm (blk Y' lam) := by
            rw [mul_sum]; exact sum_congr rfl fun lam _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_vnorm_blk_mul_le Y Y')
            (mul_nonneg hεc0 (norm_nonneg _))
    refine (sum_le_sum fun S _ => h3 S).trans ?_
    rw [← sum_mul, ← mul_sum]
    have := mul_le_mul_of_nonneg_left hDn hεc0
    have h4 : 0 ≤ vnorm Y * vnorm Y' := mul_nonneg hvY hvY'
    nlinarith
  -- step 3: back to `F = G† G`
  have e3 : ∑ S, ∑ lam, trace (restrict I (Ω lam) * W S lam) =
      ∑ lam, trace (restrict I (Ω lam) * sand I (blk Y lam) (blk Y' lam) (∑ S, D S)) := by
    simp only [hW, map_sum, Matrix.mul_sum, trace_sum]
    exact sum_comm
  rw [e3] at h2
  have h5 : ‖∑ lam, trace (restrict I (Ω lam) * sand I (blk Y lam) (blk Y' lam) (∑ S, D S)) -
      ∑ lam, trace (restrict I (Ω lam) * sand I (blk Y lam) (blk Y' lam) (Gᴴ * G))‖ ≤
      2 * εF * vnorm Y * vnorm Y' := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h6 : ∀ lam, ‖trace (restrict I (Ω lam) * sand I (blk Y lam) (blk Y' lam) (∑ S, D S)) -
        trace (restrict I (Ω lam) * sand I (blk Y lam) (blk Y' lam) (Gᴴ * G))‖ ≤
        2 * εF * (vnorm (blk Y lam) * vnorm (blk Y' lam)) := fun lam => by
      rw [← trace_sub, ← Matrix.mul_sub, ← map_sub]
      refine (hΩn lam _).trans ?_
      have := norm_sand_le I (blk Y lam) (blk Y' lam) (∑ S, D S - Gᴴ * G)
      rw [norm_sub_rev] at this
      have h7 : ‖Gᴴ * G - ∑ S, D S‖ * vnorm (blk Y lam) * vnorm (blk Y' lam) ≤
          εF * vnorm (blk Y lam) * vnorm (blk Y' lam) := by
        have := vnorm_nonneg (blk Y lam)
        have := vnorm_nonneg (blk Y' lam)
        gcongr
      nlinarith
    refine (sum_le_sum fun lam _ => h6 lam).trans ?_
    rw [← mul_sum]
    have := mul_le_mul_of_nonneg_left (sum_vnorm_blk_mul_le Y Y') (by positivity : (0 : ℝ) ≤ 2 * εF)
    linarith
  -- step 4: Lemma 26
  have h8 : ‖∑ lam, trace (restrict I (Ω lam) * sand I (blk Y lam) (blk Y' lam) (Gᴴ * G)) -
      ∑ lam, trace (productOp (ξ' lam) * sand I (blk Y lam) (blk Y' lam) (G'ᴴ * G'))‖ ≤
      εtr * vnorm Y * vnorm Y' := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h9 : ∀ lam, ‖trace (restrict I (Ω lam) * sand I (blk Y lam) (blk Y' lam) (Gᴴ * G)) -
        trace (productOp (ξ' lam) * sand I (blk Y lam) (blk Y' lam) (G'ᴴ * G'))‖ ≤
        εtr * (vnorm (blk Y lam) * vnorm (blk Y' lam)) := fun lam => by
      rw [← hξ', trace_restrict_mul_sand I (hΩ lam), trace_restrict_mul_sand I
        (supportedOn_prodDens I _), ← dotProduct_sub, ← sub_mulVec]
      refine (norm_form_le _ _ _).trans ?_
      rw [vnorm_col, vnorm_col, vnorm_ind, one_mul, one_mul]
      have := mul_le_mul_of_nonneg_right (htr lam)
        (mul_nonneg (vnorm_nonneg (blk Y lam)) (vnorm_nonneg (blk Y' lam)))
      linarith
    refine (sum_le_sum fun lam _ => h9 lam).trans ?_
    rw [← mul_sum]
    have := mul_le_mul_of_nonneg_left (sum_vnorm_blk_mul_le Y Y') hεtr
    linarith
  have := norm_sub_le_of_chain h1 h2 h5 h8
  refine this.trans (le_of_eq ?_)
  ring

end Gram

/-! ### Averaging over the signs -/

section Signs
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (I : Finset V)

theorem sum_sgn_mul {Sd : Type*} [Fintype Sd] [DecidableEq Sd] (l l' : Sd) :
    ∑ ε : Sd → Bool, sgn (ε l) * sgn (ε l') =
      if l = l' then (Fintype.card (Sd → Bool) : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp [sgn_mul_self]
  · set τ : (Sd → Bool) ≃ (Sd → Bool) :=
      { toFun := fun ε => Function.update ε l (!ε l)
        invFun := fun ε => Function.update ε l (!ε l)
        left_inv := fun ε => by funext x; by_cases hx : x = l <;> simp [hx]
        right_inv := fun ε => by funext x; by_cases hx : x = l <;> simp [hx] } with hτ
    have h1 : ∀ ε : Sd → Bool, sgn ((τ ε) l) * sgn ((τ ε) l') = -(sgn (ε l) * sgn (ε l')) :=
      fun ε => by
        simp only [hτ, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne (Ne.symm h)]
        cases ε l <;> cases ε l' <;> simp [sgn]
    have h2 := Equiv.sum_comp τ fun ε => sgn (ε l) * sgn (ε l')
    simp only [h1, sum_neg_distrib] at h2
    have h3 : (2 : ℂ) * ∑ ε : Sd → Bool, sgn (ε l) * sgn (ε l') = 0 := by
      rw [two_mul]
      nth_rewrite 1 [← h2]
      exact neg_add_cancel _
    exact (mul_eq_zero.mp h3).resolve_left two_ne_zero

variable {Sd D' : Type*} [Fintype Sd] [DecidableEq Sd] [Fintype D'] [DecidableEq D']

omit [Fintype V] [DecidableEq V] in
theorem fiberCols_snd (β : Sd × (Sd × D') → ℂ) (v : Sd × (Sd × D') → Word I q → ℂ)
    (lam : Sd × D') : fiberCols I Prod.snd β v lam = ∑ l, β (l, lam) • v (l, lam) := by
  rw [fiberCols, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_eq_single lam (fun b _ hb => by simp [hb]) (by simp)]
  simp

omit [Fintype V] in
/-- **The average over the signs** removes the cross terms between different old seeds. -/
theorem sum_sgn_vecMulVec {Cw : Sd × (Sd × D') → ℝ} (hC : ∀ L, 0 ≤ Cw L) (N : ℕ)
    (v : Sd × (Sd × D') → Word I q → ℂ) (lam : Sd × D') :
    ∑ ε : Sd → Bool, vecMulVec (fiberCols I Prod.snd (amp Cw N ε) v lam)
        (star (fiberCols I Prod.snd (amp Cw N ε) v lam)) =
      (Fintype.card (Sd → Bool) : ℂ) •
        ∑ l, ((Cw (l, lam) / N : ℝ) : ℂ) • vecMulVec (v (l, lam)) (star (v (l, lam))) := by
  ext i j
  simp only [fiberCols_snd, Matrix.sum_apply, vecMulVec_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.star_apply, star_sum, star_smul, smul_eq_mul, Matrix.smul_apply, sum_mul, mul_sum]
  have h1 : ∀ ε : Sd → Bool, ∑ l', ∑ l, amp Cw N ε (l, lam) * v (l, lam) i *
      (star (amp Cw N ε (l', lam)) * star (v (l', lam) j)) = ∑ l', ∑ l,
        (sgn (ε l) * sgn (ε l')) * ((Real.sqrt (Cw (l, lam) / N) * Real.sqrt (Cw (l', lam) / N) : ℝ) *
          (v (l, lam) i * star (v (l', lam) j))) := fun ε => by
    refine sum_congr rfl fun l' _ => sum_congr rfl fun l _ => ?_
    simp only [amp, star_mul', star_sgn, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun l' _ => ?_
  rw [sum_comm, sum_eq_single l' (fun l _ hl => by
    rw [← sum_mul, sum_sgn_mul, if_neg hl, zero_mul]) (by simp), ← sum_mul, sum_sgn_mul, if_pos rfl,
    Real.mul_self_sqrt (div_nonneg (hC _) (Nat.cast_nonneg N))]

end Signs

/-! ### Bounds on the coordinates -/

section Bounds

theorem norm_prod_one_add_sub_one_le {n : Type*} [DecidableEq n] (s : Finset n) (e : n → ℂ) {ε : ℝ}
    (he : ∀ x, ‖e x‖ ≤ ε) :
    ‖∏ x ∈ s, (1 + e x) - 1‖ ≤ (1 + ε) ^ #s - 1 ∧ ‖∏ x ∈ s, (1 + e x)‖ ≤ (1 + ε) ^ #s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih
    have hε : 0 ≤ ε := (norm_nonneg _).trans (he a)
    have h3 : ‖1 + e a‖ ≤ 1 + ε := (norm_add_le _ _).trans (by rw [norm_one]; linarith [he a])
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ]
    constructor
    · have e1 : (1 + e a) * ∏ x ∈ s, (1 + e x) - 1 = (1 + e a) * (∏ x ∈ s, (1 + e x) - 1) + e a := by
        ring
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have h4 := mul_le_mul h3 h1 (norm_nonneg _) (by linarith)
      nlinarith [he a]
    · rw [norm_mul]
      have h4 := mul_le_mul h3 h2 (norm_nonneg _) (by linarith)
      nlinarith

theorem one_add_pow_le_exp {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ) : (1 + ε) ^ N ≤ Real.exp (ε * N) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) N

theorem exp_le_of_le_small {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 100) : Real.exp t ≤ 1 + 2 * t := by
  have h := Real.exp_bound_div_one_sub_of_interval ht (by linarith)
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Bounds

/-! ### The stored coordinates as functions of the old labels -/

section Coords
variable {n : Type*} [Fintype n] [DecidableEq n] {q m : ℕ} [NeZero q] {𝒜 : Type*} [Fintype 𝒜]

/-- The sets of the pieces: `∅` for the product term and the corrections' sets. -/
def setO (R : 𝒜 → Finset n) : Option 𝒜 → Finset n
  | none => ∅
  | some α => R α

/-- The prefactors of the pieces. -/
def facO (R : 𝒜 → Finset n) (cα : (α : 𝒜) → (R α → Fin q × Fin q) → ℝ) (a : n → Fin q × Fin q) :
    Option 𝒜 → (n → Fin q × Fin q) → ℂ
  | none => fun _ => 1
  | some α => fun w => (cα α ((R α).restrict w) : ℂ) /
      ∏ x ∈ R α, (labelLaw q m (a x) (w x) : ℂ)

/-- The coordinate `C(w)` as a sum of almost product functions. -/
def coordFun (R : 𝒜 → Finset n) (cα : (α : 𝒜) → (R α → Fin q × Fin q) → ℝ) (a : n → Fin q × Fin q)
    (e : n → Fin q × Fin q → ℂ) (w : n → Fin q × Fin q) : ℂ :=
  ∑ i, facO (m := m) R cα a i w * ∏ x ∈ (setO R i)ᶜ, (1 + e x (w x))

omit [NeZero q] in
theorem coordFun_eq (R : 𝒜 → Finset n) (cα : (α : 𝒜) → (R α → Fin q × Fin q) → ℝ)
    (a : n → Fin q × Fin q) (e : n → Fin q × Fin q → ℂ) (w : n → Fin q × Fin q) :
    coordFun (m := m) R cα a e w = (∏ x, (1 + e x (w x))) + ∑ α, ((cα α ((R α).restrict w) : ℂ) /
      ∏ x ∈ R α, (labelLaw q m (a x) (w x) : ℂ)) * ∏ x ∈ (R α)ᶜ, (1 + e x (w x)) := by
  rw [coordFun, Fintype.sum_option]
  simp [facO, setO]

omit [Fintype n] [NeZero q] [DecidableEq n] [Fintype 𝒜] in
theorem facO_congr (R : 𝒜 → Finset n) (cα : (α : 𝒜) → (R α → Fin q × Fin q) → ℝ)
    (a : n → Fin q × Fin q) (i : Option 𝒜) (w w' : n → Fin q × Fin q)
    (h : ∀ x ∈ setO R i, w x = w' x) : facO (m := m) R cα a i w = facO (m := m) R cα a i w' := by
  cases i with
  | none => rfl
  | some α =>
    simp only [facO]
    have h1 : (R α).restrict w = (R α).restrict w' := funext fun x => h x x.2
    rw [h1, prod_congr rfl fun x hx => by rw [h x hx]]

omit [NeZero q] in
theorem star_coordFun (R : 𝒜 → Finset n) (cα : (α : 𝒜) → (R α → Fin q × Fin q) → ℝ)
    (a : n → Fin q × Fin q) {e : n → Fin q × Fin q → ℂ} (he : ∀ x z, star (e x z) = e x z)
    (w : n → Fin q × Fin q) : star (coordFun (m := m) R cα a e w) = coordFun (m := m) R cα a e w := by
  rw [coordFun_eq]
  simp only [star_add, star_sum, star_mul', star_prod, star_div₀, star_one, he, Complex.star_def,
    Complex.conj_ofReal]

omit [Fintype n] [DecidableEq n] in
theorem prod_labelLaw_ge (R : Finset n) (a w : n → Fin q × Fin q) :
    ((q : ℝ) ^ (m + 2))⁻¹ ^ #R ≤ ∏ x ∈ R, labelLaw q m (a x) (w x) := by
  rw [← prod_const]
  refine prod_le_prod (fun _ _ => by positivity) fun x _ => ?_
  refine le_trans (le_of_eq ?_) (le_labelLaw (q := q) (m := m) (a x) (w x))
  rw [pow_add, mul_inv, div_eq_mul_inv]

omit [NeZero q] in
theorem norm_coordFun_sub_one_le (R : 𝒜 → Finset n) (cα : (α : 𝒜) → (R α → Fin q × Fin q) → ℝ)
    (a : n → Fin q × Fin q) {e : n → Fin q × Fin q → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ x z, ‖e x z‖ ≤ ε) {K : 𝒜 → ℝ} (hK : ∀ α w, ‖facO (m := m) R cα a (some α) w‖ ≤ K α)
    (w : n → Fin q × Fin q) :
    ‖coordFun (m := m) R cα a e w - 1‖ ≤
      ((1 + ε) ^ Fintype.card n - 1) + (∑ α, K α) * (1 + ε) ^ Fintype.card n := by
  have h1 := norm_prod_one_add_sub_one_le univ (fun x => e x (w x)) (fun x => he x (w x))
  rw [card_univ] at h1
  rw [coordFun_eq, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add h1.1 ?_)
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun α _ => ?_
  rw [norm_mul]
  have h2 := (norm_prod_one_add_sub_one_le (R α)ᶜ (fun x => e x (w x)) (fun x => he x (w x))).2
  have h3 : (1 + ε) ^ #(R α)ᶜ ≤ (1 + ε) ^ Fintype.card n :=
    pow_le_pow_right₀ (by linarith) (card_le_univ _)
  exact mul_le_mul (hK α w) (h2.trans h3) (norm_nonneg _) ((norm_nonneg _).trans (hK α w))

end Coords

/-! ### Assembling the operations -/

section Assembly
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (I : Finset V)

theorem conj_sum {E : Type*} [Fintype E] (p : E → ℂ) (X : E → Op I q) (G G' : Op V q) (ω : Op V q) :
    G * (embed I (∑ e, p e • X e) * ω) * G' = ∑ e, p e • (G * (embed I (X e) * ω) * G') := by
  simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]

omit [Fintype V] [DecidableEq V] in
theorem sum_vecMulVec_eq_codeDensity {M : Type*} [Fintype M] [Nonempty M] (u : M → Word I q → ℂ) :
    ∑ L, vecMulVec (u L) (star (u L)) = (Fintype.card M : ℂ) • codeDensity u := by
  rw [codeDensity, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    one_smul]

omit [Fintype V] in
/-- `Hides` forces `δ ≥ 0`. -/
theorem Hides.nonneg [NeZero q] {M : Type*} [DecidableEq M] [Nonempty M] {k : ℕ} {δ : ℝ}
    {ξ : M → I → Matrix (Fin q) (Fin q) ℂ} {v : M → Word I q → ℂ} (h : Hides k δ ξ v) : 0 ≤ δ := by
  obtain ⟨L⟩ := ‹Nonempty M›
  have h1 := h ∅ (by simp) 1 (SupportedOn.one _) L L
  have h2 : (1 : ℝ) ≤ ‖(1 : Op I q)‖ := by
    have := ProductLaws.norm_entry_le (1 : Op I q) (fun _ => 0) (fun _ => 0)
    rwa [one_apply_eq, norm_one] at this
  have h3 := (norm_nonneg _).trans h1
  by_contra hneg
  push Not at hneg
  nlinarith

/-- The norm of the Gram matrix of a code against `G'† G'` minus the identity. -/
theorem norm_gram_code_sub_one_le [NeZero q] {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {k : ℕ}
    {δ : ℝ} {ξ : Λ → I → Matrix (Fin q) (Fin q) ℂ} {u : Λ → Word I q → ℂ} (hu : Hides k δ ξ u)
    (hδ : 0 ≤ δ) (hξ : ∀ lam x, (ξ lam x).PosSemidef ∧ trace (ξ lam x) = 1) (G' : Op V q) :
    ‖(G' * cols I u)ᴴ * (G' * cols I u) - 1‖ ≤
      (1 + δ * Fintype.card Λ ^ 2) * ‖G'ᴴ * G' - 1‖ + δ * Fintype.card Λ ^ 2 := by
  have hs : 0 ≤ δ * Fintype.card Λ ^ 2 := by positivity
  refine norm_le_of_form (by positivity) fun Y Y' => ?_
  have e1 : star Y ⬝ᵥ (((G' * cols I u)ᴴ * (G' * cols I u) - 1) *ᵥ Y') =
      star (cols I u *ᵥ Y) ⬝ᵥ ((G'ᴴ * G' - 1) *ᵥ (cols I u *ᵥ Y')) +
      (star Y ⬝ᵥ (((cols I u)ᴴ * (1 : Op V q) * cols I u) *ᵥ Y') - star Y ⬝ᵥ Y') := by
    rw [← form_conj, sub_mulVec, dotProduct_sub, one_mulVec, Matrix.mul_one, conjTranspose_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, sub_mulVec, dotProduct_sub,
      Matrix.mul_assoc]
    ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have htr : ∀ lam, trace (productOp (ξ lam)) = 1 := fun lam => by
    rw [trace_productOp']
    exact prod_eq_one fun x _ => (hξ lam x).2
  have hc : ∀ Y, vnorm (cols I u *ᵥ Y) ≤ Real.sqrt (1 + δ * Fintype.card Λ ^ 2) * vnorm Y :=
    fun Y => by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (vnorm_nonneg _))
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact vnorm_cols_code_sq_le I hu hδ hξ Y
  have h1 : ‖star (cols I u *ᵥ Y) ⬝ᵥ ((G'ᴴ * G' - 1) *ᵥ (cols I u *ᵥ Y'))‖ ≤
      (1 + δ * Fintype.card Λ ^ 2) * ‖G'ᴴ * G' - 1‖ * vnorm Y * vnorm Y' := by
    refine (norm_form_le _ _ _).trans ?_
    have h2 := mul_le_mul (hc Y) (hc Y') (vnorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (vnorm_nonneg _))
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)] at h2
    have := mul_le_mul_of_nonneg_left h2 (norm_nonneg (G'ᴴ * G' - 1))
    nlinarith [mul_nonneg (vnorm_nonneg Y) (vnorm_nonneg Y')]
  have h3 := gram_fiber I hu hδ id (fun _ => 1) (b := 1) (fun _ => by simp)
    (SupportedOn.one (∅ : Finset V)) (by simp) Y Y'
  rw [fiberCols_id, ← form_cols] at h3
  have e2 : ∑ L : Λ, star ((fun _ => (1 : ℂ)) L) * (fun _ => (1 : ℂ)) L *
      trace (productOp (ξ L) * sand I (blk Y (id L)) (blk Y' (id L)) 1) = star Y ⬝ᵥ Y' := by
    simp only [star_one, one_mul, id, sand_one, Matrix.mul_smul, trace_smul, htr, smul_eq_mul,
      mul_one]
    rw [dotProduct, Fintype.sum_prod_type]
    rfl
  rw [e2] at h3
  have h4 := norm_one_op_le (V := V) (q := q)
  have h5 : δ * ‖(1 : Op V q)‖ * (1 * Fintype.card Λ) ^ 2 * vnorm Y * vnorm Y' ≤
      δ * Fintype.card Λ ^ 2 * vnorm Y * vnorm Y' := by
    rw [one_mul]
    have h6 : 0 ≤ (Fintype.card Λ : ℝ) ^ 2 * vnorm Y * vnorm Y' :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (vnorm_nonneg Y)) (vnorm_nonneg Y')
    have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hδ) h6
    calc δ * ‖(1 : Op V q)‖ * (Fintype.card Λ : ℝ) ^ 2 * vnorm Y * vnorm Y' =
          δ * ‖(1 : Op V q)‖ * ((Fintype.card Λ : ℝ) ^ 2 * vnorm Y * vnorm Y') := by ring
      _ ≤ δ * 1 * ((Fintype.card Λ : ℝ) ^ 2 * vnorm Y * vnorm Y') := h7
      _ = _ := by ring
  nlinarith

/-- A product of weak gates of total size at most `1/8` has a Gram matrix within `1/3` of the
identity. -/
theorem norm_gram_sub_one_le {E : Type*} (gate : E → Gate V q) (l : List E)
    (h : totalSize gate l ≤ 1 / 8) :
    ‖(gprod (l.map gate))ᴴ * gprod (l.map gate) - 1‖ ≤ 1 / 3 := by
  have h0 := totalSize_nonneg gate l
  have h1 := norm_gp_sub_filter_le gate (fun _ => false) l
  simp only [List.filter_false, Bool.not_false, List.filter_true, gp_nil] at h1
  have h2 : Real.exp (totalSize gate l) ≤ 8 / 7 := by
    refine (Real.exp_le_exp.mpr h).trans ((Real.exp_bound_div_one_sub_of_interval
      (by norm_num) (by norm_num)).trans (by norm_num))
  have h3 : ‖gp gate l - 1‖ ≤ 1 / 7 := by
    refine h1.trans ?_
    have := mul_le_mul h2 h (by linarith) (by norm_num)
    linarith
  change ‖(gp gate l)ᴴ * gp gate l - 1‖ ≤ 1 / 3
  have e : (gp gate l)ᴴ * gp gate l - 1 = (gp gate l)ᴴ * (gp gate l - 1) + (gp gate l - 1)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  have h4 : ‖gp gate l‖ ≤ 1 + 1 / 7 := by
    have := norm_add_le (gp gate l - 1) 1
    rw [sub_add_cancel] at this
    linarith [norm_one_op_le (V := V) (q := q)]
  refine (add_le_add (norm_mul_le _ _) le_rfl).trans ?_
  rw [l2_opNorm_conjTranspose]
  nlinarith [norm_nonneg (gp gate l - 1), norm_nonneg (gp gate l)]

omit [Fintype V] in
/-- **Why averaging is exact.** Averaging the new columns over the signs, the shifts and the letters
with the weights of Lemma 27 gives back the mixture of the old columns. -/
theorem average_columns {Sd D' A Sh : Type*} [Fintype Sd] [DecidableEq Sd] [Fintype D']
    [DecidableEq D'] [Fintype A] [Fintype Sh] (v : Sd × (Sd × D') → Word I q → ℂ) (g : A → ℝ)
    (Cw : A → Sh → Sd × (Sd × D') → ℝ) (hC : ∀ a s L, 0 ≤ Cw a s L)
    (hex : ∀ L, ∑ a, g a * ((Fintype.card Sh : ℝ)⁻¹ * ∑ s, Cw a s L) = 1) :
    ∑ a, ∑ s, ∑ ε : Sd → Bool,
      ((g a / (Fintype.card Sh * Fintype.card (Sd → Bool)) : ℝ) : ℂ) •
      ∑ lam, vecMulVec (fiberCols I Prod.snd (amp (Cw a s) (Fintype.card Sd) ε) v lam)
        (star (fiberCols I Prod.snd (amp (Cw a s) (Fintype.card Sd) ε) v lam)) =
      ((Fintype.card Sd : ℂ))⁻¹ • ∑ L, vecMulVec (v L) (star (v L)) := by
  have hB : (Fintype.card (Sd → Bool) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ∀ a s, ∑ ε : Sd → Bool, ((g a / (Fintype.card Sh * Fintype.card (Sd → Bool)) : ℝ) : ℂ) •
      ∑ lam, vecMulVec (fiberCols I Prod.snd (amp (Cw a s) (Fintype.card Sd) ε) v lam)
        (star (fiberCols I Prod.snd (amp (Cw a s) (Fintype.card Sd) ε) v lam)) =
      ((g a / Fintype.card Sh : ℝ) : ℂ) • ∑ lam, ∑ l, ((Cw a s (l, lam) / Fintype.card Sd : ℝ) : ℂ) •
        vecMulVec (v (l, lam)) (star (v (l, lam))) := fun a s => by
    set c : ℂ := ((g a / (Fintype.card Sh * Fintype.card (Sd → Bool)) : ℝ) : ℂ)
    calc ∑ ε : Sd → Bool, c • ∑ lam, vecMulVec
          (fiberCols I Prod.snd (amp (Cw a s) (Fintype.card Sd) ε) v lam)
          (star (fiberCols I Prod.snd (amp (Cw a s) (Fintype.card Sd) ε) v lam)) =
          c • ∑ lam, ∑ ε : Sd → Bool, vecMulVec
            (fiberCols I Prod.snd (amp (Cw a s) (Fintype.card Sd) ε) v lam)
            (star (fiberCols I Prod.snd (amp (Cw a s) (Fintype.card Sd) ε) v lam)) := by
          rw [← smul_sum, sum_comm]
      _ = c • ∑ lam, (Fintype.card (Sd → Bool) : ℂ) • ∑ l,
            ((Cw a s (l, lam) / Fintype.card Sd : ℝ) : ℂ) •
              vecMulVec (v (l, lam)) (star (v (l, lam))) := by
          congr 1
          exact sum_congr rfl fun lam _ => sum_sgn_vecMulVec I (hC a s) (Fintype.card Sd) v lam
      _ = _ := by
          rw [smul_sum, smul_sum]
          refine sum_congr rfl fun lam _ => ?_
          rw [smul_smul]
          congr 1
          simp only [c]
          push_cast
          field_simp
  rw [sum_congr rfl fun a _ => sum_congr rfl fun s _ => h1 a s]
  -- collect the coefficients of each old column
  have h2 : ∀ a s, ((g a / Fintype.card Sh : ℝ) : ℂ) • ∑ lam, ∑ l,
      ((Cw a s (l, lam) / Fintype.card Sd : ℝ) : ℂ) • vecMulVec (v (l, lam)) (star (v (l, lam))) =
      ∑ L : Sd × (Sd × D'), ((g a / Fintype.card Sh * (Cw a s L / Fintype.card Sd) : ℝ) : ℂ) •
        vecMulVec (v L) (star (v L)) := fun a s => by
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [smul_sum, sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [smul_sum]
    refine sum_congr rfl fun lam _ => ?_
    rw [smul_smul]
    congr 1
    push_cast
    ring
  simp only [h2]
  -- the weights add up to one for each old column
  have h3 : ∀ L : Sd × (Sd × D'), ∑ a, ∑ s, (g a / Fintype.card Sh * (Cw a s L / Fintype.card Sd)) =
      ((Fintype.card Sd : ℝ))⁻¹ := fun L => by
    calc ∑ a, ∑ s, (g a / Fintype.card Sh * (Cw a s L / Fintype.card Sd)) =
          ((Fintype.card Sd : ℝ))⁻¹ * ∑ a, g a * ((Fintype.card Sh : ℝ)⁻¹ * ∑ s, Cw a s L) := by
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun s _ => ?_
          ring
      _ = ((Fintype.card Sd : ℝ))⁻¹ := by rw [hex L, mul_one]
  calc ∑ a, ∑ s, ∑ L : Sd × (Sd × D'),
        ((g a / Fintype.card Sh * (Cw a s L / Fintype.card Sd) : ℝ) : ℂ) • vecMulVec (v L) (star (v L))
        = ∑ L : Sd × (Sd × D'), ∑ a, ∑ s,
          ((g a / Fintype.card Sh * (Cw a s L / Fintype.card Sd) : ℝ) : ℂ) • vecMulVec (v L) (star (v L)) :=
        (sum_congr rfl fun a _ => sum_comm).trans sum_comm
    _ = ∑ L : Sd × (Sd × D'), ((Fintype.card Sd : ℂ))⁻¹ • vecMulVec (v L) (star (v L)) := by
        refine sum_congr rfl fun L _ => ?_
        simp only [← sum_smul]
        congr 1
        have := congrArg (fun r : ℝ => (r : ℂ)) (h3 L)
        push_cast at this ⊢
        exact this
    _ = _ := by rw [smul_sum]

/-- **The positive weights restore the old input**, coordinate by coordinate: averaged over the new
shifts and letters with the weights `g` of Lemma 27, the stored coordinates are one. -/
theorem coords_average [NeZero q] {m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) {c₀ : I → Matrix (Fin q) (Fin q) ℂ} {σ : ℝ}
    {a : I → Fin q × Fin q} {τ' : V → Matrix (Fin q) (Fin q) ℂ}
    (hτ' : ∀ (x : I) w, ProductLaws.coord (c₀ x) σ w (τ' x) = labelLaw q m (a x) w)
    {Ω : (I → Fin q × Fin q) → Op V q} {Cw : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℝ}
    (hdual : ∀ z w, dual c₀ σ w (restrict I (Ω z)) = (plaw q m a w : ℂ) * (Cw z w : ℂ))
    {g : (I → Fin q × Fin q) → ℝ}
    (hsum : ∑ z, ((∑ a', g a' * plaw q m a' z : ℝ) : ℂ) • Ω z = prodDens I τ')
    (l' : S → ZMod q) (w : I → Fin q × Fin q) :
    ∑ a', g a' * ((((q : ℝ) ^ (m + 2)) ^ Fintype.card I)⁻¹ *
      ∑ s', Cw (shortLabel Mg a' l' s') w) = 1 := by
  have h1 : ∀ a' : I → Fin q × Fin q, (((q : ℝ) ^ (m + 2)) ^ Fintype.card I)⁻¹ *
      ∑ s', Cw (shortLabel Mg a' l' s') w = ∑ z, plaw q m a' z * Cw z w := fun a' => by
    have h0 := average_shortLabel_shift Mg a' l' (fun z => Cw z w)
    exact h0
  simp only [h1, mul_sum]
  rw [sum_comm]
  have hp := (plaw_pos (q := q) (m := m) a w).ne'
  have h2 : (plaw q m a w : ℂ) * ((∑ z, ∑ a', g a' * (plaw q m a' z * Cw z w) : ℝ) : ℂ) =
      (plaw q m a w : ℂ) * 1 := by
    have h3 := congrArg (fun A => dual c₀ σ w (restrict I A)) hsum
    simp only [map_sum, map_smul, dual_sum, dual_smul, hdual] at h3
    rw [restrict_prodDens (subset_refl I), dual_productOp] at h3
    simp only [if_pos (Finset.coe_mem _), hτ'] at h3
    rw [mul_one]
    convert h3 using 1
    · push_cast
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun a' _ => by ring
    · simp [plaw]
  have h4 := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp) h2
  exact_mod_cast h4

end Assembly

/-! ### The numbers -/

section Numbers
open Filter Topology

theorem eventually_mul_rpow_le (A : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, A * x ^ a ≤ x ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop (max A 0),
    eventually_gt_atTop 0] with x h1 h2
  have h3 : x ^ b = x ^ (b - a) * x ^ a := by
    rw [← Real.rpow_add h2]; ring_nf
  rw [h3]
  have h4 : 0 ≤ x ^ a := Real.rpow_nonneg h2.le a
  nlinarith [le_max_left A 0]

theorem eventually_mul_log_le (A : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, A * Real.log x ≤ x ^ b := by
  have h := (isLittleO_log_rpow_atTop hb).def (c := 1 / (|A| + 1)) (by positivity)
  filter_upwards [h, eventually_gt_atTop 1] with x h1 h2
  have h3 : 0 ≤ Real.log x := Real.log_nonneg h2.le
  have h4 : 0 ≤ x ^ b := Real.rpow_nonneg (by linarith) b
  rw [Real.norm_of_nonneg h3, Real.norm_of_nonneg h4] at h1
  have h5 : A * Real.log x ≤ |A| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self A) h3
  have h6 : |A| * Real.log x ≤ |A| * (1 / (|A| + 1) * x ^ b) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
  have h7 : |A| * (1 / (|A| + 1) * x ^ b) ≤ x ^ b := by
    rw [← mul_assoc, mul_one_div]
    exact mul_le_of_le_one_left h4 ((div_le_one (by positivity)).mpr (by linarith))
  linarith

theorem eventually_const_le_rpow (A : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, A ≤ x ^ b :=
  (tendsto_rpow_atTop hb).eventually_ge_atTop A

/-- The numerical facts used in the replacement. -/
structure RNums (q : ℕ) (C c c₁ : ℝ) (X : ℕ) : Prop where
  three_le : (3 : ℝ) ≤ X
  tenC : 10 * C ≤ X
  coeff : (q : ℝ) ^ 4 * (9 * q + 10) * (X : ℝ) ^ 5 * Real.exp ((X : ℝ) ^ (1 / 10 : ℝ)) ≤
    Real.exp ((X : ℝ) ^ (1 / 8 : ℝ))
  eps : (9 * q + 10) * q ^ 2 * C * 200 ≤ (X : ℝ) ^ 13
  tail : (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + ⌊(X : ℝ) ^ (4 / 3 : ℝ)⌋₊ : ℝ) +
    (Real.log 5 + X * Real.log X) / Real.log 2 ≤ ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊
  final : 200 ≤ Real.exp (c₁ * X * Real.log X)
  thr : Transport.threshold C c ≤ (X : ℝ) ^ (1 / 8 : ℝ)
  small : Real.exp (-(X * Real.log X)) ≤ 1 / 100

theorem eventually_rnums (q : ℕ) (C c : ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∀ᶠ X : ℕ in atTop, RNums q C c c₁ X := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the real statements
  have e1 : ∀ᶠ x : ℝ in atTop, Real.log ((q : ℝ) ^ 4 * (9 * q + 10)) + 5 * Real.log x +
      x ^ (1 / 10 : ℝ) ≤ x ^ (1 / 8 : ℝ) := by
    filter_upwards [eventually_const_le_rpow (3 * Real.log ((q : ℝ) ^ 4 * (9 * q + 10)))
      (b := 1 / 8) (by norm_num), eventually_mul_log_le 15 (b := 1 / 8) (by norm_num),
      eventually_mul_rpow_le 3 (a := 1 / 10) (b := 1 / 8) (by norm_num)]
      with x h1 h2 h3
    linarith
  have e2 : ∀ᶠ x : ℝ in atTop, x ^ (1 / 2 : ℝ) + x ^ (4 / 3 : ℝ) +
      (Real.log 5 + x * Real.log x) / Real.log 2 + 1 ≤ x ^ (3 / 2 : ℝ) := by
    filter_upwards [eventually_mul_rpow_le 4 (a := 1 / 2) (b := 3 / 2) (by norm_num),
      eventually_mul_rpow_le 4 (a := 4 / 3) (b := 3 / 2) (by norm_num),
      eventually_mul_log_le (4 / Real.log 2) (b := 1 / 2) (by norm_num),
      eventually_const_le_rpow (4 * (Real.log 5 / Real.log 2 + 1)) (b := 3 / 2) (by norm_num),
      eventually_gt_atTop 0] with x h1 h2 h3 h4 h5
    have h6 : x * x ^ (1 / 2 : ℝ) = x ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' h5.le (by norm_num)]; norm_num
    have h7 : 4 / Real.log 2 * (x * Real.log x) ≤ x ^ (3 / 2 : ℝ) := by
      rw [← h6, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h3 h5.le
    have h8 : (Real.log 5 + x * Real.log x) / Real.log 2 =
        Real.log 5 / Real.log 2 + 1 / 4 * (4 / Real.log 2 * (x * Real.log x)) := by
      field_simp
    rw [h8]
    nlinarith
  have e3 : ∀ᶠ x : ℝ in atTop, Real.log 200 ≤ c₁ * x := by
    filter_upwards [eventually_ge_atTop (Real.log 200 / c₁)] with x hx
    rwa [div_le_iff₀ hc₁, mul_comm] at hx
  have e4 := (tendsto_pow_atTop (n := 13) (by norm_num)).eventually_ge_atTop
    ((9 * q + 10) * q ^ 2 * C * 200 : ℝ)
  have e5 := eventually_const_le_rpow (Transport.threshold C c) (b := 1 / 8) (by norm_num)
  have e6 : ∀ᶠ x : ℝ in atTop, max 5 (10 * C) ≤ x := eventually_ge_atTop _
  -- transfer to natural numbers
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hN.eventually e1, hN.eventually e2, hN.eventually e3, hN.eventually e4,
    hN.eventually e5, hN.eventually e6] with X h1 h2 h3 h4 h5 h6
  have hX5 : (5 : ℝ) ≤ X := (le_max_left _ _).trans h6
  have hX0 : (0 : ℝ) < X := by linarith
  have hlog : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    linarith [Real.exp_one_lt_d9]
  have hxl : (X : ℝ) ≤ X * Real.log X := le_mul_of_one_le_right hX0.le hlog
  refine ⟨by linarith, (le_max_right _ _).trans h6, ?_, h4, ?_, ?_, h5, ?_⟩
  · -- the coefficient bound
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact (Real.exp_pos _).le
    have hK : 0 < (q : ℝ) ^ 4 * (9 * q + 10) := by
      have : (0 : ℝ) < q := by exact_mod_cast hq
      positivity
    have e : (q : ℝ) ^ 4 * (9 * q + 10) * (X : ℝ) ^ 5 * Real.exp ((X : ℝ) ^ (1 / 10 : ℝ)) =
        Real.exp (Real.log ((q : ℝ) ^ 4 * (9 * q + 10)) + 5 * Real.log X +
          (X : ℝ) ^ (1 / 10 : ℝ)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hK,
        show (5 : ℝ) * Real.log X = ((5 : ℕ) : ℝ) * Real.log X by norm_num, Real.exp_nat_mul,
        Real.exp_log hX0]
    rw [e]
    exact Real.exp_le_exp.mpr h1
  · -- the tail
    have f1 := Nat.floor_le (Real.rpow_nonneg hX0.le (1 / 2 : ℝ))
    have f2 := Nat.floor_le (Real.rpow_nonneg hX0.le (4 / 3 : ℝ))
    have f3 := Nat.lt_floor_add_one ((X : ℝ) ^ (3 / 2 : ℝ))
    linarith
  · -- the final constant
    have h7 : Real.log 200 ≤ c₁ * X * Real.log X := by
      have := mul_le_mul_of_nonneg_left hxl hc₁.le
      nlinarith
    calc (200 : ℝ) = Real.exp (Real.log 200) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h7
  · -- the smallness
    have h100 : (100 : ℝ) ≤ Real.exp 5 := by
      have := Real.exp_one_gt_d9
      have h : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith : (2.7 : ℝ) ≤ Real.exp 1) 5]
    calc Real.exp (-(X * Real.log X)) ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
      _ ≤ 1 / 100 := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) h100

end Numbers

end Replacement

/-! ### Linear combinations of the conjugated inputs -/

section Combinations
open ProductLaws Transport


theorem conj_nested {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (I : Finset V)
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (coef : A → B → C → ℂ)
    (Xf : A → B → C → Op I q) (G G' ω : Op V q) :
    G * (embed I (∑ a, ∑ b, ∑ c, coef a b c • Xf a b c) * ω) * G' =
      ∑ a, ∑ b, ∑ c, coef a b c • (G * (embed I (Xf a b c) * ω) * G') := by
  simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]

theorem codeDensity_eq_average {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (I : Finset V)
    {Sd D' A Sh Bo : Type*} [Fintype Sd] [Fintype D'] [Nonempty Sd] [Nonempty D'] [Fintype A]
    [Fintype Sh] [Fintype Bo] (v : Sd × (Sd × D') → Word I q → ℂ) (cf : A → ℝ)
    (Xf : A → Sh → Bo → Op I q)
    (havg : ∑ a, ∑ s, ∑ b, ((cf a : ℝ) : ℂ) • Xf a s b =
      ((Fintype.card Sd : ℂ))⁻¹ • ∑ L, vecMulVec (v L) (star (v L))) :
    codeDensity v = ∑ a, ∑ s, ∑ b,
      ((((Fintype.card (Sd × D') : ℝ))⁻¹ * cf a : ℝ) : ℂ) • Xf a s b := by
  have h1 : (Fintype.card (Sd × (Sd × D')) : ℂ) = (Fintype.card (Sd × D') : ℂ) * Fintype.card Sd := by
    simp only [Fintype.card_prod]; push_cast; ring
  rw [codeDensity, h1, mul_inv, ← smul_smul, ← havg]
  simp only [smul_sum, smul_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]

theorem conj_term {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (I : Finset V) {Λ : Type*}
    [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {G G' B W : Op V q} {φ ψ : Λ → Word I q → ℂ}
    (h : G * cols I φ = B * W * (G' * cols I ψ)) {ω : Op V q} (hω : SupportedOn Iᶜ ω) (r : ℝ) :
    ((((Fintype.card Λ : ℝ))⁻¹ * r : ℝ) : ℂ) •
        (G * (embed I (∑ lam, vecMulVec (φ lam) (star (φ lam))) * ω) * Gᴴ) =
      (r : ℂ) • (B * W * G' * (embed I (codeDensity ψ) * ω) * G'ᴴ * Wᴴ * Bᴴ) := by
  rw [conj_eq_of_factor I h hω, sum_vecMulVec_eq_codeDensity]
  have hN : (Fintype.card Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [map_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  congr 1
  field_simp

end Combinations

section Conv
open ProductLaws Transport

/-! ### Conversion of a product input -/

section Conversion

theorem sum_labelLaw_left {q m : ℕ} [NeZero q] (z : Fin q × Fin q) :
    ∑ a, labelLaw q m a z = 1 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp only [labelLaw, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true, sum_const,
    card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp
  ring

theorem sum_plaw_left {n : Type*} [Fintype n] [DecidableEq n] {q m : ℕ} [NeZero q]
    (y : n → Fin q × Fin q) : ∑ a, plaw q m a y = 1 := by
  simp only [plaw]
  rw [← Fintype.prod_sum fun x a => labelLaw q m a (y x)]
  exact prod_eq_one fun x _ => sum_labelLaw_left _

/-- The average over the shifts, entry by entry. -/
theorem sum_shift_eq {n S κ : Type*} [Fintype n] [DecidableEq n] [Fintype S] [Fintype κ]
    {q m : ℕ} [NeZero q] (Mg : n → Matrix (Fin (m + 2)) S (ZMod q)) (a : n → Fin q × Fin q)
    (l : S → ZMod q) (F : (n → Fin q × Fin q) → Matrix κ κ ℂ) :
    ∑ s', F (shortLabel Mg a l s') = ((Fintype.card (n → Fin (m + 2) → ZMod q) : ℂ)) •
      ∑ y, (plaw q m a y : ℂ) • F y := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hN : (Fintype.card (n → Fin (m + 2) → ZMod q) : ℂ) = ((q : ℂ) ^ (m + 2)) ^ Fintype.card n := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  ext i j
  have h0 := average_shortLabel_shift Mg a l (fun z => F z i j)
  have h1 : (((q : ℝ) ^ (m + 2)) ^ Fintype.card n)⁻¹ •
      ∑ s' : n → Fin (m + 2) → ZMod q, F (shortLabel Mg a l s') i j =
      ∑ y : n → Fin q × Fin q, (∏ x, labelLaw q m (a x) (y x)) • F y i j := h0
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast] at h1
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.sum_apply, hN, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [← inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (pow_ne_zero _ hq)), h1]
  simp [plaw]

/-- **The mean of the labelled densities** over uniform letters and shifts is the product of the
centers. -/
theorem mean_labelled {n S : Type*} [Fintype n] [DecidableEq n] [Fintype S] {q m : ℕ} [NeZero q]
    (Mg : n → Matrix (Fin (m + 2)) S (ZMod q)) (c₀ : n → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ)
    (l : S → ZMod q) :
    ((Fintype.card (n → Fin q × Fin q) * Fintype.card (n → Fin (m + 2) → ZMod q) : ℂ))⁻¹ •
      ∑ a', ∑ s', productOp (labelled c₀ σ (shortLabel Mg a' l s')) = productOp c₀ := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp only [sum_shift_eq Mg _ l (fun z => productOp (labelled c₀ σ z))]
  rw [← smul_sum, sum_comm]
  simp only [← sum_smul]
  have h1 : ∀ y : n → Fin q × Fin q, ∑ a', (plaw q m a' y : ℂ) = 1 := fun y => by
    exact_mod_cast sum_plaw_left y
  simp only [h1, one_smul]
  have h2 : ∑ y : n → Fin q × Fin q, productOp (labelled c₀ σ y) =
      productOp fun x => ((q : ℂ) ^ 2) • c₀ x := by
    have h5 := sum_productOp' (n := n) (q := q) (fun x (z : Fin q × Fin q) =>
      c₀ x + (σ : ℂ) • simplex z)
    refine Eq.trans h5 ?_
    congr 1
    funext x
    rw [sum_add_distrib, ← smul_sum, sum_simplex, smul_zero, add_zero, sum_const, card_univ,
      Fintype.card_prod, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    push_cast
    ring_nf
  rw [h2, productOp_smul', prod_const, card_univ, smul_smul, smul_smul]
  have h3 : (Fintype.card (n → Fin q × Fin q) : ℂ) = ((q : ℂ) ^ 2) ^ Fintype.card n := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  rw [h3]
  have h4 : (Fintype.card (n → Fin (m + 2) → ZMod q) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [show ((((q : ℂ) ^ 2) ^ Fintype.card n * Fintype.card (n → Fin (m + 2) → ZMod q))⁻¹ *
    Fintype.card (n → Fin (m + 2) → ZMod q) * ((q : ℂ) ^ 2) ^ Fintype.card n) = 1 by
    field_simp, one_smul]

/-- Lemma 23 for two codes that hide the same densities. -/
theorem exists_factor_codes {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    {I P : Finset V} (hIP : I ⊆ P) {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {k : ℕ} {δ : ℝ}
    {ξ : Λ → I → Matrix (Fin q) (Fin q) ℂ} {u₁ u₂ : Λ → Word I q → ℂ} (h₁ : Hides k δ ξ u₁)
    (h₂ : Hides k δ ξ u₂) (hδ : 0 ≤ δ) (hξ : ∀ lam x, (ξ lam x).PosSemidef ∧ trace (ξ lam x) = 1)
    (hsmall : δ * Fintype.card Λ ^ 2 ≤ 1 / 100) {G : Op V q} (hG : SupportedOn P G)
    (hF : ‖Gᴴ * G - 1‖ ≤ 1 / 8) {vs : ℕ} (hvs : vs ≤ k) {εF : ℝ} (hεF : εF ≤ 1 / 100)
    {D : Finset V → Op V q} (hDs : ∀ S, SupportedOn S (D S)) (hDz : ∀ S, vs < #S → D S = 0)
    (hDn : ∑ S, ‖D S‖ ≤ 4) (hFD : ‖Gᴴ * G - ∑ S, D S‖ ≤ εF) :
    ∃ B Bi W : Op V q, SupportedOn P B ∧ SupportedOn P Bi ∧ SupportedOn P W ∧
      W ∈ unitary (Op V q) ∧ B * Bi = 1 ∧
      ‖B - 1‖ + ‖Bi - 1‖ ≤ 6 * (2 * (3 * εF + 4 * δ * Fintype.card Λ ^ 2)) ∧
      G * cols I u₁ = B * W * (G * cols I u₂) := by
  have hs0 : 0 ≤ δ * Fintype.card Λ ^ 2 := mul_nonneg hδ (sq_nonneg _)
  have hεF0 : 0 ≤ εF := (norm_nonneg _).trans hFD
  have hA := approx_code I h₁ hδ hξ (by linarith) (G' := G) hvs hDs hDz hDn hFD
  have hB := approx_code I h₂ hδ hξ (by linarith) (G' := G) hvs hDs hDz hDn hFD
  set η : ℝ := 2 * (3 * εF + 4 * δ * Fintype.card Λ ^ 2) with hη
  have h1 : ‖(G * cols I u₁)ᴴ * (G * cols I u₁) - (G * cols I u₂)ᴴ * (G * cols I u₂)‖ ≤ η := by
    refine norm_le_of_form (by positivity) fun Y Y' => ?_
    rw [sub_mulVec, dotProduct_sub]
    have h4 := norm_sub_le_norm_sub_add_norm_sub
      (star Y ⬝ᵥ (((G * cols I u₁)ᴴ * (G * cols I u₁)) *ᵥ Y'))
      (∑ lam, trace (productOp (ξ lam) * sand I (blk Y lam) (blk Y' lam) (Gᴴ * G)))
      (star Y ⬝ᵥ (((G * cols I u₂)ᴴ * (G * cols I u₂)) *ᵥ Y'))
    rw [norm_sub_rev (∑ lam, _)] at h4
    calc _ ≤ _ := h4
      _ ≤ _ := add_le_add (hA Y Y') (hB Y Y')
      _ = _ := by rw [hη]; ring
  have h3 : ‖(G * cols I u₂)ᴴ * (G * cols I u₂) - 1‖ ≤ (1 + 1 / 100) * (1 / 8) + 1 / 100 := by
    refine (norm_gram_code_sub_one_le I h₂ hδ hξ G).trans ?_
    have := mul_le_mul (by linarith : 1 + δ * Fintype.card Λ ^ 2 ≤ 1 + 1 / 100) hF (norm_nonneg _)
      (by norm_num)
    linarith
  have h2 : ‖(G * cols I u₁)ᴴ * (G * cols I u₁) - 1‖ ≤ 1 / 2 := by
    have h4 := norm_sub_le_norm_sub_add_norm_sub ((G * cols I u₁)ᴴ * (G * cols I u₁))
      ((G * cols I u₂)ᴴ * (G * cols I u₂)) 1
    have h5 : η ≤ 2 * (3 * (1 / 100) + 4 * (1 / 100)) := by rw [hη]; linarith
    linarith
  exact exists_factor hIP hG hG u₁ u₂ h1 h2 (h3.trans (by norm_num))

end Conversion

end Conv

end LocalReplacement
end GibbsDepth
