import GibbsDepth.LetterFrames
import GibbsDepth.LocalReplacementAux
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The Gram identity for graded densities

A formal parameter `t` is put into the noise of the input. At the storage sites the densities are maximally
mixed for all `t`. At every other site the one-site vectors deviate from a pure letter to first order in `t`.
A word of gates may act on many sites that are not storage sites, but a term of degree `m` in `t` sees at most
`m` sites where the vectors deviate from the pure letters. So the codes of `ExactCodes.lean` hide the message
from all terms of small degree, and the Gram matrix of the vectors of the code has the expected value up to a
high order in `t`.

* `defect`, `defect_eq_sum`, `defect_term_eq_zero`: the expansion of a matrix element in the deviating sites.
  The terms with few deviating sites are exact.
* `IsGraded`, `isBigO_gram`: **the Gram identity** for a pair of families of frames, up to `O(t ^ n₀)`.
* `gramDens`, `isBigO_gram_cols`, `isBigO_gram_sum`: the same for the matrix `cols` of the columns with an
  environment, and for a sum of words with prefactors `t ^ n`.
* `isPairFrame_of_real`: a holomorphic family of frames at the real points is a pair of frames at the complex
  points, with the conjugate point for the bra. So all Gram matrices are holomorphic in `t`.
* `gradedFrame`, `gradedDens`, `GradedData`: the one-site vectors of the change of scale: `store` at the
  storage sites, and `letterFrame` with the noise amplitude `t η` and the relative deviation `R₀ z + t R₁ z`
  at the other sites. `GradedData.isFrame`, `isPairFrame`, `vnorm_le`, `exists_series`: exact frames, bounds
  and power series.
* `isBigO_gram_graded`: the Gram identity for these vectors.
* `coeff_eq_zero_of_isBigO`: the coefficients of a power series below its order vanish.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset Asymptotics Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace GradedGram
open ExactCodes LetterFrames

/-! ### The expansion in the deviations -/

section Expand
variable {q : ℕ} [NeZero q] {V D Y : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    [DecidableEq D] [Fintype Y]
  {J : ℕ} {U : Finset V} {good : Finset V → Prop} (c : Code q V D Y J U good)
  (p : Word D q) (r : V × Fin (J + 1) → ZMod q) (W : Op V q) (y y' : Word Y q)

/-- The difference between a matrix element of `W` in the code and its value for free letters. -/
def defect (f' f : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ) : ℂ :=
  star (c.vec p r f' y) ⬝ᵥ (W *ᵥ c.vec p r f y') - if y = y' then
    ((q ^ (Fintype.card V * (J + 1)) : ℕ) : ℂ)⁻¹ * ∑ u : V → Word (Fin (J + 1)) q,
      star (prodVec fun x => f' y x (u x)) ⬝ᵥ (W *ᵥ prodVec fun x => f y x (u x)) else 0

theorem defect_add (a' b' a b : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ) :
    defect c p r W y y' (fun y x u => a' y x u + b' y x u) (fun y x u => a y x u + b y x u) =
      ∑ A' : Finset V, ∑ A : Finset V, defect c p r W y y' (fun y x u =>
        if x ∈ A' then b' y x u else a' y x u)
        fun y x u => if x ∈ A then b y x u else a y x u := by
  unfold defect
  simp only [sum_sub_distrib]
  congr 1
  · rw [c.vec_add p r a' b' y, c.vec_add p r a b y', star_sum, sum_dotProduct]
    refine sum_congr rfl fun A' _ => ?_
    rw [mulVec_sum, dotProduct_sum]
  · split_ifs
    · simp only [← mul_sum]
      congr 1
      have h1 : ∀ u : V → Word (Fin (J + 1)) q, star (prodVec fun x => a' y x (u x) + b' y x (u x)) ⬝ᵥ
          (W *ᵥ prodVec fun x => a y x (u x) + b y x (u x)) = ∑ A' : Finset V, ∑ A : Finset V,
            star (prodVec fun x => if x ∈ A' then b' y x (u x) else a' y x (u x)) ⬝ᵥ
              (W *ᵥ prodVec fun x => if x ∈ A then b y x (u x) else a y x (u x)) := fun u => by
        rw [prodVec_add, prodVec_add, star_sum, sum_dotProduct]
        refine sum_congr rfl fun A' _ => ?_
        rw [mulVec_sum, dotProduct_sum]
      rw [sum_congr rfl fun u _ => h1 u, sum_comm]
      exact sum_congr rfl fun A' _ => sum_comm
    · simp

/-- The vectors that deviate from the letters `e` exactly at the sites of `A`. At the sites off `S` they are
not changed. -/
def term (S : Finset V) (e : V → Fin q → ℂ) (A : Finset V)
    (f : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ) (y : Word Y q) (x : V) (u : Word (Fin (J + 1)) q) :
    Fin q → ℂ :=
  if x ∈ A then (if x ∈ S then f y x u - e x else 0) else if x ∈ S then e x else f y x u

theorem defect_eq_sum (S : Finset V) (e : V → Fin q → ℂ)
    (f' f : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ) :
    defect c p r W y y' f' f =
      ∑ A' : Finset V, ∑ A : Finset V, defect c p r W y y' (term S e A' f') (term S e A f) := by
  have h : ∀ f : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ, f = fun y x u =>
      (if x ∈ S then e x else f y x u) + if x ∈ S then f y x u - e x else 0 := fun f => by
    funext y x u
    split_ifs
    · rw [add_sub_cancel]
    · rw [add_zero]
  conv_lhs => rw [h f', h f]
  exact defect_add c p r W y y' _ _ _ _

theorem prodVec_term_eq_zero {S A : Finset V} (e : V → Fin q → ℂ) (h : ¬ A ⊆ S)
    (f : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ) (y : Word Y q) (u : V → Word (Fin (J + 1)) q) :
    prodVec (fun x => term S e A f y x (u x)) = 0 := by
  obtain ⟨x, hx, hxS⟩ := not_subset.mp h
  funext w
  rw [prodVec_apply]
  exact prod_eq_zero (mem_univ x) (by rw [term, if_pos hx, if_neg hxS]; rfl)

theorem vec_term_eq_zero {S A : Finset V} (e : V → Fin q → ℂ) (h : ¬ A ⊆ S)
    (f : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ) (y : Word Y q) : c.vec p r (term S e A f) y =
      0 := by
  rw [Code.vec, sum_eq_zero fun s _ => ?_, smul_zero]
  rw [prodVec_term_eq_zero e h f y fun x => c.letters r s y x, smul_zero]

theorem defect_term_eq_zero_of_not_subset {S A' A : Finset V} (e : V → Fin q → ℂ) (h : ¬ (A' ⊆ S ∧ A ⊆ S))
    (f' f : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ) :
    defect c p r W y y' (term S e A' f') (term S e A f) = 0 := by
  by_cases h1 : A' ⊆ S
  · have h2 : ¬ A ⊆ S := fun h2 => h ⟨h1, h2⟩
    simp only [defect, vec_term_eq_zero c p r e h2 f y', prodVec_term_eq_zero e h2 f y, mulVec_zero,
      dotProduct_zero,
      sum_const_zero, mul_zero, ite_self, sub_zero]
  · simp only [defect, vec_term_eq_zero c p r e h1 f' y, prodVec_term_eq_zero e h1 f' y, star_zero,
      zero_dotProduct,
      sum_const_zero, mul_zero, ite_self, sub_zero]

/-- **Few deviations.** The matrix elements between vectors with few deviating sites are exact. -/
theorem defect_term_eq_zero {W : Op V q} {T : Finset V} (hW : SupportedOn T W) {e : V → Fin q → ℂ}
    {f' f : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ} (hU' : ∀ y, ∀ x ∈ U, f' y x = store)
    (hU : ∀ y, ∀ x ∈ U, f y x = store) (hunit : ∀ y x u, x ∉ T → star (f' y x u) ⬝ᵥ f y x u = 1)
    {A' A : Finset V} (hT : good (T ∩ U)) (hA : good ((A' ∪ A) ∪ (T ∩ U))) :
    defect c p r W y y' (term (T \ U) e A' f') (term (T \ U) e A f) = 0 := by
  by_cases h : A' ⊆ T \ U ∧ A ⊆ T \ U
  swap
  · exact defect_term_eq_zero_of_not_subset c p r W y y' e h f' f
  have hst : ∀ (g : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ) (B : Finset V), B ⊆ T \ U →
      (∀ y, ∀ x ∈ U, g y x = store) → ∀ y, ∀ x ∈ U, term (T \ U) e B g y x = store :=
        fun g B hB hg y x hx => by
    have h1 : x ∉ T \ U := fun h => (mem_sdiff.mp h).2 hx
    funext u
    rw [term, if_neg fun h => h1 (hB h), if_neg h1, hg y x hx]
  rw [defect, c.form_vec p r (hst f' A' h.1 hU') (hst f A h.2 hU) hT hA hW y y' fun hy u u' hu => ?_,
      sub_self]
  rw [sandwich_expand hW, sandwich_expand hW]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  refine prod_congr rfl fun x _ => ?_
  by_cases hx : x ∈ T
  · by_cases hB : x ∈ (A' ∪ A) ∪ (T ∩ U)
    · rw [hu x hB]
    · -- a pure letter
      rw [mem_union, mem_union, not_or, not_or] at hB
      have h1 : x ∈ T \ U := mem_sdiff.mpr ⟨hx, fun h => hB.2 (mem_inter.mpr ⟨hx, h⟩)⟩
      simp only [term, hB.1.1, hB.1.2, h1, if_true, if_false]
  · have h1 : x ∉ T \ U := fun h => hx (mem_sdiff.mp h).1
    have h2 : x ∉ A' := fun h' => h1 (h.1 h')
    have h3 : x ∉ A := fun h' => h1 (h.2 h')
    rw [siteTest_of_notMem w hx, one_mulVec, one_mulVec]
    simp only [term, h1, h2, h3, if_false]
    rw [hunit y x _ hx, hunit y x _ hx]

end Expand

/-! ### Orders of vanishing -/

section Order
variable {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

theorem isBigO_form {ι : Type*} [Fintype ι] {v' v : ℂ → ι → ℂ} {g' g : ℂ → ℂ} {l : Filter ℂ}
    (W : Matrix ι ι ℂ)
    (h' : ∀ i, (fun t => v' t i) =O[l] g') (h : ∀ i, (fun t => v t i) =O[l] g) :
    (fun t => star (v' t) ⬝ᵥ (W *ᵥ v t)) =O[l] fun t => g' t * g t := by
  simp only [dotProduct, mulVec, Pi.star_apply]
  refine IsBigO.sum fun i _ => IsBigO.mul ?_ (IsBigO.sum fun j _ => (h j).const_mul_left _)
  exact IsBigO.of_norm_left (by simpa only [norm_star] using (h' i).norm_left)

theorem isBigO_prodVec {φ : ℂ → V → Fin q → ℂ} {A : Finset V} {l : Filter ℂ}
    (h : ∀ x i, (fun t => φ t x i) =O[l] fun t => if x ∈ A then t else 1) (w : Word V q) :
    (fun t => prodVec (φ t) w) =O[l] fun t => t ^ #A := by
  have h1 : (fun t : ℂ => t ^ #A) = fun t => ∏ x, if x ∈ A then t else 1 := funext fun t => by
    rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]
  rw [h1]
  simp only [prodVec_apply]
  exact IsBigO.finsetProd fun x _ => h x (w x)

theorem isBigO_pow_pow {m n : ℕ} (h : n ≤ m) : (fun t : ℂ => t ^ m) =O[𝓝 0] fun t => t ^ n := by
  have h1 : ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < 1 := by
    have := (continuous_norm (E := ℂ)).tendsto 0
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  refine IsBigO.of_bound 1 (h1.mono fun t ht => ?_)
  rw [norm_pow, norm_pow, one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg t) ht.le h

variable [NeZero q] {D Y : Type*} [Fintype D] [DecidableEq D] [Fintype Y] {J : ℕ} {U : Finset V}
  {good : Finset V → Prop} (c : Code q V D Y J U good) (p : Word D q) (r : V × Fin (J + 1) → ZMod q)

/-- A family of one-site vectors that writes the storage sites, and deviates from the letters `e` to first
order in `t` at the other sites. -/
structure IsGraded (U : Finset V) (e : V → Fin q → ℂ) (f : ℂ → Word Y q → V → Word (Fin (J + 1)) q → Fin q →
    ℂ) :
    Prop where
  store : ∀ t y, ∀ x ∈ U, f t y x = store
  dev : ∀ y, ∀ x ∉ U, ∀ u i, (fun t => f t y x u i - e x i) =O[𝓝 0] fun t => t

theorem IsGraded.isBigO_term {e : V → Fin q → ℂ} {f : ℂ → Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ}
    (hf : IsGraded U e f) (T A : Finset V) (y : Word Y q) (x : V) (u : Word (Fin (J + 1)) q) (i : Fin q) :
    (fun t => term (T \ U) e A (f t) y x u i) =O[𝓝 0] fun t => if x ∈ A then t else 1 := by
  by_cases hA : x ∈ A <;> by_cases hS : x ∈ T \ U
  · simp only [term, hA, hS, if_true]
    exact hf.dev y x (mem_sdiff.mp hS).2 u i
  · simp only [term, hA, hS, if_true, if_false]
    exact isBigO_zero _ _
  · simp only [term, hA, hS, if_true, if_false]
    exact isBigO_const_const _ one_ne_zero _
  · simp only [term, hA, hS, if_false]
    by_cases hx : x ∈ U
    · simp only [hf.store _ y x hx]
      exact isBigO_const_const _ one_ne_zero _
    · have h1 : (fun t : ℂ => t) =O[𝓝 0] fun _ => (1 : ℂ) := by simpa using isBigO_pow_pow (zero_le 1)
      refine (((hf.dev y x hx u i).trans h1).add (isBigO_const_const (e x i) one_ne_zero (𝓝 0))).congr_left
        fun t => ?_
      rw [sub_add_cancel]

theorem IsGraded.isBigO_defect_term {e : V → Fin q → ℂ}
    {f' f : ℂ → Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ} (hf' : IsGraded U e f') (hf : IsGraded U e f)
    (W : Op V q) (y y' : Word Y q) (T A' A : Finset V) :
    (fun t => defect c p r W y y' (term (T \ U) e A' (f' t)) (term (T \ U) e A (f t))) =O[𝓝 0]
      fun t => t ^ (#A' + #A) := by
  have h1 : ∀ {f : ℂ → Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ}, IsGraded U e f →
      ∀ (A : Finset V) y w,
      (fun t => c.vec p r (term (T \ U) e A (f t)) y w) =O[𝓝 0] fun t => t ^ #A := fun hf A y w => by
    simp only [Code.vec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact (IsBigO.sum fun s _ => (isBigO_prodVec (fun x i => hf.isBigO_term T A y x _ i) w).const_mul_left
      _).const_mul_left _
  simp only [pow_add]
  refine IsBigO.sub (isBigO_form W (h1 hf' A' y) (h1 hf A y')) ?_
  split_ifs
  · exact (IsBigO.sum fun u _ => isBigO_form W (isBigO_prodVec fun x i => hf'.isBigO_term T A' y x _ i)
      (isBigO_prodVec fun x i => hf.isBigO_term T A y x _ i)).const_mul_left _
  · exact isBigO_zero _ _

/-- **The order of the defect.** Let `W` be supported on a set `T` with few storage sites. The defect of the
graded vectors, with a prefactor of degree `n`, vanishes to the order `n₀`, if every set of fewer than `n₀ -
n` sites off `U` is good together with `T ∩ U`. -/
theorem IsGraded.isBigO_defect {e : V → Fin q → ℂ}
    {f' f : ℂ → Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ} (hf' : IsGraded U e f') (hf : IsGraded U e f)
    (hunit : ∀ᶠ t in 𝓝 0, ∀ y x u, star (f' t y x u) ⬝ᵥ f t y x u = 1) {T : Finset V} {W : Op V q}
    (hW : SupportedOn T W) {n n₀ : ℕ} (hgood : ∀ B : Finset V, Disjoint B U → #B + n < n₀ →
      good (B ∪ (T ∩ U)))
    (y y' : Word Y q) :
    (fun t => t ^ n * defect c p r W y y' (f' t) (f t)) =O[𝓝 0] fun t => t ^ n₀ := by
  refine IsBigO.congr_left (f₁ := fun t => ∑ A' : Finset V, ∑ A : Finset V, t ^ n *
    defect c p r W y y' (term (T \ U) e A' (f' t)) (term (T \ U) e A (f t))) ?_ fun t => ?_
  swap
  · rw [defect_eq_sum c p r W y y' (T \ U) e (f' t) (f t)]
    simp only [mul_sum]
  refine IsBigO.sum fun A' _ => IsBigO.sum fun A _ => ?_
  by_cases h : A' ⊆ T \ U ∧ A ⊆ T \ U
  swap
  · simp only [defect_term_eq_zero_of_not_subset c p r W y y' e h, mul_zero]
    exact isBigO_zero _ _
  by_cases hc : #(A' ∪ A) + n < n₀
  · have hd : Disjoint (A' ∪ A) U := disjoint_left.mpr fun x hx hU =>
      (mem_sdiff.mp (union_subset h.1 h.2 hx)).2 hU
    have h0 : good (T ∩ U) := by
      simpa using hgood ∅ (disjoint_empty_left _) (by rw [card_empty]; omega)
    have h1 : (fun t => t ^ n * defect c p r W y y' (term (T \ U) e A' (f' t)) (term (T \ U) e A (f t)))
      =ᶠ[𝓝 0]
        fun _ => (0 : ℂ) := hunit.mono fun t ht => by
      dsimp only
      rw [defect_term_eq_zero c p r y y' hW (hf'.store t) (hf.store t) (fun y x u _ => ht y x u) h0
        (hgood _ hd hc), mul_zero]
    exact h1.trans_isBigO (isBigO_zero _ _)
  · refine ((isBigO_refl (fun t : ℂ => t ^ n) (𝓝 0)).mul (hf'.isBigO_defect_term c p r hf W y y' T
      A' A)).trans ?_
    simp only [← pow_add]
    refine isBigO_pow_pow ?_
    have := card_union_le A' A
    omega

/-- **The Gram identity for graded densities.** The bra family `f'` and the ket family `f` are frames of the
densities `ξ t`, and they deviate from pure letters to first order in `t`. The operator `W` acts on a set `T`
with few storage sites and arbitrarily many other sites. Then the matrix elements of `W` between the vectors
of the messages are the expectations in the product densities, up to the order `n₀ - n`. -/
theorem isBigO_gram {e : V → Fin q → ℂ} {f' f : ℂ → Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ}
    (hf' : IsGraded U e f') (hf : IsGraded U e f) {ξ : ℂ → Word Y q → V → Matrix (Fin q) (Fin q) ℂ}
    (hξ : ∀ᶠ t in 𝓝 0, ∀ y x, IsPairFrame (f t y x) (f' t y x) (ξ t y x)) {T : Finset V} {W : Op V q}
    (hW : SupportedOn T W) {n n₀ : ℕ} (hgood : ∀ B : Finset V, Disjoint B U → #B + n < n₀ →
      good (B ∪ (T ∩ U)))
    (y y' : Word Y q) :
    (fun t => t ^ n * (star (c.vec p r (f' t) y) ⬝ᵥ (W *ᵥ c.vec p r (f t) y') -
      if y = y' then trace (productOp (ξ t y) * W) else 0)) =O[𝓝 0] fun t => t ^ n₀ := by
  refine IsBigO.congr' (hf'.isBigO_defect c p r hf (hξ.mono fun t ht y x u => (ht y x).unit u) hW
      hgood y y') ?_
    EventuallyEq.rfl
  refine hξ.mono fun t ht => ?_
  have hq : ((q ^ (Fintype.card V * (J + 1)) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne q))
  dsimp only
  rw [defect]
  congr 2
  split_ifs
  · rw [Code.sum_sandwich_frames (ht y) hW, inv_mul_cancel_left₀ hq]
  · rfl

end Order

/-! ### Columns with an environment -/

section Columns
open LocalReplacement

theorem isBigO_of_entries {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {M : ℂ → Matrix m n ℂ} {g : ℂ → ℂ} {l : Filter ℂ} (h : ∀ i j, (fun t => M t i j) =O[l] g) :
      M =O[l] g := by
  have h1 : ∀ t, M t = ∑ i, ∑ j, M t i j • Matrix.single i j (1 : ℂ) := fun t => by
    conv_lhs => rw [matrix_eq_sum_single (M t)]
    simp only [smul_single, smul_eq_mul, mul_one]
  refine IsBigO.congr_left (IsBigO.sum fun i _ => IsBigO.sum fun j _ => ?_) fun t => (h1 t).symm
  exact IsBigO.trans (IsBigO.of_bound ‖Matrix.single i j (1 : ℂ)‖ (Eventually.of_forall fun t => by
    rw [norm_smul, mul_comm])) (h i j)

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (I : Finset V) {Λ : Type*} [Fintype Λ]
    [DecidableEq Λ]

/-- An entry of the Gram matrix of two column families. -/
theorem gram_cols_apply (φ ψ : Λ → Word I q → ℂ) (A : Op V q) (a a' : Λ × Out I q) :
    ((cols I φ)ᴴ * A * cols I ψ) a a' =
      star (φ a.1) ⬝ᵥ (sand I (oind a.2) (oind a'.2) A *ᵥ ψ a'.1) := by
  have h1 : ∀ (φ : Λ → Word I q → ℂ) (a : Λ × Out I q), cols I φ *ᵥ Pi.single a 1 =
      col I (φ a.1) (oind a.2) :=
    fun φ a => by
      rw [mulVec_single_one]
      rfl
  have h2 := form_conj (cols I φ) A (cols I ψ) (Pi.single a 1) (Pi.single a' 1)
  rw [h1, h1, ← form_sand, mulVec_single_one, Pi.star_single, star_one, single_one_dotProduct] at h2
  exact h2

/-- **The expected Gram matrix** of the operator `A`: it is diagonal in the message, and on the environment it
is the partial expectation of `A` in the product density of the message. -/
def gramDens (ξ : Λ → I → Matrix (Fin q) (Fin q) ℂ) (A : Op V q) : Matrix (Λ × Out I q) (Λ × Out I q) ℂ :=
  of fun a a' => if a.1 = a'.1 then trace (productOp (ξ a.1) * sand I (oind a.2) (oind a'.2) A) else 0

theorem gramDens_sum {ι : Type*} (s : Finset ι) (ξ : Λ → I → Matrix (Fin q) (Fin q) ℂ) (z : ι → ℂ)
    (A : ι → Op V q) : gramDens I ξ (∑ i ∈ s, z i • A i) = ∑ i ∈ s, z i • gramDens I ξ (A i) := by
  ext a a'
  rw [Matrix.sum_apply]
  simp only [gramDens, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rw [map_sum, Matrix.mul_sum, trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  · simp

variable {I} [NeZero q] {D Y : Type*} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y] {J : ℕ}
  {U : Finset I}
  {good : Finset I → Prop} (c : Code q I D Y J U good) (p : Word D q) (r : I × Fin (J + 1) → ZMod q)

/-- **The Gram identity with an environment.** The tiles have the sites `I`, and the operator `A` acts on all
spins and is supported on `R`. -/
theorem isBigO_gram_cols {e : I → Fin q → ℂ} {f' f : ℂ → Word Y q → I → Word (Fin (J + 1)) q → Fin q → ℂ}
    (hf' : IsGraded U e f') (hf : IsGraded U e f) {ξ : ℂ → Word Y q → I → Matrix (Fin q) (Fin q) ℂ}
    (hξ : ∀ᶠ t in 𝓝 0, ∀ y x, IsPairFrame (f t y x) (f' t y x) (ξ t y x)) {R : Finset V} {A : Op V q}
    (hA : SupportedOn R A) {n n₀ : ℕ}
    (hgood : ∀ B : Finset I, Disjoint B U → #B + n < n₀ → good (B ∪ (R.subtype (· ∈ I) ∩ U))) :
    (fun t => t ^ n • ((cols I (c.vec p r (f' t)))ᴴ * A * cols I (c.vec p r (f t)) - gramDens I (ξ t) A))
      =O[𝓝 0]
      fun t => t ^ n₀ := by
  refine isBigO_of_entries fun a a' => ?_
  simp only [Matrix.smul_apply, Matrix.sub_apply, gram_cols_apply, gramDens, of_apply, smul_eq_mul]
  exact isBigO_gram c p r hf' hf hξ (supportedOn_sand I hA _ _) hgood a.1 a'.1

/-- The Gram identity for a sum of words with prefactors. -/
theorem isBigO_gram_sum {e : I → Fin q → ℂ} {f' f : ℂ → Word Y q → I → Word (Fin (J + 1)) q → Fin q → ℂ}
    (hf' : IsGraded U e f') (hf : IsGraded U e f) {ξ : ℂ → Word Y q → I → Matrix (Fin q) (Fin q) ℂ}
    (hξ : ∀ᶠ t in 𝓝 0, ∀ y x, IsPairFrame (f t y x) (f' t y x) (ξ t y x)) {ι : Type*} (s : Finset ι)
    {R : ι → Finset V} {A : ι → Op V q} (hA : ∀ i ∈ s, SupportedOn (R i) (A i)) {n : ι → ℕ} {n₀ : ℕ}
    (hgood : ∀ i ∈ s, ∀ B : Finset I, Disjoint B U → #B + n i < n₀ → good (B ∪ ((R i).subtype (· ∈ I) ∩ U))) :
    (fun t => (cols I (c.vec p r (f' t)))ᴴ * (∑ i ∈ s, t ^ n i • A i) * cols I (c.vec p r (f t)) -
      gramDens I (ξ t) (∑ i ∈ s, t ^ n i • A i)) =O[𝓝 0] fun t => t ^ n₀ := by
  refine IsBigO.congr_left (IsBigO.sum fun i hi =>
    isBigO_gram_cols c p r hf' hf hξ (hA i hi) (hgood i hi)) fun t => ?_
  rw [gramDens_sum, Matrix.mul_sum, Matrix.sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_sub, Matrix.mul_smul, Matrix.smul_mul]

end Columns

/-! ### Coefficients below the order -/

/-- The coefficients of a power series that is `O(t ^ n₀)` vanish below `n₀`. -/
theorem coeff_eq_zero_of_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : ℕ → E} {F : ℂ → E}
    (hs : ∀ᶠ t in 𝓝 0, HasSum (fun k => t ^ k • A k) (F t)) {n₀ : ℕ} (h : F =O[𝓝 0] fun t : ℂ => t ^ n₀) :
    ∀ k < n₀, A k = 0 := by
  let P : FormalMultilinearSeries ℂ ℂ E := fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (A n)
  have hP : ∀ n, P.coeff n = A n := fun n => by simp [P, FormalMultilinearSeries.coeff]
  have hF : HasFPowerSeriesAt F P 0 := hasFPowerSeriesAt_iff.mpr (hs.mono fun t ht => by
    simpa only [hP, zero_add] using ht)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    -- the first nonzero term is of higher order
    have h1 := hF.isBigO_sub_partialSum_pow (k + 1)
    have h2 : ∀ t : ℂ, P.partialSum (k + 1) t = t ^ k • A k := fun t => by
      rw [FormalMultilinearSeries.partialSum, sum_range_succ, sum_eq_zero fun j hj => ?_, zero_add,
        FormalMultilinearSeries.apply_eq_pow_smul_coeff, hP]
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, hP, ih j (mem_range.mp hj)
        ((mem_range.mp hj).trans hk),
        smul_zero]
    simp only [h2, zero_add] at h1
    have h3 : (fun t : ℂ => t ^ k • A k) =O[𝓝 0] fun t : ℂ => t ^ (k + 1) := by
      have h4 : F =O[𝓝 0] fun t : ℂ => t ^ (k + 1) := h.trans (isBigO_pow_pow hk)
      have h5 : (fun t => F t - t ^ k • A k) =O[𝓝 0] fun t : ℂ => t ^ (k + 1) :=
        h1.trans (IsBigO.of_bound 1 (Eventually.of_forall fun t => by simp))
      exact (h4.sub h5).congr_left fun t => sub_sub_cancel _ _
    obtain ⟨C, hC⟩ := h3.bound
    have h6 : ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖A k‖ ≤ C * ‖t‖ := by
      filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht h0
      have h7 : 0 < ‖t‖ ^ k := pow_pos (norm_pos_iff.mpr h0) k
      rw [norm_smul, norm_pow, norm_pow, pow_succ] at ht
      exact le_of_mul_le_mul_left (ht.trans_eq (by ring)) h7
    have h8 : Tendsto (fun t : ℂ => C * ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
      have := ((continuous_norm (E := ℂ)).const_mul C).tendsto 0
      rw [norm_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact norm_le_zero_iff.mp (ge_of_tendsto h8 h6)

/-! ### Frames for complex parameters -/

section Complex
open ComplexConjugate

/-- A holomorphic function that vanishes at the real points of a disc vanishes. -/
theorem eq_zero_of_real {G : ℂ → ℂ} {T : ℝ} (hG : ∀ t, ‖t‖ < T → DifferentiableAt ℂ G t)
    (h0 : ∀ s : ℝ, |s| < T → G s = 0) {t : ℂ} (ht : ‖t‖ < T) : G t = 0 := by
  have hd : DifferentiableOn ℂ G (Metric.ball 0 T) := fun t ht =>
    (hG t (by simpa using ht)).differentiableWithinAt
  have hT : 0 < T := (norm_nonneg t).trans_lt ht
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = 0 := by
    have h1 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun s hs => by simpa using hs
    refine h1.frequently (Eventually.frequently ?_)
    have h2 : ∀ᶠ s : ℝ in 𝓝 0, |s| < T := (continuous_abs.tendsto' 0 0 abs_zero).eventually (gt_mem_nhds hT)
    exact (h2.filter_mono nhdsWithin_le_nhds).mono fun s hs => h0 s hs
  exact (hd.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball 0 T).isPreconnected (Metric.mem_ball_self hT) hfreq (by simpa using ht)

/-- **Frames for complex parameters.** A holomorphic family of vectors that is a frame at the real points is a
pair of frames at all points of the disc, with the vectors at the conjugate point for the bra. -/
theorem isPairFrame_of_real {J q : ℕ} {T : ℝ} {f : ℂ → Word (Fin J) q → Fin q → ℂ}
    {ρ : ℂ → Matrix (Fin q) (Fin q) ℂ} (hf : ∀ t, ‖t‖ < T → ∀ u i, DifferentiableAt ℂ (fun t => f t u i) t)
    (hρ : ∀ t, ‖t‖ < T → ∀ i j, DifferentiableAt ℂ (fun t => ρ t i j) t)
    (h : ∀ s : ℝ, |s| < T → IsFrame (f s) (ρ s)) {t : ℂ} (ht : ‖t‖ < T) :
    IsPairFrame (f t) (f (conj t)) (ρ t) := by
  have hc : ∀ t : ℂ, ‖t‖ < T → ∀ u i, DifferentiableAt ℂ (fun t => star (f (conj t) u i)) t :=
      fun t ht u i => by
    have h1 := (hf (conj t) (by rwa [Complex.norm_conj]) u i).conj_conj
    rwa [Complex.conj_conj] at h1
  constructor
  · intro u
    have h1 := eq_zero_of_real (G := fun t => ∑ i, star (f (conj t) u i) * f t u i - 1)
      (fun t ht => (DifferentiableAt.fun_sum fun i _ => (hc t ht u i).mul (hf t ht u i)).sub_const 1)
      (fun s hs => by
        have h2 := (h s hs).star_dotProduct u
        rw [dotProduct] at h2
        simpa only [Complex.conj_ofReal, sub_eq_zero] using h2) ht
    exact sub_eq_zero.mp h1
  · ext i j
    have h1 := eq_zero_of_real (G := fun t => ∑ u, f t u i * star (f (conj t) u j) - (q : ℂ) ^ J * ρ t i j)
      (fun t ht => (DifferentiableAt.fun_sum fun u _ => (hf t ht u i).mul (hc t ht u j)).sub
        ((hρ t ht i j).const_mul _))
      (fun s hs => by
        have h2 := congrFun (congrFun (h s hs).mean i) j
        rw [Matrix.sum_apply] at h2
        simpa only [Complex.conj_ofReal, sub_eq_zero] using h2) ht
    rw [Matrix.sum_apply]
    exact sub_eq_zero.mp h1

end Complex

/-! ### The frames of the change of scale -/

section Concrete
open ComplexConjugate
variable {q : ℕ} [NeZero q] {V Z : Type*} [DecidableEq V]

/-- **The graded one-site vectors.** The storage sites `U` write their letter. At the other sites the noise
amplitude is `t * η x`, and the relative deviation is `R₀ x z + t R₁ x z` for the label `z`. A pure letter is
the case `η x = 0`. -/
def gradedFrame (U : Finset V) (w : V → Fin q) (η : V → ℝ) (R₀ R₁ : V → Z → Matrix (Fin q) (Fin q) ℂ) (t : ℂ)
    (x : V) (z : Z) : Word (Fin 6) q → Fin q → ℂ :=
  if x ∈ U then store else letterFrame (w x) (t * η x) (R₀ x z + t • R₁ x z)

/-- The graded one-site densities. -/
def gradedDens (U : Finset V) (w : V → Fin q) (η : V → ℝ) (R₀ R₁ : V → Z → Matrix (Fin q) (Fin q) ℂ) (t : ℂ)
    (x : V) (z : Z) : Matrix (Fin q) (Fin q) ℂ :=
  if x ∈ U then (q : ℂ)⁻¹ • 1 else Matrix.single (w x) (w x) 1 + (t * η x) ^ 2 • (R₀ x z + t • R₁ x z)

/-- The hypotheses on the parameters for `‖t‖ ≤ τ`. -/
structure GradedData (U : Finset V) (w : V → Fin q) (η : V → ℝ) (R₀ R₁ : V → Z → Matrix (Fin q) (Fin q) ℂ)
    (τ : ℝ) : Prop where
  eta : ∀ x ∉ U, 2 * (q : ℝ) ^ 3 * (τ * η x) ^ 2 ≤ 1
  mat : ∀ x ∉ U, ∀ z, 8 * (q : ℝ) ^ 2 * (‖R₀ x z - R0 (w x)‖ + τ * ‖R₁ x z‖) ≤ 1
  herm₀ : ∀ x ∉ U, ∀ z, (R₀ x z).IsHermitian
  herm₁ : ∀ x ∉ U, ∀ z, (R₁ x z).IsHermitian
  trace₀ : ∀ x ∉ U, ∀ z, trace (R₀ x z) = 0
  trace₁ : ∀ x ∉ U, ∀ z, trace (R₁ x z) = 0

variable {U : Finset V} {w : V → Fin q} {η : V → ℝ} {R₀ R₁ : V → Z → Matrix (Fin q) (Fin q) ℂ} {τ : ℝ}

namespace GradedData
variable (h : GradedData U w η R₀ R₁ τ)
include h

theorem near {t : ℂ} (ht : ‖t‖ ≤ τ) {x : V} (hx : x ∉ U) (z : Z) : Near (w x) (t * η x)
    (R₀ x z + t • R₁ x z) where
  eta := by
    refine le_trans ?_ (h.eta x hx)
    rw [norm_mul, Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
    gcongr
  mat := by
    refine le_trans ?_ (h.mat x hx z)
    have h1 : R₀ x z + t • R₁ x z - R0 (w x) = R₀ x z - R0 (w x) + t • R₁ x z := by abel
    have h2 : ‖R₀ x z + t • R₁ x z - R0 (w x)‖ ≤ ‖R₀ x z - R0 (w x)‖ + τ * ‖R₁ x z‖ := by
      rw [h1]
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    gcongr

/-- The graded vectors are frames at the real points, in particular at `t = 1`. -/
theorem isFrame (hq : 2 ≤ q) {s : ℝ} (hs : |s| ≤ τ) (x : V) (z : Z) :
    IsFrame (gradedFrame U w η R₀ R₁ s x z) (gradedDens U w η R₀ R₁ s x z) := by
  by_cases hx : x ∈ U
  · rw [gradedFrame, gradedDens, if_pos hx, if_pos hx]
    exact isFrame_store 5 q
  · have h1 := h.near (t := s) (by rwa [Complex.norm_real]) hx z
    rw [gradedFrame, gradedDens, if_neg hx, if_neg hx]
    rw [← Complex.ofReal_mul] at h1 ⊢
    refine isFrame_letterFrame hq h1 ((h.herm₀ x hx z).add ?_) ?_
    · rw [IsHermitian, conjTranspose_smul, (h.herm₁ x hx z).eq, Complex.star_def, Complex.conj_ofReal]
    · rw [trace_add, trace_smul, h.trace₀ x hx z, h.trace₁ x hx z, smul_zero, add_zero]

theorem differentiableAt_frame (hq : 2 ≤ q) {t : ℂ} (ht : ‖t‖ ≤ τ) (x : V) (z : Z)
    (u : Word (Fin 6) q) (i : Fin q) :
    DifferentiableAt ℂ (fun t => gradedFrame U w η R₀ R₁ t x z u i) t := by
  by_cases hx : x ∈ U
  · simp only [gradedFrame, if_pos hx]
    exact differentiableAt_const _
  · simp only [gradedFrame, if_neg hx, letterFrame, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : DifferentiableAt ℂ (fun t : ℂ => t * (η x : ℂ)) t := differentiableAt_id.mul_const _
    refine (h1.mul (differentiableAt_letterPart hq (h.near ht hx z) h1 (fun i j => ?_) u i)).const_add _
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (differentiableAt_id.mul_const _).const_add _

omit h in
theorem differentiable_dens (x : V) (z : Z) (i j : Fin q) :
    Differentiable ℂ fun t => gradedDens U w η R₀ R₁ t x z i j := by
  by_cases hx : x ∈ U
  · simp only [gradedDens, if_pos hx]
    exact differentiable_const _
  · simp only [gradedDens, if_neg hx, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop

/-- **The graded vectors are pairs of frames** at all complex points of the disc. -/
theorem isPairFrame (hq : 2 ≤ q) {t : ℂ} (ht : ‖t‖ < τ) (x : V) (z : Z) :
    IsPairFrame (gradedFrame U w η R₀ R₁ t x z) (gradedFrame U w η R₀ R₁ (conj t) x z)
      (gradedDens U w η R₀ R₁ t x z) :=
  isPairFrame_of_real (f := fun t => gradedFrame U w η R₀ R₁ t x z) (ρ := fun t =>
      gradedDens U w η R₀ R₁ t x z)
    (fun _ ht u i => h.differentiableAt_frame hq ht.le x z u i)
    (fun _ _ i j => (differentiable_dens x z i j).differentiableAt) (fun _ hs => h.isFrame hq hs.le x z) ht

/-- The vectors are close to unit vectors, for complex parameters too. -/
theorem vnorm_le (hq : 2 ≤ q) {t : ℂ} (ht : ‖t‖ ≤ τ) {x : V} (hx : x ∉ U) (z : Z) (u : Word (Fin 6) q) :
    vnorm (gradedFrame U w η R₀ R₁ t x z u) ≤ 1 + ‖t‖ * |η x| * (2 * (q : ℝ) ^ 3) := by
  rw [gradedFrame, if_neg hx, letterFrame]
  refine (vnorm_add_le _ _).trans (add_le_add ((isFrame_const 0 (w x)).unit fun i => i.elim0).le ?_)
  rw [vnorm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (vnorm_letterPart_le hq (h.near ht hx z) u) (by positivity)

/-- The graded vectors deviate from the letters `w` to first order. -/
theorem isGraded (hq : 2 ≤ q) (hτ : 0 < τ) {Y : Type*} [Fintype Y] (z : Word Y q → V → Z) :
    IsGraded U (fun x => Pi.single (w x) 1) fun t y x => gradedFrame U w η R₀ R₁ t x (z y x) where
  store t y x hx := by rw [gradedFrame, if_pos hx]
  dev y x hx u i := by
    have h1 : ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < τ := by
      have := (continuous_norm (E := ℂ)).tendsto 0
      rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds hτ)
    refine IsBigO.of_bound (|η x| * (2 * (q : ℝ) ^ 3)) (h1.mono fun t ht => ?_)
    have h2 : ‖letterPart (w x) (t * η x) (R₀ x (z y x) + t • R₁ x (z y x)) u i‖ ≤ 2 * (q : ℝ) ^ 3 := by
      refine le_trans ?_ (vnorm_letterPart_le hq (h.near ht.le hx (z y x)) u)
      refine le_of_sq_le_sq ?_ (vnorm_nonneg _)
      rw [vnorm_sq]
      exact single_le_sum (f := fun k => ‖letterPart (w x) (t * η x) (R₀ x (z y x) + t • R₁ x (z y x)) u k‖
        ^ 2)
        (fun k _ => sq_nonneg _) (mem_univ i)
    rw [gradedFrame, if_neg hx, letterFrame, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply,
      smul_eq_mul, norm_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖t‖ * |η x| * ‖letterPart (w x) (t * η x) (R₀ x (z y x) + t • R₁ x (z y x)) u i‖ ≤
          ‖t‖ * |η x| * (2 * (q : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = |η x| * (2 * (q : ℝ) ^ 3) * ‖t‖ := by ring

/-- **The graded vectors as power series.** The coefficient of `t ^ 0` is the frame of the pure letters, and
the other coefficients are small with the noise. -/
theorem exists_series (hq : 2 ≤ q) (hτ : 0 < τ) :
    ∃ a : ℕ → V → Z → Word (Fin 6) q → Fin q → ℂ,
      (∀ x z u, a 0 x z u = if x ∈ U then store u else Pi.single (w x) 1) ∧
      (∀ n, ∀ x ∈ U, ∀ z u, a (n + 1) x z u = 0) ∧
      (∀ n x z u, vnorm (a (n + 1) x z u) ≤ |η x| * (2 * (q : ℝ) ^ 3) / τ ^ n) ∧
      ∀ t : ℂ, ‖t‖ < τ → ∀ x z u, HasSum (fun n => t ^ n • a n x z u) (gradedFrame U w η R₀ R₁ t x z u) := by
  classical
  have h1 : ∀ x z u, ∃ b : ℕ → Fin q → ℂ, (∀ n, vnorm (b n) ≤ 2 * (q : ℝ) ^ 3 / τ ^ n) ∧ (x ∉ U →
      ∀ t : ℂ, ‖t‖ < τ → HasSum (fun n => t ^ n • b n) (letterPart (w x) (t * η x)
        (R₀ x z + t • R₁ x z) u)) :=
    fun x z u => by
      by_cases hx : x ∈ U
      · exact ⟨fun _ => 0, fun n => by rw [vnorm_zero]; positivity, fun h => absurd hx h⟩
      · obtain ⟨b, hb, hs⟩ := exists_letterPart_series hq (w := w x) (η := fun t => t * η x)
          (R := fun t => R₀ x z + t • R₁ x z) hτ (fun t ht => h.near ht hx z)
          (fun t _ => differentiableAt_id.mul_const _) (fun t _ i j => by
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            exact (differentiableAt_id.mul_const _).const_add _) u
        exact ⟨b, hb, fun _ => hs⟩
  choose b hb hs using h1
  refine ⟨fun n x z u => match n with
    | 0 => if x ∈ U then store u else Pi.single (w x) 1
    | n + 1 => if x ∈ U then 0 else (η x : ℂ) • b x z u n, fun x z u => rfl, fun n x hx z u => if_pos hx,
    fun n x z u => ?_, fun t ht x z u => ?_⟩
  · dsimp only
    split_ifs
    · rw [vnorm_zero]; positivity
    · rw [vnorm_smul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hb x z u n) (abs_nonneg _)
  · refine (hasSum_nat_add_iff' 1).mp ?_
    rw [sum_range_one, pow_zero, one_smul]
    dsimp only
    by_cases hx : x ∈ U
    · simp only [gradedFrame, if_pos hx, smul_zero, sub_self]
      exact hasSum_zero
    · simp only [gradedFrame, if_neg hx, letterFrame, add_sub_cancel_left]
      have h2 := (hs x z u hx t ht).const_smul (t * η x)
      have h3 : (fun n => t ^ (n + 1) • (η x : ℂ) • b x z u n) = fun n =>
        (t * (η x : ℂ)) • t ^ n • b x z u n :=
        funext fun n => by
          rw [smul_smul, smul_smul]
          congr 1
          ring
      rw [h3]
      exact h2

end GradedData

open LocalReplacement in
/-- **The Gram identity for the change of scale.** The vectors of the code with the graded one-site vectors,
for labels `z y x` that depend on the message `y`, have the expected Gram matrix up to the order `n₀` in `t`,
for a sum of words `t ^ n i • A i` whose supports have few storage sites. -/
theorem isBigO_gram_graded {q : ℕ} [NeZero q] (hq : 2 ≤ q) {V : Type*} [Fintype V] [DecidableEq V]
    {I : Finset V}
    {D Y Z : Type*} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y] {U : Finset I}
    {good : Finset I → Prop} (c : Code q I D Y 5 U good) (p : Word D q) (r : I × Fin 6 → ZMod q)
    {w : I → Fin q} {η : I → ℝ} {R₀ R₁ : I → Z → Matrix (Fin q) (Fin q) ℂ} {τ : ℝ}
      (h : GradedData U w η R₀ R₁ τ)
    (hτ : 0 < τ) (z : Word Y q → I → Z) {ι : Type*} (s : Finset ι) {R : ι → Finset V} {A : ι → Op V q}
    (hA : ∀ i ∈ s, SupportedOn (R i) (A i)) {n : ι → ℕ} {n₀ : ℕ}
    (hgood : ∀ i ∈ s, ∀ B : Finset I, Disjoint B U → #B + n i < n₀ → good (B ∪ ((R i).subtype (· ∈ I) ∩ U))) :
    (fun t => (cols I (c.vec p r fun y x => gradedFrame U w η R₀ R₁ (conj t) x (z y x)))ᴴ *
        (∑ i ∈ s, t ^ n i • A i) * cols I (c.vec p r fun y x => gradedFrame U w η R₀ R₁ t x (z y x)) -
      gramDens I (fun y x => gradedDens U w η R₀ R₁ t x (z y x)) (∑ i ∈ s, t ^ n i • A i)) =O[𝓝 0]
      fun t => t ^ n₀ := by
  have h1 : ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < τ := by
    have := (continuous_norm (E := ℂ)).tendsto 0
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds hτ)
  have h2 := h.isGraded hq hτ z
  have h3 : IsGraded U (fun x => Pi.single (w x) 1) fun t y x => gradedFrame U w η R₀ R₁ (conj t)
      x (z y x) := by
    refine ⟨fun t y x hx => h2.store (conj t) y x hx, fun y x hx u i => ?_⟩
    have h4 := (h2.dev y x hx u i).comp_tendsto (Complex.continuous_conj.tendsto' 0 0 (map_zero _))
    exact h4.trans (IsBigO.of_bound 1 (Eventually.of_forall fun t => by simp))
  exact isBigO_gram_sum c p r h3 h2 (h1.mono fun t ht y x => h.isPairFrame hq ht x (z y x)) s hA hgood

end Concrete

end GradedGram
end GibbsDepth
