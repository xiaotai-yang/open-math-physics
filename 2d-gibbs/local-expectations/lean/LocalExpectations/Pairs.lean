import GibbsDepth.Assembly
import GibbsDepth.FreeCircuits

/-!
# Pairs of spins, and matrices as vectors

A matrix with rows on one set of spins and columns on another one is a vector on all these spins. This file
has the rules for such vectors. They are used for the branches of the measurement, whose columns are the
registers.

* `pair ι κ Z`: the operator that prepares, from blank spins, the sum of `|a⟩|a⟩` over all letters at every
  pair `ι x`, `κ x`, `x ∈ Z`. An operator `A` on `Z`, applied to the first copy of the pairs, is the matrix
  `A` as a vector (`extend_pair_single`).
* `pair_union`: the pairs of two disjoint sets.
* `pair_gram`: `P† (F ⊗ 1) P = Tr_Z F ⊗ |0⟩⟨0|`. So the second copy of the spins in `Z` purifies them.
* `extend_transpose_pair`: on the pairs, an operator at the first copy is its transpose at the second one.
* `asVector`: a matrix as a vector. `asVector_mul_left`, `asVector_mul_right`: products from the left act on
  the rows, and products from the right act on the columns by the transpose.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations

namespace BranchVector

/-! ### Pairs of spins in the maximally entangled state -/

theorem boole_mul_boole (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℂ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

section Pair
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]
  {ι κ : V ↪ W} {Z Z₁ Z₂ : Finset V}

/-- The spins of the two copies of `Z`. -/
def both (ι κ : V ↪ W) (Z : Finset V) : Finset W := Z.map ι ∪ Z.map κ

theorem mem_both {y : W} : y ∈ both ι κ Z ↔ ∃ x ∈ Z, ι x = y ∨ κ x = y := by
  simp only [both, mem_union, mem_map]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    exacts [⟨x, hx, Or.inl rfl⟩, ⟨x, hx, Or.inr rfl⟩]
  · rintro ⟨x, hx, rfl | rfl⟩
    exacts [Or.inl ⟨x, hx, rfl⟩, Or.inr ⟨x, hx, rfl⟩]

theorem left_mem_both {x : V} (hx : x ∈ Z) : ι x ∈ both ι κ Z := mem_both.mpr ⟨x, hx, Or.inl rfl⟩

theorem right_mem_both {x : V} (hx : x ∈ Z) : κ x ∈ both ι κ Z := mem_both.mpr ⟨x, hx, Or.inr rfl⟩

theorem both_union [DecidableEq V] : both ι κ (Z₁ ∪ Z₂) = both ι κ Z₁ ∪ both ι κ Z₂ := by
  ext y
  simp only [mem_union, mem_both]
  constructor
  · rintro ⟨x, hx | hx, h⟩
    exacts [Or.inl ⟨x, hx, h⟩, Or.inr ⟨x, hx, h⟩]
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    exacts [⟨x, Or.inl hx, h⟩, ⟨x, Or.inr hx, h⟩]

theorem disjoint_both (hd : ∀ x y, ι x ≠ κ y) (h : Disjoint Z₁ Z₂) :
    Disjoint (both ι κ Z₁) (both ι κ Z₂) := by
  refine disjoint_left.mpr fun y hy hy' => ?_
  obtain ⟨x, hx, h1⟩ := mem_both.mp hy
  obtain ⟨x', hx', h2⟩ := mem_both.mp hy'
  have key : x = x' := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ι.injective (h1.trans h2.symm)
    · exact absurd (h1.trans h2.symm) (hd _ _)
    · exact absurd (h2.trans h1.symm) (hd _ _)
    · exact κ.injective (h1.trans h2.symm)
  exact disjoint_left.mp h hx (key ▸ hx')

/-- **The pair operator.** On blank spins it prepares the sum of `|a⟩|a⟩` over all letters `a` at every pair
`ι x, κ x`, `x ∈ Z`. It vanishes on all other words of these spins. -/
def pair (ι κ : V ↪ W) (Z : Finset V) : Op W q := of fun i j =>
  if AgreeOff (both ι κ Z) i j ∧ (∀ y ∈ both ι κ Z, j y = 0) ∧ ∀ x ∈ Z, i (ι x) = i (κ x) then 1 else 0

theorem pair_apply (i j : Word W q) : pair ι κ Z i j =
    if AgreeOff (both ι κ Z) i j ∧ (∀ y ∈ both ι κ Z, j y = 0) ∧ ∀ x ∈ Z, i (ι x) = i (κ x) then 1 else 0 :=
  rfl

theorem supportedOn_pair : SupportedOn (both ι κ Z) (pair ι κ Z : Op W q) where
  zero i j h := by rw [pair_apply]; exact if_neg fun h1 => h h1.1
  same i j i' j' h h' hi hj := by
    rw [pair_apply, pair_apply]
    refine if_congr ⟨fun h1 => ⟨h', fun y hy => (hj y hy) ▸ h1.2.1 y hy, fun x hx => ?_⟩,
      fun h1 => ⟨h, fun y hy => (hj y hy).symm ▸ h1.2.1 y hy, fun x hx => ?_⟩⟩ rfl rfl
    · rw [← hi _ (left_mem_both hx), ← hi _ (right_mem_both hx)]; exact h1.2.2 x hx
    · rw [hi _ (left_mem_both hx), hi _ (right_mem_both hx)]; exact h1.2.2 x hx

theorem pair_mul_blank : (pair ι κ Z : Op W q) * Insertion.blank (both ι κ Z) 0 = pair ι κ Z := by
  ext i j
  rw [Insertion.blank, mul_diagonal, pair_apply]
  by_cases h : ∀ y ∈ both ι κ Z, j y = 0
  · rw [if_pos (show AgreeOn (both ι κ Z) j 0 from h), mul_one]
  · rw [if_neg (show ¬ AgreeOn (both ι κ Z) j 0 from h), mul_zero, if_neg fun h1 => h h1.2.1]

/-- The word `j` with the letters of `w` at both copies of `Z`. -/
def twice (ι κ : V ↪ W) (Z : Finset V) (w : Z → Fin q) (j : Word W q) : Word W q := fun y =>
  if h : ∃ x : Z, ι x = y ∨ κ x = y then w h.choose else j y

theorem twice_mem (hd : ∀ x y, ι x ≠ κ y) (w : Z → Fin q) (j : Word W q) (x : Z) :
    twice ι κ Z w j (ι x) = w x ∧ twice ι κ Z w j (κ x) = w x := by
  constructor
  · have h : ∃ x' : Z, ι x' = ι x ∨ κ x' = ι x := ⟨x, Or.inl rfl⟩
    rw [twice, dif_pos h]
    rcases h.choose_spec with h1 | h1
    · rw [Subtype.ext (ι.injective h1)]
    · exact absurd h1.symm (hd _ _)
  · have h : ∃ x' : Z, ι x' = κ x ∨ κ x' = κ x := ⟨x, Or.inr rfl⟩
    rw [twice, dif_pos h]
    rcases h.choose_spec with h1 | h1
    · exact absurd h1 (hd _ _)
    · rw [Subtype.ext (κ.injective h1)]

theorem twice_notMem (w : Z → Fin q) (j : Word W q) {y : W} (hy : y ∉ both ι κ Z) :
    twice ι κ Z w j y = j y := by
  rw [twice, dif_neg]
  rintro ⟨x, h⟩
  exact hy (mem_both.mpr ⟨x, x.2, h⟩)

/-- A sum against a column of the pair operator. -/
theorem sum_mul_pair (hd : ∀ x y, ι x ≠ κ y) (f : Word W q → ℂ) (j : Word W q) :
    ∑ l, f l * pair ι κ Z l j =
      if ∀ y ∈ both ι κ Z, j y = 0 then ∑ w : Z → Fin q, f (twice ι κ Z w j) else 0 := by
  split_ifs with hj
  · refine (Fintype.sum_of_injective (fun w => twice ι κ Z w j) (fun w w' h => ?_) _ _ (fun l hl => ?_)
      fun w => ?_).symm
    · funext x
      rw [← (twice_mem hd w j x).1, ← (twice_mem hd w' j x).1]
      exact congrFun h (ι x)
    · rw [pair_apply, if_neg, mul_zero]
      rintro ⟨h1, -, h3⟩
      refine hl ⟨fun x => l (ι x), funext fun y => ?_⟩
      by_cases hy : y ∈ both ι κ Z
      · obtain ⟨x, hx, rfl | rfl⟩ := mem_both.mp hy
        · exact (twice_mem hd _ j ⟨x, hx⟩).1
        · exact ((twice_mem hd _ j ⟨x, hx⟩).2).trans (h3 x hx)
      · dsimp only
        rw [twice_notMem _ _ hy]; exact (h1 y hy).symm
    · dsimp only
      rw [pair_apply, if_pos, mul_one]
      refine ⟨fun y hy => twice_notMem _ _ hy, hj, fun x hx => ?_⟩
      rw [(twice_mem hd w j ⟨x, hx⟩).1, (twice_mem hd w j ⟨x, hx⟩).2]
  · refine sum_eq_zero fun l _ => ?_
    rw [pair_apply, if_neg fun h => hj h.2.1, mul_zero]

/-- The pairs of two disjoint sets. -/
theorem pair_union (hd : ∀ x y, ι x ≠ κ y) (h : Disjoint Z₁ Z₂) :
    (pair ι κ (Z₁ ∪ Z₂) : Op W q) = pair ι κ Z₁ * pair ι κ Z₂ := by
  have hdis := disjoint_both (ι := ι) (κ := κ) hd h
  ext i j
  rw [Matrix.mul_apply]
  -- the only intermediate word
  set k : Word W q := fun y => if y ∈ both ι κ Z₁ then 0 else i y with hk
  rw [sum_eq_single k ?_ (by simp)]
  · rw [pair_apply, pair_apply, pair_apply, boole_mul_boole]
    refine if_congr ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨fun y hy => (if_neg hy).symm, fun y hy => if_pos hy, fun x hx =>
      h3 x (mem_union_left _ hx)⟩, fun y hy => ?_, fun y hy => h2 y ?_, fun x hx => ?_⟩,
      fun ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ => ⟨fun y hy => ?_, fun y hy => ?_, fun x hx => ?_⟩⟩ rfl rfl
    · by_cases hy1 : y ∈ both ι κ Z₁
      · rw [hk]; dsimp only
        rw [if_pos hy1, h2 y (by rw [both_union]; exact mem_union_left _ hy1)]
      · rw [hk]; dsimp only
        rw [if_neg hy1]
        exact h1 y (by rw [both_union, mem_union]; exact fun h' => h'.elim hy1 hy)
    · rw [both_union]; exact mem_union_right _ hy
    · rw [hk]; dsimp only
      rw [if_neg (disjoint_right.mp hdis (left_mem_both hx)),
        if_neg (disjoint_right.mp hdis (right_mem_both hx))]
      exact h3 x (mem_union_right _ hx)
    · rw [both_union, mem_union, not_or] at hy
      have := h4 y hy.2
      rw [hk] at this; dsimp only at this
      rwa [if_neg hy.1] at this
    · rw [both_union, mem_union] at hy
      rcases hy with hy | hy
      · have := h4 y (disjoint_left.mp hdis hy)
        rw [← this]; exact if_pos hy
      · exact h5 y hy
    · rcases mem_union.mp hx with hx | hx
      · exact h3 x hx
      · have := h6 x hx
        rw [hk] at this; dsimp only at this
        rwa [if_neg (disjoint_right.mp hdis (left_mem_both hx)),
          if_neg (disjoint_right.mp hdis (right_mem_both hx))] at this
  · intro k' _ hk'
    rw [pair_apply, if_neg, zero_mul]
    rintro ⟨h1, h2, -⟩
    refine hk' (funext fun y => ?_)
    by_cases hy : y ∈ both ι κ Z₁
    · rw [h2 y hy, hk]; dsimp only; rw [if_pos hy]
    · rw [← h1 y hy, hk]; dsimp only; rw [if_neg hy]

end Pair

section Pair
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]
  {ι κ : V ↪ W} {Z : Finset V}

theorem mul_pair_apply (hd : ∀ x y, ι x ≠ κ y) (M : Op W q) (i j : Word W q) :
    (M * (pair ι κ Z : Op W q)) i j =
      if ∀ y ∈ both ι κ Z, j y = 0 then ∑ w : Z → Fin q, M i (twice ι κ Z w j) else 0 := by
  rw [Matrix.mul_apply, sum_mul_pair hd]

theorem pair_star_mul_apply (hd : ∀ x y, ι x ≠ κ y) (M : Op W q) (i j : Word W q) :
    ((pair ι κ Z : Op W q)ᴴ * M) i j =
      if ∀ y ∈ both ι κ Z, i y = 0 then ∑ w : Z → Fin q, M (twice ι κ Z w i) j else 0 := by
  rw [Matrix.mul_apply, ← sum_mul_pair hd (fun l => M l j)]
  refine sum_congr rfl fun l _ => ?_
  rw [conjTranspose_apply, pair_apply, mul_comm]
  congr 1
  split_ifs <;> simp

/-- The letters of `twice` at the first copy. -/
theorem twice_comp (hd : ∀ x y, ι x ≠ κ y) (w : Z → Fin q) (j : Word W q) :
    (fun x => twice ι κ Z w j (ι x)) = Function.updateFinset (fun x => j (ι x)) Z w := by
  funext x
  by_cases hx : x ∈ Z
  · rw [(twice_mem hd w j ⟨x, hx⟩).1, Function.updateFinset, dif_pos hx]
  · rw [twice_notMem, Function.updateFinset, dif_neg hx]
    rintro h
    obtain ⟨x', hx', h1 | h1⟩ := mem_both.mp h
    · exact hx (ι.injective h1 ▸ hx')
    · exact hd _ _ h1.symm

/-- **The Gram matrix of a pair operator is a partial trace**: `P† (F ⊗ 1) P = Tr_Z F ⊗ |0⟩⟨0|`. -/
theorem pair_gram (hd : ∀ x y, ι x ≠ κ y) (F : Op V q) :
    (pair ι κ Z : Op W q)ᴴ * extendOp ι F * (pair ι κ Z : Op W q) =
      extendOp ι (Transport.ptrace Z F) * Insertion.blank (both ι κ Z) 0 := by
  ext i j
  rw [mul_pair_apply hd, Insertion.blank, mul_diagonal]
  by_cases hj : ∀ y ∈ both ι κ Z, j y = 0
  swap
  · rw [if_neg hj, if_neg (show ¬ AgreeOn (both ι κ Z) j 0 from hj), mul_zero]
  rw [if_pos hj, if_pos (show AgreeOn (both ι κ Z) j 0 from hj), mul_one]
  simp only [pair_star_mul_apply hd]
  by_cases hi : ∀ y ∈ both ι κ Z, i y = 0
  swap
  · -- a letter of `i` is wrong
    simp only [if_neg hi, sum_const_zero]
    rw [extendOp_apply]
    split_ifs with h
    · rw [Transport.ptrace_apply, Matrix.smul_apply, GibbsDepth.expect_apply, if_neg, smul_zero]
      intro h1
      refine hi fun y hy => ?_
      obtain ⟨x, hx, rfl | rfl⟩ := mem_both.mp hy
      · exact (h1 x hx).trans (hj _ (left_mem_both hx))
      · refine (h _ ?_).trans (hj _ (right_mem_both hx))
        simp only [mem_map, mem_univ, true_and, not_exists]
        exact fun x' => hd x' x
    · rfl
  simp only [if_pos hi]
  -- the entry of the extended operator
  have hoff : ∀ w w' : Z → Fin q, AgreeOff (univ.map ι) (twice ι κ Z w' i) (twice ι κ Z w j) ↔
      w' = w ∧ AgreeOff (univ.map ι) i j := fun w w' => by
    constructor
    · intro h
      refine ⟨funext fun x => ?_, fun y hy => ?_⟩
      · rw [← (twice_mem hd w' i x).2, ← (twice_mem hd w j x).2]
        refine h _ ?_
        simp only [mem_map, mem_univ, true_and, not_exists]
        exact fun x' => hd x' x
      · by_cases hy' : y ∈ both ι κ Z
        · rw [hi y hy', hj y hy']
        · rw [← twice_notMem w' i hy', ← twice_notMem w j hy']; exact h y hy
    · rintro ⟨rfl, h⟩ y hy
      by_cases hy' : y ∈ both ι κ Z
      · obtain ⟨x, hx, rfl | rfl⟩ := mem_both.mp hy'
        · rw [(twice_mem hd w' i ⟨x, hx⟩).1, (twice_mem hd w' j ⟨x, hx⟩).1]
        · rw [(twice_mem hd w' i ⟨x, hx⟩).2, (twice_mem hd w' j ⟨x, hx⟩).2]
      · rw [twice_notMem _ _ hy', twice_notMem _ _ hy']; exact h y hy
  simp only [extendOp_apply, hoff]
  by_cases h : AgreeOff (univ.map ι) i j
  · have h1 : AgreeOn Z (fun x => i (ι x)) fun x => j (ι x) := fun x hx => by
      dsimp only
      rw [hi _ (left_mem_both hx), hj _ (left_mem_both hx)]
    rw [if_pos h, Transport.ptrace_apply, Matrix.smul_apply, GibbsDepth.expect_apply, if_pos h1, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))), one_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_eq_single w]
    · rw [if_pos ⟨rfl, h⟩, twice_comp hd, twice_comp hd]
    · exact fun w' _ hw => if_neg fun h2 => hw h2.1
    · exact fun hw => absurd (mem_univ w) hw
  · rw [if_neg h]
    exact sum_eq_zero fun w _ => sum_eq_zero fun w' _ => if_neg fun h2 => h h2.2

/-- **The entries of the prepared vector.** For an operator `A` on `Z`, the operator `A ⊗ 1` applied to the
pairs of `Z` is the matrix `A`, written with rows at the first copy and columns at the second one. -/
theorem extend_pair_single (hd : ∀ x y, ι x ≠ κ y) {A : Op V q} (hA : SupportedOn Z A) (i : Word W q) :
    ((extendOp ι A * (pair ι κ Z : Op W q)) *ᵥ Pi.single 0 1) i =
      if ∀ y ∉ both ι κ Z, i y = 0 then
        A (fun x => i (ι x)) (fun x => if x ∈ Z then i (κ x) else 0) else 0 := by
  have h0 : ∀ y ∈ both ι κ Z, (0 : Word W q) y = 0 := fun _ _ => rfl
  rw [mulVec_single_one, col_apply, mul_pair_apply hd, if_pos h0]
  have hκ : ∀ {x : V}, κ x ∉ univ.map ι := fun {x} h => by
    obtain ⟨x', -, h'⟩ := mem_map.mp h
    exact hd _ _ h'
  -- only one letter for each pair contributes
  rw [sum_eq_single (fun x : Z => i (κ x))]
  · rw [extendOp_apply, twice_comp hd]
    have e : Function.updateFinset (fun x => (0 : Word W q) (ι x)) Z (fun x : Z => i (κ x)) =
        fun x => if x ∈ Z then i (κ x) else 0 := by
      funext x
      by_cases hx : x ∈ Z
      · rw [Function.updateFinset, dif_pos hx, if_pos hx]
      · rw [Function.updateFinset, dif_neg hx, if_neg hx]; rfl
    rw [e]
    by_cases h : ∀ y ∉ both ι κ Z, i y = 0
    · rw [if_pos h, if_pos]
      intro y hy
      by_cases hy' : y ∈ both ι κ Z
      · obtain ⟨x, hx, rfl | rfl⟩ := mem_both.mp hy'
        · exact absurd (mem_map_of_mem ι (mem_univ x)) hy
        · exact (twice_mem hd (fun x : Z => i (κ x)) (0 : Word W q) ⟨x, hx⟩).2.symm
      · rw [twice_notMem _ _ hy']; exact h y hy'
    · rw [if_neg h]
      split_ifs with h1
      · refine hA.zero _ _ fun h2 => h fun y hy => ?_
        by_cases hy' : y ∈ univ.map ι
        · obtain ⟨x, -, rfl⟩ := mem_map.mp hy'
          have hx : x ∉ Z := fun hx => hy (left_mem_both hx)
          have h3 := h2 x hx
          dsimp only at h3
          rwa [if_neg hx] at h3
        · rw [h1 y hy', twice_notMem _ _ hy]; rfl
      · rfl
  · intro w _ hw
    rw [extendOp_apply, if_neg]
    refine fun h => hw (funext fun x => ?_)
    rw [h (κ x) hκ, (twice_mem hd w 0 x).2]
  · exact fun h => absurd (mem_univ _) h

end Pair

/-! ### Matrices as vectors -/

section Vec
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}

/-- A matrix with rows on `A` and columns on `B` as a vector on all spins. -/
def asVector (N : Matrix (Word A q) (Word B q) ℂ) : Word (A ⊕ B) q → ℂ :=
  fun i => N (i ∘ Sum.inl) (i ∘ Sum.inr)

theorem sum_words (f : Word (A ⊕ B) q → ℂ) :
    ∑ i, f i = ∑ a : Word A q, ∑ b : Word B q, f (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B (Fin q)) _ _ fun i =>
    congrArg f (Sum.elim_comp_inl_inr i).symm

theorem agreeOff_inl {i j : Word (A ⊕ B) q} : AgreeOff (univ.map Function.Embedding.inl) i j ↔
    i ∘ Sum.inr = j ∘ Sum.inr := by
  constructor
  · exact fun h => funext fun b => h (Sum.inr b) (by simp)
  · rintro h (a | b) hy
    · exact absurd (by simp) hy
    · exact congrFun h b

theorem agreeOff_inr {i j : Word (A ⊕ B) q} : AgreeOff (univ.map Function.Embedding.inr) i j ↔
    i ∘ Sum.inl = j ∘ Sum.inl := by
  constructor
  · exact fun h => funext fun a => h (Sum.inl a) (by simp)
  · rintro h (a | b) hy
    · exact congrFun h a
    · exact absurd (by simp) hy

/-- Operators on the rows. -/
theorem asVector_mul_left (M : Op A q) (N : Matrix (Word A q) (Word B q) ℂ) :
    asVector (M * N) = extendOp Function.Embedding.inl M *ᵥ asVector N := by
  funext i
  rw [asVector, Matrix.mul_apply, mulVec, dotProduct, sum_words]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (i ∘ Sum.inr)]
  · rw [extendOp_apply, if_pos (agreeOff_inl.mpr (Sum.elim_comp_inr _ _).symm)]
    rfl
  · intro b _ hb
    rw [extendOp_apply, if_neg, zero_mul]
    exact fun h => hb ((agreeOff_inl.mp h).trans (Sum.elim_comp_inr _ _)).symm
  · exact fun h => absurd (mem_univ _) h

/-- Operators on the columns act by their transpose. -/
theorem asVector_mul_right (N : Matrix (Word A q) (Word B q) ℂ) (M : Op B q) :
    asVector (N * M) = extendOp Function.Embedding.inr Mᵀ *ᵥ asVector N := by
  funext i
  rw [asVector, Matrix.mul_apply, mulVec, dotProduct, sum_words, sum_eq_single (i ∘ Sum.inl)]
  · refine sum_congr rfl fun b _ => ?_
    rw [extendOp_apply, if_pos (agreeOff_inr.mpr (Sum.elim_comp_inl _ _).symm), mul_comm]
    rfl
  · intro a _ ha
    refine sum_eq_zero fun b _ => ?_
    rw [extendOp_apply, if_neg, zero_mul]
    exact fun h => ha ((agreeOff_inr.mp h).trans (Sum.elim_comp_inl _ _)).symm
  · exact fun h => absurd (mem_univ _) h

end Vec

section Transpose
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]
  {ι κ : V ↪ W} {Z : Finset V}

theorem extendOp_transpose (e : V ↪ W) (A : Op V q) : (extendOp e A : Op W q)ᵀ = extendOp e Aᵀ := by
  ext i j
  rw [transpose_apply, extendOp_apply, extendOp_apply]
  exact if_congr ⟨fun h y hy => (h y hy).symm, fun h y hy => (h y hy).symm⟩ rfl rfl

theorem supportedOn_transpose {A : Op V q} (hA : SupportedOn Z A) : SupportedOn Z Aᵀ where
  zero _ _ h := hA.zero _ _ fun h' => h fun y hy => (h' y hy).symm
  same _ _ _ _ h h' hi hj := hA.same _ _ _ _ (fun y hy => (h y hy).symm) (fun y hy => (h' y hy).symm) hj hi

/-- **The transposition rule.** On the pairs of `Z` an operator at the first copy is its transpose at the
second one. -/
theorem extend_transpose_pair (hd : ∀ x y, ι x ≠ κ y) {S : Op V q} (hS : SupportedOn Z S) :
    extendOp κ Sᵀ * (pair ι κ Z : Op W q) = extendOp ι S * (pair ι κ Z : Op W q) := by
  -- one letter of each pair is summed
  have hι : ∀ {x : V}, ι x ∉ univ.map κ := fun {x} h => by
    obtain ⟨x', -, h'⟩ := mem_map.mp h
    exact hd _ _ h'.symm
  have hκ : ∀ {x : V}, κ x ∉ univ.map ι := fun {x} h => by
    obtain ⟨x', -, h'⟩ := mem_map.mp h
    exact hd _ _ h'
  ext i j
  rw [mul_pair_apply hd, mul_pair_apply hd]
  split_ifs with hj
  swap
  · rfl
  have hκt : ∀ w : Z → Fin q, (fun x => twice ι κ Z w j (κ x)) =
      Function.updateFinset (fun x => j (κ x)) Z w := fun w => by
    funext x
    by_cases hx : x ∈ Z
    · rw [(twice_mem hd w j ⟨x, hx⟩).2, Function.updateFinset, dif_pos hx]
    · rw [twice_notMem, Function.updateFinset, dif_neg hx]
      rintro h
      obtain ⟨x', hx', h1 | h1⟩ := mem_both.mp h
      · exact hd _ _ h1
      · exact hx (κ.injective h1 ▸ hx')
  rw [sum_eq_single (fun x : Z => i (ι x)), sum_eq_single (fun x : Z => i (κ x))]
  · rw [extendOp_apply, extendOp_apply, transpose_apply, twice_comp hd, hκt]
    by_cases h : AgreeOff (both ι κ Z) i j
    · have h1 : AgreeOff (univ.map κ) i (twice ι κ Z (fun x : Z => i (ι x)) j) := fun y hy => by
        by_cases hy' : y ∈ both ι κ Z
        · obtain ⟨x, hx, rfl | rfl⟩ := mem_both.mp hy'
          · exact (twice_mem hd (fun x : Z => i (ι x)) j ⟨x, hx⟩).1.symm
          · exact absurd (mem_map_of_mem κ (mem_univ x)) hy
        · rw [twice_notMem _ _ hy']; exact h y hy'
      have h2 : AgreeOff (univ.map ι) i (twice ι κ Z (fun x : Z => i (κ x)) j) := fun y hy => by
        by_cases hy' : y ∈ both ι κ Z
        · obtain ⟨x, hx, rfl | rfl⟩ := mem_both.mp hy'
          · exact absurd (mem_map_of_mem ι (mem_univ x)) hy
          · exact (twice_mem hd (fun x : Z => i (κ x)) j ⟨x, hx⟩).2.symm
        · rw [twice_notMem _ _ hy']; exact h y hy'
      rw [if_pos h1, if_pos h2]
      have hoffι : ∀ x ∉ Z, i (ι x) = j (ι x) := fun x hx => h _ fun h' => by
        obtain ⟨x', hx', h1 | h1⟩ := mem_both.mp h'
        · exact hx (ι.injective h1 ▸ hx')
        · exact hd _ _ h1.symm
      have hoffκ : ∀ x ∉ Z, i (κ x) = j (κ x) := fun x hx => h _ fun h' => by
        obtain ⟨x', hx', h1 | h1⟩ := mem_both.mp h'
        · exact hd _ _ h1
        · exact hx (κ.injective h1 ▸ hx')
      refine hS.same _ _ _ _ (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
      · rw [Function.updateFinset, dif_neg hx]; exact (hoffκ x hx).symm
      · rw [Function.updateFinset, dif_neg hx]; exact hoffι x hx
      · rw [Function.updateFinset, dif_pos hx]
      · rw [Function.updateFinset, dif_pos hx]
    · -- both entries vanish
      have hL : (if AgreeOff (univ.map κ) i (twice ι κ Z (fun x : Z => i (ι x)) j) then
          S (Function.updateFinset (fun x => j (κ x)) Z fun x : Z => i (ι x)) (fun x => i (κ x))
          else 0) = 0 := by
        split_ifs with h1
        · refine hS.zero _ _ fun h4 => h fun y hy => ?_
          by_cases hy' : y ∈ univ.map κ
          · obtain ⟨x, -, rfl⟩ := mem_map.mp hy'
            have hx : x ∉ Z := fun hx => hy (right_mem_both hx)
            have h5 := h4 x hx
            rw [Function.updateFinset, dif_neg hx] at h5
            exact h5.symm
          · rw [h1 y hy', twice_notMem _ _ hy]
        · rfl
      have hR : (if AgreeOff (univ.map ι) i (twice ι κ Z (fun x : Z => i (κ x)) j) then
          S (fun x => i (ι x)) (Function.updateFinset (fun x => j (ι x)) Z fun x : Z => i (κ x))
          else 0) = 0 := by
        split_ifs with h1
        · refine hS.zero _ _ fun h4 => h fun y hy => ?_
          by_cases hy' : y ∈ univ.map ι
          · obtain ⟨x, -, rfl⟩ := mem_map.mp hy'
            have hx : x ∉ Z := fun hx => hy (left_mem_both hx)
            have h5 := h4 x hx
            rw [Function.updateFinset, dif_neg hx] at h5
            exact h5
          · rw [h1 y hy', twice_notMem _ _ hy]
        · rfl
      exact hL.trans hR.symm
  · intro w _ hw
    rw [extendOp_apply, if_neg]
    refine fun h => hw (funext fun x => ?_)
    rw [h (κ x) hκ, (twice_mem hd w j x).2]
  · exact fun h => absurd (mem_univ _) h
  · intro w _ hw
    rw [extendOp_apply, if_neg]
    refine fun h => hw (funext fun x => ?_)
    rw [h (ι x) hι, (twice_mem hd w j x).1]
  · exact fun h => absurd (mem_univ _) h

end Transpose

end BranchVector

end LocalExpectations
