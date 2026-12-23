import GibbsDepth.GateInterpreter

/-!
# Reuse of the work in low depth (for the region executor)

`HasBlock.list_prod_reuse` reuses the work of the factors of a product, but its test of the returned work has
a depth quadratic in the number of work spins. Here the work of `nb * w0` spins is tested in blocks of `w0`
spins, all blocks in parallel, each block with its own flag (`HasBlock.letterProj_blocks`). So the depth of
every test is `2 w0² + 2`, and every level of the pairing adds `nb` flags.

* `HasBlock.mul_reuse_with`: `mul_reuse` with any block of the projector onto blank work.
* `HasBlock.list_prod_reuse_par`: at most `2 ^ k` factors with the work `nb * w0`: depth
`∑ D + (2^k - 1)(2 (w0 + k)² + 2)`,
  work `nb * (w0 + k)`. With `w0 = 1` the tests have depth `2 (1 + k)² + 2` and the work grows by the factor
`1 + k`.

Registers that are returned blank EXACTLY by every factor (classical work) are not work here: they are spins
of the
data, and the operators are shown to keep them blank (see `RegionExecutor`).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase Blocks

namespace HasBlock
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {d₁ d₂ dP w wP : ℕ} {α₁ α₂ : ℝ}
  {A₁ A₂ : Op V q}

/-- **Reuse of the work with a given test.** -/
theorem mul_reuse_with (h₁ : HasBlock d₁ w α₁ A₁) (h₂ : HasBlock d₂ w α₂ A₂)
    (hP : HasBlock dP wP 1 (letterProj (univ.map (Function.Embedding.inl : V ↪ V ⊕ Fin w))ᶜ
      (0 : Word (V ⊕ Fin w) q))) :
    HasBlock (d₁ + dP + d₂) (w + wP) (α₁ * α₂) (A₁ * A₂) := by
  obtain ⟨hα₁, U₁, hU₁, h₁⟩ := h₁
  obtain ⟨hα₂, U₂, hU₂, h₂⟩ := h₂
  refine .of_unit (mul_pos hα₁ hα₂) ?_
  have h := ((hP.circuit_mul hU₁).mul_circuit hU₂).compress (b := w) Function.Embedding.inl (by simp)
  have e : (addWord Function.Embedding.inl 0)ᴴ *
      (U₁ * letterProj (univ.map (Function.Embedding.inl : V ↪ V ⊕ Fin w))ᶜ 0 * U₂) *
      addWord Function.Embedding.inl 0 = ((α₁ * α₂ : ℝ) : ℂ)⁻¹ • (A₁ * A₂) := by
    rw [← blankIn_mul_star]
    change (blankIn w)ᴴ * (U₁ * (blankIn w * (blankIn w)ᴴ) * U₂) * blankIn w = _
    calc (blankIn w)ᴴ * (U₁ * (blankIn w * (blankIn w)ᴴ) * U₂) * blankIn w
        = ((blankIn w)ᴴ * U₁ * blankIn w) * ((blankIn w)ᴴ * U₂ * blankIn w) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₁, h₂, smul_mul_smul_comm, Complex.ofReal_mul, mul_inv]
  rw [e] at h
  exact h.mono le_rfl (by omega)

end HasBlock

/-! ### The projector onto blank work, tested in blocks -/

namespace RegionReuse
variable {X : Type*} [Fintype X] [DecidableEq X] {q : ℕ} [NeZero q]

/-- The projector onto the zero letters on a union is the product of the projectors on the parts. -/
theorem letterProj_zero_biUnion {ι : Type*} (l : List ι) (S : ι → Finset X) :
    letterProj (l.foldr (fun i T => S i ∪ T) ∅) (0 : Word X q) =
      (l.map fun i => letterProj (S i) (0 : Word X q)).prod := by
  induction l with
  | nil =>
    ext i j
    simp [letterProj, diagonal_apply, one_apply, AgreeOn]
  | cons i l ih =>
    rw [List.foldr_cons, List.map_cons, List.prod_cons, ← ih]
    simp only [letterProj, diagonal_mul_diagonal]
    congr 1
    funext a
    by_cases h1 : AgreeOn (S i) a 0 <;> by_cases h2 : AgreeOn (l.foldr (fun i T => S i ∪ T) ∅) a 0
    · rw [if_pos (show AgreeOn (S i ∪ l.foldr (fun i T => S i ∪ T) ∅) a 0 from
        fun x hx => (mem_union.mp hx).elim (h1 x) (h2 x)), if_pos h1, if_pos h2, mul_one]
    · rw [if_neg (show ¬ AgreeOn (S i ∪ l.foldr (fun i T => S i ∪ T) ∅) a 0 from
        fun h => h2 fun x hx => h x (mem_union_right _ hx)), if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg (show ¬ AgreeOn (S i ∪ l.foldr (fun i T => S i ∪ T) ∅) a 0 from
        fun h => h1 fun x hx => h x (mem_union_left _ hx)), if_neg h1, zero_mul]
    · rw [if_neg (show ¬ AgreeOn (S i ∪ l.foldr (fun i T => S i ∪ T) ∅) a 0 from
        fun h => h1 fun x hx => h x (mem_union_left _ hx)), if_neg h1, zero_mul]

/-- `letterProj` along the inclusion of a subset of spins. -/
theorem extendOp_letterProj_univ (S : Finset X) :
    extendOp (Function.Embedding.subtype (· ∈ S)) (letterProj (univ : Finset S) (0 : Word S q)) =
      letterProj S (0 : Word X q) := by
  rw [letterProj, LabelCut.extendOp_diagonal, letterProj]
  congr 1
  funext i
  refine if_congr ⟨fun h x hx => h ⟨x, hx⟩ (mem_univ _), fun h y _ => h y y.2⟩ rfl rfl

end RegionReuse

open RegionReuse

namespace HasBlock
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- **The projector onto blank work, in blocks.** The work `nb * w0` is tested in `nb` blocks of `w0` spins in
parallel, each with one flag. -/
theorem letterProj_blocks (hq : 2 ≤ q) (nb w0 : ℕ) :
    HasBlock (2 * w0 ^ 2 + 2) nb 1 (letterProj (univ.map (Function.Embedding.inl : V ↪ V ⊕ Fin (nb * w0)))ᶜ
      (0 : Word (V ⊕ Fin (nb * w0)) q)) := by
  classical
  -- the block `c` of the work
  let R : Fin nb → Finset (V ⊕ Fin (nb * w0)) := fun c =>
    univ.image fun j : Fin w0 => Sum.inr (finProdFinEquiv (c, j))
  have hR : (List.finRange nb).Pairwise fun c c' => Disjoint (R c) (R c') :=
    (List.nodup_finRange nb).pairwise_of_forall_ne fun c _ c' _ hcc' => by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨j, -, rfl⟩ := mem_image.mp hy
      obtain ⟨j', -, h⟩ := mem_image.mp hy'
      have := finProdFinEquiv.injective (Sum.inr.inj h)
      exact hcc' (congrArg Prod.fst this).symm
  have hcard (c : Fin nb) : #(R c) = w0 := by
    rw [card_image_of_injective _ (fun j j' h => by
      have := finProdFinEquiv.injective (Sum.inr.inj h)
      exact congrArg Prod.snd this), card_univ, Fintype.card_fin]
  have h1 := HasBlock.parallel (V := V ⊕ Fin (nb * w0)) (l := List.finRange nb) (R := R) (d := 2 * w0 ^ 2 + 2)
    (W := fun _ => 1) (β := fun _ => 1) hR
    (A := fun c => letterProj (univ : Finset (R c)) (0 : Word (R c) q)) fun c _ => by
      have := of_letterProj (V := R c) hq univ 0
      rwa [card_univ, Fintype.card_coe, hcard c] at this
  simp only [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, mul_one,
    List.prod_replicate, one_pow, extendOp_letterProj_univ] at h1
  rw [← letterProj_zero_biUnion] at h1
  convert h1 using 2
  ext y
  simp only [mem_compl, mem_map, mem_univ, true_and, not_exists]
  constructor
  · intro hy
    rcases y with y | y
    · exact absurd rfl (hy y)
    · obtain ⟨⟨c, j⟩, rfl⟩ := finProdFinEquiv.surjective y
      have key : ∀ l : List (Fin nb), c ∈ l → Sum.inr (finProdFinEquiv (c, j)) ∈
          l.foldr (fun i T => R i ∪ T) ∅ := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons i l ih =>
          rw [List.foldr_cons, mem_union]
          rcases List.mem_cons.mp hl with rfl | hl
          · exact Or.inl (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
          · exact Or.inr (ih hl)
      exact key _ (List.mem_finRange c)
  · intro hy v hv
    subst hv
    have key : ∀ l : List (Fin nb), Sum.inl v ∉ l.foldr (fun i T => R i ∪ T) ∅ := by
      intro l
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.foldr_cons, mem_union, not_or]
        refine ⟨fun h => ?_, ih⟩
        obtain ⟨j, -, h⟩ := mem_image.mp h
        cases h
    exact key _ hy

/-- **Products of many blocks with reuse of the work, tested in blocks.** -/
theorem list_prod_reuse_par (hq : 2 ≤ q) {ι : Type*} {D : ι → ℕ} {β : ι → ℝ} {B : ι → Op V q}
    (nb w0 k : ℕ) {l : List ι} (hl : l.length ≤ 2 ^ k) (h : ∀ i ∈ l, HasBlock (D i) (nb * w0) (β i) (B i)) :
    HasBlock ((l.map D).sum + (2 ^ k - 1) * (2 * (w0 + k) ^ 2 + 2)) (nb * (w0 + k)) (l.map β).prod
      (l.map B).prod := by
  induction k generalizing l with
  | zero =>
    rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
    · exact one.mono (Nat.zero_le _) (Nat.zero_le _)
    · simpa using h i (by simp)
    · simp at hl
  | succ k ih =>
    have h1 := ih (l := l.take (2 ^ k)) (by simp) fun i hi => h i (List.mem_of_mem_take hi)
    have h2 := ih (l := l.drop (2 ^ k)) (by rw [List.length_drop, Nat.sub_le_iff_le_add]; omega)
      fun i hi => h i (List.mem_of_mem_drop hi)
    have h3 := mul_reuse_with h1 h2 (letterProj_blocks hq nb (w0 + k))
    have e (f : ι → ℕ) : (l.map f).sum = ((l.take (2 ^ k)).map f).sum + ((l.drop (2 ^ k)).map f).sum := by
      rw [← List.sum_append, ← List.map_append, List.take_append_drop]
    rw [← List.prod_append, ← List.map_append, ← List.prod_append, ← List.map_append,
      List.take_append_drop] at h3
    refine h3.mono ?_ (le_of_eq (by ring))
    rw [e D]
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h4 : 2 * (w0 + k) ^ 2 + 2 ≤ 2 * (w0 + (k + 1)) ^ 2 + 2 := by gcongr; omega
    have h5 : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
    have h6 := Nat.mul_le_mul_left (2 ^ (k + 1) - 1) h4
    rw [h5] at h6 ⊢
    nlinarith [h6]

end HasBlock

end GibbsDepth
