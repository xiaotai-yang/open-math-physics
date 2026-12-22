import GibbsDepth.WordPhase

/-!
# Circuits with arbitrary pairs of spins

The block conventions of Section 4 use circuits in which every pair of spins may interact. This file
defines these free circuits for any finite set `V` of spins and embeds them into the lattice.

**Operators along an injection.** For an injection `e : V ↪ W` of the spins, `extendOp e A` acts as `A` on
the spins `e v` and as the identity on the others. The isometry `addWord e c` adds the other spins with the
letters of a word `c`, and `blankIn w` adds `w` blank work spins. `addWord_base_change` gives the matrix
element of an extended operator between words on the added spins.

**Circuits.** `FreeLayerOn Λ U` says that `U` is a product of unitary gates with pairwise disjoint supports
in `Λ`, each on at most two spins. `FreeDepthOn Λ d U` allows `d` layers, and `FreeDepth d U` is the case
that `Λ` is everything. A gate without spins is a number of modulus one.

**Results.** All costs are explicit, and `synthDepth q k = (144 q²)^k`.
* `FreeDepthOn.mul`, `FreeDepthOn.conjTranspose`, `FreeDepthOn.par`, `FreeDepthOn.extend` and
  `freeDepthOn_permOp`: products, adjoints, parallel composition, transport along an injection, and
  permutations of the spins in depth two.
* `FreeDepthOn.depthOn_box`: a free circuit on the sites of an `n₁ × n₂` box has nearest-neighbor depth at
  most `4 (n₁ + n₂) + 2` per layer inside the box. `DepthOn.free` is the converse.
* `freeDepthOn_of_unitary`: every unitary on `k` spins has depth at most `synthDepth q k`.
* `freeLayerOn_productOp`, `freeLayerOn_shear`: tensor products of one-spin unitaries, and additions of
  single letters to other letters in parallel, are one layer.
* `FreeDepthOn.controlled`: a circuit that is run if the letters on other spins have a given property.
  Without helper spins the depth has a factor `|Λ| + 1`. `FreeDepthOn.exists_controlled` has depth
  `C (d + log n)` with `n > |Λ|` blank helper spins, which are returned blank.
* `freeDepthOn_ctl_special`, `flag_mulVec_single`: one-spin gates and flags controlled by the word on a set
  `S` of other spins, in depth `O((|S| + 1)²)` and without further spins.
* `exists_phase_circuit`, `exists_proj_circuit`: a phase on a word and a test of a word with one blank spin.
  `exists_test_circuit`, `exists_phase_circuit_low`: the same in depth `C (1 + log |S|)` with `C |S|` blank
  spins.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-! ### Operators and words along an injection of spins -/

section Along
variable {V W X : Type*} {q : ℕ}

/-- The word on `W` with the letters of `w` at the spins `e v` and the letters of `c` elsewhere. -/
def fillWord (e : V ↪ W) (c : Word W q) (w : Word V q) : Word W q := Function.extend e w c

@[simp] theorem fillWord_apply (e : V ↪ W) (c : Word W q) (w : Word V q) (v : V) :
    fillWord e c w (e v) = w v := e.injective.extend_apply _ _ _

theorem fillWord_off (e : V ↪ W) (c : Word W q) (w : Word V q) {y : W} (hy : ∀ v, e v ≠ y) :
    fillWord e c w y = c y := Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => hy v hv

theorem fillWord_injective (e : V ↪ W) (c : Word W q) : Function.Injective (fillWord e c) :=
  fun w w' h => funext fun v => by rw [← fillWord_apply e c w, h, fillWord_apply]

theorem fillWord_trans (e : V ↪ W) (f : W ↪ X) (c : Word X q) (w : Word V q) :
    fillWord (e.trans f) c w = fillWord f c (fillWord e (fun y => c (f y)) w) := by
  funext x
  by_cases hx : ∃ y, f y = x
  · obtain ⟨y, rfl⟩ := hx
    rw [fillWord_apply]
    by_cases hy : ∃ v, e v = y
    · obtain ⟨v, rfl⟩ := hy
      rw [fillWord_apply]
      exact fillWord_apply (e.trans f) c w v
    · push Not at hy
      rw [fillWord_off e _ w hy, fillWord_off (e.trans f) c w fun v h => hy v (f.injective h)]
  · push Not at hx
    rw [fillWord_off f c _ hx, fillWord_off (e.trans f) c w fun v h => hx (e v) h]

theorem fillWord_refl (c w : Word V q) : fillWord (Function.Embedding.refl V) c w = w :=
  funext fun v => fillWord_apply (Function.Embedding.refl V) c w v

theorem fillWord_inl {B : Type*} (c : Word (V ⊕ B) q) (w : Word V q) :
    fillWord Function.Embedding.inl c w = Sum.elim w fun b => c (Sum.inr b) := by
  funext x
  rcases x with v | b
  · exact fillWord_apply Function.Embedding.inl c w v
  · exact fillWord_off Function.Embedding.inl c w (by simp)

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]

omit [DecidableEq V] [Fintype W] in
theorem fillWord_eq_iff (e : V ↪ W) (c : Word W q) (w : Word V q) (i : Word W q) :
    i = fillWord e c w ↔ AgreeOff (univ.map e) i c ∧ (fun v => i (e v)) = w := by
  constructor
  · rintro rfl
    refine ⟨fun y hy => fillWord_off e c w fun v h => hy (by simp [← h]), funext fun v => ?_⟩
    rw [fillWord_apply]
  · rintro ⟨h, rfl⟩
    funext y
    by_cases hy : ∃ v, e v = y
    · obtain ⟨v, rfl⟩ := hy
      rw [fillWord_apply]
    · push Not at hy
      rw [fillWord_off e c _ hy, h y (by simpa using hy)]

/-- The words on the range of `e` are the words on `V`. -/
def rangeWord (e : V ↪ W) (q : ℕ) : (↥(univ.map e) → Fin q) ≃ Word V q :=
  Equiv.ofBijective (fun w v => w ⟨e v, mem_map_of_mem e (mem_univ v)⟩) <| by
    constructor
    · intro w w' h
      funext ⟨y, hy⟩
      obtain ⟨v, -, rfl⟩ := mem_map.mp hy
      exact congrFun h v
    · intro w
      refine ⟨fun y => w (mem_map.mp y.2).choose, funext fun v => ?_⟩
      have h := (mem_map.mp (mem_map_of_mem e (mem_univ v))).choose_spec.2
      exact congrArg w (e.injective h)

/-- `extendOp e A` acts as `A` on the spins `e v` and as the identity on all other spins. -/
def extendOp (e : V ↪ W) : Op V q →⋆ₐ[ℂ] Op W q where
  toFun A := embed (univ.map e) (A.submatrix (rangeWord e q) (rangeWord e q))
  map_one' := by rw [submatrix_one_equiv, map_one]
  map_mul' A B := by rw [← submatrix_mul_equiv A B _ (rangeWord e q), map_mul]
  map_zero' := by rw [submatrix_zero, Pi.zero_apply, Pi.zero_apply, map_zero]
  map_add' A B := by rw [submatrix_add, Pi.add_apply, Pi.add_apply, map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, submatrix_smul, Pi.smul_apply,
      Pi.smul_apply, submatrix_one_equiv, map_smul, map_one]
  map_star' A := by
    rw [star_eq_conjTranspose, ← conjTranspose_submatrix, embed_conjTranspose]
    rfl

theorem extendOp_apply (e : V ↪ W) (A : Op V q) (i j : Word W q) :
    extendOp e A i j =
      if AgreeOff (univ.map e) i j then A (fun v => i (e v)) (fun v => j (e v)) else 0 := rfl

theorem extendOp_star (e : V ↪ W) (A : Op V q) : extendOp e Aᴴ = (extendOp e A)ᴴ :=
  map_star (extendOp e) A

theorem extendOp_refl (A : Op V q) : extendOp (Function.Embedding.refl V) A = A := by
  ext i j
  exact if_pos fun y hy => absurd (by simp) hy

omit [DecidableEq V] [DecidableEq W] [Fintype W] in
/-- Agreement off the image of a set is agreement off the range and off the set. -/
theorem agreeOff_map (e : V ↪ W) (Z : Finset V) (i j : Word W q) :
    AgreeOff (Z.map e) i j ↔
      AgreeOff (univ.map e) i j ∧ AgreeOff Z (fun v => i (e v)) (fun v => j (e v)) := by
  constructor
  · refine fun h => ⟨fun y hy => h y fun h' => hy (map_subset_map.mpr (subset_univ Z) h'),
      fun v hv => h (e v) (by simpa using hv)⟩
  · rintro ⟨h, h'⟩ y hy
    by_cases hv : ∃ v, e v = y
    · obtain ⟨v, rfl⟩ := hv
      exact h' v fun hv => hy (mem_map_of_mem e hv)
    · exact h y (by simpa using hv)

/-- The support moves along the injection. -/
theorem supportedOn_extendOp (e : V ↪ W) {Z : Finset V} {A : Op V q} (hA : SupportedOn Z A) :
    SupportedOn (Z.map e) (extendOp e A) where
  zero i j h := by
    rw [extendOp_apply]
    split_ifs with h1
    · exact hA.zero _ _ fun h2 => h ((agreeOff_map e Z i j).mpr ⟨h1, h2⟩)
    · rfl
  same i j i' j' h h' hi hj := by
    rw [agreeOff_map] at h h'
    rw [extendOp_apply, extendOp_apply, if_pos h.1, if_pos h'.1]
    exact hA.same _ _ _ _ h.2 h'.2 (fun v hv => hi _ (mem_map_of_mem e hv))
      fun v hv => hj _ (mem_map_of_mem e hv)

theorem extendOp_unitary (e : V ↪ W) {U : Op V q} (hU : U ∈ unitary (Op V q)) :
    extendOp e U ∈ unitary (Op W q) := by
  rw [Unitary.mem_iff] at hU ⊢
  rw [← map_star, ← map_mul, ← map_mul, hU.1, hU.2, map_one]
  exact ⟨rfl, rfl⟩

theorem extendOp_trans (e : V ↪ W) (f : W ↪ X) (A : Op V q) :
    extendOp (e.trans f) A = extendOp f (extendOp e A) := by
  ext i j
  rw [extendOp_apply, extendOp_apply, extendOp_apply, ← ite_and, ← Finset.map_map]
  exact WordPhase.ite_congr' (agreeOff_map f _ i j) rfl rfl

/-! ### Prescribed letters -/

/-- The isometry that adds spins with prescribed letters: the letters at the spins `e v` are those of
the input word, and the letters elsewhere are those of `c`. -/
def addWord (e : V ↪ W) (c : Word W q) : Matrix (Word W q) (Word V q) ℂ :=
  (1 : Op W q).submatrix id (fillWord e c)

section AddWord
variable (e : V ↪ W) (c c' : Word W q)

omit [Fintype V] [DecidableEq V] in
theorem mul_addWord {m : Type*} (M : Matrix m (Word W q) ℂ) :
    M * addWord e c = M.submatrix id (fillWord e c) := by
  ext i j
  rw [mul_apply, sum_eq_single (fillWord e c j)]
  · rw [addWord, submatrix_apply, id, one_apply_eq, mul_one]; rfl
  · intro k _ hk
    rw [addWord, submatrix_apply, id, one_apply_ne hk, mul_zero]
  · exact fun h => absurd (mem_univ _) h

omit [Fintype V] [DecidableEq V] in
theorem addWord_star_mul {m : Type*} (M : Matrix (Word W q) m ℂ) :
    (addWord e c)ᴴ * M = M.submatrix (fillWord e c) id := by
  rw [← conjTranspose_conjTranspose M, ← conjTranspose_mul, mul_addWord, conjTranspose_submatrix]

omit [Fintype V] [DecidableEq V] in
/-- The matrix element between two words on the added spins. -/
theorem addWord_star_mul_mul (M : Op W q) :
    (addWord e c)ᴴ * M * addWord e c' = M.submatrix (fillWord e c) (fillWord e c') := by
  rw [addWord_star_mul, mul_addWord]
  rfl

omit [DecidableEq V] in
theorem addWord_star_mul_self : (addWord e c)ᴴ * addWord e c = 1 := by
  rw [addWord_star_mul, addWord, submatrix_submatrix]
  exact submatrix_one _ (fillWord_injective e c)

omit [Fintype V] [DecidableEq V] in
theorem addWord_star_mul_of_ne {y : W} (hy : ∀ v, e v ≠ y) (h : c y ≠ c' y) :
    (addWord e c)ᴴ * addWord e c' = 0 := by
  rw [addWord_star_mul, addWord, submatrix_submatrix]
  ext i j
  refine one_apply_ne fun hij => h ?_
  have := congrFun hij y
  simpa [fillWord_off e _ _ hy] using this

/-- An operator on the spins `e v` passes through the isometry. -/
theorem extendOp_mul_addWord (A : Op V q) :
    extendOp e A * addWord e c = addWord e c * A := by
  ext i j
  rw [mul_addWord, submatrix_apply, id, extendOp_apply, mul_apply]
  simp only [fillWord_apply]
  have h (k : Word V q) : addWord e c i k * A k j =
      if k = fun v => i (e v) then (if AgreeOff (univ.map e) i c then A k j else 0) else 0 := by
    rw [addWord, submatrix_apply, id, one_apply]
    by_cases hk : k = fun v => i (e v)
    · subst hk
      rw [if_pos rfl]
      by_cases hc : AgreeOff (univ.map e) i c
      · rw [if_pos ((fillWord_eq_iff e c _ i).mpr ⟨hc, rfl⟩), if_pos hc, one_mul]
      · rw [if_neg fun h => hc ((fillWord_eq_iff e c _ i).mp h).1, if_neg hc, zero_mul]
    · rw [if_neg fun h => hk ((fillWord_eq_iff e c _ i).mp h).2.symm, if_neg hk, zero_mul]
  rw [sum_congr rfl fun k _ => h k, sum_ite_eq' univ, if_pos (mem_univ _)]
  refine if_congr ⟨fun h y hy => ?_, fun h y hy => ?_⟩ rfl rfl
  · rw [h y hy, fillWord_off e c j (by simpa using hy)]
  · rw [h y hy, fillWord_off e c j (by simpa using hy)]

theorem addWord_star_mul_extendOp (A : Op V q) :
    (addWord e c)ᴴ * extendOp e A = A * (addWord e c)ᴴ := by
  have h := congrArg conjTranspose (extendOp_mul_addWord e c Aᴴ)
  rwa [conjTranspose_mul, conjTranspose_mul, ← extendOp_star, conjTranspose_conjTranspose] at h

omit [Fintype V] [DecidableEq V] [DecidableEq X] in
theorem addWord_trans (f : W ↪ X) (c : Word X q) :
    addWord (e.trans f) c = addWord f c * addWord e fun y => c (f y) := by
  rw [mul_addWord, addWord, addWord, submatrix_submatrix]
  congr 1
  funext w
  exact fillWord_trans e f c w

/-- **Change of base.** Let the spins common to `V` and `Y` in `X` be those of `S`. The matrix element
of an operator on `Y` in a word off `V` is the matrix element in the corresponding word on `Y`. -/
theorem addWord_base_change {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
    (e : V ↪ X) (f : Y ↪ X) (g : S ↪ V) (h : S ↪ Y) (hc : ∀ s, e (g s) = f (h s))
    (hp : ∀ v y, e v = f y → ∃ s, g s = v ∧ h s = y) (c : Word X q) (A : Op Y q) :
    (addWord e c)ᴴ * extendOp f A * addWord e c =
      extendOp g ((addWord h fun y => c (f y))ᴴ * A * addWord h fun y => c (f y)) := by
  rw [addWord_star_mul_mul, addWord_star_mul_mul]
  have key (i : Word V q) : (fun y => fillWord e c i (f y)) =
      fillWord h (fun y => c (f y)) fun s => i (g s) := by
    funext y
    by_cases hy : ∃ s, h s = y
    · obtain ⟨s, rfl⟩ := hy
      rw [fillWord_apply, ← hc, fillWord_apply]
    · push Not at hy
      rw [fillWord_off h _ _ hy, fillWord_off e]
      intro v hv
      obtain ⟨s, -, hs⟩ := hp v y hv
      exact hy s hs
  ext i j
  rw [submatrix_apply, extendOp_apply, extendOp_apply, submatrix_apply, key, key]
  refine if_congr ⟨fun hij v hv => ?_, fun hij x hx => ?_⟩ rfl rfl
  · have := hij (e v) ?_
    · rwa [fillWord_apply, fillWord_apply] at this
    · intro hv'
      obtain ⟨y, -, hy⟩ := mem_map.mp hv'
      obtain ⟨s, hs, -⟩ := hp v y hy.symm
      exact hv (mem_map.mpr ⟨s, mem_univ s, hs⟩)
  · by_cases hv : ∃ v, e v = x
    · obtain ⟨v, rfl⟩ := hv
      rw [fillWord_apply, fillWord_apply]
      refine hij v fun hv' => hx ?_
      obtain ⟨s, -, hs⟩ := mem_map.mp hv'
      exact mem_map.mpr ⟨h s, mem_univ _, by rw [← hc, hs]⟩
    · push Not at hv
      rw [fillWord_off e c i hv, fillWord_off e c j hv]

theorem norm_addWord_le : ‖addWord e c‖ ≤ 1 := norm_one_submatrix_le (fillWord_injective e c)

end AddWord

/-- **Blank work.** The isometry that adds `w` work spins with the letter zero to the spins of `V`. -/
def blankIn [NeZero q] (w : ℕ) : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ :=
  addWord Function.Embedding.inl 0

omit [DecidableEq V] in
theorem blankIn_apply [NeZero q] (w : ℕ) (i : Word (V ⊕ Fin w) q) (j : Word V q) :
    blankIn w i j = if i = Sum.elim j 0 then 1 else 0 := by
  rw [blankIn, addWord, submatrix_apply, id, fillWord_inl, one_apply]
  rfl

/-! ### Every operator on the range is an extension -/

/-- The operator on `V` with a given extension, read off with prescribed letters elsewhere. -/
theorem submatrix_extendOp (e : V ↪ W) (c : Word W q) (A : Op V q) :
    (extendOp e A).submatrix (fillWord e c) (fillWord e c) = A := by
  rw [← addWord_star_mul_mul, Matrix.mul_assoc, extendOp_mul_addWord, ← Matrix.mul_assoc,
    addWord_star_mul_self, Matrix.one_mul]

variable [NeZero q]

theorem extendOp_injective (e : V ↪ W) : Function.Injective (extendOp (q := q) e) := fun A B h => by
  rw [← submatrix_extendOp e 0 A, h, submatrix_extendOp]

theorem norm_extendOp (e : V ↪ W) (A : Op V q) : ‖extendOp e A‖ = ‖A‖ := by
  refine (norm_starAlgHom_le _ A).antisymm ?_
  conv_lhs => rw [← submatrix_extendOp e 0 A]
  exact norm_submatrix_le _ (fillWord_injective e 0) (fillWord_injective e 0)

theorem extendOp_mem_unitary_iff (e : V ↪ W) {U : Op V q} :
    extendOp e U ∈ unitary (Op W q) ↔ U ∈ unitary (Op V q) := by
  refine ⟨fun h => ?_, extendOp_unitary e⟩
  rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, ← map_one (extendOp (q := q) e)] at h
  exact Unitary.mem_iff.mpr ⟨extendOp_injective e h.1, extendOp_injective e h.2⟩

/-- Every operator supported on the image of `Z` is the extension of an operator supported on `Z`. -/
theorem exists_extendOp (e : V ↪ W) {Z : Finset V} {B : Op W q} (hB : SupportedOn (Z.map e) B) :
    ∃ A : Op V q, SupportedOn Z A ∧ extendOp e A = B := by
  have off (i j : Word V q) : AgreeOff (Z.map e) (fillWord e 0 i) (fillWord e 0 j) ↔ AgreeOff Z i j := by
    rw [agreeOff_map]
    simp only [fillWord_apply]
    refine and_iff_right fun y hy => ?_
    have hy' : ∀ v, e v ≠ y := by simpa using hy
    rw [fillWord_off e _ _ hy', fillWord_off e _ _ hy']
  have on (i j : Word V q) (h : AgreeOn Z i j) :
      AgreeOn (Z.map e) (fillWord e 0 i) (fillWord e 0 j) := fun y hy => by
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    rw [fillWord_apply, fillWord_apply]; exact h v hv
  have back (i : Word W q) : AgreeOn (Z.map e) (fillWord e 0 fun v => i (e v)) i := fun y hy => by
    obtain ⟨v, -, rfl⟩ := mem_map.mp hy
    rw [fillWord_apply]
  refine ⟨B.submatrix (fillWord e 0) (fillWord e 0), ⟨fun i j h => ?_, fun i j i' j' h h' hi hj => ?_⟩,
    ?_⟩
  · exact hB.zero _ _ fun h' => h ((off i j).mp h')
  · exact hB.same _ _ _ _ ((off i j).mpr h) ((off i' j').mpr h') (on i i' hi) (on j j' hj)
  · ext i j
    rw [extendOp_apply, submatrix_apply]
    by_cases h : AgreeOff (Z.map e) i j
    · have h' := (agreeOff_map e Z i j).mp h
      rw [if_pos h'.1]
      exact hB.same _ _ _ _ ((off _ _).mpr h'.2) h (back i) (back j)
    · rw [hB.zero i j h]
      refine ite_eq_right_iff.mpr fun h1 => hB.zero _ _ fun h2 => h ?_
      exact (agreeOff_map e Z i j).mpr ⟨h1, (off _ _).mp h2⟩

end Along
/-! ### Layers and circuits with arbitrary pairs -/

section Free
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {Λ Λ' Z : Finset V} {d d' : ℕ} {U W : Op V q}

/-- One layer of gates on single spins and arbitrary pairs of spins of `Λ`: a product of unitaries
whose supports are pairwise disjoint subsets of `Λ` with at most two elements. -/
def FreeLayerOn (Λ : Finset V) (U : Op V q) : Prop :=
  ∃ gates : List (Finset V × Op V q),
    gates.Pairwise (fun g h => Disjoint g.1 h.1) ∧
    (∀ g ∈ gates, g.1 ⊆ Λ ∧ #g.1 ≤ 2 ∧ SupportedOn g.1 g.2 ∧ g.2 ∈ unitary (Op V q)) ∧
    U = (gates.map Prod.snd).prod

/-- `U` is a product of at most `d` layers of gates on arbitrary pairs of spins of `Λ`. This is the free
form of `DepthOn`. -/
def FreeDepthOn (Λ : Finset V) (d : ℕ) (U : Op V q) : Prop :=
  ∃ layers : List (Op V q), layers.length ≤ d ∧ (∀ W ∈ layers, FreeLayerOn Λ W) ∧ U = layers.prod

/-- `U` is a circuit of depth at most `d` in which every pair of spins may interact. -/
abbrev FreeDepth (d : ℕ) (U : Op V q) : Prop := FreeDepthOn univ d U

namespace FreeLayerOn

theorem one (Λ : Finset V) : FreeLayerOn Λ (1 : Op V q) :=
  ⟨[], List.Pairwise.nil, by simp, by simp⟩

theorem mono (h : FreeLayerOn Λ U) (hΛ : Λ ⊆ Λ') : FreeLayerOn Λ' U := by
  obtain ⟨gates, hp, hg, hU⟩ := h
  exact ⟨gates, hp, fun g hm => ⟨(hg g hm).1.trans hΛ, (hg g hm).2⟩, hU⟩

theorem gate (hZ : #Z ≤ 2) (hs : SupportedOn Z U) (hu : U ∈ unitary (Op V q)) : FreeLayerOn Z U :=
  ⟨[(Z, U)], List.pairwise_singleton _ _, by simpa using ⟨hZ, hs, hu⟩, by simp⟩

theorem unitary (h : FreeLayerOn Λ U) : U ∈ unitary (Op V q) := by
  obtain ⟨gates, -, hg, rfl⟩ := h
  refine list_prod_mem fun A hA => ?_
  obtain ⟨g, hm, rfl⟩ := List.mem_map.mp hA
  exact (hg g hm).2.2.2

theorem supportedOn (h : FreeLayerOn Λ U) : SupportedOn Λ U := by
  obtain ⟨gates, -, hg, rfl⟩ := h
  refine SupportedOn.list_prod fun A hA => ?_
  obtain ⟨g, hm, rfl⟩ := List.mem_map.mp hA
  exact (hg g hm).2.2.1.mono (hg g hm).1

theorem conjTranspose (h : FreeLayerOn Λ U) : FreeLayerOn Λ Uᴴ := by
  obtain ⟨gates, hp, hg, rfl⟩ := h
  refine ⟨(gates.map fun g => (g.1, g.2ᴴ)).reverse, ?_, ?_, ?_⟩
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact hp.imp fun h => h.symm
  · intro g' hm'
    obtain ⟨g, hm, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm')
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hg g hm
    exact ⟨h₁, h₂, h₃.conjTranspose, Unitary.star_mem h₄⟩
  · rw [conjTranspose_list_prod, List.map_reverse, List.map_map, List.map_map]
    rfl

/-- Layers on disjoint sets of spins combine to one layer. -/
theorem par (hd : Disjoint Λ Λ') (h : FreeLayerOn Λ U) (h' : FreeLayerOn Λ' W) :
    FreeLayerOn (Λ ∪ Λ') (U * W) := by
  obtain ⟨gates, hp, hg, rfl⟩ := h
  obtain ⟨gates', hp', hg', rfl⟩ := h'
  refine ⟨gates ++ gates', List.pairwise_append.mpr ⟨hp, hp', fun g hm g' hm' => ?_⟩, ?_, ?_⟩
  · exact disjoint_of_subset_left (hg g hm).1 (disjoint_of_subset_right (hg' g' hm').1 hd)
  · intro g hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ⟨(hg g hm).1.trans subset_union_left, (hg g hm).2⟩
    · exact ⟨(hg' g hm).1.trans subset_union_right, (hg' g hm).2⟩
  · rw [List.map_append, List.prod_append]

/-- A number of modulus one is a gate without spins. -/
theorem scalar (Λ : Finset V) {z : ℂ} (hz : ‖z‖ = 1) : FreeLayerOn Λ (z • (1 : Op V q)) := by
  refine (gate (Z := ∅) (by simp) ((SupportedOn.one _).smul z) ?_).mono (empty_subset Λ)
  have hzz : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz]; simp
  rw [Unitary.mem_iff, star_smul, star_one, smul_mul_smul_comm, smul_mul_smul_comm, one_mul,
    mul_comm z, hzz, one_smul]
  exact ⟨rfl, rfl⟩

/-- A number of modulus one can be absorbed in a layer. -/
theorem smul (h : FreeLayerOn Λ U) {z : ℂ} (hz : ‖z‖ = 1) : FreeLayerOn Λ (z • U) := by
  have := (scalar (q := q) ∅ hz).par (disjoint_empty_left Λ) h
  rwa [empty_union, smul_mul_assoc, one_mul] at this

omit [Fintype V] in
/-- Disjoint nonempty subsets of `Λ` are at most as many as the elements of `Λ`. -/
theorem length_le {ι : Type*} {R : ι → Finset V} {l : List ι}
    (hd : l.Pairwise fun a b => Disjoint (R a) (R b)) (h : ∀ a ∈ l, (R a).Nonempty ∧ R a ⊆ Λ) :
    l.length ≤ #Λ := by
  induction l generalizing Λ with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hd
    have ha := h a (by simp)
    have := ih (Λ := Λ \ R a) h2 fun b hb => ⟨(h b (by simp [hb])).1, fun x hx =>
      mem_sdiff.mpr ⟨(h b (by simp [hb])).2 hx, fun hx' => disjoint_left.mp (h1 b hb) hx' hx⟩⟩
    rw [card_sdiff_of_subset ha.2] at this
    have h3 := card_pos.mpr ha.1
    have h4 := card_le_card ha.2
    rw [List.length_cons]
    omega

/-- A unitary without spins is a number of modulus one. -/
theorem exists_scalar (hs : SupportedOn ∅ U) (hu : U ∈ _root_.unitary (Op V q)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ U = z • 1 := by
  rcases isEmpty_or_nonempty (Word V q) with he | ⟨⟨i⟩⟩
  · exact ⟨1, norm_one, by ext i; exact he.elim i⟩
  · have h := hs.eq_smul_one
    refine ⟨_, ?_, h⟩
    generalize ((q : ℂ) ^ Fintype.card V)⁻¹ * trace U = z at h
    have h1 := congrFun (congrFun (Unitary.mem_iff.mp hu).1 i) i
    rw [h, star_smul, star_one, smul_mul_smul_comm, Matrix.one_mul, smul_apply, one_apply_eq,
      smul_eq_mul, mul_one, Complex.star_def, Complex.conj_mul'] at h1
    have h2 : ‖z‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).mp h2

/-- The gates without spins are collected in one number. The other gates are at most as many as the
spins. -/
theorem exists_gates (h : FreeLayerOn Λ U) : ∃ (z : ℂ) (gates : List (Finset V × Op V q)),
    ‖z‖ = 1 ∧ gates.length ≤ #Λ ∧ gates.Pairwise (fun g h => Disjoint g.1 h.1) ∧
    (∀ g ∈ gates, g.1.Nonempty ∧ g.1 ⊆ Λ ∧ #g.1 ≤ 2 ∧ SupportedOn g.1 g.2 ∧
      g.2 ∈ _root_.unitary (Op V q)) ∧ U = z • (gates.map Prod.snd).prod := by
  obtain ⟨gates, hp, hg, rfl⟩ := h
  have hf : ∀ g ∈ gates.filter fun g => g.1.Nonempty, g.1.Nonempty ∧ g.1 ⊆ Λ ∧ #g.1 ≤ 2 ∧
      SupportedOn g.1 g.2 ∧ g.2 ∈ _root_.unitary (Op V q) := fun g hm => by
    obtain ⟨hm, hne⟩ := List.mem_filter.mp hm
    exact ⟨by simpa using hne, hg g hm⟩
  obtain ⟨z, hz, h⟩ : ∃ z : ℂ, ‖z‖ = 1 ∧ (gates.map Prod.snd).prod =
      z • ((gates.filter fun g => g.1.Nonempty).map Prod.snd).prod := by
    clear hf hp
    induction gates with
    | nil => exact ⟨1, norm_one, by simp⟩
    | cons g l ih =>
      obtain ⟨z, hz, h⟩ := ih fun g' hg' => hg g' (by simp [hg'])
      by_cases hne : g.1.Nonempty
      · refine ⟨z, hz, ?_⟩
        rw [List.filter_cons_of_pos (by simpa using hne), List.map_cons, List.prod_cons, h,
          List.map_cons, List.prod_cons, mul_smul_comm]
      · obtain ⟨-, -, h1, h2⟩ := hg g (by simp)
        rw [not_nonempty_iff_eq_empty.mp hne] at h1
        obtain ⟨z', hz', h'⟩ := exists_scalar h1 h2
        refine ⟨z' * z, by rw [norm_mul, hz, hz', one_mul], ?_⟩
        rw [List.filter_cons_of_neg (by simpa using hne), List.map_cons, List.prod_cons, h, h',
          smul_mul_smul_comm, one_mul]
  exact ⟨z, _, hz, length_le (R := Prod.fst) (hp.filter _) fun g hm => ⟨(hf g hm).1, (hf g hm).2.1⟩,
    hp.filter _, hf, h⟩

end FreeLayerOn

namespace FreeDepthOn

/-- The set of spins and the depth may be enlarged. -/
theorem mono (h : FreeDepthOn Λ d U) (hΛ : Λ ⊆ Λ') (hd : d ≤ d') : FreeDepthOn Λ' d' U := by
  obtain ⟨layers, hl, hW, hU⟩ := h
  exact ⟨layers, hl.trans hd, fun W hm => (hW W hm).mono hΛ, hU⟩

theorem mono_depth (h : FreeDepthOn Λ d U) (hd : d ≤ d') : FreeDepthOn Λ d' U := h.mono subset_rfl hd

theorem mono_region (h : FreeDepthOn Λ d U) (hΛ : Λ ⊆ Λ') : FreeDepthOn Λ' d U := h.mono hΛ le_rfl

/-- Forget the set of spins. -/
theorem free (h : FreeDepthOn Λ d U) : FreeDepth d U := h.mono_region (subset_univ Λ)

theorem one (Λ : Finset V) (d : ℕ) : FreeDepthOn Λ d (1 : Op V q) :=
  ⟨[], Nat.zero_le _, by simp, by simp⟩

theorem layer (h : FreeLayerOn Λ U) : FreeDepthOn Λ 1 U := ⟨[U], by simp, by simpa using h, by simp⟩

/-- One gate on at most two spins has depth one. -/
theorem gate (hZ : #Z ≤ 2) (hs : SupportedOn Z U) (hu : U ∈ unitary (Op V q)) : FreeDepthOn Z 1 U :=
  layer (.gate hZ hs hu)

/-- Depths add under products. -/
theorem mul (h : FreeDepthOn Λ d U) (h' : FreeDepthOn Λ d' W) : FreeDepthOn Λ (d + d') (U * W) := by
  obtain ⟨layers, hl, hW, rfl⟩ := h
  obtain ⟨layers', hl', hW', rfl⟩ := h'
  refine ⟨layers ++ layers', by rw [List.length_append]; omega, fun W hm => ?_, by simp⟩
  exact (List.mem_append.mp hm).elim (hW W) (hW' W)

/-- Depths add under products of lists. -/
theorem list_prod_sum {ι : Type*} {l : List ι} {F : ι → Op V q} {D : ι → ℕ}
    (h : ∀ a ∈ l, FreeDepthOn Λ (D a) (F a)) : FreeDepthOn Λ (l.map D).sum (l.map F).prod := by
  induction l with
  | nil => exact one Λ _
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons]
    exact (h a (by simp)).mul (ih fun b hb => h b (by simp [hb]))

/-- A product of `n` circuits of depth `d` has depth `n * d`. -/
theorem list_prod {l : List (Op V q)} (h : ∀ U ∈ l, FreeDepthOn Λ d U) :
    FreeDepthOn Λ (l.length * d) l.prod := by
  have := list_prod_sum (F := id) (D := fun _ => d) h
  simpa using this

theorem pow (h : FreeDepthOn Λ d U) (n : ℕ) : FreeDepthOn Λ (n * d) (U ^ n) := by
  have := list_prod (l := List.replicate n U) fun W hW => (List.eq_of_mem_replicate hW) ▸ h
  rwa [List.length_replicate, List.prod_replicate] at this

/-- Adjoints keep the depth. -/
theorem conjTranspose (h : FreeDepthOn Λ d U) : FreeDepthOn Λ d Uᴴ := by
  obtain ⟨layers, hl, hW, rfl⟩ := h
  refine ⟨(layers.map Matrix.conjTranspose).reverse, by simpa using hl, fun W' hm' => ?_,
    conjTranspose_list_prod _⟩
  obtain ⟨W, hm, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm')
  exact (hW W hm).conjTranspose

theorem unitary (h : FreeDepthOn Λ d U) : U ∈ _root_.unitary (Op V q) := by
  obtain ⟨layers, -, hW, rfl⟩ := h
  exact list_prod_mem fun W hm => (hW W hm).unitary

theorem supportedOn (h : FreeDepthOn Λ d U) : SupportedOn Λ U := by
  obtain ⟨layers, -, hW, rfl⟩ := h
  exact SupportedOn.list_prod fun W hm => (hW W hm).supportedOn

/-- A number of modulus one costs one layer, also without spins. -/
theorem scalar (Λ : Finset V) {z : ℂ} (hz : ‖z‖ = 1) : FreeDepthOn Λ 1 (z • (1 : Op V q)) :=
  layer (.scalar Λ hz)

theorem smul (h : FreeDepthOn Λ d U) {z : ℂ} (hz : ‖z‖ = 1) : FreeDepthOn Λ (d + 1) (z • U) := by
  have := h.mul (scalar Λ hz)
  rwa [mul_smul_comm, mul_one] at this

theorem zero_iff : FreeDepthOn Λ 0 U ↔ U = 1 := by
  refine ⟨fun ⟨layers, hl, _, hU⟩ => ?_, fun h => h ▸ one Λ 0⟩
  rw [hU, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl), List.prod_nil]

/-- Split off the first layer. -/
theorem succ_iff :
    FreeDepthOn Λ (d + 1) U ↔ ∃ W U', FreeLayerOn Λ W ∧ FreeDepthOn Λ d U' ∧ U = W * U' := by
  constructor
  · rintro ⟨_ | ⟨W, layers⟩, hl, hW, rfl⟩
    · exact ⟨1, 1, .one Λ, one Λ d, by simp⟩
    · exact ⟨W, layers.prod, hW W (by simp),
        ⟨layers, by simpa using hl, fun W' hm => hW W' (by simp [hm]), rfl⟩, by simp⟩
  · rintro ⟨W, U', hW, h, rfl⟩
    rw [add_comm]
    exact (layer hW).mul h

/-- **Parallel composition.** Circuits on two disjoint sets of spins run at the same time. -/
theorem par (hd : Disjoint Λ Λ') (h : FreeDepthOn Λ d U) (h' : FreeDepthOn Λ' d W) :
    FreeDepthOn (Λ ∪ Λ') d (U * W) := by
  induction d generalizing U W with
  | zero => rw [zero_iff.mp h, zero_iff.mp h', mul_one]; exact one _ 0
  | succ d ih =>
    obtain ⟨A, U, hA, hU, rfl⟩ := succ_iff.mp h
    obtain ⟨B, W, hB, hW, rfl⟩ := succ_iff.mp h'
    refine succ_iff.mpr ⟨A * B, U * W, hA.par hd hB, ih hU hW, ?_⟩
    rw [mul_assoc, ← mul_assoc U, hU.supportedOn.mul_comm hB.supportedOn hd, mul_assoc, mul_assoc]

/-- Parallel composition over a list of indices. -/
theorem parallel_map {ι : Type*} {l : List ι} {R : ι → Finset V} {F : ι → Op V q}
    (hd : l.Pairwise fun a b => Disjoint (R a) (R b)) (hΛ : ∀ a ∈ l, R a ⊆ Λ)
    (h : ∀ a ∈ l, FreeDepthOn (R a) d (F a)) : FreeDepthOn Λ d (l.map F).prod := by
  induction l generalizing Λ with
  | nil => exact one Λ d
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hd
    have ha := hΛ a (by simp)
    have := (h a (by simp)).par disjoint_sdiff (ih (Λ := Λ \ R a) h2 (fun b hb x hx =>
      mem_sdiff.mpr ⟨hΛ b (by simp [hb]) hx, fun hx' => disjoint_left.mp (h1 b hb) hx' hx⟩)
      fun b hb => h b (by simp [hb]))
    rwa [union_sdiff_of_subset ha] at this

end FreeDepthOn

end Free

/-! ### Transport along an injection of spins -/

section Transport
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ}
  {Λ : Finset V} {d : ℕ} {U : Op V q}

theorem FreeLayerOn.extend (h : FreeLayerOn Λ U) (e : V ↪ W) :
    FreeLayerOn (Λ.map e) (extendOp e U) := by
  obtain ⟨gates, hp, hg, rfl⟩ := h
  refine ⟨gates.map fun g => (g.1.map e, extendOp e g.2), ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hp.imp fun h => (disjoint_map e).mpr h
  · intro g' hm'
    obtain ⟨g, hm, rfl⟩ := List.mem_map.mp hm'
    obtain ⟨h1, h2, h3, h4⟩ := hg g hm
    exact ⟨map_subset_map.mpr h1, by rwa [card_map], supportedOn_extendOp e h3, extendOp_unitary e h4⟩
  · rw [map_list_prod, List.map_map, List.map_map]
    rfl

/-- **Transport.** A circuit moves along an injection of the spins into a larger set of spins. -/
theorem FreeDepthOn.extend (h : FreeDepthOn Λ d U) (e : V ↪ W) :
    FreeDepthOn (Λ.map e) d (extendOp e U) := by
  obtain ⟨layers, hl, hW, rfl⟩ := h
  refine ⟨layers.map (extendOp e), by simpa using hl, fun W' hm' => ?_, map_list_prod _ _⟩
  obtain ⟨W, hm, rfl⟩ := List.mem_map.mp hm'
  exact (hW W hm).extend e

theorem FreeLayerOn.exists_extend [NeZero q] {e : V ↪ W} {A : Op W q} (h : FreeLayerOn (Λ.map e) A) :
    ∃ U, FreeLayerOn Λ U ∧ extendOp e U = A := by
  obtain ⟨gates, hp, hg, rfl⟩ := h
  have hpre : ∀ g ∈ gates, ∃ g' : Finset V × Op V q, (g'.1.map e, extendOp e g'.2) = g ∧
      g'.1 ⊆ Λ ∧ #g'.1 ≤ 2 ∧ SupportedOn g'.1 g'.2 ∧ g'.2 ∈ _root_.unitary (Op V q) := fun g hm => by
    obtain ⟨h1, h2, h3, h4⟩ := hg g hm
    obtain ⟨Z, hZ, e1⟩ := subset_map_iff.mp h1
    rw [e1] at h2 h3
    obtain ⟨B, hB, e2⟩ := exists_extendOp e h3
    refine ⟨(Z, B), Prod.ext e1.symm e2, hZ, by rwa [card_map] at h2, hB, ?_⟩
    rwa [← e2, extendOp_mem_unitary_iff] at h4
  choose! f hf hf' using hpre
  have hmap : (gates.map f).map (fun g => (g.1.map e, extendOp e g.2)) = gates := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id gates]
    exact List.map_congr_left hf
  refine ⟨((gates.map f).map Prod.snd).prod, ⟨gates.map f, ?_, fun g hm => ?_, rfl⟩, ?_⟩
  · rw [← hmap, List.pairwise_map] at hp
    exact hp.imp fun h => (disjoint_map e).mp h
  · obtain ⟨g', hm', rfl⟩ := List.mem_map.mp hm
    exact hf' g' hm'
  · conv_rhs => rw [← hmap]
    simp only [map_list_prod, List.map_map]
    rfl

/-- **Transport backwards.** A circuit for an extended operator that uses only the spins `e v` comes
from a circuit on the original spins. -/
theorem FreeDepthOn.of_extend [NeZero q] {e : V ↪ W} (h : FreeDepthOn (Λ.map e) d (extendOp e U)) :
    FreeDepthOn Λ d U := by
  obtain ⟨layers, hl, hW, hU⟩ := h
  choose! f hf hf' using fun W hm => (hW W hm).exists_extend
  refine ⟨layers.map f, by simpa using hl, fun W hm => ?_, extendOp_injective e ?_⟩
  · obtain ⟨W', hm', rfl⟩ := List.mem_map.mp hm
    exact hf W' hm'
  · rw [hU, map_list_prod, List.map_map]
    congr 1
    conv_lhs => rw [← List.map_id layers]
    exact List.map_congr_left fun W hm => (hf' W hm).symm

/-- Transport without a record of the spins that are used. -/
theorem FreeDepthOn.along (h : FreeDepthOn Λ d U) (e : V ↪ W) : FreeDepth d (extendOp e U) :=
  (h.extend e).free

theorem freeDepthOn_extend_iff [NeZero q] {e : V ↪ W} :
    FreeDepthOn (Λ.map e) d (extendOp e U) ↔ FreeDepthOn Λ d U :=
  ⟨.of_extend, fun h => h.extend e⟩

/-- **Relabelling.** The names of the spins do not matter. -/
theorem freeDepth_relabel_iff [NeZero q] (e : V ≃ W) :
    FreeDepth d (extendOp e.toEmbedding U) ↔ FreeDepth d U := by
  have := freeDepthOn_extend_iff (Λ := univ) (d := d) (U := U) (e := e.toEmbedding)
  rwa [map_univ_equiv] at this

end Transport

/-! ### Circuits on the lattice are free circuits -/

section Lattice
variable {L q : ℕ} [NeZero L] {Λ : Finset (Site L)} {d : ℕ} {U : Op (Site L) q}

omit [NeZero L] in
theorem Elementary.card_le {Z : Finset (Site L)} (h : Elementary Z) : #Z ≤ 2 := by
  rcases h with ⟨x, rfl⟩ | ⟨x, y, -, rfl⟩
  · simp
  · exact card_le_two

/-- A nearest-neighbor circuit is a free circuit. -/
theorem DepthOn.free (h : DepthOn Λ d U) : FreeDepthOn Λ d U := by
  obtain ⟨layers, hl, hW, hU⟩ := h
  refine ⟨layers, hl, fun W hm => ?_, hU⟩
  obtain ⟨gates, hp, hg, hW'⟩ := hW W hm
  exact ⟨gates, hp, fun g hm => ⟨(hg g hm).1, (hg g hm).2.1.card_le, (hg g hm).2.2⟩, hW'⟩

theorem HasDepth.free (h : HasDepth d U) : FreeDepth d U := (depthOn_univ.mpr h).free

end Lattice

/-! ### Free circuits in a box of the lattice -/

namespace FreeCircuits

/-! ### Dominoes in a box -/

/-- Two injective families in a finite set differ by a permutation of this set. -/
theorem exists_perm {α ι : Type*} [DecidableEq α] {T : Finset α} {φ ψ : ι → α}
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (hφT : ∀ i, φ i ∈ T) (hψT : ∀ i, ψ i ∈ T) :
    ∃ π : Equiv.Perm α, (∀ x, x ∉ T → π x = x) ∧ ∀ i, π (φ i) = ψ i := by
  classical
  let f : {x // x ∈ T} → α := fun x => if h : ∃ i, φ i = x then ψ h.choose else x
  have hf (i : ι) (h : φ i ∈ T) : f ⟨φ i, h⟩ = ψ i := by
    have h' : ∃ j, φ j = φ i := ⟨i, rfl⟩
    rw [show f ⟨φ i, h⟩ = ψ h'.choose from dif_pos h', hφ h'.choose_spec]
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := T)
    (s := ({x | ∃ i, φ i = x} : Finset {x // x ∈ T})) (f := f) (Fintype.card_coe _)
    (fun x hx => by
      obtain ⟨⟨y, hy⟩, hy', rfl⟩ := mem_image.mp hx
      obtain ⟨i, rfl⟩ := (mem_filter.mp hy').2
      rw [hf]; exact hψT i)
    (fun x hx y hy hxy => by
      obtain ⟨x, hxT⟩ := x
      obtain ⟨y, hyT⟩ := y
      obtain ⟨i, rfl⟩ := (mem_filter.mp (mem_coe.mp hx)).2
      obtain ⟨j, rfl⟩ := (mem_filter.mp (mem_coe.mp hy)).2
      rw [hf, hf] at hxy
      have := hψ hxy
      subst this
      rfl)
  refine ⟨Equiv.Perm.ofSubtype g, fun x hx => Equiv.Perm.ofSubtype_apply_of_not_mem g hx, fun i => ?_⟩
  rw [Equiv.Perm.ofSubtype_apply_of_mem g (hφT i), hg ⟨φ i, hφT i⟩ (by simp), hf]

/-- The order of the points of a rectangle with rows of length `n` in which consecutive points are
neighbors: every second row is read backwards. -/
def snake (n k : ℕ) : ℕ × ℕ := (k / n, if k / n % 2 = 0 then k % n else n - 1 - k % n)

theorem snake_mul_add {n r c : ℕ} (hc : c < n) :
    snake n (n * r + c) = (r, if r % 2 = 0 then c else n - 1 - c) := by
  have h1 : (n * r + c) / n = r := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, add_zero]
  have h2 : (n * r + c) % n = c := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  rw [snake, h1, h2]

theorem snake_lt {m n k : ℕ} (hk : k < m * n) : (snake n k).1 < m ∧ (snake n k).2 < n := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  refine ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), ?_⟩
  have := Nat.mod_lt k hn
  rw [snake]
  split_ifs
  · exact this
  · dsimp only; omega

theorem snake_injOn {m n k k' : ℕ} (hk : k < m * n) (h : snake n k = snake n k') : k = k' := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  have h1 : k / n = k' / n := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have h3 := Nat.mod_lt k hn
  have h4 := Nat.mod_lt k' hn
  have h5 : k % n = k' % n := by
    simp only [snake, ← h1] at h2
    split_ifs at h2 <;> omega
  rw [← Nat.div_add_mod k n, ← Nat.div_add_mod k' n, h1, h5]

/-- Consecutive points are neighbors. -/
theorem snake_step {n k : ℕ} (hn : 0 < n) :
    ((snake n k).1 = (snake n (k + 1)).1 ∧ (snake n k).2 ≠ (snake n (k + 1)).2 ∧
      (snake n (k + 1)).2 ≤ (snake n k).2 + 1 ∧ (snake n k).2 ≤ (snake n (k + 1)).2 + 1) ∨
    ((snake n (k + 1)).1 = (snake n k).1 + 1 ∧ (snake n k).2 = (snake n (k + 1)).2) := by
  obtain ⟨r, c, hc, rfl⟩ : ∃ r c, c < n ∧ k = n * r + c :=
    ⟨k / n, k % n, Nat.mod_lt k hn, (Nat.div_add_mod k n).symm⟩
  by_cases hc' : c + 1 < n
  · rw [snake_mul_add hc, add_assoc, snake_mul_add hc']
    left
    refine ⟨rfl, ?_⟩
    dsimp only
    split_ifs <;> omega
  · have e : n * r + c + 1 = n * (r + 1) + 0 := by rw [mul_add, mul_one]; omega
    rw [snake_mul_add hc, e, snake_mul_add hn]
    right
    refine ⟨rfl, ?_⟩
    dsimp only
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · rw [if_pos h, if_neg (by omega)]; omega
    · rw [if_neg (by omega), if_pos (by omega)]; omega

section Site
variable {L : ℕ} {a b : ZMod L} {n₁ n₂ : ℕ}

/-- The `k`-th site of a box. -/
def snakeSite (a b : ZMod L) (n k : ℕ) : Site L :=
  (a + ((snake n k).1 : ZMod L), b + ((snake n k).2 : ZMod L))

theorem snakeSite_mem {k : ℕ} (hk : k < n₁ * n₂) : snakeSite a b n₂ k ∈ box a b n₁ n₂ :=
  mem_box.mpr ⟨_, (snake_lt hk).1, _, (snake_lt hk).2, rfl⟩

theorem snakeSite_inj (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) {k k' : ℕ} (hk : k < n₁ * n₂) (hk' : k' < n₁ * n₂)
    (h : snakeSite a b n₂ k = snakeSite a b n₂ k') : k = k' := by
  refine snake_injOn hk (Prod.ext ?_ ?_)
  · exact CircAux.natCast_inj_of_lt ((snake_lt hk).1.trans_le h₁) ((snake_lt hk').1.trans_le h₁)
      (add_left_cancel (congrArg Prod.fst h))
  · exact CircAux.natCast_inj_of_lt ((snake_lt hk).2.trans_le h₂) ((snake_lt hk').2.trans_le h₂)
      (add_left_cancel (congrArg Prod.snd h))

theorem dist_snakeSite (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) {k : ℕ} (hk : k + 1 < n₁ * n₂) :
    Site.dist (snakeSite a b n₂ k) (snakeSite a b n₂ (k + 1)) = 1 := by
  have hn : 0 < n₂ := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  have h3 := snake_lt (k := k) (m := n₁) (n := n₂) (by omega)
  have h4 := snake_lt hk
  rw [Site.dist, snakeSite, snakeSite]
  rcases snake_step (k := k) hn with ⟨e, h5, h6, h7⟩ | ⟨e, h5⟩
  · rw [← e, sub_self, CircAux.cyc_zero, zero_add]
    exact CircAux.cyc_step b (h3.2.trans_le h₂) (h4.2.trans_le h₂) h5 h6 h7
  · rw [h5, sub_self, CircAux.cyc_zero, add_zero]
    exact CircAux.cyc_step a (h3.1.trans_le h₁) (h4.1.trans_le h₁) (by omega) (by omega) (by omega)

end Site


/-- Conjugation of a product. -/
theorem conj_list_prod {R : Type*} [Monoid R] {P P' : R} (h : P' * P = 1) (h' : P * P' = 1) (l : List R) :
    P * l.prod * P' = (l.map fun A => P * A * P').prod := by
  induction l with
  | nil => simp [h']
  | cons A l ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
    calc P * (A * l.prod) * P' = P * A * 1 * l.prod * P' := by simp only [mul_assoc, one_mul]
      _ = _ := by rw [← h]; simp only [mul_assoc]

section Route
variable {L q : ℕ} [NeZero L] {a b : ZMod L} {n₁ n₂ : ℕ}

omit [NeZero L] in
/-- Disjoint pairs of sites of a box are moved to disjoint pairs of neighbors by one permutation. -/
theorem exists_pairing (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) {gates : List (Finset (Site L) × Op (Site L) q)}
    (hp : gates.Pairwise fun g h => Disjoint g.1 h.1)
    (hg : ∀ g ∈ gates, g.1.Nonempty ∧ g.1 ⊆ box a b n₁ n₂ ∧ #g.1 ≤ 2) :
    ∃ π : Equiv.Perm (Site L), (∀ x, x ∉ box a b n₁ n₂ → π x = x) ∧
      ∀ g ∈ gates, Elementary (g.1.map π.toEmbedding) := by
  let G := gates.filter fun g => #g.1 = 2
  have hG : ∀ i : Fin G.length, (G.get i) ∈ gates ∧ #(G.get i).1 = 2 := fun i => by
    have := List.mem_filter.mp (List.get_mem G i)
    exact ⟨this.1, by simpa using this.2⟩
  have hGp : G.Pairwise fun g h => Disjoint g.1 h.1 := hp.filter _
  choose x y hxy hG' using fun i => card_eq_two.mp (hG i).2
  have hdis : ∀ i j : Fin G.length, i ≠ j → Disjoint (G.get i).1 (G.get j).1 := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_get.mp hGp i j h
    · exact (List.pairwise_iff_get.mp hGp j i h).symm
  let φ : Fin G.length × Fin 2 → Site L := fun p => if p.2 = 0 then x p.1 else y p.1
  have hφG (p : Fin G.length × Fin 2) : φ p ∈ (G.get p.1).1 := by
    rw [hG']
    simp only [φ]
    split_ifs <;> simp
  have hφ : Function.Injective φ := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    have hij : i = j := by
      by_contra hij
      exact disjoint_left.mp (hdis i j hij) (hφG (i, s)) (h ▸ hφG (j, t))
    subst hij
    refine Prod.ext rfl ?_
    have h1 := hxy i
    simp only [φ] at h
    fin_cases s <;> fin_cases t <;> simp_all [eq_comm]
  have hφB (p : Fin G.length × Fin 2) : φ p ∈ box a b n₁ n₂ := (hg _ (hG p.1).1).2.1 (hφG p)
  have hcard : G.length * 2 ≤ n₁ * n₂ := by
    have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin G.length × Fin 2))) φ
      (fun p _ => hφB p) hφ.injOn
    rwa [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_box h₁ h₂] at this
  let ψ : Fin G.length × Fin 2 → Site L := fun p => snakeSite a b n₂ (2 * p.1 + p.2)
  have hlt (p : Fin G.length × Fin 2) : 2 * (p.1 : ℕ) + p.2 < n₁ * n₂ := by
    have := p.1.2; have := p.2.2; omega
  have hψ : Function.Injective ψ := fun p p' h => by
    have := snakeSite_inj h₁ h₂ (hlt p) (hlt p') h
    have h3 := p.2.2; have h4 := p'.2.2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  obtain ⟨π, hπ, hπφ⟩ := exists_perm hφ hψ hφB fun p => snakeSite_mem (hlt p)
  refine ⟨π, hπ, fun g hm => ?_⟩
  obtain ⟨hne, hB, h2⟩ := hg g hm
  rcases Nat.lt_or_ge #g.1 2 with h | h
  · obtain ⟨z, hz⟩ := card_eq_one.mp (by have := card_pos.mpr hne; omega : #g.1 = 1)
    exact .inl ⟨π z, by rw [hz, map_singleton]; rfl⟩
  · have hmG : g ∈ G := List.mem_filter.mpr ⟨hm, by simpa using le_antisymm h2 h⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hmG
    refine .inr ⟨π (x i), π (y i), ?_, by rw [hG', map_insert, map_singleton]; rfl⟩
    have e1 : π (x i) = snakeSite a b n₂ (2 * i) := hπφ (i, 0)
    have e2 : π (y i) = snakeSite a b n₂ (2 * i + 1) := hπφ (i, 1)
    rw [e1, e2]
    exact dist_snakeSite h₁ h₂ (hlt (i, 1))

/-- One free layer in a box. The pairs are brought together by routing. -/
theorem depthOn_layer (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) (h₁' : 0 < n₁) (h₂' : 0 < n₂) {U : Op (Site L) q}
    (h : FreeLayerOn (box a b n₁ n₂) U) :
    DepthOn (box a b n₁ n₂) (4 * (n₁ + n₂) + 2) U := by
  obtain ⟨z, gates, hz, -, hp, hg, rfl⟩ := h.exists_gates
  obtain ⟨π, hπ, hE⟩ := exists_pairing h₁ h₂ hp fun g hm => ⟨(hg g hm).1, (hg g hm).2.1, (hg g hm).2.2.1⟩
  have hu := Unitary.mem_iff.mp (permOp_unitary (q := q) π)
  rw [star_eq_conjTranspose] at hu
  have hπB (Z : Finset (Site L)) (hZ : Z ⊆ box a b n₁ n₂) : Z.map π.toEmbedding ⊆ box a b n₁ n₂ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    by_contra hn
    have := π.injective (hπ _ hn)
    exact hn (this.symm ▸ hZ hx)
  have hL : IsLayerOn (box a b n₁ n₂) (permOp π * (gates.map Prod.snd).prod * (permOp π)ᴴ) := by
    refine ⟨gates.map fun g => (g.1.map π.toEmbedding, permOp π * g.2 * (permOp π)ᴴ), ?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact hp.imp fun h => (disjoint_map _).mpr h
    · intro g' hm'
      obtain ⟨g, hm, rfl⟩ := List.mem_map.mp hm'
      obtain ⟨-, h3, -, h5, h6⟩ := hg g hm
      exact ⟨hπB _ h3, hE g hm, permOp_conj_supportedOn h5 π,
        mul_mem (mul_mem (permOp_unitary π) h6) (Unitary.star_mem (permOp_unitary π))⟩
    · rw [conj_list_prod hu.1 hu.2, List.map_map, List.map_map]
      rfl
  have hP := depthOn_permOp_box (q := q) h₁ h₂ hπ
  have hs : DepthOn (box a b n₁ n₂) 1 (z • (1 : Op (Site L) q)) :=
    WordPhase.depthOn_scalar (mem_box.mpr ⟨0, h₁', 0, h₂', rfl⟩) hz
  have e : z • (gates.map Prod.snd).prod = (permOp π)ᴴ *
      (permOp π * (gates.map Prod.snd).prod * (permOp π)ᴴ) * permOp π * (z • (1 : Op (Site L) q)) := by
    rw [mul_smul_comm, mul_one]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [hu.1, Matrix.mul_one, ← Matrix.mul_assoc, hu.1, Matrix.one_mul]
  rw [e]
  exact (((hP.conjTranspose.mul (.layer hL)).mul hP).mul hs).mono_depth (by omega)

end Route

end FreeCircuits

section Box
variable {L q : ℕ} [NeZero L] {a b : ZMod L} {n₁ n₂ d : ℕ}

/-- **Free circuits in the lattice.** A circuit with arbitrary pairs of sites of an `n₁ × n₂` box has
nearest-neighbor depth at most `4 (n₁ + n₂) + 2` per layer, inside the box. -/
theorem FreeDepthOn.depthOn_box (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) (h₁' : 0 < n₁) (h₂' : 0 < n₂)
    {U : Op (Site L) q} (h : FreeDepthOn (box a b n₁ n₂) d U) :
    DepthOn (box a b n₁ n₂) (d * (4 * (n₁ + n₂) + 2)) U := by
  obtain ⟨layers, hl, hW, rfl⟩ := h
  exact (DepthOn.list_prod fun W hm => FreeCircuits.depthOn_layer h₁ h₂ h₁' h₂' (hW W hm)).mono_depth
    (Nat.mul_le_mul_right _ hl)

/-- The same for spins that are placed in the box by an injection. -/
theorem FreeDepthOn.depthOn_box_along {V : Type*} [Fintype V] [DecidableEq V] (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L)
    (h₁' : 0 < n₁) (h₂' : 0 < n₂) (e : V ↪ Site L) (he : ∀ v, e v ∈ box a b n₁ n₂) {U : Op V q}
    (h : FreeDepth d U) : DepthOn (box a b n₁ n₂) (d * (4 * (n₁ + n₂) + 2)) (extendOp e U) := by
  refine FreeDepthOn.depthOn_box h₁ h₂ h₁' h₂' ((h.extend e).mono_region fun y hy => ?_)
  obtain ⟨v, -, rfl⟩ := mem_map.mp hy
  exact he v

end Box

/-! ### Synthesis -/

section Synthesis
open WordPhase
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {Z : Finset V} {U : Op V q}

/-- **Synthesis.** Every unitary on the spins of `Z` is a circuit on these spins of depth at most
`synthDepth q |Z| = (144 q²)^|Z|`. No phase is lost and no other spin is used. -/
theorem freeDepthOn_of_unitary [NeZero q] (hU : U ∈ unitary (Op V q)) (hs : SupportedOn Z U) :
    FreeDepthOn Z (synthDepth q #Z) U := by
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · exact (FreeDepthOn.gate (by simp) hs hU).mono_depth (by simp [synthDepth])
  · -- the spins of `Z` are placed on a line of a torus
    have hk : 0 < #Z := card_pos.mpr hne
    haveI : NeZero #Z := ⟨hk.ne'⟩
    let e₀ : Z ↪ V := Function.Embedding.subtype _
    have hZ : univ.map e₀ = Z := by
      ext x; simp [e₀]
    rw [← hZ] at hs
    obtain ⟨u, -, hu⟩ := exists_extendOp e₀ hs
    have hc : Fintype.card Z = #(box (0 : ZMod #Z) 0 1 #Z) := by
      rw [card_box hk le_rfl, Fintype.card_coe]; exact (one_mul _).symm
    let e₁ : Z ≃ box (0 : ZMod #Z) 0 1 #Z := Fintype.equivOfCardEq (by rw [hc, Fintype.card_coe])
    let e : Z ↪ Site #Z := e₁.toEmbedding.trans (Function.Embedding.subtype _)
    have he : univ.map e = box (0 : ZMod #Z) 0 1 #Z := by
      ext x
      simp only [e, mem_map, mem_univ, true_and]
      exact ⟨fun ⟨v, hv⟩ => hv ▸ (e₁ v).2, fun hx => ⟨e₁.symm ⟨x, hx⟩, by simp⟩⟩
    have huU : u ∈ unitary (Op Z q) := (extendOp_mem_unitary_iff e₀).mp (hu ▸ hU)
    have h := depthOn_of_supportedOn_box (a := (0 : ZMod #Z)) (b := 0) (n₁ := 1) (n₂ := #Z) hk le_rfl
      one_pos hk (extendOp_unitary e huU) (he ▸ supportedOn_extendOp e (SupportedOn.univ u))
    have h' := h.free
    rw [← he, freeDepthOn_extend_iff, one_mul] at h'
    have h2 := h'.extend e₀
    rwa [hu, hZ] at h2

/-- Classical functions: a permutation of the words that reads and changes only the letters on `Z`. -/
theorem freeDepthOn_wordOp [NeZero q] {σ : Equiv.Perm (Word V q)} (h₁ : ∀ w x, x ∉ Z → σ w x = w x)
    (h₂ : ∀ w w', AgreeOn Z w w' → AgreeOn Z (σ w) (σ w')) :
    FreeDepthOn Z (synthDepth q #Z) (wordOp σ : Op V q) :=
  freeDepthOn_of_unitary (wordOp_unitary σ) (wordOp_supportedOn h₁ h₂)

end Synthesis

/-! ### Permutations of the spins -/

section Permutations
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- An involution of the spins is one layer of swaps. -/
theorem freeLayerOn_permOp {π : Equiv.Perm V} (hinv : ∀ x, π (π x) = x) {Λ : Finset V}
    (hΛ : ∀ x, π x ≠ x → x ∈ Λ) : FreeLayerOn Λ (permOp π : Op V q) := by
  induction hn : #{x | π x ≠ x} using Nat.strong_induction_on generalizing π Λ with
  | h n ih =>
    by_cases h1 : ∀ x, π x = x
    · have : π = 1 := Equiv.ext h1
      rw [this, permOp_one]
      exact .one Λ
    push Not at h1
    obtain ⟨x, hx⟩ := h1
    let σ : Equiv.Perm V := Equiv.swap x (π x) * π
    have hσx : σ x = x := by simp [σ]
    have hσy : σ (π x) = π x := by simp [σ, hinv]
    have hσ (z : V) (h₁ : z ≠ x) (h₂ : z ≠ π x) : σ z = π z := by
      refine Equiv.swap_apply_of_ne_of_ne (fun e => h₂ ?_) fun e => h₁ (π.injective e)
      rw [← e, hinv]
    have hσm (z : V) (hz : σ z ≠ z) : z ≠ x ∧ z ≠ π x ∧ σ z = π z := by
      have h₁ : z ≠ x := fun e => hz (by rw [e, hσx])
      have h₂ : z ≠ π x := fun e => hz (by rw [e, hσy])
      exact ⟨h₁, h₂, hσ z h₁ h₂⟩
    have hlt : #{z | σ z ≠ z} < n := by
      rw [← hn]
      refine card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
      · rw [mem_filter_univ] at hz ⊢
        rwa [← (hσm z hz).2.2]
      · have := h ((mem_filter_univ _).mpr hx)
        rw [mem_filter_univ] at this
        exact this hσx
    have hσinv (z : V) : σ (σ z) = z := by
      by_cases hz : σ z = z
      · rw [hz, hz]
      · obtain ⟨h₁, h₂, h₃⟩ := hσm z hz
        rw [h₃, hσ _ (fun e => h₂ (by rw [← e, hinv])) (fun e => h₁ (π.injective e)), hinv]
    have h := ih _ hlt hσinv (Λ := Λ \ {x, π x}) (fun z hz => by
      obtain ⟨h1, h2, h₃⟩ := hσm z hz
      rw [h₃] at hz
      exact mem_sdiff.mpr ⟨hΛ z hz, by simp [h1, h2]⟩) rfl
    have hpair : ({x, π x} : Finset V) ⊆ Λ := by
      refine insert_subset (hΛ x hx) (singleton_subset_iff.mpr (hΛ _ ?_))
      rw [hinv]; exact hx.symm
    have hg : FreeLayerOn {x, π x} (permOp (Equiv.swap x (π x)) : Op V q) := by
      refine .gate card_le_two (permOp_supportedOn fun z hz => ?_) (permOp_unitary _)
      rw [mem_insert, mem_singleton, not_or] at hz
      exact Equiv.swap_apply_of_ne_of_ne hz.1 hz.2
    have := hg.par disjoint_sdiff h
    rwa [union_sdiff_of_subset hpair, ← permOp_mul,
      show Equiv.swap x (π x) * σ = π by simp [σ, ← mul_assoc]] at this

/-- Every permutation is inverted by an involution, on each of its cycles. -/
theorem FreeCircuits.exists_reflection {α : Type*} (σ : Equiv.Perm α) :
    ∃ τ : α → α, (∀ x, τ (τ x) = x) ∧ (∀ x, τ (σ (τ x)) = σ⁻¹ x) ∧ ∀ x, σ x = x → τ x = x := by
  classical
  -- a base point on each cycle, and the time from the base point
  let s : Setoid α := Equiv.Perm.SameCycle.setoid σ
  let b (x : α) : α := (Quotient.mk s x).out
  have hb (x : α) : ∃ k : ℤ, (σ ^ k) (b x) = x := (Quotient.exact (s := s) (Quotient.out_eq _))
  have hbc (x y : α) (h : ∃ k : ℤ, (σ ^ k) x = y) : b x = b y :=
    congrArg Quotient.out (Quotient.sound (s := s) h)
  choose k hk using hb
  let τ (x : α) : α := (σ ^ (-k x)) (b x)
  -- the reflection does not depend on the choice of the time
  have hτ (x : α) (m : ℤ) : τ ((σ ^ m) (b x)) = (σ ^ (-m)) (b x) := by
    have h1 : b ((σ ^ m) (b x)) = b x := by
      refine hbc _ _ ⟨-m + k x, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← _root_.zpow_add, show -m + k x + m = k x by ring, hk]
    have h2 := hk ((σ ^ m) (b x))
    simp only [τ]
    rw [h1] at h2 ⊢
    generalize k ((σ ^ m) (b x)) = l at h2 ⊢
    have h3 := congrArg (σ ^ (-l - m)) h2
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← _root_.zpow_add, ← _root_.zpow_add] at h3
    rw [show -l - m + l = -m by ring, show -l - m + m = -l by ring] at h3
    exact h3.symm
  refine ⟨τ, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · have h1 : τ x = (σ ^ (-k x)) (b x) := rfl
    rw [h1, hτ, neg_neg, hk]
  · have h1 : σ (τ x) = (σ ^ (1 - k x)) (b x) := by
      rw [show (1 : ℤ) - k x = 1 + -k x by ring, _root_.zpow_add, zpow_one]; rfl
    rw [h1, hτ, show -(1 - k x) = -1 + k x by ring, _root_.zpow_add, Equiv.Perm.mul_apply, hk,
      _root_.zpow_neg_one]
  · have h1 (m : ℤ) : (σ ^ m) x = x := Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hx m
    have h2 : b x = x := by
      have h3 := congrArg (σ ^ (-k x)) (hk x)
      rw [← Equiv.Perm.mul_apply, ← _root_.zpow_add, neg_add_cancel, zpow_zero, h1] at h3
      exact h3
    change (σ ^ (-k x)) (b x) = x
    rw [h2, h1]

/-- **Permutations of the spins have depth two.** Every permutation is a product of two involutions. -/
theorem freeDepthOn_permOp {π : Equiv.Perm V} {Λ : Finset V} (hΛ : ∀ x, π x ≠ x → x ∈ Λ) :
    FreeDepthOn Λ 2 (permOp π : Op V q) := by
  obtain ⟨τ, h1, h2, h3⟩ := FreeCircuits.exists_reflection π
  let τ' : Equiv.Perm V := Function.Involutive.toPerm τ h1
  have hτ (x : V) : τ' x = τ x := rfl
  have h4 (x : V) : (τ' * π) ((τ' * π) x) = x := by
    change τ (π (τ (π x))) = x
    rw [h2]; simp
  have hL1 : FreeLayerOn Λ (permOp τ' : Op V q) :=
    freeLayerOn_permOp h1 fun x hx => hΛ x fun h => hx (h3 x h)
  have hL2 : FreeLayerOn Λ (permOp (τ' * π) : Op V q) := by
    refine freeLayerOn_permOp h4 fun x hx => hΛ x fun h => hx ?_
    rw [Equiv.Perm.mul_apply, h, hτ, h3 x h]
  have := (FreeDepthOn.layer hL1).mul (.layer hL2)
  rwa [← permOp_mul, ← mul_assoc, show τ' * τ' = 1 from Equiv.ext h1, one_mul] at this

end Permutations

/-! ### Two kinds of layers -/

section Layers
open WordPhase
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- A tensor product of one-spin unitaries is one layer. -/
theorem freeLayerOn_productOp {M : V → Matrix (Fin q) (Fin q) ℂ}
    (hM : ∀ x, M x ∈ unitary (Matrix (Fin q) (Fin q) ℂ)) : FreeLayerOn univ (productOp M) := by
  have h1 (Z : Finset V) : SupportedOn Z (productOp fun x => if x ∈ Z then M x else 1) := by
    constructor
    · intro i j hij
      unfold AgreeOff at hij
      push Not at hij
      obtain ⟨x, hx, hne⟩ := hij
      refine prod_eq_zero (mem_univ x) ?_
      dsimp only
      rw [if_neg hx, one_apply_ne hne]
    · intro i j i' j' h h' hi hj
      refine prod_congr rfl fun x _ => ?_
      dsimp only
      by_cases hx : x ∈ Z
      · rw [hi x hx, hj x hx]
      · rw [if_neg hx, h x hx, h' x hx, one_apply_eq, one_apply_eq]
  have key : ∀ Z : Finset V, FreeLayerOn Z (productOp fun x => if x ∈ Z then M x else 1) := by
    intro Z
    induction Z using Finset.induction_on with
    | empty =>
      simp only [notMem_empty, if_false]
      rw [productOp_one]
      exact .one _
    | insert x Z hx ih =>
      have h2 : FreeLayerOn {x} (productOp fun y => if y ∈ ({x} : Finset V) then M y else 1) := by
        refine .gate (by simp) (h1 {x}) (productOp_mem_unitary fun y => ?_)
        split_ifs
        · exact hM y
        · exact one_mem _
      have h3 := h2.par (disjoint_singleton_left.mpr hx) ih
      rw [productOp_mul, singleton_union] at h3
      convert h3 using 2
      funext y
      by_cases hy : y = x
      · subst hy; simp [hx]
      · by_cases hyZ : y ∈ Z <;> simp [hy, hyZ]
  simpa using key univ

variable [NeZero q]

/-- Additions of single letters to other letters in parallel. Every spin of `T` receives the letter at its
partner `p s`. -/
theorem freeLayerOn_shear {T : Finset V} {p : V → V} (hp : Set.InjOn p T) (hT : ∀ s ∈ T, p s ∉ T) :
    FreeLayerOn (T ∪ T.image p) (wordOp (shear T fun w s => w (p s)) : Op V q) := by
  induction T using Finset.induction_on with
  | empty =>
    have : shear (q := q) (∅ : Finset V) (fun w s => w (p s)) = 1 := by
      ext1 w
      funext s
      exact shear_of_notMem (notMem_empty s)
    rw [this, wordOp_one]
    exact .one _
  | insert s T hs ih =>
    have hsT : Disjoint {s} T := disjoint_singleton_left.mpr hs
    have h1 := ih (hp.mono (by simp)) fun t ht h => hT t (mem_insert_of_mem ht) (mem_insert_of_mem h)
    have h2 : FreeLayerOn {s, p s} (wordOp (shear {s} fun w s => w (p s)) : Op V q) := by
      refine .gate card_le_two (wordOp_supportedOn (fun w y hy => ?_) fun w w' hw y hy => ?_)
        (wordOp_unitary _)
      · exact shear_of_notMem fun h => hy (by simp [mem_singleton.mp h])
      · have hps : p s ∉ ({s} : Finset V) := fun h =>
          hT s (mem_insert_self s T) (mem_insert.mpr (.inl (mem_singleton.mp h)))
        rw [shear_apply, shear_apply, hw y hy]
        by_cases hys : y ∈ ({s} : Finset V)
        · obtain rfl := mem_singleton.mp hys
          rw [if_pos hys, if_pos hys, zeroOn_of_notMem hps, zeroOn_of_notMem hps, hw _ (by simp)]
        · rw [if_neg hys, if_neg hys]
    have hd : Disjoint ({s, p s} : Finset V) (T ∪ T.image p) := by
      rw [disjoint_left]
      intro y hy hy'
      rcases mem_insert.mp hy with rfl | hy
      · rcases mem_union.mp hy' with h | h
        · exact hs h
        · obtain ⟨t, ht, h⟩ := mem_image.mp h
          exact hT t (mem_insert_of_mem ht) (h ▸ mem_insert_self _ T)
      · obtain rfl := mem_singleton.mp hy
        rcases mem_union.mp hy' with h | h
        · exact hT s (mem_insert_self s T) (mem_insert_of_mem h)
        · obtain ⟨t, ht, h⟩ := mem_image.mp h
          have := hp (by simp [ht]) (by simp) h
          exact hs (this ▸ ht)
    have h3 := h2.par hd h1
    -- the letters that are added are not changed
    let f : Word V q → V → Fin q := fun w y => if y ∈ insert s T then w (p y) else 0
    have hf (Z : Finset V) (hZ : Z ⊆ insert s T) : shear Z (fun w y => w (p y)) = shear Z f := by
      ext1 w
      funext y
      rw [shear_apply, shear_apply]
      by_cases hy : y ∈ Z
      · rw [if_pos hy, if_pos hy]
        exact congrArg _ (if_pos (hZ hy)).symm
      · rw [if_neg hy, if_neg hy]
    have e1 : ({s} : Finset V) ∪ T = insert s T := singleton_union _ _
    have e2 : ({s, p s} : Finset V) ∪ (T ∪ T.image p) = insert s T ∪ (insert s T).image p := by
      ext y
      simp only [mem_union, mem_insert, mem_image, mem_singleton, exists_eq_or_imp, eq_comm (a := y)]
      tauto
    rw [hf {s} (by simp), hf T (subset_insert s T), ← wordOp_mul, ← shear_union hsT, e1, e2] at h3
    · rwa [hf _ subset_rfl]
    · intro w w' h
      funext y
      by_cases hy : y ∈ insert s T
      · simp only [f, if_pos hy]
        exact h _ (by rw [singleton_union]; exact hT y hy)
      · simp only [f, if_neg hy]

end Layers

/-! ### Controlled circuits -/

section Controlled
open WordPhase
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {S Z Λ : Finset V} {P : Word V q → Prop}
  {U W : Op V q} {d : ℕ}

/-- The property `P` of words depends only on the letters on `S`. -/
def ReadsOn (S : Finset V) (P : Word V q → Prop) : Prop := ∀ w w', AgreeOn S w w' → (P w ↔ P w')

open Classical in
/-- `U` if the word has the property `P`, and the identity otherwise. -/
def controlled (P : Word V q → Prop) (U : Op V q) : Op V q :=
  fun i j => if P i then U i j else (1 : Op V q) i j

omit [DecidableEq V] in
theorem controlled_of_pos {i : Word V q} (h : P i) (j : Word V q) : controlled P U i j = U i j :=
  if_pos h

omit [DecidableEq V] in
theorem controlled_of_neg {i : Word V q} (h : ¬ P i) (j : Word V q) :
    controlled P U i j = (1 : Op V q) i j := if_neg h

omit [DecidableEq V] in
theorem controlled_one (P : Word V q → Prop) : controlled P (1 : Op V q) = 1 := by
  ext i j
  exact ite_self _

omit [Fintype V] [DecidableEq V] in
theorem ReadsOn.iff_of_agreeOff (hP : ReadsOn S P) (hd : Disjoint S Z) {i j : Word V q}
    (h : AgreeOff Z i j) : P i ↔ P j := hP i j fun x hx => h x (disjoint_left.mp hd hx)

/-- Controls that are not changed can be distributed over a product. -/
theorem controlled_mul (hP : ReadsOn S P) (hU : SupportedOn Z U) (hd : Disjoint S Z) (W : Op V q) :
    controlled P (U * W) = controlled P U * controlled P W := by
  ext i j
  rw [mul_apply]
  by_cases h : P i
  · rw [controlled_of_pos h, mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [controlled_of_pos h]
    by_cases hk : AgreeOff Z i k
    · rw [controlled_of_pos ((hP.iff_of_agreeOff hd hk).mp h)]
    · rw [hU.zero i k hk, zero_mul, zero_mul]
  · rw [controlled_of_neg h, sum_eq_single i (fun k _ hk => by
      rw [controlled_of_neg h, one_apply_ne hk.symm, zero_mul]) fun h => absurd (mem_univ i) h,
      controlled_of_neg h, controlled_of_neg h, one_apply_eq, one_mul]

theorem controlled_star (hP : ReadsOn S P) (hU : SupportedOn Z U) (hd : Disjoint S Z) :
    (controlled P U)ᴴ = controlled P Uᴴ := by
  ext i j
  rw [conjTranspose_apply]
  by_cases hk : AgreeOff Z j i
  · by_cases h : P i
    · rw [controlled_of_pos h, controlled_of_pos ((hP.iff_of_agreeOff hd hk).mpr h), conjTranspose_apply]
    · rw [controlled_of_neg h, controlled_of_neg fun h' => h ((hP.iff_of_agreeOff hd hk).mp h'),
        ← conjTranspose_apply, conjTranspose_one]
  · have hij : i ≠ j := fun e => hk (e ▸ fun _ _ => rfl)
    have e1 : (1 : Op V q) i j = 0 := one_apply_ne hij
    have e2 : (1 : Op V q) j i = 0 := one_apply_ne hij.symm
    by_cases h : P i <;> by_cases h' : P j
    · rw [controlled_of_pos h, controlled_of_pos h', conjTranspose_apply]
    · rw [controlled_of_pos h, controlled_of_neg h', conjTranspose_apply, hU.zero j i hk, e2]
    · rw [controlled_of_neg h, controlled_of_pos h', hU.zero j i hk, e1, star_zero]
    · rw [controlled_of_neg h, controlled_of_neg h', e1, e2, star_zero]

theorem controlled_unitary (hP : ReadsOn S P) (hU : SupportedOn Z U) (hd : Disjoint S Z)
    (hu : U ∈ unitary (Op V q)) : controlled P U ∈ unitary (Op V q) := by
  have h := Unitary.mem_iff.mp hu
  rw [star_eq_conjTranspose] at h
  rw [Unitary.mem_iff, star_eq_conjTranspose, controlled_star hP hU hd,
    ← controlled_mul hP hU.conjTranspose hd, ← controlled_mul hP hU hd, h.1, h.2, controlled_one]
  exact ⟨rfl, rfl⟩

theorem controlled_supportedOn (hP : ReadsOn S P) (hU : SupportedOn Z U) :
    SupportedOn (S ∪ Z) (controlled P U) where
  zero i j h := by
    by_cases h' : P i
    · rw [controlled_of_pos h']
      exact hU.zero i j fun h2 => h (h2.mono subset_union_right)
    · rw [controlled_of_neg h']
      exact one_apply_ne fun e => h (e ▸ fun _ _ => rfl)
  same i j i' j' h h' hi hj := by
    have e := hP i i' (hi.mono subset_union_left)
    by_cases h1 : P i
    · rw [controlled_of_pos h1, controlled_of_pos (e.mp h1)]
      exact (hU.mono subset_union_right).same i j i' j' h h' hi hj
    · rw [controlled_of_neg h1, controlled_of_neg fun h2 => h1 (e.mpr h2)]
      exact (SupportedOn.one _).same i j i' j' h h' hi hj

theorem controlled_list_prod (hP : ReadsOn S P) (hd : Disjoint S Λ) {l : List (Op V q)}
    (h : ∀ A ∈ l, SupportedOn Λ A) : controlled P l.prod = (l.map (controlled P)).prod := by
  induction l with
  | nil => exact controlled_one P
  | cons A l ih =>
    rw [List.prod_cons, controlled_mul hP (h A (by simp)) hd, ih fun B hB => h B (by simp [hB]),
      List.map_cons, List.prod_cons]

variable [NeZero q]

/-- **Controlled circuits.** A circuit on `Λ` that is run only if the letters on `S` have a given
property. The gates of one layer are done one after the other. With one control the depth is at most
`C d (|Λ| + 1)`. -/
theorem FreeDepthOn.controlled (h : FreeDepthOn Λ d U) (hP : ReadsOn S P) (hd : Disjoint S Λ) :
    FreeDepthOn (S ∪ Λ) (d * ((#Λ + 1) * synthDepth q (#S + 2))) (controlled P U) := by
  have gate {Z : Finset V} {A : Op V q} (hZ : Z ⊆ Λ) (h2 : #Z ≤ 2) (hs : SupportedOn Z A)
      (hu : A ∈ _root_.unitary (Op V q)) :
      FreeDepthOn (S ∪ Λ) (synthDepth q (#S + 2)) (GibbsDepth.controlled P A) :=
    (freeDepthOn_of_unitary (controlled_unitary hP hs (disjoint_of_subset_right hZ hd) hu)
      (controlled_supportedOn hP hs)).mono (union_subset_union_right hZ)
        (synthDepth_mono ((card_union_le _ _).trans (by omega)))
  obtain ⟨layers, hl, hW, rfl⟩ := h
  rw [controlled_list_prod hP hd fun A hA => (hW A hA).supportedOn]
  refine (FreeDepthOn.list_prod (d := (#Λ + 1) * synthDepth q (#S + 2)) fun A' hA' => ?_).mono_depth
    (Nat.mul_le_mul_right _ (by simpa using hl))
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
  obtain ⟨z, gates, hz, hlen, -, hg, rfl⟩ := (hW A hA).exists_gates
  have e : z • (gates.map Prod.snd).prod = ((z • (1 : Op V q)) :: gates.map Prod.snd).prod := by
    rw [List.prod_cons, smul_mul_assoc, one_mul]
  have hz1 := FreeLayerOn.scalar (q := q) (∅ : Finset V) hz
  rw [e, controlled_list_prod hP hd]
  · refine (FreeDepthOn.list_prod (d := synthDepth q (#S + 2)) fun B' hB' => ?_).mono_depth
      (Nat.mul_le_mul_right _ (by simpa using hlen))
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    rcases List.mem_cons.mp hB with rfl | hB
    · exact gate (empty_subset Λ) (by simp) hz1.supportedOn hz1.unitary
    · obtain ⟨g, hm, rfl⟩ := List.mem_map.mp hB
      obtain ⟨-, h1, h2, h3, h4⟩ := hg g hm
      exact gate h1 h2 h3 h4
  · intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact (SupportedOn.one _).smul z
    · obtain ⟨g, hm, rfl⟩ := List.mem_map.mp hB
      obtain ⟨-, h1, h2, h3, h4⟩ := hg g hm
      exact h3.mono h1

/-- One control: the circuit is run if the letter at `c` lies in `T`. -/
theorem FreeDepthOn.controlled_letter (h : FreeDepthOn Λ d U) {c : V} (hc : c ∉ Λ) (T : Finset (Fin q)) :
    FreeDepthOn (insert c Λ) (d * ((#Λ + 1) * synthDepth q 3))
      (GibbsDepth.controlled (fun w => w c ∈ T) U) := by
  have := h.controlled (S := {c}) (P := fun w => w c ∈ T) (fun w w' hw => by
    change w c ∈ T ↔ w' c ∈ T; rw [hw c (by simp)])
    (disjoint_singleton_left.mpr hc)
  rwa [card_singleton] at this

end Controlled

/-! ### Controlled circuits in low depth, with blank helper spins -/

section Fanout
open WordPhase
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {S Z Λ : Finset V}
  {P : Word V q → Prop} {A U : Op V q} {d n k : ℕ}

namespace FreeCircuits

open Classical in
/-- The letter one if the word has the property `P`, and zero otherwise. -/
def mark (P : Word V q → Prop) (w : Word V q) : Fin q := if P w then 1 else 0

/-- The isometry that writes the letter `mark P w` on `n` further spins. -/
def copies (n : ℕ) (P : Word V q → Prop) : Matrix (Word (V ⊕ Fin n) q) (Word V q) ℂ :=
  (1 : Op (V ⊕ Fin n) q).submatrix id fun w => Sum.elim w fun _ => mark P w

omit [DecidableEq V] in
theorem copies_apply (i : Word (V ⊕ Fin n) q) (w : Word V q) :
    copies n P i w = if (fun v => i (Sum.inl v)) = w ∧ (fun j => i (Sum.inr j)) = fun _ => mark P w
      then 1 else 0 := by
  rw [copies, submatrix_apply, id, one_apply]
  refine if_congr ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩ rfl rfl
  funext x
  rcases x with x | x
  · exact congrFun h1 x
  · exact congrFun h2 x

theorem mul_copies {m : Type*} (M : Matrix m (Word (V ⊕ Fin n) q) ℂ) :
    M * copies n P = M.submatrix id fun w => Sum.elim w fun _ => mark P w := by
  ext i w
  rw [mul_apply, sum_eq_single (Sum.elim w fun _ => mark P w)]
  · rw [copies, submatrix_apply, id, one_apply_eq, mul_one]; rfl
  · intro j _ hj
    rw [copies, submatrix_apply, id, one_apply_ne hj, mul_zero]
  · exact fun h => absurd (mem_univ _) h

theorem copies_mul_apply (M : Op V q) (i : Word (V ⊕ Fin n) q) (w : Word V q) :
    (copies n P * M) i w = if (fun j => i (Sum.inr j)) = fun _ => mark P fun v => i (Sum.inl v)
      then M (fun v => i (Sum.inl v)) w else 0 := by
  rw [mul_apply, sum_eq_single fun v => i (Sum.inl v)]
  · rw [copies_apply]
    by_cases h : (fun j => i (Sum.inr j)) = fun _ => mark P fun v => i (Sum.inl v)
    · rw [if_pos h, if_pos ⟨rfl, h⟩, one_mul]
    · rw [if_neg h, if_neg fun h' => h h'.2, zero_mul]
  · intro j _ hj
    rw [copies_apply, if_neg fun h => hj h.1.symm, zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- A gate that is controlled by one of the copies acts as the gate controlled by the property. -/
theorem controlled_mul_copies (hq : 2 ≤ q) (hP : ReadsOn S P) (hA : SupportedOn Z A) (hd : Disjoint S Z)
    (j : Fin n) :
    controlled (fun w : Word (V ⊕ Fin n) q => w (Sum.inr j) = 1) (extendOp Function.Embedding.inl A) *
      copies n P = copies n P * controlled P A := by
  have h10 := one_ne_zero_letter hq
  ext i w
  rw [mul_copies, submatrix_apply, id, copies_mul_apply]
  have hrange (x y : Word (V ⊕ Fin n) q) :
      AgreeOff (univ.map (Function.Embedding.inl : V ↪ V ⊕ Fin n)) x y ↔
        (fun j => x (Sum.inr j)) = fun j => y (Sum.inr j) := by
    refine ⟨fun h => funext fun j => h _ (by simp), fun h y hy => ?_⟩
    rcases y with y | y
    · exact absurd (mem_map_of_mem _ (mem_univ y)) hy
    · exact congrFun h y
  have hext : extendOp Function.Embedding.inl A i (Sum.elim w fun _ => mark P w) =
      if (fun j => i (Sum.inr j)) = fun _ => mark P w then A (fun v => i (Sum.inl v)) w else 0 := by
    rw [extendOp_apply]
    exact ite_congr' (hrange _ _) rfl rfl
  have hone : (1 : Op (V ⊕ Fin n) q) i (Sum.elim w fun _ => mark P w) =
      if (fun v => i (Sum.inl v)) = w ∧ (fun j => i (Sum.inr j)) = fun _ => mark P w then 1 else 0 :=
    copies_apply (P := P) i w
  -- the property does not change under `A`
  have hch : ¬ (P (fun v => i (Sum.inl v)) ↔ P w) → A (fun v => i (Sum.inl v)) w = 0 := fun h =>
    hA.zero _ _ fun h' => h (hP.iff_of_agreeOff hd h')
  have hne : ¬ (P (fun v => i (Sum.inl v)) ↔ P w) → (fun v => i (Sum.inl v)) ≠ w := fun h h' =>
    h (by rw [h'])
  have h01 (hw : ¬ P w) (hv : P fun v => i (Sum.inl v)) : ¬ (P (fun v => i (Sum.inl v)) ↔ P w) :=
    fun h => hw (h.mp hv)
  have h02 (hw : P w) (hv : ¬ P fun v => i (Sum.inl v)) : ¬ (P (fun v => i (Sum.inl v)) ↔ P w) :=
    fun h => hv (h.mpr hw)
  by_cases hi : i (Sum.inr j) = 1
  · rw [controlled_of_pos (P := fun w : Word (V ⊕ Fin n) q => w (Sum.inr j) = 1) hi, hext]
    by_cases hw : P w <;> by_cases hv : P fun v => i (Sum.inl v)
    · rw [controlled_of_pos hv, mark, mark, if_pos hw, if_pos hv]
    · rw [hch (h02 hw hv), controlled_of_neg hv, one_apply_ne (hne (h02 hw hv)), ite_self, ite_self]
    · rw [hch (h01 hw hv), controlled_of_pos hv, hch (h01 hw hv), ite_self, ite_self]
    · have h0 : ¬ ((fun j => i (Sum.inr j)) = fun _ => (0 : Fin q)) := fun h =>
        h10 (hi.symm.trans (congrFun h j))
      rw [mark, mark, if_neg hw, if_neg hv, if_neg h0, if_neg h0]
  · rw [controlled_of_neg (P := fun w : Word (V ⊕ Fin n) q => w (Sum.inr j) = 1) hi, hone]
    by_cases hw : P w <;> by_cases hv : P fun v => i (Sum.inl v)
    · have h1 : ¬ ((fun j => i (Sum.inr j)) = fun _ => (1 : Fin q)) := fun h => hi (congrFun h j)
      rw [mark, mark, if_pos hw, if_pos hv, if_neg fun h => h1 h.2, if_neg h1]
    · rw [if_neg fun h => hne (h02 hw hv) h.1, controlled_of_neg hv, one_apply_ne (hne (h02 hw hv)),
        ite_self]
    · rw [if_neg fun h => hne (h01 hw hv) h.1, controlled_of_pos hv, hch (h01 hw hv), ite_self]
    · rw [controlled_of_neg hv, one_apply, mark, mark, if_neg hw, if_neg hv, ite_and]
      split_ifs <;> rfl

omit [Fintype V] [DecidableEq V] [NeZero q] in
theorem wordOp_mul_submatrix {W : Type*} [Fintype W] [DecidableEq W] (σ : Equiv.Perm (Word W q))
    (f : Word V q → Word W q) :
    wordOp σ * (1 : Op W q).submatrix id f = (1 : Op W q).submatrix id fun w => σ (f w) := by
  ext i w
  rw [mul_apply, sum_eq_single (f w), submatrix_apply, submatrix_apply, id, id, one_apply_eq, mul_one,
    wordOp_apply, one_apply]
  · intro k _ hk
    rw [submatrix_apply, id, one_apply_ne hk, mul_zero]
  · exact fun h => absurd (mem_univ _) h

omit [DecidableEq V] in
theorem blankIn_eq_submatrix (n : ℕ) : (blankIn n : Matrix (Word (V ⊕ Fin n) q) (Word V q) ℂ) =
    (1 : Op (V ⊕ Fin n) q).submatrix id fun w => Sum.elim w 0 := by
  rw [blankIn, addWord]
  congr 1
  funext w
  exact fillWord_inl 0 w

/-- The first copy. -/
theorem exists_first_copy (hP : ReadsOn S P) (hn : 0 < n) :
    ∃ K : Op (V ⊕ Fin n) q, FreeDepth (synthDepth q (#S + 1)) K ∧
      K * blankIn n = (1 : Op (V ⊕ Fin n) q).submatrix id fun w =>
        Sum.elim w fun i : Fin n => if (i : ℕ) < 1 then mark P w else 0 := by
  classical
  let h₀ : V ⊕ Fin n := Sum.inr ⟨0, hn⟩
  let σ : Equiv.Perm (Word (V ⊕ Fin n) q) := shear {h₀} fun w _ => mark P fun v => w (Sum.inl v)
  have hz (w : Word (V ⊕ Fin n) q) : (fun v => zeroOn {h₀} w (Sum.inl v)) = fun v => w (Sum.inl v) :=
    funext fun v => zeroOn_of_notMem (by simp [h₀])
  refine ⟨wordOp σ, ?_, ?_⟩
  · have h1 := freeDepthOn_wordOp (Z := insert h₀ (S.map Function.Embedding.inl)) (σ := σ)
      (fun w x hx => shear_of_notMem fun h => hx (by simp [mem_singleton.mp h])) fun w w' hw y hy => by
        rw [shear_apply, shear_apply, hw y hy, hz, hz]
        have : mark P (fun v => w (Sum.inl v)) = mark P fun v => w' (Sum.inl v) := by
          have := hP (fun v => w (Sum.inl v)) (fun v => w' (Sum.inl v)) fun v hv =>
            hw _ (mem_insert_of_mem (mem_map_of_mem _ hv))
          exact ite_congr' this rfl rfl
        rw [this]
    exact h1.free.mono_depth (synthDepth_mono ((card_insert_le _ _).trans (by rw [card_map])))
  · rw [blankIn_eq_submatrix, wordOp_mul_submatrix]
    congr 1
    funext w x
    rw [shear_apply, hz]
    rcases x with v | i
    · rw [if_neg (by simp [h₀])]; rfl
    · by_cases hi : (i : ℕ) < 1
      · have : i = ⟨0, hn⟩ := Fin.ext (by simpa using hi)
        subst this
        rw [if_pos (mem_singleton_self _)]
        change (0 : Fin q) + mark P w = if (0 : ℕ) < 1 then mark P w else 0
        rw [zero_add, if_pos one_pos]
      · rw [if_neg fun h => hi (by
          have := Sum.inr_injective (mem_singleton.mp h)
          rw [this]; exact one_pos)]
        change (0 : Fin q) = if (i : ℕ) < 1 then mark P w else 0
        rw [if_neg hi]

/-- **Copies in logarithmic depth.** Every further layer doubles the number of copies. -/
theorem exists_copier (hP : ReadsOn S P) (hn : 0 < n) (hk : n ≤ 2 ^ k) :
    ∃ K : Op (V ⊕ Fin n) q, FreeDepth (synthDepth q (#S + 1) + k) K ∧ K * blankIn n = copies n P := by
  classical
  have key : ∀ j : ℕ, ∃ K : Op (V ⊕ Fin n) q, FreeDepth (synthDepth q (#S + 1) + j) K ∧
      K * blankIn n = (1 : Op (V ⊕ Fin n) q).submatrix id fun w =>
        Sum.elim w fun i : Fin n => if (i : ℕ) < 2 ^ j then mark P w else 0 := by
    intro j
    induction j with
    | zero => simpa using exists_first_copy hP hn
    | succ j ih =>
      obtain ⟨K, hK, h⟩ := ih
      let p : V ⊕ Fin n → V ⊕ Fin n := Sum.elim Sum.inl fun i =>
        Sum.inr ⟨i - 2 ^ j, (Nat.sub_le _ _).trans_lt i.2⟩
      let T : Finset (V ⊕ Fin n) := (univ.filter fun i : Fin n => 2 ^ j ≤ (i : ℕ) ∧ (i : ℕ) < 2 ^ (j + 1)).map
        Function.Embedding.inr
      have hT (i : Fin n) : (Sum.inr i : V ⊕ Fin n) ∈ T ↔ 2 ^ j ≤ (i : ℕ) ∧ (i : ℕ) < 2 ^ (j + 1) := by
        simp [T]
      have hT' (v : V) : (Sum.inl v : V ⊕ Fin n) ∉ T := by simp [T]
      have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
      have hp1 : Set.InjOn p T := by
        rintro (v | i) hi (v' | i') hi' e
        · exact absurd hi (hT' v)
        · exact absurd hi (hT' v)
        · exact absurd hi' (hT' v')
        · have e1 := congrArg Fin.val (Sum.inr_injective e)
          dsimp only at e1
          have h3 := (hT i).mp hi
          have h4 := (hT i').mp hi'
          exact congrArg Sum.inr (Fin.ext (by omega))
      have hp2 : ∀ s ∈ T, p s ∉ T := by
        rintro (v | i) hi
        · exact absurd hi (hT' v)
        · intro h'
          have h3 := (hT i).mp hi
          have h4 := (hT _).mp h'
          dsimp only at h4
          omega
      refine ⟨wordOp (shear T fun w s => w (p s)) * K, ?_, ?_⟩
      · exact ((FreeDepthOn.layer ((freeLayerOn_shear hp1 hp2).mono (subset_univ _))).mul hK).mono_depth
          (by omega)
      · rw [Matrix.mul_assoc, h, wordOp_mul_submatrix]
        congr 1
        funext w x
        rw [shear_apply]
        rcases x with v | i
        · rw [if_neg (hT' v)]; rfl
        · by_cases hi : (Sum.inr i : V ⊕ Fin n) ∈ T
          · have h3 := (hT i).mp hi
            rw [if_pos hi, zeroOn_of_notMem (hp2 _ hi)]
            change (if (i : ℕ) < 2 ^ j then mark P w else 0) +
              (if (i : ℕ) - 2 ^ j < 2 ^ j then mark P w else 0) =
                if (i : ℕ) < 2 ^ (j + 1) then mark P w else 0
            rw [if_neg (by omega), if_pos (by omega), if_pos h3.2, zero_add]
          · rw [if_neg hi]
            rw [hT] at hi
            change (if (i : ℕ) < 2 ^ j then mark P w else 0) = if (i : ℕ) < 2 ^ (j + 1) then mark P w else 0
            by_cases h3 : (i : ℕ) < 2 ^ j
            · rw [if_pos h3, if_pos (by omega)]
            · rw [if_neg h3, if_neg (by omega)]
  obtain ⟨K, hK, h⟩ := key k
  refine ⟨K, hK, h.trans ?_⟩
  rw [copies]
  congr 1
  funext w
  congr 1
  funext i
  rw [if_pos (i.2.trans_le hk)]

/-- One layer with a separate copy of the control for every gate. -/
theorem exists_controlled_layer (hq : 2 ≤ q) (hP : ReadsOn S P) {l : List (Finset V × Op V q)} (Λ : Finset V)
    (hd : Disjoint S Λ) (m : ℕ) (hm : m + l.length ≤ n) (hp : l.Pairwise fun g h => Disjoint g.1 h.1)
    (hg : ∀ g ∈ l, g.1 ⊆ Λ ∧ #g.1 ≤ 2 ∧ SupportedOn g.1 g.2 ∧ g.2 ∈ unitary (Op V q)) :
    ∃ L : Op (V ⊕ Fin n) q, FreeDepthOn (Λ.map Function.Embedding.inl ∪
        (univ.filter fun i : Fin n => m ≤ (i : ℕ)).map Function.Embedding.inr) (synthDepth q 3) L ∧
      L * copies n P = copies n P * controlled P (l.map Prod.snd).prod := by
  induction l generalizing Λ m with
  | nil =>
    refine ⟨1, .one _ _, ?_⟩
    rw [List.map_nil, List.prod_nil, controlled_one, Matrix.one_mul, Matrix.mul_one]
  | cons g l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    obtain ⟨hgΛ, hg2, hgs, hgu⟩ := hg g (by simp)
    rw [List.length_cons] at hm
    obtain ⟨L, hL, hL'⟩ := ih (Λ \ g.1) (disjoint_of_subset_right sdiff_subset hd) (m + 1) (by omega) h2
      fun g' hg' => ⟨fun x hx => mem_sdiff.mpr ⟨(hg g' (by simp [hg'])).1 hx,
        fun hx' => disjoint_left.mp (h1 g' hg') hx' hx⟩, (hg g' (by simp [hg'])).2⟩
    let j : Fin n := ⟨m, by omega⟩
    let C : Word (V ⊕ Fin n) q → Prop := fun w => w (Sum.inr j) = 1
    have hC : ReadsOn {Sum.inr j} C := fun w w' hw => by
      change _ = _ ↔ _ = _
      rw [hw _ (mem_singleton_self _)]
    have hgs' := supportedOn_extendOp (Function.Embedding.inl : V ↪ V ⊕ Fin n) hgs
    have hCd : Disjoint ({Sum.inr j} : Finset (V ⊕ Fin n)) (g.1.map Function.Embedding.inl) := by
      rw [disjoint_singleton_left]
      simp
    have hG := freeDepthOn_of_unitary (controlled_unitary hC hgs' hCd (extendOp_unitary _ hgu))
      (controlled_supportedOn hC hgs')
    have hcard : #({Sum.inr j} ∪ g.1.map (Function.Embedding.inl : V ↪ V ⊕ Fin n)) ≤ 3 := by
      refine (card_union_le _ _).trans ?_
      rw [card_singleton, card_map]
      omega
    refine ⟨controlled C (extendOp Function.Embedding.inl g.2) * L,
      ((hG.mono_depth (synthDepth_mono hcard)).par ?_ hL).mono_region ?_, ?_⟩
    · rw [disjoint_left]
      intro x hx hx'
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hx' with hx' | hx'
      · obtain rfl := mem_singleton.mp hx
        simp at hx'
      · obtain rfl := mem_singleton.mp hx
        obtain ⟨i, hi, h⟩ := mem_map.mp hx'
        have := (mem_filter.mp hi).2
        obtain rfl := Sum.inr_injective h
        simp [j] at this
      · obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
        obtain ⟨v', hv', h⟩ := mem_map.mp hx'
        obtain rfl := Sum.inl_injective h
        exact (mem_sdiff.mp hv').2 hv
      · obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
        obtain ⟨i, hi, h⟩ := mem_map.mp hx'
        cases h
    · intro x hx
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hx with hx | hx
      · obtain rfl := mem_singleton.mp hx
        exact mem_union_right _ (mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, le_rfl⟩))
      · exact mem_union_left _ (map_subset_map.mpr hgΛ hx)
      · exact mem_union_left _ (map_subset_map.mpr sdiff_subset hx)
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
        exact mem_union_right _ (mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _,
          (Nat.le_succ m).trans (mem_filter.mp hi).2⟩))
    · have hdg : Disjoint S g.1 := disjoint_of_subset_right hgΛ hd
      rw [Matrix.mul_assoc, hL', ← Matrix.mul_assoc, controlled_mul_copies hq hP hgs hdg j,
        Matrix.mul_assoc, ← controlled_mul hP hgs hdg, List.map_cons, List.prod_cons]

end FreeCircuits

open FreeCircuits in
/-- **Controlled circuits in low depth.** With `n ≥ |Λ| + 1` blank helper spins the control is copied in
logarithmic depth, and all gates of a layer are done at the same time. The helper spins are returned blank.
Here `n ≤ 2 ^ k`. The depth is at most `C (d + log n)` for a fixed number of controls. -/
theorem FreeDepthOn.exists_controlled (hq : 2 ≤ q) (h : FreeDepthOn Λ d U) (hP : ReadsOn S P)
    (hd : Disjoint S Λ) (hn : #Λ + 1 ≤ n) (hk : n ≤ 2 ^ k) :
    ∃ C : Op (V ⊕ Fin n) q,
      FreeDepth (d * synthDepth q 3 + 2 * (synthDepth q (#S + 1) + k)) C ∧
        C * blankIn n = blankIn n * GibbsDepth.controlled P U := by
  obtain ⟨K, hK, hK'⟩ := exists_copier (n := n) hP (by omega) hk
  obtain ⟨layers, hl, hW, rfl⟩ := h
  have key : ∀ ls : List (Op V q), (∀ L ∈ ls, FreeLayerOn Λ L) → ∃ C : Op (V ⊕ Fin n) q,
      FreeDepth (ls.length * synthDepth q 3) C ∧
        C * copies n P = copies n P * GibbsDepth.controlled P ls.prod := by
    intro ls hls
    induction ls with
    | nil =>
      refine ⟨1, .one _ _, ?_⟩
      rw [List.prod_nil, controlled_one, Matrix.one_mul, Matrix.mul_one]
    | cons L ls ih =>
      obtain ⟨C, hC, hC'⟩ := ih fun L' hL' => hls L' (by simp [hL'])
      have hL := hls L (by simp)
      obtain ⟨z, gates, hz, hlen, hp, hg, hLe⟩ := hL.exists_gates
      have hz1 := FreeLayerOn.scalar (q := q) (∅ : Finset V) hz
      have e : L = ((((∅ : Finset V), z • (1 : Op V q)) :: gates).map Prod.snd).prod := by
        rw [List.map_cons, List.prod_cons, smul_mul_assoc, one_mul, hLe]
      obtain ⟨C₁, hC₁, hC₁'⟩ := exists_controlled_layer (n := n) hq hP
        (l := ((∅ : Finset V), z • (1 : Op V q)) :: gates) Λ hd 0
        (by rw [List.length_cons]; omega) (List.pairwise_cons.mpr ⟨fun g _ => disjoint_empty_left _, hp⟩)
        (fun g hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨empty_subset _, by simp, hz1.supportedOn, hz1.unitary⟩
          · exact (hg g hm).2)
      rw [← e] at hC₁'
      refine ⟨C₁ * C, ?_, ?_⟩
      · rw [List.length_cons, add_mul, one_mul, add_comm]
        exact hC₁.free.mul hC
      · rw [Matrix.mul_assoc, hC', ← Matrix.mul_assoc, hC₁', Matrix.mul_assoc,
          ← controlled_mul hP hL.supportedOn hd, List.prod_cons]
  obtain ⟨C, hC, hC'⟩ := key layers hW
  have hKu := (Unitary.mem_iff.mp hK.unitary).1
  rw [star_eq_conjTranspose] at hKu
  refine ⟨Kᴴ * C * K, ((hK.conjTranspose.mul hC).mul hK).mono_depth ?_, ?_⟩
  · have := Nat.mul_le_mul_right (synthDepth q 3) hl
    omega
  · rw [Matrix.mul_assoc, hK', Matrix.mul_assoc, hC', ← Matrix.mul_assoc, ← hK', ← Matrix.mul_assoc Kᴴ,
      hKu, Matrix.one_mul]

end Fanout

/-! ### One-spin gates controlled by a word -/

section Tests
open WordPhase Synth
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {S : Finset V} {x : V} {u v : Fin q}

/-- A relative phase or a rotation of two letters at `x`, controlled by the word on `S`. The controls are
halved with a commutator. No other spin is used, and the depth is quadratic in `|S|`. -/
theorem freeDepthOn_ctl_duo (huv : u ≠ v) (k : Bool) (t : ℝ) (hx : x ∉ S) (c : Word V q) :
    FreeDepthOn (insert x S) (2 * #S ^ 2 + 1) (ctl x S c (duo k u v t)) := by
  have base (S : Finset V) (k : Bool) (t : ℝ) (h : #S ≤ 1) :
      FreeDepthOn (insert x S) 1 (ctl x S c (duo k u v t)) :=
    .gate ((card_insert_le _ _).trans (by omega)) ctl_supportedOn (ctl_unitary (duo_unit huv k t))
  -- for a nonempty set of controls the bound is a little better
  have key : ∀ (n : ℕ) (S : Finset V) (k : Bool) (t : ℝ), #S = n → 1 ≤ n → x ∉ S →
      FreeDepthOn (insert x S) (2 * n ^ 2 - 1) (ctl x S c (duo k u v t)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S k t hS hn hx
      rcases Nat.lt_or_ge n 2 with h | h
      · obtain rfl : n = 1 := by omega
        exact base S k t hS.le
      · obtain ⟨S₁, hS₁, hc⟩ := exists_subset_card_eq (s := S) (n := n / 2) (by omega)
        have hc' : #(S \ S₁) = n - n / 2 := by rw [card_sdiff_of_subset hS₁, hS, hc]
        have h₁ := (ih (n / 2) (by omega) S₁ k (t / 2) hc (by omega) fun h => hx (hS₁ h)).mono_region
          (insert_subset_insert x hS₁)
        have hx' : x ∉ S \ S₁ := fun h => hx (mem_sdiff.mp h).1
        have h₂ := (ih (n - n / 2) (by omega) (S \ S₁) (!k) (Real.pi / 2) hc' (by omega)
          hx').mono_region (insert_subset_insert x sdiff_subset)
        have e : ctl x S c (duo k u v t) = ctl x S₁ c (duo k u v (t / 2)) *
            ctl x (S \ S₁) c (duo (!k) u v (Real.pi / 2)) * (ctl x S₁ c (duo k u v (t / 2)))ᴴ *
            (ctl x (S \ S₁) c (duo (!k) u v (Real.pi / 2)))ᴴ := by
          rw [ctl_eq_pctl hx, ctl_eq_pctl fun h => hx (hS₁ h), ctl_eq_pctl hx',
            pctl_commutator (duo_flow huv k)]
          refine pctl_congr fun w => ⟨fun h => ⟨fun y hy => h y (hS₁ hy),
            fun y hy => h y (mem_sdiff.mp hy).1⟩, fun h y hy => ?_⟩
          by_cases hy' : y ∈ S₁
          · exact h.1 y hy'
          · exact h.2 y (mem_sdiff.mpr ⟨hy, hy'⟩)
        rw [e]
        refine (((h₁.mul h₂).mul h₁.conjTranspose).mul h₂.conjTranspose).mono_depth ?_
        obtain ⟨a, b, ha, hb, hab, ha', hb'⟩ : ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ n = a + b ∧ n / 2 = a ∧
            n - n / 2 = b := ⟨n / 2, n - n / 2, by omega, by omega, by omega, rfl, rfl⟩
        have hd : a = b ∨ b = a + 1 := by omega
        rw [hb', ha', hab]
        have h1 : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ ha
        have h2 : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ hb
        have h3 : 4 * a ^ 2 + 4 * b ^ 2 ≤ 2 * (a + b) ^ 2 + 2 := by
          rcases hd with rfl | rfl <;> nlinarith
        omega
  rcases Nat.eq_zero_or_pos #S with h | h
  · exact (base S k t (by omega)).mono_depth (by omega)
  · exact (key _ S k t rfl h hx).mono_depth (by omega)

/-- **Controlled special unitaries.** A unitary of determinant one at `x`, controlled by the word on any
set `S` of other spins, has depth `O((|S| + 1)²)` and uses no other spin. -/
theorem freeDepthOn_ctl_special (hx : x ∉ S) (c : Word V q) {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : A ∈ unitary (Matrix (Fin q) (Fin q) ℂ)) (hd : A.det = 1) :
    FreeDepthOn (insert x S) ((q + 3 * q ^ 2) * (2 * #S ^ 2 + 1)) (ctl x S c A) := by
  obtain ⟨l, hl, hT, rfl⟩ := twoProd_of_det hA hd
  rw [ctl_list_prod]
  refine (FreeDepthOn.list_prod (d := 2 * #S ^ 2 + 1) fun U hU => ?_).mono_depth
    (Nat.mul_le_mul_right _ (by simpa using hl))
  obtain ⟨A, hAl, rfl⟩ := List.mem_map.mp hU
  obtain ⟨i, -, j, -, hij, t, rfl | rfl⟩ := hT A hAl
  · exact freeDepthOn_ctl_duo hij true t hx c
  · exact freeDepthOn_ctl_duo hij false t hx c

/-- The gate that writes a flag: a quarter rotation of the letters zero and one at `x`, controlled by the
word on `S`. -/
def flag (x : V) (S : Finset V) (c : Word V q) : Op V q := ctl x S c (duo false 0 1 (Real.pi / 2))

theorem freeDepthOn_flag (hq : 2 ≤ q) (hx : x ∉ S) (c : Word V q) :
    FreeDepthOn (insert x S) (2 * #S ^ 2 + 1) (flag x S c) :=
  freeDepthOn_ctl_duo (one_ne_zero_letter hq).symm false _ hx c

/-- **Tests of several spins.** If the spin `x` is blank, then `flag x S c` changes its letter to one if
the letters on `S` are those of `c`, and does nothing otherwise. -/
theorem flag_mulVec_single (hq : 2 ≤ q) (hx : x ∉ S) (c w : Word V q) (hw : w x = 0) :
    flag x S c *ᵥ Pi.single w 1 =
      Pi.single (if ∀ y ∈ S, w y = c y then Function.update w x 1 else w) 1 := by
  classical
  have h01 : (0 : Fin q) ≠ 1 := (one_ne_zero_letter hq).symm
  have hR (l : Fin q) : duo false 0 1 (Real.pi / 2) l 0 = if l = (1 : Fin q) then 1 else 0 := by
    have := two_mulVec h01 (g := rot (Real.pi / 2)) (Pi.single 0 1) l
    rw [mulVec_single_one] at this
    change two 0 1 (rot (Real.pi / 2)) l 0 = _
    rw [show two 0 1 (rot (Real.pi / 2)) l 0 = (two 0 1 (rot (Real.pi / 2))).col 0 l from rfl, this]
    by_cases h0 : l = 0
    · subst h0; simp [rot, h01, h01.symm]
    · by_cases h1 : l = 1
      · subst h1; simp [rot, h0]
      · simp [h0, h1]
  funext i
  rw [mulVec_single_one, flag, ctl_eq_pctl hx, pctl, col_apply, mux_apply, fill_restrict,
    Pi.single_apply]
  by_cases ho : AgreeOff {x} i w
  · have hc : (∀ y ∈ S, Function.update i x 0 y = c y) ↔ ∀ y ∈ S, w y = c y := by
      refine forall₂_congr fun y hy => ?_
      have hyx : y ≠ x := fun e => hx (e ▸ hy)
      rw [Function.update_of_ne hyx, ho y (by simpa using hyx)]
    have hi (l : Fin q) : i = Function.update w x l ↔ i x = l := by
      constructor
      · rintro rfl; simp
      · rintro rfl
        funext y
        by_cases hy : y = x
        · subst hy; simp
        · rw [Function.update_of_ne hy, ho y (by simpa using hy)]
    rw [if_pos ho, hw]
    by_cases h : ∀ y ∈ S, w y = c y
    · rw [if_pos (hc.mpr h), if_pos h, hR]
      exact ite_congr' (hi 1).symm rfl rfl
    · rw [if_neg (mt hc.mp h), if_neg h, one_apply]
      refine ite_congr' ?_ rfl rfl
      rw [← hi 0, ← hw, Function.update_eq_self]
  · rw [if_neg ho, if_neg]
    rintro rfl
    refine ho fun y hy => ?_
    split_ifs
    · rw [Function.update_of_ne (by simpa using hy)]
    · rfl

/-! ### One blank spin -/

section BlankSpin
variable {W : Type*} [Fintype W] [DecidableEq W] (e : V ↪ W) {h : W} (S : Finset V) (c : Word V q)

/-- **A phase on a word, with one blank spin.** The phase `z` on the words with the letters of `c` on `S`
is one gate at a blank spin `h`, controlled by the letters on `S`. The spin `h` is returned blank. -/
theorem exists_phase_circuit (hq : 2 ≤ q) (hh : ∀ v, e v ≠ h) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ G : Op W q, FreeDepthOn (insert h (S.map e)) (2 * #S ^ 2 + 1) G ∧
      G * addWord e 0 = addWord e 0 * phase (letterProj S c) z := by
  have h01 : (0 : Fin q) ≠ 1 := (one_ne_zero_letter hq).symm
  have hS : h ∉ S.map e := fun hS => by
    obtain ⟨v, -, hv⟩ := mem_map.mp hS
    exact hh v hv
  refine ⟨ctl h (S.map e) (fillWord e 0 c) (duo true 0 1 z.arg), ?_, ?_⟩
  · have := freeDepthOn_ctl_duo h01 true z.arg hS (fillWord e 0 c)
    rwa [card_map] at this
  · have hexp : Complex.exp (z.arg * Complex.I) = z := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz, Complex.ofReal_one, one_mul] at this
    have hd : duo true (0 : Fin q) 1 z.arg = diagonal fun k => if k = 0 then z
        else if k = 1 then Complex.exp (-(z.arg * Complex.I)) else 1 := by
      change two 0 1 (turn z.arg) = _
      rw [turn, two_diagonal h01, hexp]
    rw [hd, ctl_diagonal hS, phase_letterProj]
    ext i j
    rw [diagonal_mul, mul_diagonal, mul_comm]
    by_cases hij : i = fillWord e 0 j
    · subst hij
      congr 1
      refine ite_congr' ?_ ?_ rfl
      · constructor
        · intro H v hv
          have := H (e v) (mem_map_of_mem e hv)
          rwa [fillWord_apply, fillWord_apply] at this
        · intro H y hy
          obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
          rw [fillWord_apply, fillWord_apply, H v hv]
      · rw [fillWord_off e 0 j hh]
        exact if_pos rfl
    · have : addWord e 0 i j = 0 := one_apply_ne hij
      rw [this, zero_mul, zero_mul]

/-- **A test of a word, with one blank spin.** The projector onto the words with the letters of `c` on `S`
is the matrix element of a circuit between blank letters at `h`. -/
theorem exists_proj_circuit (hq : 2 ≤ q) (hh : ∀ v, e v ≠ h) :
    ∃ G : Op W q, FreeDepthOn (insert h (S.map e)) (2 * #S ^ 2 + 2) G ∧
      (addWord e 0)ᴴ * G * addWord e 0 = letterProj S c := by
  classical
  have h01 : (0 : Fin q) ≠ 1 := (one_ne_zero_letter hq).symm
  have hS : h ∉ S.map e := fun hS => by
    obtain ⟨v, -, hv⟩ := mem_map.mp hS
    exact hh v hv
  set R : Matrix (Fin q) (Fin q) ℂ := duo false 0 1 (Real.pi / 2) with hR
  have hRu : R * Rᴴ = 1 := duo_unit h01 false _
  have hR0 : R 0 0 = 0 := by
    have := two_mulVec h01 (g := rot (Real.pi / 2)) (Pi.single 0 1) 0
    rw [mulVec_single_one, col_apply] at this
    rw [hR]
    exact this.trans (by simp [rot, h01])
  refine ⟨ctl h ∅ (fillWord e 0 c) R * (ctl h (S.map e) (fillWord e 0 c) R)ᴴ, ?_, ?_⟩
  · have h1 := freeDepthOn_ctl_duo h01 false (Real.pi / 2) (notMem_empty h) (fillWord e 0 c)
    have h2 := freeDepthOn_ctl_duo h01 false (Real.pi / 2) hS (fillWord e 0 c)
    rw [card_map] at h2
    exact ((h1.mono_region (insert_subset_insert h (empty_subset _))).mul h2.conjTranspose).mono_depth
      (by simp; omega)
  · rw [ctl_star, ctl, ctl, mux_mul, addWord_star_mul_mul]
    ext i j
    rw [submatrix_apply, mux_apply, letterProj, diagonal_apply]
    have hij : AgreeOff {h} (fillWord e 0 i) (fillWord e 0 j) ↔ i = j := by
      refine ⟨fun H => funext fun v => ?_, fun H => H ▸ fun _ _ => rfl⟩
      have := H (e v) (by simpa using hh v)
      rwa [fillWord_apply, fillWord_apply] at this
    have hc : (∀ y : {y // y ≠ h}, (y : W) ∈ S.map e → fillWord e 0 i y = fillWord e 0 c y) ↔
        AgreeOn S i c := by
      constructor
      · intro H v hv
        have := H ⟨e v, hh v⟩ (mem_map_of_mem e hv)
        rwa [fillWord_apply, fillWord_apply] at this
      · rintro H ⟨y, hy⟩ hyS
        obtain ⟨v, hv, rfl⟩ := mem_map.mp hyS
        rw [fillWord_apply, fillWord_apply, H v hv]
    refine ite_congr' hij ?_ rfl
    rw [fillWord_off e 0 i hh, fillWord_off e 0 j hh, if_pos fun _ hy => absurd hy (notMem_empty _)]
    by_cases h' : AgreeOn S i c
    · rw [if_pos (hc.mpr h'), if_pos h', hRu]
      exact one_apply_eq 0
    · rw [if_neg (mt hc.mp h'), if_neg h', Matrix.mul_one]
      exact hR0

end BlankSpin

end Tests

/-! ### Tests of many spins in logarithmic depth -/

section Tree
open WordPhase FreeCircuits
variable {X : Type*} [Fintype X] [DecidableEq X] {q : ℕ} [NeZero q]

namespace FreeCircuits

/-- Add the mark of a property to the letter at `r`. -/
def addMark (r : X) (P : Word X q → Prop) : Equiv.Perm (Word X q) := shear {r} fun w _ => mark P w

variable {S : Finset X} {P : Word X q → Prop} {r : X}

omit [Fintype X] in
theorem mark_zeroOn (hP : ReadsOn S P) (hr : r ∉ S) (w : Word X q) :
    mark P (zeroOn {r} w) = mark P w :=
  ite_congr' (hP _ _ fun x hx => zeroOn_of_notMem fun h => hr (by rw [← mem_singleton.mp h]; exact hx))
    rfl rfl

omit [Fintype X] in
theorem addMark_apply (hP : ReadsOn S P) (hr : r ∉ S) (w : Word X q) (x : X) :
    addMark r P w x = if x = r then w x + mark P w else w x := by
  rw [addMark, shear_apply, mark_zeroOn hP hr]
  exact if_congr mem_singleton rfl rfl

theorem freeDepthOn_addMark (hP : ReadsOn S P) (hr : r ∉ S) :
    FreeDepthOn (insert r S) (synthDepth q (#S + 1)) (wordOp (addMark r P) : Op X q) := by
  refine (freeDepthOn_wordOp (Z := insert r S) (fun w x hx => ?_) fun w w' hw y hy => ?_).mono_depth
    (synthDepth_mono (card_insert_le _ _))
  · rw [addMark_apply hP hr, if_neg fun h => hx (by rw [h]; exact mem_insert_self _ _)]
  · rw [addMark_apply hP hr, addMark_apply hP hr, hw y hy,
      show mark P w = mark P w' from ite_congr' (hP _ _ fun x hx => hw x (mem_insert_of_mem hx)) rfl rfl]

/-- **A tree of tests.** The spins of `H` are blank. In `k + 1` steps they are filled with the tests of
larger and larger parts of `S`, in parallel. One of them receives the letter one if the letters on `S` are
those of `c`, and zero otherwise. -/
theorem exists_test_tree (hq : 2 ≤ q) (c : Word X q) (k : ℕ) {S H : Finset X} (hd : Disjoint S H)
    (hS : #S ≤ 2 ^ k) (hH : 2 ^ (k + 1) ≤ #H + 1) : ∃ r ∈ H, ∃ κ : Equiv.Perm (Word X q),
      FreeDepthOn (S ∪ H) ((k + 1) * synthDepth q 3) (wordOp κ : Op X q) ∧
      ∀ w : Word X q, (∀ x ∈ H, w x = 0) → (∀ x, x ∉ H → κ w x = w x) ∧
        κ w r = mark (fun w => AgreeOn S w c) w := by
  have hreads (S : Finset X) : ReadsOn S fun w : Word X q => AgreeOn S w c := fun w w' hw =>
    ⟨fun h x hx => (hw x hx).symm.trans (h x hx), fun h x hx => (hw x hx).trans (h x hx)⟩
  have h10 := one_ne_zero_letter hq
  induction k generalizing S H with
  | zero =>
    obtain ⟨r, hr⟩ : H.Nonempty := card_pos.mp (by rw [zero_add, pow_one] at hH; omega)
    have hrS : r ∉ S := disjoint_right.mp hd hr
    refine ⟨r, hr, addMark r fun w => AgreeOn S w c, ?_, fun w hw => ⟨fun x hx => ?_, ?_⟩⟩
    · refine (freeDepthOn_addMark (hreads S) hrS).mono (insert_subset (mem_union_right _ hr)
        subset_union_left) ?_
      rw [zero_add, one_mul]
      rw [pow_zero] at hS
      exact synthDepth_mono (Nat.succ_le_succ (hS.trans one_le_two))
    · rw [addMark_apply (hreads S) hrS, if_neg fun h => hx (by rw [h]; exact hr)]
    · rw [addMark_apply (hreads S) hrS, if_pos rfl, hw r hr, zero_add]
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    have h3 : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; ring
    have h4 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    obtain ⟨S₁, hS₁, hc₁⟩ := exists_subset_card_eq (s := S) (n := #S / 2) (by omega)
    have hc₂ : #(S \ S₁) = #S - #S / 2 := by rw [card_sdiff_of_subset hS₁, hc₁]
    obtain ⟨H₁, hH₁, hh₁⟩ := exists_subset_card_eq (s := H) (n := 2 ^ (k + 1) - 1) (by omega)
    have hh₁' : #(H \ H₁) = #H - (2 ^ (k + 1) - 1) := by rw [card_sdiff_of_subset hH₁, hh₁]
    obtain ⟨H₂, hH₂, hh₂⟩ := exists_subset_card_eq (s := H \ H₁) (n := 2 ^ (k + 1) - 1) (by omega)
    obtain ⟨r, hr⟩ : ((H \ H₁) \ H₂).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hH₂]; omega)
    have hr₁ : r ∈ H \ H₁ := (mem_sdiff.mp hr).1
    have hrH : r ∈ H := (mem_sdiff.mp hr₁).1
    have hrH₁ : r ∉ H₁ := (mem_sdiff.mp hr₁).2
    have hrH₂ : r ∉ H₂ := (mem_sdiff.mp hr).2
    have hH₂' : H₂ ⊆ H := hH₂.trans sdiff_subset
    have hH₁₂ : Disjoint H₁ H₂ := disjoint_of_subset_right hH₂ disjoint_sdiff
    obtain ⟨r₁, hr₁', κ₁, hκ₁, h₁⟩ := ih (disjoint_of_subset_left hS₁ (disjoint_of_subset_right hH₁ hd))
      (by omega) (by omega)
    obtain ⟨r₂, hr₂', κ₂, hκ₂, h₂⟩ := ih (S := S \ S₁)
      (disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right hH₂' hd)) (by omega) (by omega)
    let Q : Word X q → Prop := fun w => w r₁ = 1 ∧ w r₂ = 1
    have hQ : ReadsOn {r₁, r₂} Q := fun w w' hw => by
      change _ ∧ _ ↔ _ ∧ _
      rw [hw r₁ (by simp), hw r₂ (by simp)]
    have hr12 : r ∉ ({r₁, r₂} : Finset X) := by
      rw [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hrH₁ (h ▸ hr₁'), fun h => hrH₂ (h ▸ hr₂')⟩
    refine ⟨r, hrH, addMark r Q * (κ₁ * κ₂), ?_, fun w hw => ?_⟩
    · rw [wordOp_mul, wordOp_mul, add_mul (k + 1), one_mul, add_comm]
      have hpar := hκ₁.par (disjoint_union_left.mpr ⟨disjoint_union_right.mpr
        ⟨disjoint_sdiff, disjoint_of_subset_left hS₁ (disjoint_of_subset_right hH₂' hd)⟩,
        disjoint_union_right.mpr ⟨(disjoint_of_subset_left sdiff_subset
          (disjoint_of_subset_right hH₁ hd)).symm, hH₁₂⟩⟩) hκ₂
      refine ((freeDepthOn_addMark hQ hr12).mono (insert_subset (mem_union_right _ hrH) ?_)
        (synthDepth_mono (Nat.succ_le_succ card_le_two))).mul (hpar.mono_region ?_)
      · exact insert_subset (mem_union_right _ (hH₁ hr₁')) (singleton_subset_iff.mpr
          (mem_union_right _ (hH₂' hr₂')))
      · exact union_subset (union_subset_union hS₁ hH₁) (union_subset_union sdiff_subset hH₂')
    · obtain ⟨a₂, b₂⟩ := h₂ w fun x hx => hw x (hH₂' hx)
      have hw₁ : ∀ x ∈ H₁, κ₂ w x = 0 := fun x hx => by
        rw [a₂ x (disjoint_left.mp hH₁₂ hx), hw x (hH₁ hx)]
      obtain ⟨a₁, b₁⟩ := h₁ (κ₂ w) hw₁
      have hoff (x : X) (hx₁ : x ∉ H₁) (hx₂ : x ∉ H₂) : κ₁ (κ₂ w) x = w x := by rw [a₁ x hx₁, a₂ x hx₂]
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, addMark_apply hQ hr12, if_neg fun h => hx (by rw [h]; exact hrH),
          Equiv.Perm.mul_apply,
          hoff x (fun h => hx (hH₁ h)) fun h => hx (hH₂' h)]
      · rw [Equiv.Perm.mul_apply, addMark_apply hQ hr12, if_pos rfl, Equiv.Perm.mul_apply,
          hoff r hrH₁ hrH₂, hw r hrH, zero_add]
        have e₂ : κ₁ (κ₂ w) r₂ = mark (fun w => AgreeOn (S \ S₁) w c) w := by
          rw [a₁ r₂ (disjoint_right.mp hH₁₂ hr₂'), b₂]
        have e₁ : κ₁ (κ₂ w) r₁ = mark (fun w => AgreeOn S₁ w c) w := by
          rw [b₁]
          exact ite_congr' (hreads S₁ _ _ fun x hx => a₂ x fun h =>
            disjoint_left.mp hd (hS₁ hx) (hH₂' h)) rfl rfl
        have hm (P : Word X q → Prop) (w : Word X q) : mark P w = 1 ↔ P w := by
          rw [mark]
          split_ifs with h
          · exact ⟨fun _ => h, fun _ => rfl⟩
          · exact ⟨fun h' => absurd h'.symm h10, fun h' => absurd h' h⟩
        refine ite_congr' ?_ rfl rfl
        change κ₁ (κ₂ w) r₁ = 1 ∧ κ₁ (κ₂ w) r₂ = 1 ↔ _
        rw [e₁, e₂, hm, hm]
        refine ⟨fun h x hx => ?_, fun h => ⟨fun x hx => h x (hS₁ hx), fun x hx => h x (mem_sdiff.mp hx).1⟩⟩
        by_cases hx' : x ∈ S₁
        · exact h.1 x hx'
        · exact h.2 x (mem_sdiff.mpr ⟨hx, hx'⟩)

end FreeCircuits

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [NeZero q] in
/-- The test of the letters on `S` acts only on these spins. -/
theorem FreeCircuits.supportedOn_letterProj (S : Finset V) (c : Word V q) :
    SupportedOn S (letterProj S c) where
  zero i j h := by
    rw [letterProj, diagonal_apply, if_neg]
    rintro rfl
    exact h fun _ _ => rfl
  same i j i' j' h h' hi hj := by
    rw [letterProj, diagonal_apply, diagonal_apply]
    refine ite_congr' ⟨fun e => ?_, fun e => ?_⟩ ?_ rfl
    · exact h'.eq_of_agreeOn fun x hx => (hi x hx).symm.trans ((congrFun e x).trans (hj x hx))
    · exact h.eq_of_agreeOn fun x hx => (hi x hx).trans ((congrFun e x).trans (hj x hx).symm)
    · exact ite_congr' ⟨fun H x hx => (hi x hx).symm.trans (H x hx), fun H x hx => (hi x hx).trans (H x hx)⟩
        rfl rfl

/-- **Tests in logarithmic depth.** Let `S` have at most `2 ^ k` spins and let `H` be a set of at least
`2 ^ (k + 1) - 1` blank spins. A circuit `K` of depth `C (k + 1)` writes the test of the letters on `S` on one
spin `r` of `H`: the projector onto the letter one at `r` after `K` is the test before `K`. -/
theorem exists_test_circuit (hq : 2 ≤ q) (e : V ↪ W) (S : Finset V) (c : Word V q) {H : Finset W}
    (hH : ∀ v, e v ∉ H) {k : ℕ} (hS : #S ≤ 2 ^ k) (hH' : 2 ^ (k + 1) ≤ #H + 1) : ∃ r ∈ H, ∃ K : Op W q,
      FreeDepthOn (S.map e ∪ H) ((k + 1) * synthDepth q 3) K ∧
        letterProj {r} (1 : Word W q) * (K * addWord e 0 : Matrix (Word W q) (Word V q) ℂ) =
          (K * addWord e 0 : Matrix (Word W q) (Word V q) ℂ) * letterProj S c := by
  have hd : Disjoint (S.map e) H := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨v, -, rfl⟩ := mem_map.mp hx
    exact hH v hx'
  obtain ⟨r, hr, κ, hκ, h⟩ := exists_test_tree hq (fillWord e 0 c) k hd (by rwa [card_map]) hH'
  refine ⟨r, hr, wordOp κ, hκ, ?_⟩
  have h10 := one_ne_zero_letter hq
  have e1 : (wordOp κ * addWord e 0 : Matrix (Word W q) (Word V q) ℂ) =
      (1 : Op W q).submatrix id fun w => κ (fillWord e 0 w) :=
    wordOp_mul_submatrix κ (fillWord e 0)
  rw [e1]
  ext i w
  rw [letterProj, letterProj, diagonal_mul, mul_diagonal, submatrix_apply, id, one_apply]
  by_cases hi : i = κ (fillWord e 0 w)
  · rw [if_pos hi, mul_one, one_mul]
    have h1 := (h (fillWord e 0 w) fun x hx => fillWord_off e 0 w fun v hv => hH v (hv ▸ hx)).2
    refine ite_congr' ?_ rfl rfl
    have h2 : AgreeOn {r} i 1 ↔ i r = 1 := ⟨fun H => H r (mem_singleton_self r), fun H x hx => by
      rw [mem_singleton.mp hx]; exact H⟩
    have h3 : AgreeOn (S.map e) (fillWord e 0 w) (fillWord e 0 c) ↔ AgreeOn S w c := by
      constructor
      · intro H v hv
        have := H (e v) (mem_map_of_mem e hv)
        rwa [fillWord_apply, fillWord_apply] at this
      · intro H x hx
        obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
        rw [fillWord_apply, fillWord_apply, H v hv]
    rw [h2, hi, h1, mark, ← h3]
    split_ifs with h4
    · exact ⟨fun _ => h4, fun _ => rfl⟩
    · exact ⟨fun h' => absurd h'.symm h10, fun h' => absurd h' h4⟩
  · rw [if_neg hi, mul_zero, zero_mul]

/-- **A phase on a word in logarithmic depth**, with blank helper spins that are returned blank. -/
theorem exists_phase_circuit_low (hq : 2 ≤ q) (e : V ↪ W) (S : Finset V) (c : Word V q) {H : Finset W}
    (hH : ∀ v, e v ∉ H) {k : ℕ} (hS : #S ≤ 2 ^ k) (hH' : 2 ^ (k + 1) ≤ #H + 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ G : Op W q, FreeDepthOn (S.map e ∪ H) (2 * ((k + 1) * synthDepth q 3) + 1) G ∧
      G * addWord e 0 = addWord e 0 * phase (letterProj S c) z := by
  obtain ⟨r, hr, K, hK, h⟩ := exists_test_circuit hq e S c hH hS hH'
  have hKu := (Unitary.mem_iff.mp hK.unitary).1
  rw [star_eq_conjTranspose] at hKu
  have hD : FreeDepthOn {r} 1 (phase (letterProj {r} (1 : Word W q)) z) := by
    refine .gate (by simp) ?_ (phase_mem_unitary (letterProj_isProj _ _) hz)
    exact (SupportedOn.one _).add ((supportedOn_letterProj _ _).smul _)
  refine ⟨Kᴴ * phase (letterProj {r} 1) z * K, ((hK.conjTranspose.mul (hD.mono_region
    (singleton_subset_iff.mpr (mem_union_right _ hr)))).mul hK).mono_depth (by omega), ?_⟩
  have h1 : phase (letterProj {r} (1 : Word W q)) z * (K * addWord e 0 : Matrix (Word W q) (Word V q) ℂ) =
      (K * addWord e 0 : Matrix (Word W q) (Word V q) ℂ) * phase (letterProj S c) z := by
    rw [phase, phase, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, h]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hKu, Matrix.one_mul]

end Tree

end GibbsDepth
