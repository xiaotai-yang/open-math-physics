import GibbsDepth.Synthesis
import GibbsDepth.Twirl
import GibbsDepth.OneAngle

/-!
# A phase with no blank sites (Section 22.2)

* `word_phase` is Lemma 43: a phase on one product word of all the spins, with error `C √m e^{-c L²}`
  on a list of `m` vectors, at depth `O(L)` and with no further spins. `word_phase_on` prescribes only
  the letters on a set `S` inside a box of side `N`. Its circuit has depth `O(N)`, stays in the box, and
  has error `C √m e^{-c |S|}`. `prepared_phase` is the phase on the line of a prepared vector.
* `occupied_additions` is Lemma 42: adding the indicator of a word to one letter, adding multiples of
  one letter to all others, and adding a prescribed vector of letters if a word is seen. All other
  letters are occupied and are returned. The word may use up to half of the sites.
* `depthOn_ctl_special`: a unitary of determinant one at one site of a box of side `N`, controlled by
  the letters at any set of other sites of the box, has depth `O(N)` in the box.

The proof replaces the ladders of additions, the arrangement in rows and columns, and the splitting
into a fixed number of groups by one recursion over the side of the box. Consider a gate at `x` that is
controlled by the letters on `S`. Choose one site of `S` in every `8 × 8` block that meets `S`, and let
`H` be the set of these sites. A bounded-depth operation adds one to the letter at a site of `H` if the
other letters of `S` in its block are the prescribed ones. The letters on `S` are the prescribed ones if
and only if this holds on `H` and the operation raises every letter on `H`. The gate is therefore a
commutator of two gates that are controlled by `H`, up to conjugation by the bounded-depth operation
(`WordPhase.ctl_split`). The sites of `H` and `x` are gathered in a box of side `N / 8 + 2`, and the
depth obeys `D(N) ≤ 4 D(N / 8 + 2) + O(N)`. So `D(N) = O(N)`. The recursion uses relative phases and
real rotations of two letters. Each of these one-parameter groups is inverted by an element of the
other one, and every element of such a group is a commutator. The determinant is one throughout, which
is why no free site is needed. The broadcast of a letter follows from the same choice of sites.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-! ### Permutations of the basis words -/

section WordOp
variable {V : Type*} [Fintype V] {q : ℕ}

/-- The operator of a permutation of the basis words, `wordOp σ |w⟩ = |σ w⟩`. -/
def wordOp (σ : Equiv.Perm (Word V q)) : Op V q := fun i j => if i = σ j then 1 else 0

theorem wordOp_apply (σ : Equiv.Perm (Word V q)) (i j : Word V q) :
    wordOp σ i j = if i = σ j then 1 else 0 := rfl

@[simp] theorem wordOp_one : wordOp (1 : Equiv.Perm (Word V q)) = (1 : Op V q) := by
  ext i j
  rw [wordOp_apply, one_apply]
  rfl

theorem wordOp_conjTranspose (σ : Equiv.Perm (Word V q)) : (wordOp σ : Op V q)ᴴ = wordOp σ⁻¹ := by
  ext i j
  rw [conjTranspose_apply, wordOp_apply, wordOp_apply, apply_ite star, star_one, star_zero]
  exact if_congr (by rw [Equiv.Perm.eq_inv_iff_eq, eq_comm]) rfl rfl

variable [DecidableEq V]

theorem wordOp_mul_apply (σ : Equiv.Perm (Word V q)) (A : Op V q) (i j : Word V q) :
    (wordOp σ * A : Op V q) i j = A (σ⁻¹ i) j := by
  rw [mul_apply, Finset.sum_eq_single (σ⁻¹ i)]
  · rw [wordOp_apply, if_pos (by simp), one_mul]
  · intro k _ hk
    rw [wordOp_apply, if_neg fun e => hk (by rw [e]; simp), zero_mul]
  · exact fun h => absurd (mem_univ _) h

theorem wordOp_mul (σ τ : Equiv.Perm (Word V q)) :
    (wordOp (σ * τ) : Op V q) = wordOp σ * wordOp τ := by
  ext i j
  rw [wordOp_mul_apply, wordOp_apply, wordOp_apply]
  exact if_congr (by rw [Equiv.Perm.inv_eq_iff_eq]; rfl) rfl rfl

theorem wordOp_unitary (σ : Equiv.Perm (Word V q)) : (wordOp σ : Op V q) ∈ unitary (Op V q) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, wordOp_conjTranspose, ← wordOp_mul, ← wordOp_mul]
  simp

theorem wordOp_mulVec (σ : Equiv.Perm (Word V q)) (v : Word V q → ℂ) (i : Word V q) :
    (wordOp σ *ᵥ v) i = v (σ⁻¹ i) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (σ⁻¹ i)]
  · rw [wordOp_apply, if_pos (by simp), one_mul]
  · intro k _ hk
    rw [wordOp_apply, if_neg fun e => hk (by rw [e]; simp), zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- The action on basis words. -/
theorem wordOp_mulVec_single (σ : Equiv.Perm (Word V q)) (w : Word V q) :
    (wordOp σ : Op V q) *ᵥ Pi.single w 1 = Pi.single (σ w) 1 := by
  funext i
  rw [wordOp_mulVec, Pi.single_apply, Pi.single_apply]
  exact if_congr Equiv.Perm.inv_eq_iff_eq rfl rfl

/-- Conjugation by a permutation of the basis words relabels the entries. -/
theorem wordOp_conj_apply (σ : Equiv.Perm (Word V q)) (A : Op V q) (i j : Word V q) :
    (wordOp σ * A * (wordOp σ)ᴴ : Op V q) i j = A (σ⁻¹ i) (σ⁻¹ j) := by
  rw [← conjTranspose_conjTranspose (wordOp σ * A), ← conjTranspose_mul, conjTranspose_apply,
    wordOp_mul_apply, conjTranspose_apply, wordOp_mul_apply, star_star]

theorem wordOp_conj_diagonal (σ : Equiv.Perm (Word V q)) (d : Word V q → ℂ) :
    wordOp σ * diagonal d * (wordOp σ)ᴴ = diagonal fun i => d (σ⁻¹ i) := by
  ext i j
  rw [wordOp_conj_apply, diagonal_apply, diagonal_apply]
  exact if_congr (σ⁻¹).injective.eq_iff rfl rfl

/-- A permutation of words that changes only the letters on `Z`, as a function of the letters
on `Z`, gives an operator supported on `Z`. -/
theorem wordOp_supportedOn {Z : Finset V} {σ : Equiv.Perm (Word V q)}
    (h₁ : ∀ w x, x ∉ Z → σ w x = w x) (h₂ : ∀ w w', AgreeOn Z w w' → AgreeOn Z (σ w) (σ w')) :
    SupportedOn Z (wordOp σ : Op V q) where
  zero i j hij := by
    rw [wordOp_apply, if_neg]
    rintro rfl
    exact hij fun x hx => h₁ j x hx
  same i j i' j' hij hij' hi hj := by
    rw [wordOp_apply, wordOp_apply]
    refine if_congr ⟨fun e => funext fun x => ?_, fun e => funext fun x => ?_⟩ rfl rfl
    · by_cases hx : x ∈ Z
      · rw [← hi x hx, e, h₂ j j' hj x hx]
      · rw [hij' x hx, h₁ j' x hx]
    · by_cases hx : x ∈ Z
      · rw [hi x hx, e, h₂ j j' hj x hx]
      · rw [hij x hx, h₁ j x hx]

/-- Conjugation by a permutation of the sites. -/
theorem permOp_conj_wordOp (π : Equiv.Perm V) {σ τ : Equiv.Perm (Word V q)}
    (h : ∀ w, τ w ∘ π = σ (w ∘ π)) : permOp π * wordOp σ * (permOp π)ᴴ = (wordOp τ : Op V q) := by
  ext i j
  rw [permOp_conj_apply, wordOp_apply, wordOp_apply, ← h]
  exact if_congr (π.surjective.injective_comp_right.eq_iff) rfl rfl

end WordOp

/-! ### The operations in Lemmas 42 and 43 -/

section Operations
variable {V : Type*} [DecidableEq V] {q : ℕ}

/-- The multiple `w x * v` of the vector of letters `v` is added to the letters at the sites other
than `x`, where `w x` is the letter at `x`. -/
def broadcast (x : V) (v : Word V q) [NeZero q] : Equiv.Perm (Word V q) where
  toFun w s := if s = x then w s else w s + w x * v s
  invFun w s := if s = x then w s else w s - w x * v s
  left_inv w := by
    funext s
    by_cases h : s = x <;> simp [h]
  right_inv w := by
    funext s
    by_cases h : s = x <;> simp [h]

/-- The letters of `v` are added to the letters off `Z` if the letters on `Z` are those of `c`. -/
def addIf [Fintype V] (Z : Finset V) (c v : Word V q) [NeZero q] : Equiv.Perm (Word V q) where
  toFun w s := if s ∉ Z ∧ ∀ y ∈ Z, w y = c y then w s + v s else w s
  invFun w s := if s ∉ Z ∧ ∀ y ∈ Z, w y = c y then w s - v s else w s
  left_inv w := by
    have h : (∀ y ∈ Z, (if y ∉ Z ∧ ∀ y ∈ Z, w y = c y then w y + v y else w y) = c y) ↔
        ∀ y ∈ Z, w y = c y :=
      forall_congr' fun y => forall_congr' fun hy => by rw [if_neg fun h => h.1 hy]
    funext s
    dsimp only
    rw [if_congr (and_congr_right fun _ => h) rfl rfl]
    by_cases hs : s ∉ Z ∧ ∀ y ∈ Z, w y = c y
    · rw [if_pos hs, if_pos hs, add_sub_cancel_right]
    · rw [if_neg hs, if_neg hs]
  right_inv w := by
    have h : (∀ y ∈ Z, (if y ∉ Z ∧ ∀ y ∈ Z, w y = c y then w y - v y else w y) = c y) ↔
        ∀ y ∈ Z, w y = c y :=
      forall_congr' fun y => forall_congr' fun hy => by rw [if_neg fun h => h.1 hy]
    funext s
    dsimp only
    rw [if_congr (and_congr_right fun _ => h) rfl rfl]
    by_cases hs : s ∉ Z ∧ ∀ y ∈ Z, w y = c y
    · rw [if_pos hs, if_pos hs, sub_add_cancel]
    · rw [if_neg hs, if_neg hs]

theorem broadcast_apply [NeZero q] (x : V) (v w : Word V q) (s : V) :
    broadcast x v w s = if s = x then w s else w s + w x * v s := rfl

theorem addIf_apply [Fintype V] [NeZero q] (Z : Finset V) (c v w : Word V q) (s : V) :
    addIf Z c v w s = if s ∉ Z ∧ ∀ y ∈ Z, w y = c y then w s + v s else w s := rfl

/-- The projector onto the words that have the letters of `w` on `S`. -/
def letterProj [Fintype V] (S : Finset V) (w : Word V q) : Op V q :=
  diagonal fun i => if AgreeOn S i w then 1 else 0

theorem letterProj_isProj [Fintype V] (S : Finset V) (w : Word V q) : IsProj (letterProj S w) where
  sq := by
    rw [letterProj, diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  adj := by
    rw [letterProj, diagonal_conjTranspose]
    congr 1
    funext i
    rw [Pi.star_apply]
    split_ifs <;> simp

/-- If all letters are prescribed then the projector has rank one. -/
theorem letterProj_univ [Fintype V] (w : Word V q) : letterProj univ w = wordState w := by
  ext i j
  rw [letterProj, wordState, diagonal_apply, single_apply]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    exact if_congr ⟨fun h => ⟨(funext fun s => h s (mem_univ s)).symm,
      (funext fun s => h s (mem_univ s)).symm⟩, fun h s _ => by rw [h.1]⟩ rfl rfl
  · rw [if_neg h, if_neg fun h' => h (h'.1.symm.trans h'.2)]

theorem phase_letterProj [Fintype V] (S : Finset V) (w : Word V q) (z : ℂ) :
    phase (letterProj S w) z = diagonal fun i => if ∀ s ∈ S, i s = w s then z else 1 := by
  rw [phase, letterProj, ← diagonal_one, ← diagonal_smul, diagonal_add]
  congr 1
  funext i
  rw [Pi.smul_apply]
  by_cases h : ∀ s ∈ S, i s = w s
  · rw [if_pos h, if_pos (show AgreeOn S i w from h)]
    simp
  · rw [if_neg h, if_neg (show ¬ AgreeOn S i w from h)]
    simp

end Operations

namespace WordPhase

/-! ### Additions in parallel -/

section Shear
variable {V : Type*} [DecidableEq V] {q : ℕ} [NeZero q]

/-- Replace the letters on `T` by zero. -/
def zeroOn (T : Finset V) (w : Word V q) : Word V q := fun s => if s ∈ T then 0 else w s

variable {T T' : Finset V} {f : Word V q → V → Fin q}

theorem zeroOn_of_mem {w : Word V q} {s : V} (h : s ∈ T) : zeroOn T w s = 0 := if_pos h

theorem zeroOn_of_notMem {w : Word V q} {s : V} (h : s ∉ T) : zeroOn T w s = w s := if_neg h

theorem zeroOn_agreeOff (T : Finset V) (w : Word V q) : AgreeOff T (zeroOn T w) w :=
  fun _ hs => zeroOn_of_notMem hs

theorem zeroOn_congr {w w' : Word V q} (h : AgreeOff T w w') : zeroOn T w = zeroOn T w' := by
  funext s
  by_cases hs : s ∈ T
  · rw [zeroOn_of_mem hs, zeroOn_of_mem hs]
  · rw [zeroOn_of_notMem hs, zeroOn_of_notMem hs, h s hs]

/-- Add to every letter on `T` a function of the letters off `T`. -/
def shear (T : Finset V) (f : Word V q → V → Fin q) : Equiv.Perm (Word V q) where
  toFun w s := if s ∈ T then w s + f (zeroOn T w) s else w s
  invFun w s := if s ∈ T then w s - f (zeroOn T w) s else w s
  left_inv w := by
    have h : zeroOn T (fun s => if s ∈ T then w s + f (zeroOn T w) s else w s) = zeroOn T w :=
      zeroOn_congr fun s hs => if_neg hs
    funext s
    dsimp only
    rw [h]
    by_cases hs : s ∈ T <;> simp [hs]
  right_inv w := by
    have h : zeroOn T (fun s => if s ∈ T then w s - f (zeroOn T w) s else w s) = zeroOn T w :=
      zeroOn_congr fun s hs => if_neg hs
    funext s
    dsimp only
    rw [h]
    by_cases hs : s ∈ T <;> simp [hs]

theorem shear_apply (w : Word V q) (s : V) :
    shear T f w s = if s ∈ T then w s + f (zeroOn T w) s else w s := rfl

theorem shear_of_mem {w : Word V q} {s : V} (h : s ∈ T) :
    shear T f w s = w s + f (zeroOn T w) s := if_pos h

theorem shear_of_notMem {w : Word V q} {s : V} (h : s ∉ T) : shear T f w s = w s := if_neg h

/-- Additions on two disjoint sets, both controlled by the letters off their union. -/
theorem shear_union (hd : Disjoint T T')
    (hf : ∀ w w', AgreeOff (T ∪ T') w w' → f w = f w') :
    shear (T ∪ T') f = shear T f * shear T' f := by
  have h₁ (w : Word V q) : f (zeroOn T w) = f w := hf _ _ fun s hs =>
    zeroOn_agreeOff T w s fun h => hs (mem_union_left _ h)
  have h₂ (w : Word V q) : f (zeroOn T' w) = f w := hf _ _ fun s hs =>
    zeroOn_agreeOff T' w s fun h => hs (mem_union_right _ h)
  have h₃ (w : Word V q) : f (zeroOn (T ∪ T') w) = f w := hf _ _ (zeroOn_agreeOff _ w)
  have h₄ (w : Word V q) : f (shear T' f w) = f w := hf _ _ fun s hs =>
    shear_of_notMem fun h => hs (mem_union_right _ h)
  ext1 w
  funext s
  rw [Equiv.Perm.mul_apply, shear_apply, shear_apply, h₁, h₃, h₄, shear_apply, h₂]
  by_cases hs : s ∈ T
  · rw [if_pos (mem_union_left _ hs), if_pos hs, if_neg (disjoint_left.mp hd hs)]
  · by_cases hs' : s ∈ T'
    · rw [if_pos (mem_union_right _ hs'), if_neg hs, if_pos hs']
    · rw [if_neg (by simp [hs, hs']), if_neg hs, if_neg hs']

end Shear

section Blocks
variable {L q : ℕ}

/-- The sites are divided into disjoint regions `R β`, and each letter on `T` receives a function of
the letters off `T` in its own region. If a unitary on one region has depth `d` then so does the whole
operation. -/
theorem depthOn_shear [NeZero L] [NeZero q] {ι : Type*} [DecidableEq ι] {B : Finset ι}
    {R : ι → Finset (Site L)} {d : ℕ} (hd : (B : Set ι).PairwiseDisjoint R)
    (hR : ∀ β ∈ B, ∀ U ∈ unitary (Op (Site L) q), SupportedOn (R β) U → DepthOn (R β) d U)
    {T : Finset (Site L)} {f : Word (Site L) q → Site L → Fin q} (hT : T ⊆ B.biUnion R)
    (hf : ∀ β ∈ B, ∀ s ∈ T, s ∈ R β → ∀ w w', (∀ y ∈ R β, y ∉ T → w y = w' y) →
      f w s = f w' s) :
    DepthOn (B.biUnion R) d (wordOp (shear T f) : Op (Site L) q) := by
  let f' : Word (Site L) q → Site L → Fin q := fun w => f (zeroOn T w)
  have hf' (w w' : Word (Site L) q) (h : AgreeOff T w w') : f' w = f' w' := by
    simp only [f', zeroOn_congr h]
  have e : shear T f = shear T f' := by
    ext1 w
    funext s
    rw [shear_apply, shear_apply, hf' _ w (zeroOn_agreeOff T w)]
  have key : ∀ B' ⊆ B, DepthOn (B'.biUnion R) d
      (wordOp (shear (T ∩ B'.biUnion R) f') : Op (Site L) q) := by
    intro B' hB'
    induction B' using Finset.induction_on with
    | empty =>
      have : shear (T ∩ (∅ : Finset ι).biUnion R) f' = 1 := by
        ext1 w
        funext s
        rw [shear_of_notMem (by simp)]
        rfl
      rw [this, wordOp_one]
      exact .one _ _
    | insert β B' hβ ih =>
      have hβB := hB' (mem_insert_self β B')
      have hB'B := (subset_insert β B').trans hB'
      have hdis : Disjoint (R β) (B'.biUnion R) := (disjoint_biUnion_right _ _ _).mpr
        fun γ hγ => hd hβB (hB'B hγ) fun h => hβ (h ▸ hγ)
      rw [biUnion_insert, inter_union_distrib_left, shear_union
        (disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right
          hdis)), wordOp_mul]
      · refine DepthOn.par hdis (hR β hβB _ (wordOp_unitary _) (wordOp_supportedOn ?_ ?_)) (ih hB'B)
        · exact fun w s hs => shear_of_notMem fun h => hs (mem_inter.mp h).2
        · intro w w' hw s hs
          rw [shear_apply, shear_apply, hw s hs]
          by_cases hsT : s ∈ T
          · rw [if_pos (mem_inter.mpr ⟨hsT, hs⟩), if_pos (mem_inter.mpr ⟨hsT, hs⟩)]
            congr 1
            refine hf β hβB s hsT hs _ _ fun y hy hyT => ?_
            have hyn : y ∉ T ∩ R β := fun h => hyT (mem_inter.mp h).1
            rw [zeroOn_of_notMem hyT, zeroOn_of_notMem hyT, zeroOn_of_notMem hyn,
              zeroOn_of_notMem hyn, hw y hy]
          · rw [if_neg fun h => hsT (mem_inter.mp h).1, if_neg fun h => hsT (mem_inter.mp h).1]
      · intro w w' h
        refine hf' w w' fun s hs => h s fun h' => ?_
        rcases mem_union.mp h' with h' | h'
        · exact hs (mem_inter.mp h').1
        · exact hs (mem_inter.mp h').1
  have := key B subset_rfl
  rwa [inter_eq_left.mpr hT, ← e] at this

/-- The index of the `8 × 8` block of a site, counted from the corner `(a, b)`. -/
def blockIdx (a b : ZMod L) (x : Site L) : ℕ × ℕ := ((x.1 - a).val / 8, (x.2 - b).val / 8)

variable {a b : ZMod L} {N : ℕ}

theorem blockIdx_apply {i j : ℕ} (hi : i < L) (hj : j < L) :
    blockIdx a b (a + (i : ZMod L), b + (j : ZMod L)) = (i / 8, j / 8) := by
  rw [blockIdx]
  dsimp only
  rw [add_sub_cancel_left, add_sub_cancel_left, ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj]

/-- A block is a box. -/
theorem block_eq_box (hN : N ≤ L) (k l : ℕ) :
    {x ∈ box a b N N | blockIdx a b x = (k, l)} =
      box (a + ((8 * k : ℕ) : ZMod L)) (b + ((8 * l : ℕ) : ZMod L)) (min 8 (N - 8 * k))
        (min 8 (N - 8 * l)) := by
  ext x
  rw [mem_filter, mem_box, mem_box]
  constructor
  · rintro ⟨⟨i, hi, j, hj, rfl⟩, h⟩
    rw [blockIdx_apply (hi.trans_le hN) (hj.trans_le hN), Prod.mk.injEq] at h
    refine ⟨i % 8, by omega, j % 8, by omega, ?_⟩
    rw [add_assoc, add_assoc, ← Nat.cast_add, ← Nat.cast_add, ← h.1, ← h.2, Nat.div_add_mod,
      Nat.div_add_mod]
  · rintro ⟨i, hi, j, hj, rfl⟩
    rw [add_assoc, add_assoc, ← Nat.cast_add, ← Nat.cast_add]
    refine ⟨⟨8 * k + i, by omega, 8 * l + j, by omega, rfl⟩, ?_⟩
    rw [blockIdx_apply (by omega) (by omega), Prod.mk.injEq]
    omega

/-- The bound of `depthOn_of_supportedOn_box` for the depth of a unitary on a box of `n` sites. -/
def synthDepth (q n : ℕ) : ℕ := (144 * q ^ 2) ^ n

variable [NeZero q]

theorem synthDepth_mono {m n : ℕ} (h : m ≤ n) : synthDepth q m ≤ synthDepth q n := by
  refine Nat.pow_le_pow_right ?_ h
  have := NeZero.pos q
  positivity

/-- The bound for the depth of a unitary on one block. -/
def blockDepth (q : ℕ) : ℕ := synthDepth q 64

variable [NeZero L]

theorem depthOn_block (hN : N ≤ L) {β : ℕ × ℕ} (hβ : β ∈ (box a b N N).image (blockIdx a b))
    {U : Op (Site L) q} (hU : U ∈ unitary (Op (Site L) q))
    (hs : SupportedOn {x ∈ box a b N N | blockIdx a b x = β} U) :
    DepthOn {x ∈ box a b N N | blockIdx a b x = β} (blockDepth q) U := by
  obtain ⟨k, l⟩ := β
  obtain ⟨x, hx, hxβ⟩ := mem_image.mp hβ
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_box.mp hx
  rw [blockIdx_apply (hi.trans_le hN) (hj.trans_le hN), Prod.mk.injEq] at hxβ
  rw [block_eq_box hN] at hs ⊢
  refine (depthOn_of_supportedOn_box (by omega) (by omega) (by omega) (by omega) hU hs).mono_depth
    (synthDepth_mono (q := q) ?_)
  exact Nat.mul_le_mul (min_le_left 8 (N - 8 * k)) (min_le_left 8 (N - 8 * l))

/-- Additions within the blocks of a box have bounded depth. -/
theorem depthOn_shear_blocks (hN : N ≤ L) {T : Finset (Site L)}
    {f : Word (Site L) q → Site L → Fin q} (hT : T ⊆ box a b N N)
    (hf : ∀ s ∈ T, ∀ w w', (∀ y ∈ box a b N N, blockIdx a b y = blockIdx a b s → y ∉ T →
      w y = w' y) → f w s = f w' s) :
    DepthOn (box a b N N) (blockDepth q) (wordOp (shear T f) : Op (Site L) q) := by
  refine (depthOn_shear (B := (box a b N N).image (blockIdx a b))
    (R := fun β => {x ∈ box a b N N | blockIdx a b x = β}) (d := blockDepth q) ?_ ?_ ?_ ?_).mono_region
    (biUnion_subset.mpr fun β _ => filter_subset _ _)
  · intro β _ γ _ hne
    exact disjoint_left.mpr fun x hx hx' => hne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2)
  · exact fun β hβ U hU hs => depthOn_block hN hβ hU hs
  · intro x hx
    exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ (hT hx), mem_filter.mpr ⟨hT hx, rfl⟩⟩
  · intro β _ s hs hsβ w w' h
    refine hf s hs w w' fun y hy hys hyT => h y (mem_filter.mpr ⟨hy, ?_⟩) hyT
    rw [hys, (mem_filter.mp hsβ).2]

end Blocks

/-! ### One site per block, and gathering these sites in a smaller box -/

section Gather
variable {L q : ℕ} {a b : ZMod L} {N M : ℕ} {S : Finset (Site L)} {s t : Site L}

/-- A site of `S` in the block of `s`. The choice depends only on the block. -/
def rep (a b : ZMod L) (S : Finset (Site L)) (s : Site L) : Site L :=
  Function.invFunOn (blockIdx a b) S (blockIdx a b s)

/-- One site of `S` in every block that meets `S`. -/
def reps (a b : ZMod L) (S : Finset (Site L)) : Finset (Site L) := S.image (rep a b S)

theorem rep_mem (hs : s ∈ S) : rep a b S s ∈ S := Function.invFunOn_mem ⟨s, hs, rfl⟩

theorem blockIdx_rep (hs : s ∈ S) : blockIdx a b (rep a b S s) = blockIdx a b s :=
  Function.invFunOn_eq (f := blockIdx a b) (s := (S : Set (Site L))) ⟨s, hs, rfl⟩

theorem rep_mem_reps (hs : s ∈ S) : rep a b S s ∈ reps a b S := mem_image_of_mem _ hs

theorem reps_subset : reps a b S ⊆ S := image_subset_iff.mpr fun _ hs => rep_mem hs

theorem card_reps_le (hN : N ≤ L) (hS : S ⊆ box a b N N) :
    #(reps a b S) + 1 ≤ (N / 8 + 2) * (N / 8 + 2) := by
  have h₁ : #(reps a b S) ≤ #(S.image (blockIdx a b)) := by
    have : reps a b S = (S.image (blockIdx a b)).image
        (Function.invFunOn (blockIdx a b) (S : Set (Site L))) := by
      rw [image_image]
      rfl
    rw [this]
    exact card_image_le
  have h₂ : S.image (blockIdx a b) ⊆ range (N / 8 + 1) ×ˢ range (N / 8 + 1) := by
    intro β hβ
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hβ
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_box.mp (hS hx)
    rw [blockIdx_apply (hi.trans_le hN) (hj.trans_le hN), mem_product, mem_range, mem_range]
    dsimp only
    omega
  have h₃ := card_le_card h₂
  rw [card_product, card_range] at h₃
  generalize N / 8 = n at h₃ ⊢
  have h₄ : (n + 2) * (n + 2) = (n + 1) * (n + 1) + 2 * n + 3 := by ring
  omega

/-- A box is contained in a larger box with the same corner. -/
theorem box_subset (hM : M ≤ N) : box a b M M ⊆ box a b N N := fun x hx => by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_box.mp hx
  exact mem_box.mpr ⟨i, by omega, j, by omega, rfl⟩

/-- A set of at most `M²` sites of a box can be moved into the box of side `M` at the same corner. -/
theorem exists_gather (hN : N ≤ L) (hM : M ≤ N) {Y : Finset (Site L)} (hY : Y ⊆ box a b N N)
    (hc : #Y ≤ M * M) : ∃ π : Equiv.Perm (Site L), (∀ x, x ∉ box a b N N → π x = x) ∧
      ∀ y ∈ Y, π y ∈ box a b M M := by
  classical
  obtain ⟨e⟩ : Nonempty ({y // y ∈ Y} ↪ {x // x ∈ box a b M M}) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_coe, card_box (hM.trans hN) (hM.trans hN)]
      exact hc)
  let f : {x // x ∈ box a b N N} → Site L := fun x =>
    if h : (x : Site L) ∈ Y then (e ⟨x, h⟩ : Site L) else x
  have hf (x : {x // x ∈ box a b N N}) (h : (x : Site L) ∈ Y) : f x = e ⟨x, h⟩ := dif_pos h
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := box a b N N)
    (s := ({x | (x : Site L) ∈ Y} : Finset {x // x ∈ box a b N N})) (f := f)
    (Fintype.card_coe _) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rw [hf y (mem_filter.mp hy).2]
      exact box_subset hM (e _).2) (fun x hx y hy hxy => by
      have hx' := (mem_filter.mp (mem_coe.mp hx)).2
      have hy' := (mem_filter.mp (mem_coe.mp hy)).2
      rw [hf x hx', hf y hy'] at hxy
      have := e.injective (Subtype.ext hxy)
      exact Subtype.ext (congrArg (fun z : {y // y ∈ Y} => (z : Site L)) this))
  refine ⟨Equiv.Perm.ofSubtype g, fun x hx => Equiv.Perm.ofSubtype_apply_of_not_mem g hx,
    fun y hy => ?_⟩
  rw [Equiv.Perm.ofSubtype_apply_of_mem g (hY hy), hg ⟨y, hY hy⟩ (by simpa using hy), hf _ hy]
  exact (e _).2

/-- Undo a permutation of the sites of a box. -/
theorem of_permOp_conj [NeZero L] (hN : N ≤ L) {π : Equiv.Perm (Site L)}
    (hπ : ∀ x, x ∉ box a b N N → π x = x) {d : ℕ} {U : Op (Site L) q}
    (h : DepthOn (box a b N N) d (permOp π * U * (permOp π)ᴴ)) :
    DepthOn (box a b N N) (d + 8 * N) U := by
  have hp := depthOn_permOp_box (q := q) hN hN hπ
  have hu := Unitary.mem_iff.mp (permOp_unitary (q := q) π)
  rw [star_eq_conjTranspose] at hu
  have e : U = (permOp π)ᴴ * (permOp π * U * (permOp π)ᴴ) * permOp π := by
    simp only [Matrix.mul_assoc]
    rw [hu.1, Matrix.mul_one, ← Matrix.mul_assoc, hu.1, Matrix.one_mul]
  rw [e]
  exact ((hp.conjTranspose.mul h).mul hp).mono_depth (by omega)

end Gather

/-! ### Gates controlled by a predicate -/

section Predicate
open Synth

/-- `if_congr` for arbitrary decidability instances. -/
theorem ite_congr' {α : Type*} {b c : Prop} {i₁ : Decidable b} {i₂ : Decidable c} {x y u v : α}
    (h : b ↔ c) (h₁ : x = u) (h₂ : y = v) : @ite α b i₁ x y = @ite α c i₂ u v := by
  subst h₁ h₂
  exact if_congr h rfl rfl

variable {V : Type*} [DecidableEq V] {q : ℕ} [NeZero q]

/-- Extend a word on the sites other than `x` by the letter zero at `x`. -/
def fill (x : V) (r : Word {y // y ≠ x} q) : Word V q :=
  fun y => if h : y ≠ x then r ⟨y, h⟩ else 0

variable {x : V}

theorem fill_restrict (w : Word V q) :
    fill x (fun y : {y // y ≠ x} => w y) = Function.update w x 0 := by
  funext y
  by_cases h : y = x
  · subst h; simp [fill]
  · simp [fill, h]

omit [NeZero q] in
theorem agreeOff_singleton {u v : Word V q} :
    AgreeOff {x} u v ↔ Function.update u x (v x) = v := by
  constructor
  · intro h
    funext y
    by_cases hy : y = x
    · subst hy; simp
    · rw [Function.update_of_ne hy, h y (by simpa using hy)]
  · intro h y hy
    rw [← h, Function.update_of_ne (by simpa using hy)]

variable [Fintype V]

open Classical in
/-- The matrix `M` at the site `x` if the word satisfies `P` after its letter at `x` is replaced by
zero, and the identity otherwise. -/
def pctl (x : V) (P : Word V q → Prop) (M : Matrix (Fin q) (Fin q) ℂ) : Op V q :=
  mux x fun r => if P (fill x r) then M else 1

variable {S H : Finset V} {c : Word V q} {M : Matrix (Fin q) (Fin q) ℂ} {P Q : Word V q → Prop}

theorem ctl_eq_pctl (hx : x ∉ S) :
    ctl x S c M = pctl x (fun w => ∀ y ∈ S, w y = c y) M := by
  classical
  rw [ctl, pctl]
  congr 1
  funext r
  refine ite_congr' ⟨fun h y hy => ?_, fun h y hy => ?_⟩ rfl rfl
  · have hyx : y ≠ x := fun e => hx (e ▸ hy)
    rw [fill, dif_pos hyx]
    exact h ⟨y, hyx⟩ hy
  · have := h y hy
    rwa [fill, dif_pos y.2] at this

theorem pctl_congr (h : ∀ w, P w ↔ Q w) : pctl x P M = pctl x Q M := by
  rw [show P = Q from funext fun w => propext (h w)]

/-- The commutator of two controlled gates is controlled by both conditions. -/
theorem pctl_commutator {g : ℝ → Matrix (Fin q) (Fin q) ℂ} {B : Matrix (Fin q) (Fin q) ℂ}
    (h : Flow g B) (t : ℝ) :
    pctl x P (g (t / 2)) * pctl x Q B * (pctl x P (g (t / 2)))ᴴ * (pctl x Q B)ᴴ =
      pctl x (fun w => P w ∧ Q w) (g t) := by
  classical
  rw [pctl, pctl, pctl, mux_star, mux_star, mux_mul, mux_mul, mux_mul]
  congr 1
  funext r
  by_cases h₁ : P (fill x r) <;> by_cases h₂ : Q (fill x r)
  · rw [if_pos h₁, if_pos h₂, if_pos ⟨h₁, h₂⟩, h.star, h.commutator]
  · rw [if_pos h₁, if_neg h₂, if_neg fun h => h₂ h.2, h.star, conjTranspose_one, Matrix.mul_one,
      Matrix.mul_one, h.cancel]
  · rw [if_neg h₁, if_pos h₂, if_neg fun h => h₁ h.1, conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, h.unit]
  · rw [if_neg h₁, if_neg h₂, if_neg fun h => h₁ h.1, conjTranspose_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.one_mul]

/-- Conjugation by a permutation of words that neither changes nor reads the letter at `x`. -/
theorem pctl_conj {σ : Equiv.Perm (Word V q)}
    (hσ : ∀ w l, σ (Function.update w x l) = Function.update (σ w) x l)
    (hP : ∀ w l, P (Function.update w x l) ↔ P w) :
    (wordOp σ)ᴴ * pctl x P M * wordOp σ = pctl x (fun w => P (σ w)) M := by
  classical
  have hσx (i : Word V q) : σ i x = i x := by
    have := congrFun (hσ i (i x)) x
    rwa [Function.update_eq_self, Function.update_self] at this
  have e : (wordOp σ : Op V q) = (wordOp σ⁻¹)ᴴ := by rw [wordOp_conjTranspose, inv_inv]
  have e' : (wordOp σ : Op V q)ᴴ = wordOp σ⁻¹ := wordOp_conjTranspose σ
  rw [e', e]
  ext i j
  rw [wordOp_conj_apply, inv_inv, pctl, pctl, mux_apply, mux_apply, hσx, hσx, fill_restrict,
    fill_restrict, hσ]
  refine ite_congr' ?_ (congrFun (congrFun (ite_congr' ?_ rfl rfl) _) _) rfl
  · rw [agreeOff_singleton, agreeOff_singleton, hσx, ← hσ, σ.injective.eq_iff]
  · rw [hP]

/-- Conjugation of a controlled gate by a permutation of the sites. -/
theorem permOp_conj_ctl (π : Equiv.Perm V) (hx : x ∉ S) :
    permOp π * ctl x S c M * (permOp π)ᴴ =
      ctl (π x) (S.map π.toEmbedding) (fun y => c (π.symm y)) M := by
  classical
  have hx' : π x ∉ S.map π.toEmbedding := by simpa using hx
  rw [ctl_eq_pctl hx, ctl_eq_pctl hx']
  ext i j
  rw [permOp_conj_apply, pctl, pctl, mux_apply, mux_apply, fill_restrict, fill_restrict]
  refine ite_congr' ?_ (congrFun (congrFun (ite_congr' ?_ rfl rfl) _) _) rfl
  · constructor
    · intro h y hy
      have := h (π.symm y) fun e => hy ?_
      · simpa using this
      · rw [mem_singleton] at e ⊢
        rw [← e, π.apply_symm_apply]
    · intro h y hy
      refine h (π y) fun e => hy ?_
      rw [mem_singleton] at e ⊢
      exact π.injective e
  · constructor
    · intro h y hy
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
      have hzx : z ≠ x := fun e => hx (e ▸ hz)
      have := h z hz
      rw [Function.update_of_ne hzx] at this
      rw [Equiv.coe_toEmbedding, Function.update_of_ne fun e => hzx (π.injective e),
        π.symm_apply_apply]
      exact this
    · intro h z hz
      have hzx : z ≠ x := fun e => hx (e ▸ hz)
      have := h (π z) (mem_map_of_mem _ hz)
      rw [Function.update_of_ne fun e => hzx (π.injective e), π.symm_apply_apply] at this
      rw [Function.update_of_ne hzx]
      exact this

/-- A controlled diagonal gate is diagonal. -/
theorem ctl_diagonal (hx : x ∉ S) (d : Fin q → ℂ) :
    ctl x S c (diagonal d) =
      diagonal fun i => if ∀ y ∈ S, i y = c y then d (i x) else 1 := by
  rw [ctl_eq_pctl hx, pctl]
  ext i j
  rw [mux_apply, fill_restrict, diagonal_apply]
  have h : (∀ y ∈ S, Function.update i x 0 y = c y) ↔ ∀ y ∈ S, i y = c y := by
    refine forall_congr' fun y => forall_congr' fun hy => ?_
    have hyx : y ≠ x := fun e => hx (e ▸ hy)
    rw [Function.update_of_ne hyx]
  by_cases hij : i = j
  · subst hij
    rw [if_pos (show AgreeOff {x} i i from fun _ _ => rfl), if_pos rfl]
    by_cases hS : ∀ y ∈ S, i y = c y
    · rw [if_pos (h.mpr hS), if_pos hS, diagonal_apply_eq]
    · rw [if_neg (mt h.mp hS), if_neg hS, one_apply_eq]
  · rw [if_neg hij]
    by_cases ho : AgreeOff {x} i j
    · have hxx : i x ≠ j x := fun e => hij (funext fun y => by
        by_cases hy : y = x
        · rw [hy, e]
        · exact ho y (by simpa using hy))
      rw [if_pos ho]
      split_ifs
      · rw [diagonal_apply_ne _ hxx]
      · rw [one_apply_ne hxx]
    · rw [if_neg ho]

/-- Add one to the letter at each site `h` of `H` if the letters at the sites of `S \ H` that `ρ`
assigns to `h` are those of `c`. -/
def flags (S H : Finset V) (ρ : V → V) (c : Word V q) : Equiv.Perm (Word V q) :=
  shear H fun w h => if ∀ y ∈ S, y ∉ H → ρ y = h → w y = c y then 1 else 0

/-- **Splitting the controls.** The letters on `S` are those of `c` if and only if this holds on `H`
and `flags` raises all letters on `H`. So the gate controlled by `S` is a commutator of two gates that
are controlled by `H`. -/
theorem ctl_split (hq : (1 : Fin q) ≠ 0) (hx : x ∉ S) (hH : H ⊆ S) {ρ : V → V}
    (hρ : ∀ s ∈ S, ρ s ∈ H) {g : ℝ → Matrix (Fin q) (Fin q) ℂ} {B : Matrix (Fin q) (Fin q) ℂ}
    (h : Flow g B) (t : ℝ) :
    ctl x S c (g t) =
      (wordOp (flags S H ρ c))ᴴ * ctl x H (c + 1) (g (t / 2)) * wordOp (flags S H ρ c) *
        ctl x H c B *
        ((wordOp (flags S H ρ c))ᴴ * ctl x H (c + 1) (g (t / 2)) * wordOp (flags S H ρ c))ᴴ *
        (ctl x H c B)ᴴ := by
  have hxH : x ∉ H := fun h => hx (hH h)
  have hupd (w : Word V q) (l : Fin q) :
      flags S H ρ c (Function.update w x l) = Function.update (flags S H ρ c w) x l := by
    funext s
    by_cases hsx : s = x
    · subst hsx
      rw [Function.update_self, flags, shear_of_notMem hxH, Function.update_self]
    · rw [Function.update_of_ne hsx, flags, shear_apply, shear_apply, Function.update_of_ne hsx]
      have : (∀ y ∈ S, y ∉ H → ρ y = s → zeroOn H (Function.update w x l) y = c y) ↔
          ∀ y ∈ S, y ∉ H → ρ y = s → zeroOn H w y = c y := by
        refine forall_congr' fun y => imp_congr_right fun hy => imp_congr_right fun hyH => ?_
        have hyx : y ≠ x := fun e => hx (e ▸ hy)
        rw [zeroOn_of_notMem hyH, zeroOn_of_notMem hyH, Function.update_of_ne hyx]
      simp only [this]
  rw [ctl_eq_pctl hx, ctl_eq_pctl hxH, ctl_eq_pctl hxH, pctl_conj hupd, pctl_commutator h]
  · refine pctl_congr fun w => ⟨fun hw => ⟨fun y hy => ?_, fun y hy => hw y (hH hy)⟩, ?_⟩
    · rw [flags, shear_of_mem hy, if_pos, hw y (hH hy)]
      · rfl
      · intro z hz hzH _
        rw [zeroOn_of_notMem hzH, hw z hz]
    · rintro ⟨h₁, h₂⟩ y hy
      by_cases hyH : y ∈ H
      · exact h₂ y hyH
      · have h₃ := h₁ (ρ y) (hρ y hy)
        rw [flags, shear_of_mem (hρ y hy), h₂ _ (hρ y hy)] at h₃
        have h₄ := add_left_cancel h₃
        split_ifs at h₄ with h₅
        · have := h₅ y hy hyH rfl
          rwa [zeroOn_of_notMem hyH] at this
        · exact absurd h₄.symm hq
  · intro w l
    refine forall_congr' fun y => imp_congr_right fun hy => ?_
    have hyx : y ≠ x := fun e => hxH (e ▸ hy)
    rw [Function.update_of_ne hyx]

end Predicate

/-! ### Controlled gates in linear depth -/

section Controls
open Synth

/-- The quarter rotation inverts the relative phase. -/
theorem turn_flow_rot : Flow turn (rot (Real.pi / 2)) where
  add := turn_flow.add
  zero := turn_flow.zero
  star := turn_flow.star
  unit := by rw [rot_flow.star, rot_flow.cancel]
  flip t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turn, rot, Matrix.mul_apply, Fin.sum_univ_two]

/-- The relative phase `diag(i, -i)` inverts the rotation. -/
theorem rot_flow_turn : Flow rot (turn (Real.pi / 2)) where
  add := rot_flow.add
  zero := rot_flow.zero
  star := rot_flow.star
  unit := by rw [turn_flow.star, turn_flow.cancel]
  flip t := by
    have h₁ : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp
    have h₂ : Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -Complex.I := by
      rw [Complex.exp_neg, h₁, Complex.inv_I]
    rw [turn, h₁, h₂]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, ← mul_assoc]

variable {q : ℕ} {u v : Fin q}

/-- A relative phase or a real rotation of the letters `u` and `v`. -/
def duo (k : Bool) (u v : Fin q) (t : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  two u v (cond k (turn t) (rot t))

theorem duo_flow (huv : u ≠ v) (k : Bool) :
    Flow (duo k u v) (duo (!k) u v (Real.pi / 2)) := by
  cases k
  · exact rot_flow_turn.two huv
  · exact turn_flow_rot.two huv

theorem duo_unit (huv : u ≠ v) (k : Bool) (t : ℝ) : duo k u v t * (duo k u v t)ᴴ = 1 := by
  rw [(duo_flow huv k).star, (duo_flow huv k).cancel]

/-- The constant in the depth of a controlled gate. -/
def ctlConst (q : ℕ) : ℕ := synthDepth q 1024 + (128 + 16 * blockDepth q)

/-- One step of the recursion for the depth. -/
theorem step_bound {K N D : ℕ} (hN : 32 ≤ N) (hK : 128 + 16 * D ≤ K) :
    4 * (K * (N / 8 + 2)) + 32 * N + 4 * D ≤ K * N := by
  have h₁ : 8 * (N / 8 + 2) ≤ N + 16 := by omega
  generalize N / 8 + 2 = M at h₁ ⊢
  have h₂ : K * (8 * M) ≤ K * (N + 16) := Nat.mul_le_mul_left K h₁
  have h₃ : K * 32 ≤ K * N := Nat.mul_le_mul_left K hN
  have h₄ : (128 + 16 * D) * N ≤ K * N := Nat.mul_le_mul_right N hK
  have h₅ : D * 1 ≤ D * N := Nat.mul_le_mul_left D (by omega)
  nlinarith

variable [NeZero q]

theorem one_ne_zero_letter (hq : 2 ≤ q) : (1 : Fin q) ≠ 0 := by
  intro e
  have h := congrArg Fin.val e
  have h₀ : ((0 : Fin q) : ℕ) = 0 := by simp
  rw [Fin.val_one', h₀, Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- Small boxes are covered by exact synthesis. -/
theorem base_bound {N K : ℕ} (hN : N < 32) (h1 : 1 ≤ N) (hK : synthDepth q 1024 ≤ K) :
    synthDepth q (N * N) ≤ K * N := by
  have h : N * N ≤ 1024 := Nat.mul_le_mul hN.le hN.le
  calc synthDepth q (N * N) ≤ synthDepth q 1024 := synthDepth_mono h
    _ ≤ K * 1 := by rwa [mul_one]
    _ ≤ K * N := Nat.mul_le_mul_left K h1

variable {L : ℕ} [NeZero L] {a b : ZMod L}

/-- A relative phase or a rotation at one site of a box of side `N`, controlled by any set of other
sites of the box, has depth `O(N)` inside the box. No free site is needed. -/
theorem depthOn_ctl_duo (hq : 2 ≤ q) (N : ℕ) (h1 : 1 ≤ N) (hN : N ≤ L) (k : Bool) (huv : u ≠ v)
    (t : ℝ) {x : Site L} (hx : x ∈ box a b N N) {S : Finset (Site L)} (hS : S ⊆ box a b N N)
    (hxS : x ∉ S) (c : Word (Site L) q) :
    DepthOn (box a b N N) (ctlConst q * N) (ctl x S c (duo k u v t)) := by
  induction N using Nat.strong_induction_on generalizing k t x S c with
  | h N ih =>
    by_cases hs : N < 32
    · exact (depthOn_of_supportedOn_box hN hN h1 h1 (ctl_unitary (duo_unit huv k t))
        (CircAux.mono ctl_supportedOn (insert_subset hx hS))).mono_depth
          (base_bound (q := q) hs h1 (Nat.le_add_right _ _))
    · have hM : N / 8 + 2 ≤ N := by omega
      let H := reps a b S
      have hHS : H ⊆ S := reps_subset
      have hxH : x ∉ H := fun h => hxS (hHS h)
      have hcard : #(insert x H) ≤ (N / 8 + 2) * (N / 8 + 2) :=
        (card_insert_le _ _).trans (card_reps_le hN hS)
      obtain ⟨π, hπ, hπH⟩ := exists_gather hN hM (insert_subset hx (hHS.trans hS)) hcard
      -- gates controlled by the chosen sites are gathered in a smaller box
      have small (k : Bool) (t : ℝ) (c : Word (Site L) q) : DepthOn (box a b N N)
          (ctlConst q * (N / 8 + 2) + 8 * N) (ctl x H c (duo k u v t)) := by
        refine of_permOp_conj hN hπ ?_
        rw [permOp_conj_ctl π hxH]
        refine (ih (N / 8 + 2) (by omega) (by omega) (by omega) k t
          (hπH x (mem_insert_self _ _)) ?_ ?_ _).mono_region (box_subset hM)
        · intro y hy
          obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
          exact hπH z (mem_insert_of_mem hz)
        · simpa using hxH
      have hG : DepthOn (box a b N N) (blockDepth q)
          (wordOp (flags S H (rep a b S) c) : Op (Site L) q) := by
        refine depthOn_shear_blocks hN (hHS.trans hS) fun h _ w w' hw => ?_
        refine ite_congr' ?_ rfl rfl
        refine forall_congr' fun y => forall_congr' fun hy => forall_congr' fun hyH =>
          forall_congr' fun hyh => ?_
        rw [hw y (hS hy) (by rw [← hyh, blockIdx_rep hy]) hyH]
      rw [ctl_split (one_ne_zero_letter hq) hxS hHS (fun s hs => rep_mem_reps hs) (duo_flow huv k)]
      have h₁ := (hG.conjTranspose.mul (small k (t / 2) (c + 1))).mul hG
      have h₂ := small (!k) (Real.pi / 2) c
      refine (((h₁.mul h₂).mul h₁.conjTranspose).mul h₂.conjTranspose).mono_depth ?_
      have := step_bound (K := ctlConst q) (D := blockDepth q) (N := N) (by omega)
        (Nat.le_add_left _ _)
      omega

end Controls

/-! ### Broadcast of one letter -/

section Broadcast
variable {V : Type*} [DecidableEq V] {q : ℕ} [NeZero q] {x : V} {v v' : Word V q}

theorem broadcast_self (w : Word V q) : broadcast x v w x = w x := if_pos rfl

theorem broadcast_of_ne (w : Word V q) {s : V} (h : s ≠ x) :
    broadcast x v w s = w s + w x * v s := if_neg h

theorem broadcast_of_zero (w : Word V q) {s : V} (h : v s = 0) : broadcast x v w s = w s := by
  by_cases hs : s = x
  · rw [hs, broadcast_self]
  · rw [broadcast_of_ne w hs, h, mul_zero, add_zero]

theorem broadcast_mul : broadcast x v * broadcast x v' = broadcast x (v + v') := by
  ext1 w
  funext s
  rw [Equiv.Perm.mul_apply]
  by_cases hs : s = x
  · rw [hs, broadcast_self, broadcast_self, broadcast_self]
  · rw [broadcast_of_ne _ hs, broadcast_of_ne _ hs, broadcast_of_ne _ hs, broadcast_self,
      Pi.add_apply, mul_add, add_assoc, add_comm (w x * v' s)]

theorem permOp_conj_broadcast [Fintype V] (π : Equiv.Perm V) :
    permOp π * wordOp (broadcast x v) * (permOp π)ᴴ =
      (wordOp (broadcast (π x) fun y => v (π.symm y)) : Op V q) := by
  refine permOp_conj_wordOp π fun w => funext fun s => ?_
  rw [Function.comp_apply]
  by_cases hs : s = x
  · rw [hs, broadcast_self, broadcast_self, Function.comp_apply]
  · rw [broadcast_of_ne _ hs, broadcast_of_ne _ fun e => hs (π.injective e), π.symm_apply_apply,
      Function.comp_apply, Function.comp_apply]

end Broadcast

end WordPhase

section Broadcast
open WordPhase
variable {q L : ℕ} [NeZero q] [NeZero L] {a b : ZMod L}

/-- **Broadcast.** Adding prescribed multiples of the letter at one site to all other letters of a box
of side `N` has depth `O(N)` inside the box. All sites of the box may be occupied. -/
theorem depthOn_broadcast (N : ℕ) (h1 : 1 ≤ N) (hN : N ≤ L) {x : Site L} (hx : x ∈ box a b N N)
    {v : Word (Site L) q} (hv : ∀ s, s ∉ box a b N N → v s = 0) :
    DepthOn (box a b N N) (ctlConst q * N) (wordOp (broadcast x v) : Op (Site L) q) := by
  induction N using Nat.strong_induction_on generalizing x v with
  | h N ih =>
    by_cases hs : N < 32
    · refine (depthOn_of_supportedOn_box hN hN h1 h1 (wordOp_unitary _)
        (wordOp_supportedOn (fun w s hs => broadcast_of_zero w (hv s hs)) ?_)).mono_depth
          (base_bound (q := q) hs h1 (Nat.le_add_right _ _))
      intro w w' h s hs
      by_cases hsx : s = x
      · rw [hsx, broadcast_self, broadcast_self, h x hx]
      · rw [broadcast_of_ne _ hsx, broadcast_of_ne _ hsx, h s hs, h x hx]
    · have hM : N / 8 + 2 ≤ N := by omega
      let S := (box a b N N).erase x
      let H := reps a b S
      let ρ := rep a b S
      have hS : S ⊆ box a b N N := erase_subset _ _
      have hHS : H ⊆ S := reps_subset
      have hxS : x ∉ S := notMem_erase _ _
      have hxH : x ∉ H := fun h => hxS (hHS h)
      have hρ {s : Site L} (hs : s ∈ S) : ρ s ∈ H := rep_mem_reps hs
      have hcard : #(insert x H) ≤ (N / 8 + 2) * (N / 8 + 2) :=
        (card_insert_le _ _).trans (card_reps_le hN hS)
      obtain ⟨π, hπ, hπH⟩ := exists_gather hN hM (insert_subset hx (hHS.trans hS)) hcard
      -- a broadcast to the chosen sites is gathered in a smaller box
      have small (u : Word (Site L) q) (hu : ∀ s, s ∉ H → u s = 0) : DepthOn (box a b N N)
          (ctlConst q * (N / 8 + 2) + 8 * N) (wordOp (broadcast x u) : Op (Site L) q) := by
        refine of_permOp_conj hN hπ ?_
        rw [permOp_conj_broadcast]
        refine (ih (N / 8 + 2) (by omega) (by omega) (by omega)
          (hπH x (mem_insert_self _ _)) fun y hy => hu _ fun h => hy ?_).mono_region (box_subset hM)
        have := hπH _ (mem_insert_of_mem h)
        rwa [π.apply_symm_apply] at this
      -- distribute the letters at the chosen sites inside the blocks
      let A : Equiv.Perm (Word (Site L) q) := shear (S \ H) fun w s => w (ρ s) * v s
      have hA : DepthOn (box a b N N) (blockDepth q) (wordOp A : Op (Site L) q) := by
        refine depthOn_shear_blocks hN (sdiff_subset.trans hS) fun s hs w w' hw => ?_
        have hs' := (mem_sdiff.mp hs).1
        change w (ρ s) * v s = w' (ρ s) * v s
        rw [hw (ρ s) (hS (hHS (hρ hs'))) (blockIdx_rep hs') fun h => (mem_sdiff.mp h).2 (hρ hs')]
      let e : Word (Site L) q := fun s => if s ∈ H then 1 else 0
      let u : Word (Site L) q := fun s => if s ∈ H then v s - 1 else 0
      let v' : Word (Site L) q := fun s => if s ∈ H then 1 else v s
      have h₁ : A * broadcast x e = broadcast x v' * A := by
        have hAx (w : Word (Site L) q) : A w x = w x :=
          shear_of_notMem fun h => hxS (mem_sdiff.mp h).1
        ext1 w
        funext s
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        by_cases hsx : s = x
        · rw [hsx, broadcast_self, hAx, hAx, broadcast_self]
        · rw [broadcast_of_ne _ hsx, hAx]
          by_cases hsT : s ∈ S \ H
          · obtain ⟨hsS, hsH⟩ := mem_sdiff.mp hsT
            have hr : ρ s ∉ S \ H := fun h => (mem_sdiff.mp h).2 (hρ hsS)
            have hrx : ρ s ≠ x := fun h => hxH (h ▸ hρ hsS)
            have e₁ : e s = 0 := if_neg hsH
            have e₂ : e (ρ s) = 1 := if_pos (hρ hsS)
            have e₃ : v' s = v s := if_neg hsH
            simp only [A]
            rw [shear_of_mem hsT, shear_of_mem hsT, zeroOn_of_notMem hr, zeroOn_of_notMem hr,
              broadcast_of_ne _ hsx, broadcast_of_ne _ hrx, e₁, e₂, e₃, mul_zero, add_zero, mul_one,
              add_mul, add_assoc]
          · have e₄ : e s = v' s := by
              by_cases hsH : s ∈ H
              · simp [e, v', hsH]
              · have : s ∉ box a b N N := fun h =>
                  hsT (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hsx, h⟩, hsH⟩)
                simp [e, v', hsH, hv s this]
            simp only [A]
            rw [shear_of_notMem hsT, shear_of_notMem hsT, broadcast_of_ne _ hsx, e₄]
      have h₂ : broadcast x v = A * broadcast x e * A⁻¹ * broadcast x u := by
        have hsum : v' + u = v := by
          funext s
          by_cases hsH : s ∈ H <;> simp [v', u, hsH]
        rw [h₁, mul_inv_cancel_right, broadcast_mul, hsum]
      rw [h₂, wordOp_mul, wordOp_mul, wordOp_mul, ← wordOp_conjTranspose]
      refine (((hA.mul (small e fun s hs => if_neg hs)).mul hA.conjTranspose).mul
        (small u fun s hs => if_neg hs)).mono_depth ?_
      have := step_bound (K := ctlConst q) (D := blockDepth q) (N := N) (by omega)
        (Nat.le_add_left _ _)
      omega

end Broadcast

/-! ### Controlled special unitaries -/

namespace WordPhase

section Algebra
open Synth
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {x : V} {S : Finset V} {c : Word V q}

theorem ctl_one : ctl x S c 1 = (1 : Op V q) := by
  rw [ctl, ← mux_one x]
  congr 1
  funext r
  rw [ite_self]

theorem ctl_mul (A B : Matrix (Fin q) (Fin q) ℂ) :
    ctl x S c (A * B) = ctl x S c A * ctl x S c B := by
  rw [ctl, ctl, ctl, mux_mul]
  congr 1
  funext r
  split_ifs
  · rfl
  · rw [Matrix.one_mul]

theorem ctl_list_prod (l : List (Matrix (Fin q) (Fin q) ℂ)) :
    ctl x S c l.prod = (l.map (ctl x S c)).prod := by
  induction l with
  | nil => rw [List.prod_nil, ctl_one, List.map_nil, List.prod_nil]
  | cons A l ih => rw [List.prod_cons, ctl_mul, ih, List.map_cons, List.prod_cons]

/-- A change of basis at the target needs no control. -/
theorem ctl_conj {F : Matrix (Fin q) (Fin q) ℂ} (hF : F * Fᴴ = 1) (D : Matrix (Fin q) (Fin q) ℂ) :
    ctl x S c (F * D * Fᴴ) = ctl x ∅ c F * ctl x S c D * (ctl x ∅ c F)ᴴ := by
  rw [ctl_star, ctl, ctl, ctl, ctl, mux_mul, mux_mul]
  congr 1
  funext r
  rw [if_pos fun _ h => absurd h (notMem_empty _), if_pos fun _ h => absurd h (notMem_empty _)]
  split_ifs
  · rfl
  · rw [Matrix.mul_one, hF]

theorem det_two {i j : Fin q} (hij : i ≠ j) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (two i j g).det = g.det := by
  rw [two, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_assoc, cols_isometry hij,
    Matrix.mul_one, add_sub_cancel]

theorem isTwo_det {s : Finset (Fin q)} {A : Matrix (Fin q) (Fin q) ℂ} (h : IsTwo s A) :
    A.det = 1 := by
  obtain ⟨i, -, j, -, hij, t, rfl | rfl⟩ := h
  · rw [det_two hij, turn, det_fin_two_of, mul_zero, sub_zero, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero]
  · rw [det_two hij, rot, det_fin_two_of]
    have := Complex.cos_sq_add_sin_sq (t : ℂ)
    push_cast
    linear_combination this

theorem twoProd_det {s : Finset (Fin q)} {n : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}
    (h : TwoProd s n A) : A.det = 1 := by
  obtain ⟨l, -, hl, rfl⟩ := h
  induction l with
  | nil => rw [List.prod_nil, det_one]
  | cons A l ih =>
    rw [List.prod_cons, det_mul, isTwo_det (hl A (by simp)), one_mul]
    exact ih fun B hB => hl B (by simp [hB])

/-- A scalar matrix of determinant one is a product of relative phases. -/
theorem twoProd_scalar [NeZero q] {ζ : ℂ} (hζ : ζ ^ q = 1) :
    TwoProd univ q (diagonal fun _ => ζ : Matrix (Fin q) (Fin q) ℂ) := by
  have hq := NeZero.pos q
  have h0 : ζ ≠ 0 := fun e => by
    rw [e, zero_pow hq.ne'] at hζ
    exact zero_ne_one hζ
  have h1 : ‖ζ‖ = 1 := by
    have := congrArg norm hζ
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hq.ne').mp this
  have e : Complex.exp (ζ.arg * Complex.I) = ζ := by
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [h1, Complex.ofReal_one, one_mul] at this
  have hc : #((univ : Finset (Fin q)).erase 0) = q - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have h := exists_star_phase (s := (univ : Finset (Fin q)).erase 0) (notMem_erase 0 univ) (-ζ.arg)
  convert h.mono subset_rfl (show _ ≤ q by omega) using 2
  funext k
  have e' : Complex.exp (((-ζ.arg : ℝ) : ℂ) * Complex.I) = ζ⁻¹ := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, e]
  rw [Complex.exp_neg, e', inv_inv, hc]
  by_cases hk : k = 0
  · rw [if_pos hk, inv_pow, eq_comm, inv_eq_iff_eq_inv, ← mul_eq_one_iff_eq_inv₀ h0, ← pow_succ,
      Nat.sub_add_cancel hq, hζ]
  · rw [if_neg hk, if_pos (mem_erase.mpr ⟨hk, mem_univ k⟩)]

/-- A unitary matrix of determinant one is a product of relative phases and real rotations. -/
theorem twoProd_of_det [NeZero q] {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : A ∈ unitary (Matrix (Fin q) (Fin q) ℂ)) (hd : A.det = 1) :
    TwoProd univ (q + 3 * q ^ 2) A := by
  obtain ⟨z, hz, h⟩ := exists_twoProd hA
  have hzq : z ^ q = 1 := by
    have := twoProd_det h
    rwa [det_smul, hd, mul_one, Fintype.card_fin] at this
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  have h' := twoProd_scalar (q := q) (ζ := z⁻¹) (by rw [inv_pow, hzq, inv_one])
  have e : A = diagonal (fun _ => z⁻¹) * (z • A) := by
    rw [← smul_one_eq_diagonal, smul_mul_smul_comm, inv_mul_cancel₀ hz0, one_mul, one_smul]
  rw [e]
  have := h'.mul h
  rwa [Fintype.card_fin] at this

end Algebra

end WordPhase

section Special
open Synth WordPhase
variable {q L : ℕ} [NeZero q] [NeZero L] {a b : ZMod L} {N : ℕ} {x : Site L}
  {S : Finset (Site L)}

theorem WordPhase.depthOn_ctl_twoProd (hq : 2 ≤ q) (h1 : 1 ≤ N) (hN : N ≤ L)
    (hx : x ∈ box a b N N) (hS : S ⊆ box a b N N) (hxS : x ∉ S) (c : Word (Site L) q) {n : ℕ}
    {A : Matrix (Fin q) (Fin q) ℂ} (hA : TwoProd univ n A) :
    DepthOn (box a b N N) (n * (ctlConst q * N)) (ctl x S c A) := by
  obtain ⟨l, hl, hA, rfl⟩ := hA
  rw [ctl_list_prod]
  refine (DepthOn.list_prod (d := ctlConst q * N) fun U hU => ?_).mono_depth ?_
  · obtain ⟨A, hAl, rfl⟩ := List.mem_map.mp hU
    obtain ⟨i, -, j, -, hij, t, rfl | rfl⟩ := hA A hAl
    · exact depthOn_ctl_duo hq N h1 hN true hij t hx hS hxS c
    · exact depthOn_ctl_duo hq N h1 hN false hij t hx hS hxS c
  · rw [List.length_map]
    exact Nat.mul_le_mul_right _ hl

/-- **Controlled special unitaries.** A unitary of determinant one at one site of a box of side `N`,
controlled by the letters at any set of other sites of the box, has depth `O(N)` inside the box. -/
theorem depthOn_ctl_special (hq : 2 ≤ q) (h1 : 1 ≤ N) (hN : N ≤ L) (hx : x ∈ box a b N N)
    (hS : S ⊆ box a b N N) (hxS : x ∉ S) (c : Word (Site L) q) {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : A ∈ unitary (Matrix (Fin q) (Fin q) ℂ)) (hd : A.det = 1) :
    DepthOn (box a b N N) ((q + 3 * q ^ 2) * ctlConst q * N) (ctl x S c A) := by
  rw [mul_assoc]
  exact depthOn_ctl_twoProd hq h1 hN hx hS hxS c (twoProd_of_det hA hd)

end Special

/-! ### Lemma 42 -/

namespace WordPhase

section Fourier
variable {q : ℕ}

/-- The discrete Fourier transform of one spin. -/
def fourier (q : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  of fun k l => ((√(q : ℝ) : ℝ) : ℂ)⁻¹ * clockRoot q ^ (k * l : ℕ)

theorem fourier_mul_star : fourier q * (fourier q)ᴴ = 1 := by
  ext k l
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr fun h => (h ▸ k).elim0
  have hs : ((√(q : ℝ) : ℝ) : ℂ)⁻¹ * star ((√(q : ℝ) : ℝ) : ℂ)⁻¹ = (q : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
  calc (fourier q * (fourier q)ᴴ) k l
      = ∑ b : Fin q, (q : ℂ)⁻¹ *
          (clockRoot q ^ (b * k : ℕ) * star (clockRoot q ^ (b * l : ℕ))) := by
        rw [mul_apply]
        refine sum_congr rfl fun b _ => ?_
        rw [conjTranspose_apply, fourier, of_apply, of_apply, star_mul', mul_mul_mul_comm, hs,
          mul_comm (k : ℕ), mul_comm (l : ℕ)]
    _ = (1 : Matrix (Fin q) (Fin q) ℂ) k l := by
        rw [← mul_sum, sum_clockRoot, one_apply]
        split_ifs
        · exact inv_mul_cancel₀ hq
        · exact mul_zero _

variable [NeZero q]

theorem clockRoot_pow_self : clockRoot q ^ q = 1 :=
  (Complex.isPrimitiveRoot_exp q (NeZero.ne q)).pow_eq_one

/-- The Fourier transform diagonalizes the shifts, with eigenvalues that are `q`-th roots of one. -/
theorem siteShift_eq (a : Fin q) :
    siteShift a = fourier q * diagonal (fun l : Fin q => star (clockRoot q ^ (a * l : ℕ))) *
      (fourier q)ᴴ := by
  have key : siteShift a * fourier q =
      fourier q * diagonal fun l : Fin q => star (clockRoot q ^ (a * l : ℕ)) := by
    ext k l
    rw [mul_diagonal, mul_apply, Finset.sum_eq_single (k - a)]
    · have h₁ : clockRoot q ^ (k * l : ℕ) =
          clockRoot q ^ ((k - a : Fin q) * l : ℕ) * clockRoot q ^ (a * l : ℕ) := by
        have h : (k : ℕ) = ((k - a : Fin q) + a : ℕ) % q := by
          rw [← Fin.val_add, sub_add_cancel]
        rw [← pow_add, ← add_mul, pow_mul, pow_mul]
        congr 1
        rw [pow_eq_pow_mod ((k - a : Fin q) + a : ℕ) clockRoot_pow_self, ← h]
      rw [siteShift, of_apply, if_pos (sub_add_cancel k a).symm, one_mul, fourier, of_apply,
        of_apply, h₁, mul_assoc, mul_assoc, clockRoot_pow_mul_star, mul_one]
    · intro j _ hj
      rw [siteShift, of_apply, if_neg fun e => hj (by rw [e, add_sub_cancel_right]), zero_mul]
    · exact fun h => absurd (mem_univ _) h
  rw [← key, Matrix.mul_assoc, fourier_mul_star, Matrix.mul_one]

end Fourier

section AddIf
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {Z : Finset V}
  {c v v' : Word V q}

theorem addIf_of_mem (w : Word V q) {s : V} (hs : s ∈ Z) : addIf Z c v w s = w s :=
  if_neg fun h => h.1 hs

theorem addIf_of_notMem (w : Word V q) {s : V} (hs : s ∉ Z) :
    addIf Z c v w s = w s + if ∀ y ∈ Z, w y = c y then v s else 0 := by
  change (if s ∉ Z ∧ ∀ y ∈ Z, w y = c y then w s + v s else w s) = _
  rw [if_congr (and_iff_right hs) rfl rfl, add_ite, add_zero]

theorem addIf_congr (h : ∀ s, s ∉ Z → v s = v' s) : addIf Z c v = addIf Z c v' := by
  ext1 w
  funext s
  by_cases hs : s ∈ Z
  · rw [addIf_of_mem w hs, addIf_of_mem w hs]
  · rw [addIf_of_notMem w hs, addIf_of_notMem w hs, h s hs]

theorem addIf_mul : addIf Z c v * addIf Z c v' = addIf Z c (v + v') := by
  ext1 w
  funext s
  rw [Equiv.Perm.mul_apply]
  by_cases hs : s ∈ Z
  · rw [addIf_of_mem _ hs, addIf_of_mem _ hs, addIf_of_mem _ hs]
  · have h : (∀ y ∈ Z, addIf Z c v' w y = c y) ↔ ∀ y ∈ Z, w y = c y :=
      forall_congr' fun y => forall_congr' fun hy => by rw [addIf_of_mem w hy]
    rw [addIf_of_notMem _ hs, addIf_of_notMem _ hs, addIf_of_notMem _ hs, if_congr h rfl rfl,
      Pi.add_apply]
    split_ifs
    · rw [add_assoc, add_comm (v' s)]
    · rw [add_zero, add_zero]

end AddIf

end WordPhase

section Addition
open Synth WordPhase

/-- An addition at one site is a controlled shift. -/
theorem wordOp_addIf_single {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    {Z : Finset V} {c : Word V q} {x : V} (hx : x ∉ Z) (r : Fin q) :
    (wordOp (addIf Z c (Pi.single x r)) : Op V q) = ctl x Z c (siteShift r) := by
  classical
  ext i j
  rw [ctl_eq_pctl hx, pctl, mux_apply, fill_restrict, wordOp_apply]
  have h (i : Word V q) : (∀ y ∈ Z, Function.update i x 0 y = c y) ↔ ∀ y ∈ Z, i y = c y := by
    refine forall_congr' fun y => forall_congr' fun hy => ?_
    have hyx : y ≠ x := fun e => hx (e ▸ hy)
    rw [Function.update_of_ne hyx]
  have hne {s : V} (hs : s ≠ x) : addIf Z c (Pi.single x r) j s = j s := by
    by_cases hsZ : s ∈ Z
    · exact addIf_of_mem j hsZ
    · rw [addIf_of_notMem j hsZ, Pi.single_eq_of_ne hs, ite_self, add_zero]
  have hxx := addIf_of_notMem (c := c) (v := Pi.single x r) j hx
  rw [Pi.single_eq_same] at hxx
  by_cases ho : AgreeOff {x} i j
  · have hZ : (∀ y ∈ Z, i y = c y) ↔ ∀ y ∈ Z, j y = c y :=
      forall_congr' fun y => forall_congr' fun hy => by
        rw [ho y fun e => hx (mem_singleton.mp e ▸ hy)]
    have e : i = addIf Z c (Pi.single x r) j ↔ i x = addIf Z c (Pi.single x r) j x := by
      refine ⟨fun h => by rw [← h], fun h => funext fun s => ?_⟩
      by_cases hs : s = x
      · rw [hs, h]
      · rw [hne hs, ho s (by simpa using hs)]
    rw [if_pos ho, if_congr e rfl rfl, hxx]
    by_cases hc : ∀ y ∈ Z, j y = c y
    · rw [if_pos hc, if_pos ((h i).mpr (hZ.mpr hc)), siteShift, of_apply]
    · rw [if_neg hc, if_neg fun h' => hc (hZ.mp ((h i).mp h')), add_zero, one_apply]
  · rw [if_neg ho, if_neg]
    rintro rfl
    exact ho fun s hs => hne (by simpa using hs)

/-- The action of a controlled shift on basis words. All letters other than the one at `x` are
returned. -/
theorem ctl_siteShift_mulVec_single {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    {Z : Finset V} {x : V} (hx : x ∉ Z) (c w : Word V q) (r : Fin q) :
    (ctl x Z c (siteShift r) : Op V q) *ᵥ Pi.single w 1 =
      Pi.single (fun s => if s = x ∧ ∀ y ∈ Z, w y = c y then w s + r else w s) 1 := by
  rw [← wordOp_addIf_single hx, wordOp_mulVec_single]
  congr 1
  funext s
  rw [addIf_apply]
  by_cases hs : s = x
  · subst hs
    simp [hx]
  · simp [hs]

variable {q L : ℕ} [NeZero q] [NeZero L] {a b : ZMod L} {N : ℕ} {x y : Site L}
  {Z : Finset (Site L)}

/-- The constant in the depth of a controlled shift. -/
def WordPhase.shiftConst (q : ℕ) : ℕ := q * (q * ctlConst q) + 2

/-- **Addition controlled by a word.** The addition of a letter at one site `x`, controlled by the
letters on a set `Z`, has linear depth if the box contains one more site `y`. The letter at `y` is
arbitrary and is returned. For even `q` the shift by one has determinant `-1`. The site `y` turns it
into gates of determinant one. -/
theorem depthOn_ctl_shift (hq : 2 ≤ q) (h1 : 1 ≤ N) (hN : N ≤ L) (hx : x ∈ box a b N N)
    (hy : y ∈ box a b N N) (hxy : y ≠ x) (hZ : Z ⊆ box a b N N) (hxZ : x ∉ Z) (hyZ : y ∉ Z)
    (c : Word (Site L) q) (r : Fin q) :
    DepthOn (box a b N N) (shiftConst q * N) (ctl x Z c (siteShift r)) := by
  let d : Fin q → ℂ := fun l => star (clockRoot q ^ (r * l : ℕ))
  have hd (l : Fin q) : d l ^ q = 1 := by
    simp only [d]
    rw [← star_pow, ← pow_mul, mul_comm, pow_mul, clockRoot_pow_self, one_pow, star_one]
  have hyI : y ∉ insert x Z := by simp [hxy, hyZ]
  -- the diagonal gate acts on `y` by scalars of determinant one, one for each letter at `x`
  have key (A : Finset (Fin q)) : DepthOn (box a b N N) (#A * (q * (ctlConst q * N)))
      (diagonal fun i => if (∀ s ∈ Z, i s = c s) ∧ i x ∈ A then d (i x) else 1 :
        Op (Site L) q) := by
    induction A using Finset.induction_on with
    | empty =>
      convert DepthOn.one (box a b N N) _
      rw [← diagonal_one]
      congr 1
      funext i
      simp
    | insert l A hl ih =>
      have h := depthOn_ctl_twoProd hq h1 hN hy (insert_subset hx hZ) hyI (Function.update c x l)
        (twoProd_scalar (hd l))
      rw [ctl_diagonal hyI] at h
      convert (ih.mul h).mono_depth (show _ ≤ #(insert l A) * (q * (ctlConst q * N)) by
        rw [card_insert_of_notMem hl, add_mul, one_mul]) using 1
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      have e : (∀ s ∈ insert x Z, i s = Function.update c x l s) ↔
          i x = l ∧ ∀ s ∈ Z, i s = c s := by
        rw [forall_mem_insert, Function.update_self]
        refine and_congr_right fun _ => forall_congr' fun s => forall_congr' fun hs => ?_
        have hsx : s ≠ x := fun e => hxZ (e ▸ hs)
        rw [Function.update_of_ne hsx]
      rw [if_congr e rfl rfl]
      by_cases hc : ∀ s ∈ Z, i s = c s
      · by_cases hil : i x = l
        · rw [if_pos ⟨hc, by rw [hil]; exact mem_insert_self l A⟩, if_neg fun h => hl (hil ▸ h.2),
            if_pos ⟨hil, hc⟩, one_mul, hil]
        · rw [if_congr (and_congr_right fun _ => by rw [mem_insert, or_iff_right hil]) rfl rfl,
            if_neg (show ¬(i x = l ∧ ∀ s ∈ Z, i s = c s) from fun h => hil h.1), mul_one]
      · rw [if_neg fun h => hc h.1, if_neg fun h => hc h.1, if_neg fun h => hc h.2, one_mul]
  have hF : DepthOn (box a b N N) 1 (ctl x ∅ c (fourier q)) := by
    refine .gate (.inl ⟨x, rfl⟩) (singleton_subset_iff.mpr hx) ?_ (ctl_unitary fourier_mul_star)
    simpa using ctl_supportedOn (x := x) (S := ∅) (c := c) (M := fourier q)
  have hD := key univ
  rw [card_univ, Fintype.card_fin] at hD
  simp only [mem_univ, and_true] at hD
  rw [siteShift_eq, ctl_conj fourier_mul_star, ctl_diagonal hxZ]
  refine ((hF.mul hD).mul hF.conjTranspose).mono_depth ?_
  rw [shiftConst, add_mul]
  have : q * (q * (ctlConst q * N)) = q * (q * ctlConst q) * N := by ring
  omega

/-- The constant of Lemma 42. -/
def WordPhase.addConst (q : ℕ) : ℕ := 2 * ctlConst q + 3 * shiftConst q

/-- **Additions of a vector controlled by a word.** Let `Z` be a set of sites of a box of side `N` that
leaves at least two sites of the box free, or let `N = 1`. Adding prescribed letters to the letters of
the box off `Z`, if the letters on `Z` are those of `c`, has depth `O(N)` inside the box. -/
theorem depthOn_addIf (hq : 2 ≤ q) (h1 : 1 ≤ N) (hN : N ≤ L) (hZ : Z ⊆ box a b N N)
    (hcard : 2 ≤ N → #Z + 2 ≤ N * N) (c : Word (Site L) q) {v : Word (Site L) q}
    (hv : ∀ s, s ∉ box a b N N → v s = 0) :
    DepthOn (box a b N N) (addConst q * N) (wordOp (addIf Z c v) : Op (Site L) q) := by
  by_cases hs : N < 2
  · -- one site
    have hbase : synthDepth q 1024 ≤ addConst q := by
      rw [addConst, ctlConst]
      omega
    refine (depthOn_of_supportedOn_box hN hN h1 h1 (wordOp_unitary _)
      (wordOp_supportedOn (fun w s hs => ?_) ?_)).mono_depth
        (base_bound (q := q) (by omega) h1 hbase)
    · rw [addIf_of_notMem w fun h => hs (hZ h), hv s hs, ite_self, add_zero]
    · intro w w' h s hs
      by_cases hsZ : s ∈ Z
      · rw [addIf_of_mem _ hsZ, addIf_of_mem _ hsZ, h s hs]
      · rw [addIf_of_notMem _ hsZ, addIf_of_notMem _ hsZ, h s hs, if_congr
          (forall_congr' fun y => forall_congr' fun hy => by rw [h y (hZ hy)]) rfl rfl]
  have hbox := card_box (a := a) (b := b) hN hN
  replace hcard := hcard (by omega)
  obtain ⟨d, hd, hdZ⟩ : ∃ d ∈ box a b N N, d ∉ Z :=
    exists_mem_notMem_of_card_lt_card (by omega)
  obtain ⟨y, hy, hyI⟩ : ∃ y ∈ box a b N N, y ∉ insert d Z :=
    exists_mem_notMem_of_card_lt_card (by
      have := card_insert_le d Z
      omega)
  rw [mem_insert, not_or] at hyI
  let v₁ : Word (Site L) q := fun s => if s = d ∨ s ∈ Z then 0 else v s
  let α (r : Fin q) : Equiv.Perm (Word (Site L) q) := addIf Z c (Pi.single d r)
  let β : Equiv.Perm (Word (Site L) q) := broadcast d v₁
  have hα (r : Fin q) : DepthOn (box a b N N) (shiftConst q * N) (wordOp (α r) : Op (Site L) q) := by
    simp only [α]
    rw [wordOp_addIf_single hdZ]
    exact depthOn_ctl_shift hq h1 hN hd hy hyI.1 hZ hdZ hyI.2 c r
  have hβ : DepthOn (box a b N N) (ctlConst q * N) (wordOp β : Op (Site L) q) := by
    refine depthOn_broadcast N h1 hN hd fun s hs => ?_
    simp only [v₁]
    rw [hv s hs, ite_self]
  have hβZ (w : Word (Site L) q) {s : Site L} (hs : s ∈ Z) : β w s = w s :=
    broadcast_of_zero w (if_pos (Or.inr hs))
  -- the commutator with the broadcast from `d`
  have h₁ : β * α 1 = addIf Z c v₁ * α 1 * β := by
    ext1 w
    funext s
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have hαZ (w : Word (Site L) q) {s : Site L} (hs : s ∈ Z) : α 1 w s = w s := addIf_of_mem w hs
    have hα' (w : Word (Site L) q) {s : Site L} (hs : s ∉ Z) (hsd : s ≠ d) : α 1 w s = w s := by
      simp only [α]
      rw [addIf_of_notMem w hs, Pi.single_eq_of_ne hsd, ite_self, add_zero]
    have hαd (w : Word (Site L) q) : α 1 w d = w d + if ∀ y ∈ Z, w y = c y then 1 else 0 := by
      simp only [α]
      rw [addIf_of_notMem w hdZ, Pi.single_eq_same]
    have hc₁ : (∀ y ∈ Z, β w y = c y) ↔ ∀ y ∈ Z, w y = c y :=
      forall_congr' fun y => forall_congr' fun hy => by rw [hβZ w hy]
    have hc₂ : (∀ y ∈ Z, α 1 (β w) y = c y) ↔ ∀ y ∈ Z, w y = c y :=
      forall_congr' fun y => forall_congr' fun hy => by rw [hαZ _ hy, hβZ w hy]
    by_cases hsZ : s ∈ Z
    · rw [hβZ _ hsZ, hαZ _ hsZ, addIf_of_mem _ hsZ, hαZ _ hsZ, hβZ _ hsZ]
    · by_cases hsd : s = d
      · subst hsd
        rw [broadcast_self, hαd, addIf_of_notMem _ hsZ, hαd, broadcast_self, if_congr hc₁ rfl rfl,
          show v₁ s = 0 from if_pos (Or.inl rfl), ite_self, add_zero]
      · rw [broadcast_of_ne _ hsd, hα' _ hsZ hsd, hαd, addIf_of_notMem _ hsZ, hα' _ hsZ hsd,
          broadcast_of_ne _ hsd, if_congr hc₂ rfl rfl, add_mul, ite_mul, one_mul, zero_mul, add_assoc]
  have h₂ : addIf Z c v = β * α 1 * β⁻¹ * (α 1)⁻¹ * α (v d) := by
    have h₃ : addIf Z c v = addIf Z c v₁ * α (v d) := by
      rw [addIf_mul]
      refine addIf_congr fun s hsZ => ?_
      rw [Pi.add_apply]
      by_cases hsd : s = d
      · subst hsd
        rw [Pi.single_eq_same, show v₁ s = 0 from if_pos (Or.inl rfl), zero_add]
      · rw [Pi.single_eq_of_ne hsd, show v₁ s = v s from if_neg (by simp [hsd, hsZ]), add_zero]
    rw [h₃, h₁, mul_inv_cancel_right, mul_inv_cancel_right]
  rw [h₂, wordOp_mul, wordOp_mul, wordOp_mul, wordOp_mul, ← wordOp_conjTranspose,
    ← wordOp_conjTranspose]
  refine ((((hβ.mul (hα 1)).mul hβ.conjTranspose).mul (hα 1).conjTranspose).mul
    (hα (v d))).mono_depth (le_of_eq ?_)
  rw [addConst]
  ring

end Addition

/-- **Lemma 42 (Addition using occupied helpers).** For every `q ≥ 2` there is a constant `C` such that
the following operations on the torus of side `L` have depth at most `C L`. Let `Z` be a set of at most
half of the sites, and let `c` be a word.
1. Add a letter `r` at a site `x` off `Z` if the letters on `Z` are those of `c`. With `c = 0` and
   `r = 1` this adds the indicator of the zero word.
2. Add the letter at a site `x`, multiplied by prescribed letters `v`, to all other letters.
3. Add prescribed letters `v` to the letters off `Z` if the letters on `Z` are those of `c`.

All other letters are occupied and are returned, since each operator is given exactly. -/
theorem occupied_additions (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∃ C : ℕ, ∀ (L : ℕ) [NeZero L],
      (∀ (Z : Finset (Site L)) (x : Site L), 2 * #Z ≤ L ^ 2 → x ∉ Z →
        ∀ (c : Word (Site L) q) (r : Fin q), HasDepth (C * L) (Synth.ctl x Z c (siteShift r))) ∧
      (∀ (x : Site L) (v : Word (Site L) q), HasDepth (C * L) (wordOp (broadcast x v))) ∧
      ∀ Z : Finset (Site L), 2 * #Z ≤ L ^ 2 →
        ∀ c v : Word (Site L) q, HasDepth (C * L) (wordOp (addIf Z c v)) := by
  refine ⟨WordPhase.addConst q, fun L _ => ?_⟩
  have h1 : 1 ≤ L := NeZero.pos L
  have hbox (s : Site L) : s ∈ box (0 : ZMod L) 0 L L := by rw [box_eq_univ]; exact mem_univ s
  have h₃ (Z : Finset (Site L)) (hZ : 2 * #Z ≤ L ^ 2) (c v : Word (Site L) q) :
      HasDepth (WordPhase.addConst q * L) (wordOp (addIf Z c v)) :=
    (depthOn_addIf (a := 0) (b := 0) hq h1 le_rfl (fun s _ => hbox s) (fun h2 => by
      have := Nat.mul_le_mul h2 h2
      rw [sq] at hZ
      omega) c fun s hs => absurd (hbox s) hs).hasDepth
  refine ⟨fun Z x hZ hx c r => ?_, fun x v => ?_, h₃⟩
  · rw [← wordOp_addIf_single hx]
    exact h₃ Z hZ c _
  · refine ((depthOn_broadcast (a := 0) (b := 0) L h1 le_rfl (hbox x)
      fun s hs => absurd (hbox s) hs).mono_depth ?_).hasDepth
    exact Nat.mul_le_mul_right L (by rw [WordPhase.addConst]; omega)

/-! ### Lemma 43 -/

namespace WordPhase

/-- Among events that exclude each other one has at most the average weight. -/
theorem exists_light {I W : Type*} [Fintype I] [Fintype W] [Nonempty W]
    (r : W → I → Prop) [∀ f, DecidablePred (r f)] (hr : ∀ i f f', r f i → r f' i → f = f')
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∃ f, ∑ i, (if r f i then p i else 0) ≤ (∑ i, p i) / Fintype.card W := by
  classical
  have hW : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  obtain ⟨f, -, hf⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset W)) univ_nonempty
    (f := fun f => ∑ i, if r f i then p i else 0) (g := fun _ => (∑ i, p i) / Fintype.card W) (by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hW.ne', sum_comm]
      refine sum_le_sum fun i _ => ?_
      by_cases h : ∃ f, r f i
      · obtain ⟨f, hf⟩ := h
        rw [Finset.sum_eq_single f (fun f' _ hne => if_neg fun h' => hne (hr i f' f h' hf))
          fun h => absurd (mem_univ f) h, if_pos hf]
      · rw [Finset.sum_eq_zero fun f _ => if_neg fun h' => h ⟨f, h'⟩]
        exact hp i)
  exact ⟨f, hf⟩

section Pair
open Synth
variable {q L : ℕ} [NeZero L] {a b : ZMod L} {N : ℕ}

/-- A scalar is a gate at one site. -/
theorem depthOn_scalar {Λ : Finset (Site L)} {x : Site L} (hx : x ∈ Λ) {z : ℂ} (hz : ‖z‖ = 1) :
    DepthOn Λ 1 (z • (1 : Op (Site L) q)) := by
  refine .gate (.inl ⟨x, rfl⟩) (singleton_subset_iff.mpr hx) (CircAux.smul _ (CircAux.one _)) ?_
  have hzz : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz]; simp
  rw [Unitary.mem_iff, star_smul, star_one, smul_mul_smul_comm, smul_mul_smul_comm, one_mul,
    mul_comm z, hzz, one_smul]
  exact ⟨rfl, rfl⟩

/-- The constant in the depth of a word phase. -/
def wordConst (q : ℕ) : ℕ := 5 * ctlConst q

variable [NeZero q]

/-- **Opposite phases on two words.** Let the letters of `w'` at a site `x` of `S` be that of `w` plus
one. The phase `z` on the words with the letters of `w` on `S` and the phase `z̄` on those with the
letters of `w'` on `S` can be applied together in linear depth. -/
theorem depthOn_pairPhase (hq : 2 ≤ q) (h1 : 1 ≤ N) (hN : N ≤ L) {S : Finset (Site L)}
    (hS : S ⊆ box a b N N) {x : Site L} (hx : x ∈ S) {z : ℂ} (hz : ‖z‖ = 1)
    {w w' : Word (Site L) q} (hw : w' x = w x + 1) :
    DepthOn (box a b N N) (wordConst q * N) (diagonal fun i => if ∀ s ∈ S, i s = w s then z
      else if ∀ s ∈ S, i s = w' s then star z else 1 : Op (Site L) q) := by
  have h10 := one_ne_zero_letter hq
  have hxE : x ∉ S.erase x := notMem_erase x S
  -- the special gate at `x` that is controlled by the rest of `S`
  have hgate : ctl x (S.erase x) 0 (duo true 0 1 z.arg) = diagonal fun i : Word (Site L) q =>
      if ∀ y ∈ S.erase x, i y = 0 then (if i x = 0 then z else if i x = 1 then star z else 1)
        else 1 := by
    have e : Complex.exp (z.arg * Complex.I) = z := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz, Complex.ofReal_one, one_mul] at this
    have e' : Complex.exp (-(z.arg * Complex.I)) = star z := by
      rw [Complex.exp_neg, e, Complex.star_def, Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
      simp
    rw [duo, cond_true, turn, two_diagonal h10.symm, ctl_diagonal hxE, e, e']
    rfl
  -- a permutation that maps the zero word to `w` and the word with a single one at `x` to `w'`
  let v : Word (Site L) q := fun s => if s ∈ S then w' s - w s else 0
  let σ : Equiv.Perm (Word (Site L) q) := shear S (fun _ s => w s) * broadcast x v
  have hσx (j : Word (Site L) q) : σ j x = j x + w x := by
    simp only [σ, Equiv.Perm.mul_apply]
    rw [shear_of_mem hx, broadcast_self]
  have hσ (j : Word (Site L) q) {s : Site L} (hs : s ∈ S) (hsx : s ≠ x) :
      σ j s = j s + j x * (w' s - w s) + w s := by
    simp only [σ, Equiv.Perm.mul_apply]
    rw [shear_of_mem hs, broadcast_of_ne _ hsx]
    simp only [v]
    rw [if_pos hs]
  have hmain : (diagonal fun i => if ∀ s ∈ S, i s = w s then z
      else if ∀ s ∈ S, i s = w' s then star z else 1 : Op (Site L) q) =
      wordOp σ * ctl x (S.erase x) 0 (duo true 0 1 z.arg) * (wordOp σ)ᴴ := by
    rw [hgate, wordOp_conj_diagonal]
    congr 1
    funext i
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [show σ⁻¹ (σ j) = j from σ.symm_apply_apply j]
    have e₁ : (∀ s ∈ S, σ j s = w s) ↔ (∀ y ∈ S.erase x, j y = 0) ∧ j x = 0 := by
      constructor
      · intro h
        have hj : j x = 0 := by
          have := h x hx
          rwa [hσx, add_eq_right] at this
        refine ⟨fun y hy => ?_, hj⟩
        have := h y (mem_of_mem_erase hy)
        rwa [hσ j (mem_of_mem_erase hy) (ne_of_mem_erase hy), hj, zero_mul, add_zero,
          add_eq_right] at this
      · rintro ⟨h, hj⟩ s hs
        by_cases hsx : s = x
        · rw [hsx, hσx, hj, zero_add]
        · rw [hσ j hs hsx, hj, h s (mem_erase.mpr ⟨hsx, hs⟩), zero_mul, add_zero, zero_add]
    have e₂ : (∀ s ∈ S, σ j s = w' s) ↔ (∀ y ∈ S.erase x, j y = 0) ∧ j x = 1 := by
      constructor
      · intro h
        have hj : j x = 1 := by
          have := h x hx
          rwa [hσx, hw, add_comm, add_right_inj] at this
        refine ⟨fun y hy => ?_, hj⟩
        have := h y (mem_of_mem_erase hy)
        rwa [hσ j (mem_of_mem_erase hy) (ne_of_mem_erase hy), hj, one_mul, add_assoc,
          sub_add_cancel, add_eq_right] at this
      · rintro ⟨h, hj⟩ s hs
        by_cases hsx : s = x
        · rw [hsx, hσx, hj, hw, add_comm]
        · rw [hσ j hs hsx, hj, h s (mem_erase.mpr ⟨hsx, hs⟩), one_mul, zero_add, sub_add_cancel]
    rw [if_congr e₁ rfl (if_congr e₂ rfl rfl)]
    by_cases hA : ∀ y ∈ S.erase x, j y = 0
    · rw [if_pos hA, if_congr (and_iff_right hA) rfl (if_congr (and_iff_right hA) rfl rfl)]
    · rw [if_neg hA, if_neg fun h => hA h.1, if_neg fun h => hA h.1]
  have hσd : DepthOn (box a b N N) (blockDepth q + ctlConst q * N) (wordOp σ : Op (Site L) q) := by
    rw [wordOp_mul]
    exact (depthOn_shear_blocks hN hS fun _ _ _ _ _ => rfl).mul
      (depthOn_broadcast N h1 hN (hS hx) fun s hs => if_neg fun h => hs (hS h))
  rw [hmain]
  refine ((hσd.mul (depthOn_ctl_duo hq N h1 hN true h10.symm z.arg (hS hx)
    ((erase_subset _ _).trans hS) hxE 0)).mul hσd.conjTranspose).mono_depth ?_
  have hD : blockDepth q ≤ ctlConst q * N := by
    calc blockDepth q ≤ ctlConst q * 1 := by rw [ctlConst]; omega
      _ ≤ ctlConst q * N := Nat.mul_le_mul_left _ h1
  rw [wordConst, mul_assoc]
  omega

/-- The phase on prescribed letters with an explicit error. The phase `z̄` is placed on one of the
`q^{|S| - 1}` words with a fixed letter at a site `x` of `S`, chosen so that the list has little weight
on it. -/
theorem exists_letter_phase (hq : 2 ≤ q) (h1 : 1 ≤ N) (hN : N ≤ L) {S : Finset (Site L)}
    (hS : S ⊆ box a b N N) (w : Word (Site L) q) {z : ℂ} (hz : ‖z‖ = 1) {m : ℕ}
    (ψ : Fin m → Word (Site L) q → ℂ) (hψ : ∀ j, vnorm (ψ j) ≤ 1) :
    ∃ U : Op (Site L) q, DepthOn (box a b N N) (wordConst q * N) U ∧
      ∀ j, vnorm (U *ᵥ ψ j - phase (letterProj S w) z *ᵥ ψ j) ≤
        2 * √(q * m) * Real.exp (-(Real.log q / 2 * #S)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · -- no letters are prescribed: a scalar
    refine ⟨z • 1, (depthOn_scalar (mem_box.mpr ⟨0, h1, 0, h1, rfl⟩) hz).mono_depth ?_,
      fun j => ?_⟩
    · have : 1 ≤ ctlConst q := by rw [ctlConst]; omega
      rw [wordConst]
      nlinarith
    · have e : (z • 1 : Op (Site L) q) = phase (letterProj ∅ w) z := by
        rw [phase_letterProj]
        ext i j
        rw [smul_apply, one_apply, diagonal_apply]
        by_cases hij : i = j <;> simp [hij]
      rw [e, sub_self, vnorm_zero]
      positivity
  · let W := {s // s ∈ S.erase x} → Fin q
    let w' (f : W) : Word (Site L) q := fun s =>
      if h : s ∈ S.erase x then f ⟨s, h⟩ else w s + 1
    have hw'x (f : W) : w' f x = w x + 1 := dif_neg (notMem_erase x S)
    obtain ⟨f, hf⟩ := exists_light (I := Word (Site L) q) (W := W)
      (fun f i => ∀ s ∈ S, i s = w' f s) (fun i f f' h h' => funext fun s => by
        have e (f : W) : w' f s = f s := dif_pos s.2
        rw [← e f, ← e f', ← h s (mem_of_mem_erase s.2), h' s (mem_of_mem_erase s.2)])
      (p := fun i => ∑ j, ‖ψ j i‖ ^ 2) (fun i => sum_nonneg fun j _ => sq_nonneg _)
    refine ⟨_, depthOn_pairPhase hq h1 hN hS hx hz (hw'x f), fun j => ?_⟩
    have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hcard : (Fintype.card W : ℝ) * q = (q : ℝ) ^ #S := by
      have h₁ : Fintype.card W = q ^ (#S - 1) := by
        simp only [W, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        rw [card_erase_of_mem hx]
      have h₂ : 0 < #S := card_pos.mpr ⟨x, hx⟩
      rw [h₁, Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel h₂]
    have hW : (0 : ℝ) < Fintype.card W := by
      have : (0 : ℝ) < Fintype.card W * q := by rw [hcard]; positivity
      exact pos_of_mul_pos_left this hq0.le
    have hsum : ∑ i, ∑ j, ‖ψ j i‖ ^ 2 ≤ (m : ℝ) := by
      rw [sum_comm]
      calc ∑ j, ∑ i, ‖ψ j i‖ ^ 2 = ∑ j, vnorm (ψ j) ^ 2 := sum_congr rfl fun j _ => (vnorm_sq _).symm
        _ ≤ ∑ _j : Fin m, (1 : ℝ) := sum_le_sum fun j _ => pow_le_one₀ (vnorm_nonneg _) (hψ j)
        _ = m := by simp
    have hexp : Real.exp (-(Real.log q / 2 * #S)) ^ 2 = ((q : ℝ) ^ #S)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_log (pow_pos hq0 #S), ← Real.exp_neg, Real.log_pow]
      congr 1
      push_cast
      ring
    refine (sq_le_sq₀ (vnorm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hexp, vnorm_sq, phase_letterProj]
    have hzz : ‖star z - 1‖ ≤ 2 := by
      calc ‖star z - 1‖ ≤ ‖star z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_star, hz, norm_one]; norm_num
    calc _ ≤ ∑ i, 4 * (if ∀ s ∈ S, i s = w' f s then ∑ j, ‖ψ j i‖ ^ 2 else 0) := by
          refine sum_le_sum fun i _ => ?_
          rw [Pi.sub_apply, mulVec_diagonal, mulVec_diagonal, ← sub_mul, norm_mul, mul_pow]
          have h₀ : ‖ψ j i‖ ^ 2 ≤ ∑ j, ‖ψ j i‖ ^ 2 :=
            single_le_sum (f := fun j => ‖ψ j i‖ ^ 2) (fun j _ => sq_nonneg _) (mem_univ j)
          by_cases h₁ : ∀ s ∈ S, i s = w s
          · rw [if_pos h₁, if_pos h₁, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul]
            refine mul_nonneg (by norm_num) ?_
            split_ifs
            · exact sum_nonneg fun j _ => sq_nonneg _
            · exact le_rfl
          · rw [if_neg h₁, if_neg h₁]
            by_cases h₂ : ∀ s ∈ S, i s = w' f s
            · rw [if_pos h₂, if_pos h₂]
              have h₃ : ‖star z - 1‖ ^ 2 ≤ 4 := by
                calc ‖star z - 1‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzz 2
                  _ = 4 := by norm_num
              exact mul_le_mul h₃ h₀ (sq_nonneg _) (by norm_num)
            · rw [if_neg h₂, if_neg h₂, sub_self, norm_zero]
              simp
      _ = 4 * ∑ i, (if ∀ s ∈ S, i s = w' f s then ∑ j, ‖ψ j i‖ ^ 2 else 0) := by rw [mul_sum]
      _ ≤ 4 * (m / Fintype.card W) := by
          refine mul_le_mul_of_nonneg_left (hf.trans ?_) (by norm_num)
          exact div_le_div_of_nonneg_right hsum hW.le
      _ = 2 ^ 2 * (q * m) * ((q : ℝ) ^ #S)⁻¹ := by
          rw [← hcard]
          field_simp
          ring

end Pair

end WordPhase

/-- **Lemma 43 for prescribed letters on a set.** For every `q ≥ 2` there are `C` and `c > 0` with the
following property. Let `S` be any set of sites of a box of side `N`. The phase `z` on all words with the
letters of `w` on `S` has an implementation of depth at most `C N` by gates inside the box, with error at
most `C √m e^{-c |S|}` on a prescribed list of `m` vectors of norm at most one. There are no further
spins. The vectors are vectors of the whole torus. -/
theorem word_phase_on (q : ℕ) (hq : 2 ≤ q) :
    ∃ (C : ℕ) (c : ℝ), 0 < c ∧ ∀ (L : ℕ) [NeZero L] (a b : ZMod L) (N : ℕ), 1 ≤ N → N ≤ L →
      ∀ S ⊆ box a b N N, ∀ (w : Word (Site L) q) (z : ℂ), ‖z‖ = 1 →
        ∀ (m : ℕ) (ψ : Fin m → Word (Site L) q → ℂ), (∀ j, vnorm (ψ j) ≤ 1) →
          ∃ U ∈ unitary (Op (Site L) q), DepthOn (box a b N N) (C * N) U ∧
            ∀ j, vnorm (U *ᵥ ψ j - phase (letterProj S w) z *ᵥ ψ j) ≤
              C * √m * Real.exp (-(c * #S)) := by
  haveI : NeZero q := ⟨by omega⟩
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  refine ⟨WordPhase.wordConst q + 2 * q, Real.log q / 2, half_pos (Real.log_pos hq1),
    fun L _ a b N h1 hN S hS w z hz m ψ hψ => ?_⟩
  obtain ⟨U, hU, h⟩ := WordPhase.exists_letter_phase hq h1 hN hS w hz ψ hψ
  refine ⟨U, hU.unitary, hU.mono_depth (Nat.mul_le_mul_right N (Nat.le_add_right _ _)),
    fun j => (h j).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Real.sqrt_mul (Nat.cast_nonneg q), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have h₁ : √(q : ℝ) ≤ q := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg q)]
    nlinarith
  push_cast
  have h₂ : (0 : ℝ) ≤ WordPhase.wordConst q := Nat.cast_nonneg _
  linarith

/-- **Lemma 43 for a box.** The phase on the words with prescribed letters on a box of side `N` has
depth at most `C N` inside this box and error at most `C √m e^{-c N²}`. -/
theorem word_phase_box (q : ℕ) (hq : 2 ≤ q) :
    ∃ (C : ℕ) (c : ℝ), 0 < c ∧ ∀ (L : ℕ) [NeZero L] (a b : ZMod L) (N : ℕ), 1 ≤ N → N ≤ L →
      ∀ (w : Word (Site L) q) (z : ℂ), ‖z‖ = 1 →
        ∀ (m : ℕ) (ψ : Fin m → Word (Site L) q → ℂ), (∀ j, vnorm (ψ j) ≤ 1) →
          ∃ U ∈ unitary (Op (Site L) q), DepthOn (box a b N N) (C * N) U ∧
            ∀ j, vnorm (U *ᵥ ψ j - phase (letterProj (box a b N N) w) z *ᵥ ψ j) ≤
              C * √m * Real.exp (-(c * (N : ℝ) ^ 2)) := by
  obtain ⟨C, c, hc, h⟩ := word_phase_on q hq
  refine ⟨C, c, hc, fun L _ a b N h1 hN w z hz m ψ hψ => ?_⟩
  obtain ⟨U, hU, hd, he⟩ := h L a b N h1 hN _ subset_rfl w z hz m ψ hψ
  refine ⟨U, hU, hd, fun j => ?_⟩
  have := he j
  rwa [card_box hN hN, Nat.cast_mul, ← sq] at this

/-- **Lemma 43 (Product word phase).** For every `q ≥ 2` there are `C` and `c > 0` such that for every
side `L`, every word `w` of all the spins, every phase `z` and every list of `m` unit vectors, the
operator `1 + (z - 1)|w⟩⟨w|` is implemented on the list by a circuit of depth at most `C L`, with error
at most `C √m e^{-c L²}` and with no further spins. -/
theorem word_phase (q : ℕ) (hq : 2 ≤ q) :
    ∃ (C : ℕ) (c : ℝ), 0 < c ∧ ∀ (L : ℕ) [NeZero L] (w : Word (Site L) q) (z : ℂ), ‖z‖ = 1 →
      ∀ (m : ℕ) (ψ : Fin m → Word (Site L) q → ℂ), (∀ j, vnorm (ψ j) = 1) →
        ∃ U ∈ unitary (Op (Site L) q), HasDepth (C * L) U ∧
          ∀ j, vnorm (U *ᵥ ψ j - phase (wordState w) z *ᵥ ψ j) ≤
            C * √m * Real.exp (-(c * (L : ℝ) ^ 2)) := by
  obtain ⟨C, c, hc, h⟩ := word_phase_box q hq
  refine ⟨C, c, hc, fun L _ w z hz m ψ hψ => ?_⟩
  obtain ⟨U, hU, hd, he⟩ := h L 0 0 L (NeZero.pos L) le_rfl w z hz m ψ fun j => (hψ j).le
  refine ⟨U, hU, hd.hasDepth, fun j => ?_⟩
  have := he j
  rwa [box_eq_univ, letterProj_univ] at this

/-- **Lemma 43 with the error `e^{-c L²}`.** For a list of `m` vectors the prefactor of `word_phase` is
absorbed in the constant of the depth, which then depends on `m`. The exponent does not. On small tori
the phase is synthesized exactly. -/
theorem word_phase_exp (q : ℕ) (hq : 2 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∃ C : ℕ, ∀ (L : ℕ) [NeZero L] (w : Word (Site L) q) (z : ℂ), ‖z‖ = 1 →
      ∀ ψ : Fin m → Word (Site L) q → ℂ, (∀ j, vnorm (ψ j) = 1) →
        ∃ U ∈ unitary (Op (Site L) q), HasDepth (C * L) U ∧
          ∀ j, vnorm (U *ᵥ ψ j - phase (wordState w) z *ᵥ ψ j) ≤ Real.exp (-(c * (L : ℝ) ^ 2)) := by
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨C, c, hc, h⟩ := word_phase q hq
  refine ⟨c / 2, half_pos hc, fun m => ?_⟩
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (C * √m / (c / 2))
  refine ⟨C + WordPhase.synthDepth q (L₀ * L₀), fun L _ w z hz ψ hψ => ?_⟩
  have h1 : 1 ≤ L := NeZero.pos L
  have h1' : (1 : ℝ) ≤ L := by exact_mod_cast h1
  by_cases hL : L₀ ≤ L
  · obtain ⟨U, hU, hd, he⟩ := h L w z hz m ψ hψ
    refine ⟨U, hU, depthOn_univ.mp ((depthOn_univ.mpr hd).mono_depth
      (Nat.mul_le_mul_right L (Nat.le_add_right _ _))), fun j => (he j).trans ?_⟩
    have h₁ : C * √m ≤ Real.exp (c / 2 * (L : ℝ) ^ 2) := by
      have h₂ : C * √m / (c / 2) ≤ L := hL₀.trans (by exact_mod_cast hL)
      rw [div_le_iff₀ (half_pos hc)] at h₂
      have h₃ : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      have h₄ := mul_le_mul_of_nonneg_left h₃ (half_pos hc).le
      linarith [Real.add_one_le_exp (c / 2 * (L : ℝ) ^ 2)]
    calc C * √m * Real.exp (-(c * (L : ℝ) ^ 2))
        ≤ Real.exp (c / 2 * (L : ℝ) ^ 2) * Real.exp (-(c * (L : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
      _ = Real.exp (-(c / 2 * (L : ℝ) ^ 2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  · have hP : IsProj (wordState w : Op (Site L) q) := by
      rw [← letterProj_univ]
      exact letterProj_isProj _ _
    refine ⟨_, phase_mem_unitary hP hz, ?_, fun j => ?_⟩
    · refine ((depthOn_of_supportedOn_box (a := 0) (b := 0) le_rfl le_rfl h1 h1
        (phase_mem_unitary hP hz) ?_).mono_depth ?_).hasDepth
      · rw [box_eq_univ]
        exact SupportedOn.univ _
      · calc WordPhase.synthDepth q (L * L) ≤ WordPhase.synthDepth q (L₀ * L₀) :=
              WordPhase.synthDepth_mono (Nat.mul_le_mul (by omega) (by omega))
          _ ≤ (C + WordPhase.synthDepth q (L₀ * L₀)) * 1 := by omega
          _ ≤ _ := Nat.mul_le_mul_left _ h1
    · rw [sub_self, vnorm_zero]
      exact (Real.exp_pos _).le

/-- **The phase on a prepared vector.** Conjugation with a circuit `W` turns the phase on the word `w`
into the phase on the line of `W |w⟩`, as used after Eq. (581). -/
theorem prepared_phase (q : ℕ) (hq : 2 ≤ q) :
    ∃ (C : ℕ) (c : ℝ), 0 < c ∧ ∀ (L : ℕ) [NeZero L] (w : Word (Site L) q) (z : ℂ), ‖z‖ = 1 →
      ∀ (D : ℕ) (W : Op (Site L) q), HasDepth D W →
        ∀ (m : ℕ) (ψ : Fin m → Word (Site L) q → ℂ), (∀ j, vnorm (ψ j) = 1) →
          ∃ U ∈ unitary (Op (Site L) q), HasDepth (C * L + 2 * D) U ∧
            ∀ j, vnorm (U *ᵥ ψ j - phase (ket (W *ᵥ Pi.single w 1)) z *ᵥ ψ j) ≤
              C * √m * Real.exp (-(c * (L : ℝ) ^ 2)) := by
  obtain ⟨C, c, hc, h⟩ := word_phase q hq
  refine ⟨C, c, hc, fun L _ w z hz D W hW m ψ hψ => ?_⟩
  have hWd := depthOn_univ.mpr hW
  have hWu := hWd.unitary
  have hWs : Wᴴ ∈ unitary (Op (Site L) q) := Unitary.star_mem hWu
  have hWW : W * Wᴴ = 1 := hWu.2
  obtain ⟨U, hU, hd, he⟩ := h L w z hz m (fun j => Wᴴ *ᵥ ψ j) fun j => by
    rw [vnorm_unitary_mulVec hWs, hψ]
  refine ⟨W * U * Wᴴ, mul_mem (mul_mem hWu hU) hWs, ?_, fun j => ?_⟩
  · exact (((hWd.mul (depthOn_univ.mpr hd)).mul hWd.conjTranspose).mono_depth (by omega)).hasDepth
  · have hword : ket (Pi.single w 1) = (wordState w : Op (Site L) q) := by
      rw [ket, wordState, ← Pi.single_star, star_one, single_eq_single_vecMulVec_single]
    have e : phase (ket (W *ᵥ Pi.single w 1)) z = W * phase (wordState w) z * Wᴴ := by
      rw [phase, phase, ← mul_ket_mul, hword]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hWW]
    have e' : (W * U * Wᴴ) *ᵥ ψ j - phase (ket (W *ᵥ Pi.single w 1)) z *ᵥ ψ j =
        W *ᵥ (U *ᵥ (Wᴴ *ᵥ ψ j) - phase (wordState w) z *ᵥ (Wᴴ *ᵥ ψ j)) := by
      rw [e, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
    rw [e', vnorm_unitary_mulVec hWu]
    exact he j

end GibbsDepth
