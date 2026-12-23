import GibbsDepth.BlocksAux

/-!
# Blocks (Section 4)

A block of an operator `A` at scale `α` is a circuit with blank work whose matrix element between blank
work is `A / α`, Eq. (33). The circuits are free circuits: every pair of spins may interact. The lattice
versions are at the end of the file.

**Definitions.**
* `HasBlock d w α A`: a block of `A` at scale `α`, with depth `d` and `w` work spins. It is exact.
* `ApproxOn d w δ U₀`: a circuit of depth `d` with `w` work spins implements the unitary `U₀` with error at
  most `δ`, including the return of the work. `ApproxIso` is the version for isometries.

**Rules.** The costs are explicit. `synthDepth q k = (144 q²)^k` is the depth of a unitary on `k` spins, and
`prodDepth`, `sumDepth` and `amplifyDepth` are the depths of products, sums and amplified blocks. In the
statements with the suffix `poly` one number bounds depth and work, and the constants depend only on `q`.
* `HasBlock.of_unitary`, `HasBlock.of_norm_le`: unitaries and contractions on few spins.
* `HasBlock.conjTranspose`, `HasBlock.smul`, `HasBlock.mono_scale`: adjoints, multiples, larger scales.
* `HasBlock.mul`, `HasBlock.list_prod`: products with separate work. `HasBlock.mul_reuse`,
  `HasBlock.list_prod_reuse`, `HasBlock.list_prod_log`: products with reuse of the work, with one more
  spin for every doubling of the number of factors.
* `HasBlock.par`, `HasBlock.parallel`, `ApproxOn.par`, `ApproxOn.parallel`: parallel composition on disjoint
  sets of spins. The depth does not grow.
* `HasBlock.select`, `HasBlock.choice`, `HasBlock.sum`, `HasBlock.sum_poly`: coherent selection, blocks
  chosen by a register, and linear combinations. `HasBlock.choice_low` and `HasBlock.sum_low` use further
  blank spins, and their depth has no factor that depends on the number of spins.
* `HasBlock.extend`, `HasBlock.compress`, `HasBlock.matrixElement`, `HasBlock.partialTrace`,
  `HasBlock.expect`, `HasBlock.traceMul`: more spins, partial matrix elements, and partial traces with the
  uniform weight or with the weight of any operator.
* `HasBlock.update`: Section 4.1, the exact update of a prepared vector with one angle.
* `HasBlock.amplify`, `HasBlock.amplify_isometry`, `HasBlock.amplify_low`: Proposition 4, with the rotation
  of Eq. (39). In the last version the reflections have logarithmic depth.
  `HasBlock.tripleAngle` is the exact identity for three calls that is used in Eq. (508).
* `HasBlock.series_tail`, `HasBlock.series_poly`, `HasBlock.powerSum_poly`: convergent series.
* `HasBlock.evolution`, `HasBlock.evolution_poly`: Hamiltonian simulation.
* `ApproxOn.mul`, `ApproxOn.list_prod`, `ApproxIso.comp`: composition, with errors that add.
* `HasBlock.on_box`, `ApproxOn.on_box`: the same circuits with nearest-neighbor gates in a box of the
  lattice, with all other sites as spectators.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open Blocks WordPhase

universe u v

/-! ### Definitions -/

section Defs
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]

/-- **A block of `A` at scale `α`, Eq. (33).** A circuit of depth at most `d` on the spins of `V` and `w`
work spins has the matrix element `A / α` between blank work. -/
def HasBlock (d w : ℕ) (α : ℝ) (A : Op V q) : Prop :=
  0 < α ∧ ∃ U : Op (V ⊕ Fin w) q, FreeDepth d U ∧ (blankIn w)ᴴ * U * blankIn w = (α : ℂ)⁻¹ • A

/-- A circuit of depth at most `d` with `w` blank work spins implements `U₀` and returns the work blank,
with error at most `δ` on all inputs. -/
def ApproxOn (d w : ℕ) (δ : ℝ) (U₀ : Op V q) : Prop :=
  ∃ U : Op (V ⊕ Fin w) q, FreeDepth d U ∧ ‖U * blankIn w - blankIn w * U₀‖ ≤ δ

/-- A circuit of depth at most `d` with `w` blank work spins implements an isometry `U₀` from the spins of
`V` to the spins of `W`, with error at most `δ` on all inputs. The spins of `W` that are not spins of `V`
are blank at the beginning, and the work is returned blank. For `V = W` this is `ApproxOn`. -/
def ApproxIso (d w : ℕ) (δ : ℝ) (e : V ↪ W) (U₀ : Matrix (Word W q) (Word V q) ℂ) : Prop :=
  ∃ U : Op (W ⊕ Fin w) q, FreeDepth d U ∧
    ‖U * addWord (e.trans Function.Embedding.inl) 0 - blankIn w * U₀‖ ≤ δ

/-- It is enough to have at most `w` work spins. -/
theorem hasBlock_iff {d w : ℕ} {α : ℝ} {A : Op V q} : HasBlock d w α A ↔ 0 < α ∧ ∃ w' ≤ w,
    ∃ U : Op (V ⊕ Fin w') q, FreeDepth d U ∧ (blankIn w')ᴴ * U * blankIn w' = (α : ℂ)⁻¹ • A := by
  refine ⟨fun ⟨hα, U, h⟩ => ⟨hα, w, le_rfl, U, h⟩, fun ⟨hα, w', hw, U, hU, h⟩ => ?_⟩
  obtain ⟨f, hf⟩ := exists_numbering (Function.Embedding.inl : V ↪ V ⊕ Fin w') (w := w) (by simpa using hw)
  refine ⟨hα, extendOp f U, hU.along f, ?_⟩
  rw [blankIn, ← hf, addWord_zero_trans, conj_comp, addWord_star_mul_mul f, submatrix_extendOp]
  exact h

theorem approxIso_refl_iff {d w : ℕ} {δ : ℝ} {U₀ : Op V q} :
    ApproxIso d w δ (Function.Embedding.refl V) U₀ ↔ ApproxOn d w δ U₀ := Iff.rfl

/-- The depth of a product of at most `2 ^ k` blocks of total depth `D` that use the same `w` work spins. -/
def prodDepth (w k D : ℕ) : ℕ := D + (2 ^ k - 1) * (2 * (w + k) ^ 2 + 2)

/-- The depth of a sum of blocks of total depth `D` on `s` spins, with `m` spins for the index. -/
def sumDepth (q m s D : ℕ) : ℕ := 2 * synthDepth q m + D * ((s + 1) * synthDepth q (m + 2))

/-- The depth of a sum of `c` blocks of total depth `D` if the controls are copied to `n ≤ 2 ^ k` helper
spins, with `m` spins for the index. No factor depends on the number of spins of the blocks. -/
def lowSumDepth (q m k c D : ℕ) : ℕ :=
  2 * synthDepth q m + (D * synthDepth q 3 + c * (2 * (synthDepth q (m + 1) + k)))

/-- The depth of the circuit in Proposition 4 for a block of depth `d` at scale `α`, if a reflection about
blank letters has depth `g`. -/
def amplifyDepth (α : ℝ) (d g : ℕ) : ℕ := (2 * ⌈α⌉₊ + 1) * (d + 1) + 2 * ⌈α⌉₊ * g + 1

end Defs

/-! ### Rules for blocks -/

section Rules
variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype X]
  [DecidableEq X] {q : ℕ} [NeZero q] {d d' d₁ d₂ w w' w₁ w₂ : ℕ} {α α' α₁ α₂ : ℝ}
  {A A₁ A₂ : Op V q}

/-- The work spins can be any added spins. -/
theorem HasBlock.of_embedding (e : V ↪ X) (hX : Fintype.card X ≤ Fintype.card V + w) (hα : 0 < α)
    {U : Op X q} (hU : FreeDepth d U)
    (h : (addWord e 0)ᴴ * U * addWord e 0 = (α : ℂ)⁻¹ • A) : HasBlock d w α A := by
  obtain ⟨f, hf⟩ := exists_numbering e hX
  refine ⟨hα, extendOp f U, hU.along f, ?_⟩
  have h1 : (addWord f 0)ᴴ * extendOp f U * addWord f 0 = U := by
    rw [addWord_star_mul_mul, submatrix_extendOp]
  rw [blankIn, ← hf, addWord_zero_trans, conjTranspose_mul, ← h]
  conv_rhs => rw [← h1]
  simp only [Matrix.mul_assoc]

theorem ApproxOn.of_embedding {δ : ℝ} {U₀ : Op V q} (e : V ↪ X)
    (hX : Fintype.card X ≤ Fintype.card V + w) {U : Op X q} (hU : FreeDepth d U)
    (h : ‖U * addWord e 0 - addWord e 0 * U₀‖ ≤ δ) : ApproxOn d w δ U₀ := by
  obtain ⟨f, hf⟩ := exists_numbering e hX
  refine ⟨extendOp f U, hU.along f, ?_⟩
  have h1 : extendOp f U * blankIn w - blankIn w * U₀ =
      addWord f 0 * (U * addWord e 0 - addWord e 0 * U₀) := by
    rw [blankIn, ← hf, addWord_zero_trans, ← Matrix.mul_assoc, extendOp_mul_addWord, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
  rw [h1]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_addWord_le f 0)).trans h

namespace HasBlock

theorem pos (h : HasBlock d w α A) : 0 < α := h.1

/-- Depth and work may be enlarged. -/
theorem mono (h : HasBlock d w α A) (hd : d ≤ d') (hw : w ≤ w') : HasBlock d' w' α A := by
  obtain ⟨hα, U, hU, h⟩ := h
  exact .of_embedding Function.Embedding.inl (by simpa using hw) hα (hU.mono_depth hd) h

/-- A circuit is a block of itself at scale one, without work. -/
theorem of_circuit {U : Op V q} (h : FreeDepth d U) : HasBlock d 0 1 U := by
  refine .of_embedding (Function.Embedding.refl V) (by simp) one_pos h ?_
  have h1 : (addWord (Function.Embedding.refl V) 0 : Matrix (Word V q) (Word V q) ℂ) = 1 := by
    rw [addWord, show fillWord (Function.Embedding.refl V) 0 = (id : Word V q → Word V q) from
      funext (fillWord_refl 0), submatrix_id_id]
  rw [h1, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Complex.ofReal_one, inv_one, one_smul]

theorem one : HasBlock 0 0 1 (1 : Op V q) := of_circuit (.one _ 0)

theorem conjTranspose (h : HasBlock d w α A) : HasBlock d w α Aᴴ := by
  obtain ⟨hα, U, hU, h⟩ := h
  refine ⟨hα, Uᴴ, hU.conjTranspose, ?_⟩
  have := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
    star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Matrix.mul_assoc] at this
  exact this

/-- A positive factor changes the scale and costs nothing. -/
theorem smul_pos (h : HasBlock d w α A) {c : ℝ} (hc : 0 < c) : HasBlock d w (c * α) ((c : ℂ) • A) := by
  obtain ⟨hα, U, hU, h⟩ := h
  refine ⟨mul_pos hc hα, U, hU, ?_⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [h, smul_smul, Complex.ofReal_mul, mul_inv, mul_comm (c : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hc',
    mul_one]

/-- The scale can be moved into the operator. -/
theorem of_unit (hα : 0 < α) (h : HasBlock d w 1 ((α : ℂ)⁻¹ • A)) : HasBlock d w α A := by
  have := h.smul_pos hα
  have hc' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  rwa [mul_one, smul_smul, mul_inv_cancel₀ hc', one_smul] at this

theorem to_unit (h : HasBlock d w α A) : HasBlock d w 1 ((α : ℂ)⁻¹ • A) := by
  have := h.smul_pos (inv_pos.mpr h.pos)
  rwa [inv_mul_cancel₀ h.pos.ne', Complex.ofReal_inv] at this

/-- A complex factor costs one layer for its phase. -/
theorem smul (h : HasBlock d w α A) {c : ℂ} (hc : c ≠ 0) : HasBlock (d + 1) w (‖c‖ * α) (c • A) := by
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h1 := h.smul_pos hn
  obtain ⟨hα, U, hU, h⟩ := h1
  have hz : ‖c / (‖c‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hn.ne']
  refine ⟨hα, (c / (‖c‖ : ℂ)) • U, hU.smul hz, ?_⟩
  have hn' : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Matrix.mul_smul, Matrix.smul_mul, h, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

/-- **Products.** Scales multiply, and depths and work add. -/
theorem mul (h₁ : HasBlock d₁ w₁ α₁ A₁) (h₂ : HasBlock d₂ w₂ α₂ A₂) :
    HasBlock (d₁ + d₂) (w₁ + w₂) (α₁ * α₂) (A₁ * A₂) := by
  obtain ⟨hα₁, U₁, hU₁, h₁⟩ := h₁
  obtain ⟨hα₂, U₂, hU₂, h₂⟩ := h₂
  refine .of_embedding (Function.Embedding.inl.trans (reg₁ V w₁ w₂)) (by simp [add_assoc])
    (mul_pos hα₁ hα₂) ((hU₁.along (reg₁ V w₁ w₂)).mul (hU₂.along (reg₂ V w₁ w₂))) ?_
  rw [mul_element, h₁, h₂, smul_mul_smul_comm, Complex.ofReal_mul, mul_inv]

/-- Multiplication by a circuit on the left. -/
theorem circuit_mul (h : HasBlock d w α A) {U : Op V q} (hU : FreeDepth d' U) :
    HasBlock (d' + d) w α (U * A) := by
  have := (of_circuit hU).mul h
  rwa [zero_add, one_mul] at this

/-- Multiplication by a circuit on the right. -/
theorem mul_circuit (h : HasBlock d w α A) {U : Op V q} (hU : FreeDepth d' U) :
    HasBlock (d + d') w α (A * U) := by
  have := h.mul (of_circuit hU)
  rwa [add_zero, mul_one] at this

/-- **More spins.** The tensor product with the identity on other spins has the same costs. -/
theorem extend (h : HasBlock d w α A) (e : V ↪ W) : HasBlock d w α (extendOp e A) := by
  obtain ⟨hα, U, hU, h⟩ := h
  exact ⟨hα, _, hU.along (e.sumMap (Function.Embedding.refl _)), by rw [blankIn_extend, h, map_smul]⟩

/-- **Matrix elements between blank letters.** The spins of `W` that are not spins of `V` become work. -/
theorem compress {b : ℕ} {A : Op W q} (h : HasBlock d w α A) (e : V ↪ W)
    (hW : Fintype.card W ≤ Fintype.card V + b) :
    HasBlock d (b + w) α ((addWord e 0)ᴴ * A * addWord e 0) := by
  obtain ⟨hα, U, hU, h⟩ := h
  refine .of_embedding (X := W ⊕ Fin w) (e.trans Function.Embedding.inl) ?_ hα hU ?_
  · rw [Fintype.card_sum, Fintype.card_fin]; omega
  · rw [addWord_zero_trans, conj_comp]
    change (addWord e 0)ᴴ * ((blankIn w)ᴴ * U * blankIn w) * addWord e 0 = _
    rw [h, Matrix.mul_smul, Matrix.smul_mul]

/-- The scale bounds the operator norm. -/
theorem norm_le (h : HasBlock d w α A) : ‖A‖ ≤ α := by
  obtain ⟨hα, U, hU, h⟩ := h
  have h1 : ‖(α : ℂ)⁻¹ • A‖ ≤ 1 := by
    rw [← h]
    have hE : ‖(blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ)‖ ≤ 1 := norm_addWord_le _ _
    have hU1 : ‖U‖ ≤ 1 := norm_isometry_le (Unitary.mem_iff.mp hU.unitary).1
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_one₀ ?_ (norm_nonneg _) hU1)) (norm_nonneg _) hE)
    rwa [Matrix.l2_opNorm_conjTranspose]
  rwa [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le, inv_mul_le_iff₀ hα,
    mul_one] at h1

/-- **A larger scale** costs one layer and one work spin. -/
theorem mono_scale (hq : 2 ≤ q) (h : HasBlock d w α A) (hα : α ≤ α') :
    HasBlock (d + 1) (w + 1) α' A := by
  have h0 := h.pos
  have h0' : 0 < α' := h0.trans_le hα
  obtain ⟨G, hG, hG'⟩ := exists_rotation (V := V) hq (r := α / α') (by positivity)
    ((div_le_one h0').mpr hα)
  have h1 : HasBlock 1 1 1 (((α / α' : ℝ) : ℂ) • (1 : Op V q)) :=
    ⟨one_pos, G, hG, by rw [hG', Complex.ofReal_one, inv_one, one_smul]⟩
  have h2 := (h.mul h1).smul_pos (div_pos h0' h0)
  have e : α' / α * (α * 1) = α' := by field_simp
  have e' : (((α' / α : ℝ) : ℂ)) * ((α / α' : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, div_mul_div_cancel₀ h0.ne', div_self h0'.ne', Complex.ofReal_one]
  rwa [e, Matrix.mul_smul, Matrix.mul_one, smul_smul, e', one_smul] at h2

/-- **Unitaries on few spins.** -/
theorem of_unitary {Z : Finset V} {U : Op V q} (hU : U ∈ unitary (Op V q)) (hs : SupportedOn Z U) :
    HasBlock (synthDepth q #Z) 0 1 U := of_circuit (freeDepthOn_of_unitary hU hs).free

/-- **Contractions on few spins**, by a unitary dilation. The norm is the scale. -/
theorem of_norm_le (hq : 2 ≤ q) {Z : Finset V} (hs : SupportedOn Z A) (hα : 0 < α) (hA : ‖A‖ ≤ α) :
    HasBlock (synthDepth q (#Z + 1)) 1 α A := by
  refine .of_unit hα ?_
  have hs' : SupportedOn (univ.map (Function.Embedding.subtype (· ∈ Z))) ((α : ℂ)⁻¹ • A) := by
    refine SupportedOn.mono (hs.smul _) fun x hx => ?_
    simpa using hx
  obtain ⟨B, -, hB⟩ := exists_extendOp _ hs'
  have hB1 : ‖B‖ ≤ 1 := by
    rw [← norm_extendOp (Function.Embedding.subtype (· ∈ Z)) B, hB, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hα.le]
    exact (inv_mul_le_one₀ hα).mpr hA
  obtain ⟨U, hU, h⟩ := exists_dilation hq hB1
  have hd := (freeDepthOn_of_unitary hU (SupportedOn.univ U)).free
  rw [card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hd
  rw [← hB]
  exact HasBlock.extend ⟨one_pos, U, hd, by rw [h, Complex.ofReal_one, inv_one, one_smul]⟩ _

/-- The projector onto a word on few spins has a block at scale one with one work spin. -/
theorem of_letterProj (hq : 2 ≤ q) (S : Finset V) (c : Word V q) :
    HasBlock (2 * #S ^ 2 + 2) 1 1 (letterProj S c) := by
  obtain ⟨G, hG, h⟩ := exists_proj_circuit (Function.Embedding.inl : V ↪ V ⊕ Fin 1) (h := Sum.inr 0) S c hq
    fun v h => by cases h
  exact ⟨one_pos, G, hG.free, h.trans (by rw [Complex.ofReal_one, inv_one, one_smul])⟩

/-- **Reuse of the work in a product (Section 4.2).** The second factor uses the same work spins as the
first. One further spin records whether the work was returned blank. Nothing else touches this spin, so its
blank letter selects the return. -/
theorem mul_reuse (hq : 2 ≤ q) (h₁ : HasBlock d₁ w α₁ A₁) (h₂ : HasBlock d₂ w α₂ A₂) :
    HasBlock (d₁ + d₂ + (2 * w ^ 2 + 2)) (w + 1) (α₁ * α₂) (A₁ * A₂) := by
  obtain ⟨hα₁, U₁, hU₁, h₁⟩ := h₁
  obtain ⟨hα₂, U₂, hU₂, h₂⟩ := h₂
  refine .of_unit (mul_pos hα₁ hα₂) ?_
  have hP := of_letterProj hq (univ.map (Function.Embedding.inl : V ↪ V ⊕ Fin w))ᶜ 0
  rw [card_work] at hP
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
  exact h.mono (by omega) le_rfl

/-- **Products of many blocks with reuse of the work.** For at most `2 ^ k` factors the number of work
spins is the largest one plus `k`. The factors are combined in pairs, and every level of the pairing has
its own spin for the test of the return. -/
theorem list_prod_reuse (hq : 2 ≤ q) {ι : Type*} {D : ι → ℕ} {β : ι → ℝ} {B : ι → Op V q} (k : ℕ)
    {l : List ι} (hl : l.length ≤ 2 ^ k) (h : ∀ i ∈ l, HasBlock (D i) w (β i) (B i)) :
    HasBlock (prodDepth w k (l.map D).sum) (w + k) (l.map β).prod (l.map B).prod := by
  induction k generalizing l with
  | zero =>
    rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
    · exact one.mono (Nat.zero_le _) (Nat.zero_le _)
    · simpa [prodDepth] using h i (by simp)
    · simp at hl
  | succ k ih =>
    have h1 := ih (l := l.take (2 ^ k)) (by simp) fun i hi => h i (List.mem_of_mem_take hi)
    have h2 := ih (l := l.drop (2 ^ k)) (by rw [List.length_drop, Nat.sub_le_iff_le_add]; omega)
      fun i hi => h i (List.mem_of_mem_drop hi)
    have h3 := mul_reuse hq h1 h2
    have e (f : ι → ℕ) : (l.map f).sum = ((l.take (2 ^ k)).map f).sum + ((l.drop (2 ^ k)).map f).sum := by
      rw [← List.sum_append, ← List.map_append, List.take_append_drop]
    rw [← List.prod_append, ← List.map_append, ← List.prod_append, ← List.map_append,
      List.take_append_drop] at h3
    refine h3.mono ?_ le_rfl
    rw [e D]
    unfold prodDepth
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h4 : 2 * (w + k) ^ 2 + 2 ≤ 2 * (w + (k + 1)) ^ 2 + 2 := by gcongr; omega
    have h5 : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
    have h6 := Nat.mul_le_mul_left (2 ^ (k + 1) - 1) h4
    rw [h5] at h6 ⊢
    refine le_trans (le_of_eq ?_) (Nat.add_le_add_left h6 _)
    ring

/-- **Coherent selection of blocks.** Let `S` be an operator with a block that applies `U a` if the spins of
`B` have the word `a`. The circuits `P` and `P'` prepare superpositions of these words. Then the weighted
sum of the `U a` has a block with the spins of `B` as further work. The number of terms does not enter
the costs. -/
theorem select {B : Type*} [Fintype B] [DecidableEq B] {S : Op (V ⊕ B) q} {U : Word B q → Op V q}
    (h : HasBlock d w α S) (hS : ∀ a, S * addWord Function.Embedding.inl (Sum.elim 0 a) =
      addWord Function.Embedding.inl (Sum.elim 0 a) * U a) {P P' : Op B q} (hP : FreeDepth d₁ P)
    (hP' : FreeDepth d₂ P') :
    HasBlock (d₂ + d + d₁) (Fintype.card B + w) α (∑ a, (star (P' a 0) * P a 0) • U a) := by
  have h1 := ((h.circuit_mul (hP'.conjTranspose.along Function.Embedding.inr)).mul_circuit
    (hP.along Function.Embedding.inr)).compress (b := Fintype.card B)
      (Function.Embedding.inl : V ↪ V ⊕ B) (by simp)
  rwa [extendOp_star, select_eq hS] at h1

/-- A linear combination of circuits from a block of the operator that selects them. The index register has
`m` spins. -/
theorem sum_of_select (hq : 2 ≤ q) {ι : Type*} [Fintype ι] {U : ι → Op V q} {m : ℕ}
    (hm : Fintype.card ι + 2 ≤ 2 ^ m)
    (h : ∀ x : ι ↪ Word (Fin m) q, ∃ S : Op (V ⊕ Fin m) q, HasBlock d w 1 S ∧
      (∀ i, S * addWord Function.Embedding.inl (Sum.elim 0 (x i)) =
        addWord Function.Embedding.inl (Sum.elim 0 (x i)) * U i) ∧
      ∀ a, (∀ i, x i ≠ a) → S * addWord Function.Embedding.inl (Sum.elim 0 a) =
        addWord Function.Embedding.inl (Sum.elim 0 a)) {γ : ι → ℂ} (hγ : ∑ i, ‖γ i‖ ≤ 1) :
    HasBlock (2 * synthDepth q m + d) (m + w) 1 (∑ i, γ i • U i) := by
  classical
  obtain ⟨x⟩ : Nonempty (Option (Option ι) ↪ Word (Fin m) q) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_option, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hm.trans (Nat.pow_le_pow_left hq m))
  let x' : ι ↪ Word (Fin m) q := (Function.Embedding.some.trans Function.Embedding.some).trans x
  obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := exists_amplitudes hγ
  have hext (f : Option (Option ι) → ℂ) (hf : ∑ o, ‖f o‖ ^ 2 = 1) :
      ∑ a, ‖Function.extend x f 0 a‖ ^ 2 = 1 := by
    rw [← hf]
    refine (Fintype.sum_of_injective x x.injective _ _ (fun a ha => ?_) fun o => ?_).symm
    · rw [Function.extend_apply' _ _ _ ha]; simp
    · rw [x.injective.extend_apply]
  obtain ⟨P, hP, hPv⟩ := exists_unitary_col (0 : Word (Fin m) q) (hext v hv)
  obtain ⟨P', hP', hPu⟩ := exists_unitary_col (0 : Word (Fin m) q) (hext u hu)
  obtain ⟨S, hS, hS1, hS2⟩ := h x'
  have hdP := (freeDepthOn_of_unitary hP (SupportedOn.univ P)).free
  have hdP' := (freeDepthOn_of_unitary hP' (SupportedOn.univ P')).free
  rw [card_univ, Fintype.card_fin] at hdP hdP'
  have h := hS.select (U := Function.extend x' U 1) (fun a => ?_) hdP hdP'
  · rw [Fintype.card_fin] at h
    have e : ∑ a, (star (P' a 0) * P a 0) • Function.extend x' U 1 a = ∑ i, γ i • U i := by
      have e1 : ∑ a, (star (P' a 0) * P a 0) • Function.extend x' U 1 a =
          ∑ o, (star (u o) * v o) • Function.extend x' U 1 (x o) := by
        refine (Fintype.sum_of_injective x x.injective _ _ (fun a ha => ?_) fun o => ?_).symm
        · rw [hPv, Function.extend_apply' _ _ _ ha, Pi.zero_apply, mul_zero, zero_smul]
        · rw [hPv, hPu, x.injective.extend_apply, x.injective.extend_apply]
      rw [e1, Fintype.sum_option, Fintype.sum_option, h1, h2, zero_smul, zero_smul, zero_add, zero_add]
      refine sum_congr rfl fun i _ => ?_
      rw [h3]
      exact congrArg _ (x'.injective.extend_apply U 1 i)
    rw [e] at h
    exact h.mono (by omega) le_rfl
  · by_cases ha : ∃ i, x' i = a
    · obtain ⟨i, rfl⟩ := ha
      rw [hS1 i, x'.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ ha, Pi.one_apply, Matrix.mul_one]
      exact hS2 a fun i h => ha ⟨i, h⟩

/-- **A linear combination of circuits** with coefficients of absolute sum at most one is a block at scale
one. The index register has `m` spins. -/
theorem sum_circuits (hq : 2 ≤ q) {ι : Type*} [Fintype ι] {U : ι → Op V q} {D : ι → ℕ}
    (hU : ∀ i, FreeDepth (D i) (U i)) {γ : ι → ℂ} (hγ : ∑ i, ‖γ i‖ ≤ 1) {m : ℕ}
    (hm : Fintype.card ι + 2 ≤ 2 ^ m) :
    HasBlock (sumDepth q m (Fintype.card V) (∑ i, D i)) m 1 (∑ i, γ i • U i) := by
  refine sum_of_select (w := 0) hq hm (fun x => ?_) hγ
  obtain ⟨S, hS, h1, h2⟩ := exists_select x hU univ
  rw [Fintype.card_fin] at hS
  exact ⟨S, of_circuit hS, fun i => h1 i (mem_univ i), fun a ha => h2 a fun i _ => ha i⟩

/-- Linear combinations of blocks from linear combinations of their circuits. -/
theorem sum_of_circuits {ι : Type*} [Fintype ι] {B : ι → Op V q} {D : ι → ℕ} {β : ι → ℝ}
    (h : ∀ i, HasBlock (D i) w (β i) (B i)) {c : ι → ℂ} (hα : 0 < α) (hc : ∑ i, ‖c i‖ * β i ≤ α)
    (H : ∀ (U : ι → Op (V ⊕ Fin w) q) (γ : ι → ℂ), (∀ i, FreeDepth (D i) (U i)) → ∑ i, ‖γ i‖ ≤ 1 →
      HasBlock d' w' 1 (∑ i, γ i • U i)) :
    HasBlock d' (w + w') α (∑ i, c i • B i) := by
  choose hβ U hU hUB using h
  refine .of_unit hα ?_
  have hγ : ∑ i, ‖c i * (β i / α : ℝ)‖ ≤ 1 := by
    have e (i : ι) : ‖c i * ((β i / α : ℝ) : ℂ)‖ = ‖c i‖ * β i / α := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hβ i).le hα.le), mul_div_assoc]
    rw [sum_congr rfl fun i _ => e i, ← sum_div]
    exact (div_le_one hα).mpr hc
  have h1 := (H U _ hU hγ).compress (b := w) (Function.Embedding.inl : V ↪ V ⊕ Fin w) (by simp)
  have e : (addWord (Function.Embedding.inl : V ↪ V ⊕ Fin w) 0)ᴴ *
      (∑ i, (c i * ((β i / α : ℝ) : ℂ)) • U i) * addWord Function.Embedding.inl 0 =
      (α : ℂ)⁻¹ • ∑ i, c i • B i := by
    change (blankIn w)ᴴ * _ * blankIn w = _
    rw [Matrix.mul_sum, Matrix.sum_mul, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hβ' : (β i : ℂ) ≠ 0 := by exact_mod_cast (hβ i).ne'
    rw [Matrix.mul_smul, Matrix.smul_mul, hUB, smul_smul, smul_smul]
    congr 1
    rw [Complex.ofReal_div]
    field_simp
  rwa [e] at h1

/-- **Sums of blocks.** The scale is the sum of the absolute coefficients times the scales, or any larger
number. The blocks use the same work, and the index register has `m` further spins. -/
theorem sum (hq : 2 ≤ q) {ι : Type*} [Fintype ι] {B : ι → Op V q} {D : ι → ℕ} {β : ι → ℝ}
    (h : ∀ i, HasBlock (D i) w (β i) (B i)) {c : ι → ℂ} (hα : 0 < α) (hc : ∑ i, ‖c i‖ * β i ≤ α) {m : ℕ}
    (hm : Fintype.card ι + 2 ≤ 2 ^ m) :
    HasBlock (sumDepth q m (Fintype.card V + w) (∑ i, D i)) (w + m) α (∑ i, c i • B i) := by
  refine sum_of_circuits h hα hc fun U γ hU hγ => ?_
  have h1 := sum_circuits hq hU hγ hm
  rwa [Fintype.card_sum, Fintype.card_fin] at h1

/-! ### Partial matrix elements and partial traces -/

section Partial
variable {B : Type*} [Fintype B] [DecidableEq B] {A : Op (V ⊕ B) q}

/-- The matrix element between two superpositions on the spins of `B` that are prepared by circuits. -/
theorem element (h : HasBlock d w α A) {P P' : Op B q} (hP : FreeDepth d₁ P) (hP' : FreeDepth d₂ P') :
    HasBlock (d₂ + d + d₁) (Fintype.card B + w) α
      (of fun i j => ∑ a, ∑ b, star (P' a 0) * A (Sum.elim i a) (Sum.elim j b) * P b 0) := by
  have h1 := ((h.circuit_mul (hP'.conjTranspose.along Function.Embedding.inr)).mul_circuit
    (hP.along Function.Embedding.inr)).compress (b := Fintype.card B)
      (Function.Embedding.inl : V ↪ V ⊕ B) (by simp)
  rwa [extendOp_star, element_eq] at h1

/-- **Partial matrix elements.** The matrix element `⟨x| A |y⟩` between two words on the spins of `B`. -/
theorem matrixElement (h : HasBlock d w α A) (x y : Word B q) :
    HasBlock (d + 2) (Fintype.card B + w) α (of fun i j => A (Sum.elim i x) (Sum.elim j y)) := by
  have hs (z : Word B q) : FreeDepth 1 (productOp fun b => siteShift (z b)) :=
    .layer (freeLayerOn_productOp fun b => siteShift_mem_unitary _)
  have hz (z a : Word B q) : productOp (fun b => siteShift (z b)) a 0 = if a = z then 1 else 0 := by
    rw [productOp_apply]
    simp only [siteShift, of_apply, Pi.zero_apply, zero_add]
    rw [Fintype.prod_ite_zero]
    exact if_congr ⟨fun H => funext H, fun H b => congrFun H b⟩ (prod_const_one) rfl
  have h1 := h.element (hs y) (hs x)
  have e : (of fun i j => ∑ a, ∑ b, star (productOp (fun b => siteShift (x b)) a 0) *
      A (Sum.elim i a) (Sum.elim j b) * productOp (fun b => siteShift (y b)) b 0 : Op V q) =
      of fun i j => A (Sum.elim i x) (Sum.elim j y) := by
    ext i j
    rw [of_apply, of_apply, sum_eq_single x, sum_eq_single y]
    · rw [hz, hz, if_pos rfl, if_pos rfl, star_one, one_mul, mul_one]
    · intro b _ hb
      rw [hz y b, if_neg hb, mul_zero]
    · exact fun h => absurd (mem_univ _) h
    · intro a _ ha
      refine sum_eq_zero fun b _ => ?_
      rw [hz x a, if_neg ha, star_zero, zero_mul, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  rw [e] at h1
  exact h1.mono (by omega) le_rfl

/-- **Matrix elements between unit vectors** on the spins of `B`. -/
theorem vectorElement (h : HasBlock d w α A) {u v : Word B q → ℂ} (hu : ∑ a, ‖u a‖ ^ 2 = 1)
    (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    HasBlock (d + 2 * synthDepth q (Fintype.card B)) (Fintype.card B + w) α
      (of fun i j => ∑ a, ∑ b, star (u a) * A (Sum.elim i a) (Sum.elim j b) * v b) := by
  obtain ⟨P, hP, hPv⟩ := exists_unitary_col (0 : Word B q) hv
  obtain ⟨P', hP', hPu⟩ := exists_unitary_col (0 : Word B q) hu
  have h1 := h.element (freeDepthOn_of_unitary hP (SupportedOn.univ P)).free
    (freeDepthOn_of_unitary hP' (SupportedOn.univ P')).free
  simp only [hPv, hPu, card_univ] at h1
  exact h1.mono (by omega) le_rfl

/-- **Normalized partial traces.** The average of the diagonal matrix elements over all words on the spins
of `B`. The input is one half of a maximally entangled pair at every spin of `B`. The scale does not
change. -/
theorem partialTrace (h : HasBlock d w α A) :
    HasBlock (d + 4) (2 * Fintype.card B + w) α
      (of fun i j => ((q : ℂ) ^ Fintype.card B)⁻¹ * ∑ b : Word B q, A (Sum.elim i b) (Sum.elim j b)) := by
  obtain ⟨C, hC, hCa⟩ := exists_adder (X := V) (B := B) (q := q)
  have hF : FreeDepth 1 (productOp fun _ : B => WordPhase.fourier q) :=
    .layer (freeLayerOn_productOp fun _ => Unitary.mem_iff.mpr
      ⟨mul_eq_one_comm.mp WordPhase.fourier_mul_star, WordPhase.fourier_mul_star⟩)
  have hCu := Unitary.mem_iff.mp hC.unitary
  rw [star_eq_conjTranspose] at hCu
  let σ (a : Word B q) : Equiv.Perm (Word (V ⊕ B) q) := Equiv.addRight (Sum.elim 0 a)
  have hσ (a : Word B q) := Unitary.mem_iff.mp (wordOp_unitary (σ a))
  -- the letters of the register are added before `A` and subtracted after it
  have h1 := ((h.extend (Function.Embedding.inl : V ⊕ B ↪ (V ⊕ B) ⊕ B)).circuit_mul
    hC.conjTranspose).mul_circuit hC
  have hS (a : Word B q) : Cᴴ * extendOp Function.Embedding.inl A * C *
      addWord Function.Embedding.inl (Sum.elim 0 a) = addWord Function.Embedding.inl (Sum.elim 0 a) *
        ((wordOp (σ a))ᴴ * A * wordOp (σ a)) := by
    have h2 : Cᴴ * addWord Function.Embedding.inl (Sum.elim 0 a) =
        addWord Function.Embedding.inl (Sum.elim 0 a) * (wordOp (σ a))ᴴ := by
      have h3 := congrArg (fun M => Cᴴ * M * (wordOp (σ a))ᴴ) (hCa a)
      dsimp only at h3
      rw [← Matrix.mul_assoc, hCu.1, Matrix.one_mul, Matrix.mul_assoc Cᴴ, Matrix.mul_assoc _ (wordOp _),
        ← star_eq_conjTranspose (wordOp _), (hσ a).2, Matrix.mul_one] at h3
      rw [← h3, star_eq_conjTranspose]
    rw [Matrix.mul_assoc _ C, hCa, ← Matrix.mul_assoc, Matrix.mul_assoc Cᴴ, extendOp_mul_addWord,
      ← Matrix.mul_assoc, h2]
    simp only [Matrix.mul_assoc]
    rfl
  have h2 := (h1.select hS hF hF).compress (b := Fintype.card B) (Function.Embedding.inl : V ↪ V ⊕ B)
    (by simp)
  have e : (addWord (Function.Embedding.inl : V ↪ V ⊕ B) 0)ᴴ *
      (∑ a, (star (productOp (fun _ : B => WordPhase.fourier q) a 0) *
        productOp (fun _ : B => WordPhase.fourier q) a 0) • ((wordOp (σ a))ᴴ * A * wordOp (σ a))) *
      addWord Function.Embedding.inl 0 =
      of fun i j => ((q : ℂ) ^ Fintype.card B)⁻¹ *
        ∑ b : Word B q, A (Sum.elim i b) (Sum.elim j b) := by
    have h3 (a : Word B q) : (addWord (Function.Embedding.inl : V ↪ V ⊕ B) 0)ᴴ *
        ((wordOp (σ a))ᴴ * A * wordOp (σ a)) * addWord Function.Embedding.inl 0 =
        A.submatrix (fun i => Sum.elim i a) fun i => Sum.elim i a := by
      have h4 := wordOp_addRight_mul_addWord (X := V) a
      have h5 : (addWord (Function.Embedding.inl : V ↪ V ⊕ B) (Sum.elim 0 a))ᴴ * A *
          addWord Function.Embedding.inl (Sum.elim 0 a) =
          A.submatrix (fun i => Sum.elim i a) fun i => Sum.elim i a := by
        rw [addWord_star_mul_mul]
        ext i j
        rw [submatrix_apply, fillWord_inl, fillWord_inl]
        rfl
      rw [← h5, ← h4, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
      rfl
    rw [sum_congr rfl fun a _ => by rw [fourier_col], ← smul_sum, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul, sum_congr rfl fun a _ => h3 a]
    ext i j
    rw [smul_apply, Matrix.sum_apply, of_apply, smul_eq_mul]
    rfl
  rw [e] at h2
  exact h2.mono (by omega) (by omega)

end Partial

/-- **Partial expectations.** `expect Z A` traces out the spins of `Z` and puts the normalized identity back
there. The spins of `Z` themselves are not touched. -/
theorem expect (h : HasBlock d w α A) (Z : Finset V) :
    HasBlock (d + 4) (2 * #Z + w) α (GibbsDepth.expect Z A) := by
  let f : V ↪ (Zᶜ : Finset V) ⊕ Z :=
    ⟨fun v => if hv : v ∈ Z then Sum.inr ⟨v, hv⟩ else Sum.inl ⟨v, mem_compl.mpr hv⟩, fun v v' h => by
      by_cases hv : v ∈ Z <;> by_cases hv' : v' ∈ Z <;> simp_all⟩
  have hf1 (v : V) (hv : v ∈ Z) : f v = Sum.inr ⟨v, hv⟩ := dif_pos hv
  have hf2 (v : V) (hv : v ∉ Z) : f v = Sum.inl ⟨v, mem_compl.mpr hv⟩ := dif_neg hv
  have hf (y : (Zᶜ : Finset V) ⊕ Z) : y ∈ univ.map f := by
    rcases y with y | y
    · exact mem_map.mpr ⟨y, mem_univ _, hf2 y (mem_compl.mp y.2)⟩
    · exact mem_map.mpr ⟨y, mem_univ _, hf1 y y.2⟩
  have h1 := ((h.extend f).partialTrace).extend (Function.Embedding.subtype (· ∈ (Zᶜ : Finset V)))
  rw [Fintype.card_coe] at h1
  convert h1 using 1
  ext i j
  have hu (k : Word V q) (b : Z → Fin q) : (fun v => (Sum.elim (fun x : (Zᶜ : Finset V) => k x) b :
      Word ((Zᶜ : Finset V) ⊕ Z) q) (f v)) = Function.updateFinset k Z b := by
    funext v
    by_cases hv : v ∈ Z
    · rw [hf1 v hv, Function.updateFinset, dif_pos hv]; rfl
    · rw [hf2 v hv, Function.updateFinset, dif_neg hv]; rfl
  rw [expect_apply, extendOp_apply]
  refine WordPhase.ite_congr' ⟨fun H y hy => H y ?_, fun H y hy => H y ?_⟩ ?_ rfl
  · by_contra hyZ
    exact hy (by simpa using hyZ)
  · simpa using hy
  · rw [of_apply]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [extendOp_apply, if_pos (show AgreeOff _ _ _ from fun y hy => absurd (hf y) hy)]
    change _ = A (fun v => (Sum.elim (fun x : (Zᶜ : Finset V) => i x) b) (f v))
      (fun v => (Sum.elim (fun x : (Zᶜ : Finset V) => j x) b) (f v))
    rw [hu, hu]

end HasBlock

end Rules

/-! ### Operators chosen by a register -/

section Choice
variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] {q : ℕ}

/-- The operator that acts as `A a` on the spins of `V` if the spins of `B` have the word `a`. -/
def choice (A : Word B q → Op V q) : Op (V ⊕ B) q :=
  of fun i j => if (fun b => i (Sum.inr b)) = (fun b => j (Sum.inr b)) then
    A (fun b => i (Sum.inr b)) (fun v => i (Sum.inl v)) (fun v => j (Sum.inl v)) else 0

omit [DecidableEq V] [DecidableEq B] in
theorem addWord_inl_apply (c : Word B q) (i : Word (V ⊕ B) q) (k : Word V q) [NeZero q] :
    addWord (Function.Embedding.inl : V ↪ V ⊕ B) (Sum.elim 0 c) i k =
      if (fun v => i (Sum.inl v)) = k ∧ (fun b => i (Sum.inr b)) = c then 1 else 0 := by
  rw [addWord, submatrix_apply, id, fillWord_inl, one_apply]
  refine if_congr ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩ rfl rfl
  funext x
  rcases x with x | x
  · exact congrFun h1 x
  · exact congrFun h2 x

/-- The register with the word `a` selects `A a`. -/
theorem choice_mul_addWord [NeZero q] (A : Word B q → Op V q) (a : Word B q) :
    choice A * addWord Function.Embedding.inl (Sum.elim 0 a) =
      addWord Function.Embedding.inl (Sum.elim 0 a) * A a := by
  ext i j
  rw [mul_addWord, submatrix_apply, id, fillWord_inl, mul_apply]
  simp only [addWord_inl_apply, choice, of_apply, Sum.elim_inl, Sum.elim_inr, ite_and, ite_mul, one_mul,
    zero_mul, sum_ite_eq, mem_univ, if_true]
  by_cases h : (fun b => i (Sum.inr b)) = a
  · subst h
    rfl
  · rw [if_neg h, if_neg h]

/-- A choice by some of the spins of a larger register. -/
theorem extendOp_choice_mul_addWord [NeZero q] {B' : Type*} [Fintype B'] [DecidableEq B'] (e : B' ↪ B)
    (A : Word B' q → Op V q) (a : Word B q) :
    extendOp ((Function.Embedding.refl V).sumMap e) (choice A) *
        addWord Function.Embedding.inl (Sum.elim 0 a) =
      addWord Function.Embedding.inl (Sum.elim 0 a) * A fun b => a (e b) := by
  let f : V ⊕ B' ↪ V ⊕ B := (Function.Embedding.refl V).sumMap e
  have h1 : (addWord Function.Embedding.inl (Sum.elim 0 a) : Matrix (Word (V ⊕ B) q) (Word V q) ℂ) =
      addWord f (Sum.elim 0 a) * addWord Function.Embedding.inl (Sum.elim 0 fun b => a (e b)) := by
    have := addWord_trans (Function.Embedding.inl : V ↪ V ⊕ B') f (Sum.elim 0 a : Word (V ⊕ B) q)
    rw [show (Function.Embedding.inl : V ↪ V ⊕ B').trans f = Function.Embedding.inl from rfl] at this
    rw [this]
    congr 2
    funext y
    rcases y with y | y <;> rfl
  rw [h1, ← Matrix.mul_assoc, extendOp_mul_addWord, Matrix.mul_assoc, choice_mul_addWord, Matrix.mul_assoc]

/-- A choice of blocks from a block of the operator that selects their circuits. -/
theorem HasBlock.choice_of_select [NeZero q] {A : Word B q → Op V q} {w w' d : ℕ} {α : ℝ} (hα : 0 < α)
    {U : Word B q → Op (V ⊕ Fin w) q} (hU : ∀ a, (blankIn w)ᴴ * U a * blankIn w = (α : ℂ)⁻¹ • A a)
    {S : Op ((V ⊕ Fin w) ⊕ B) q} (hS : HasBlock d w' 1 S)
    (hS1 : ∀ a, S * addWord Function.Embedding.inl (Sum.elim 0 a) =
      addWord Function.Embedding.inl (Sum.elim 0 a) * U a) :
    HasBlock d (w + w') α (GibbsDepth.choice A) := by
  let e : V ⊕ B ↪ (V ⊕ Fin w) ⊕ B := Function.Embedding.inl.sumMap (Function.Embedding.refl B)
  refine .of_unit hα ?_
  have h := hS.compress (b := w) e (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  convert h using 1
  ext i j
  have hfill (k : Word (V ⊕ B) q) : fillWord e 0 k =
      Sum.elim (Sum.elim (fun v => k (Sum.inl v)) 0) fun b => k (Sum.inr b) := by
    funext y
    rcases y with (y | y) | y
    · exact fillWord_apply e 0 k (Sum.inl y)
    · refine fillWord_off e 0 k fun v hv => ?_
      rcases v with v | v <;> cases hv
    · exact fillWord_apply e 0 k (Sum.inr y)
  have h1 := congrFun (congrFun (hS1 (fun b => j (Sum.inr b))) (fillWord e 0 i))
    (Sum.elim (fun v => j (Sum.inl v)) 0)
  have h2 := congrFun (congrFun (hU fun b => j (Sum.inr b)) fun v => i (Sum.inl v)) fun v => j (Sum.inl v)
  rw [blankIn, addWord_star_mul_mul, submatrix_apply, fillWord_inl, fillWord_inl] at h2
  rw [mul_addWord, submatrix_apply, id, fillWord_inl, mul_apply] at h1
  rw [addWord_star_mul_mul, submatrix_apply, hfill j]
  refine Eq.trans ?_ h1.symm
  simp only [addWord_inl_apply, hfill i, Sum.elim_inl, Sum.elim_inr, ite_and, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, if_true]
  rw [Matrix.smul_apply, GibbsDepth.choice, of_apply]
  by_cases hij : (fun b => i (Sum.inr b)) = fun b => j (Sum.inr b)
  · rw [if_pos hij, if_pos hij, hij]
    exact h2.symm
  · rw [if_neg hij, if_neg hij, smul_zero]

/-- **Choice of blocks.** Blocks of the same scale are applied under the control of a register. The scale
does not grow with the number of the choices. -/
theorem HasBlock.choice [NeZero q] {A : Word B q → Op V q} {D : Word B q → ℕ} {w : ℕ} {α : ℝ} (hα : 0 < α)
    (h : ∀ a, HasBlock (D a) w α (A a)) :
    HasBlock ((∑ a, D a) * ((Fintype.card V + w + 1) * synthDepth q (Fintype.card B + 2))) w α
      (GibbsDepth.choice A) := by
  choose _ U hU hUA using h
  obtain ⟨S, hS, hS1, -⟩ := exists_select (Function.Embedding.refl (Word B q)) hU univ
  rw [Fintype.card_sum, Fintype.card_fin] at hS
  exact choice_of_select (w' := 0) hα hUA (of_circuit hS) fun a => hS1 a (mem_univ a)

end Choice

/-! ### Phases on a word, and the triple angle -/

namespace HasBlock
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {d w : ℕ} {α : ℝ} {A : Op V q}

/-- A phase on a word on few spins has a block at scale one with one work spin. -/
theorem of_phase (hq : 2 ≤ q) (S : Finset V) (c : Word V q) {z : ℂ} (hz : ‖z‖ = 1) :
    HasBlock (2 * #S ^ 2 + 1) 1 1 (phase (letterProj S c) z) := by
  obtain ⟨G, hG, h⟩ := exists_phase_circuit (Function.Embedding.inl : V ↪ V ⊕ Fin 1) (h := Sum.inr 0) S c hq
    (fun v h => by cases h) hz
  refine ⟨one_pos, G, hG.free, ?_⟩
  change (addWord Function.Embedding.inl 0)ᴴ * G * addWord Function.Embedding.inl 0 = _
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, addWord_star_mul_self, Matrix.one_mul, Complex.ofReal_one,
    inv_one, one_smul]

/-- **The triple angle (Eq. (508)).** If `A` has a block at scale `α` then `3 B - 4 B B† B` for `B = A / α`
has a block at scale one, with three uses of the block of `A`. For `α = 2` this is `(3 A - A A† A) / 2`. -/
theorem tripleAngle (hq : 2 ≤ q) (h : HasBlock d w α A) :
    HasBlock (3 * d + 2 * (2 * w ^ 2 + 1) + 1) (w + 2) 1
      ((3 : ℂ) • ((α : ℂ)⁻¹ • A) -
        (4 : ℂ) • (((α : ℂ)⁻¹ • A) * ((α : ℂ)⁻¹ • A)ᴴ * ((α : ℂ)⁻¹ • A))) := by
  obtain ⟨-, U, hU, hUA⟩ := h
  have hneg : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  have hP := of_phase hq (univ.map (Function.Embedding.inl : V ↪ V ⊕ Fin w))ᶜ 0 hneg
  rw [card_work] at hP
  have h1 := ((((hP.circuit_mul hU).mul_circuit hU.conjTranspose).mul hP).mul_circuit hU).compress (b := w)
    (Function.Embedding.inl : V ↪ V ⊕ Fin w) (by simp)
  have h2 := h1.smul (c := -1) (by norm_num)
  have hUU := Unitary.mem_iff.mp hU.unitary
  rw [star_eq_conjTranspose] at hUU
  have e : (-1 : ℂ) • ((addWord (Function.Embedding.inl : V ↪ V ⊕ Fin w) 0)ᴴ *
      (U * phase (letterProj (univ.map (Function.Embedding.inl : V ↪ V ⊕ Fin w))ᶜ 0) (-1) * Uᴴ *
        phase (letterProj (univ.map (Function.Embedding.inl : V ↪ V ⊕ Fin w))ᶜ 0) (-1) * U) *
      addWord Function.Embedding.inl 0) = (3 : ℂ) • ((α : ℂ)⁻¹ • A) -
        (4 : ℂ) • (((α : ℂ)⁻¹ • A) * ((α : ℂ)⁻¹ • A)ᴴ * ((α : ℂ)⁻¹ • A)) := by
    rw [← hUA, ← blankIn_mul_star]
    change (-1 : ℂ) • ((blankIn w)ᴴ * _ * blankIn w) = _
    have hE := blankIn_star_mul_self (V := V) (q := q) w
    generalize (blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ) = E at hE ⊢
    have h3 : phase (E * Eᴴ) (-1) = 1 - (2 : ℂ) • (E * Eᴴ) := by
      rw [phase, show (-1 : ℂ) - 1 = -2 by norm_num, neg_smul, sub_eq_add_neg]
    have h4 : Eᴴ * (U * phase (E * Eᴴ) (-1) * Uᴴ * phase (E * Eᴴ) (-1) * U) * E =
        (4 : ℂ) • ((Eᴴ * U * E) * (Eᴴ * U * E)ᴴ * (Eᴴ * U * E)) - (3 : ℂ) • (Eᴴ * U * E) := by
      have e1 : (Eᴴ * U * E)ᴴ = Eᴴ * Uᴴ * E := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      have e2 : Eᴴ * (U * phase (E * Eᴴ) (-1) * Uᴴ * phase (E * Eᴴ) (-1) * U) * E =
          Eᴴ * (U * Uᴴ) * U * E - (2 : ℂ) • (Eᴴ * U * E * Eᴴ * (Uᴴ * U) * E) -
            (2 : ℂ) • (Eᴴ * (U * Uᴴ) * E * Eᴴ * U * E) +
            (4 : ℂ) • ((Eᴴ * U * E) * (Eᴴ * Uᴴ * E) * (Eᴴ * U * E)) := by
        rw [h3]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc, smul_sub, smul_smul]
        rw [show (2 : ℂ) * 2 = 4 by norm_num]
        abel
      rw [e2, hUU.1, hUU.2, e1]
      simp only [Matrix.mul_one]
      rw [hE, Matrix.one_mul, Matrix.mul_assoc (Eᴴ * U * E) Eᴴ E, hE, Matrix.mul_one,
        show (4 : ℂ) • ((Eᴴ * U * E) * (Eᴴ * Uᴴ * E) * (Eᴴ * U * E)) - (3 : ℂ) • (Eᴴ * U * E) =
          (4 : ℂ) • ((Eᴴ * U * E) * (Eᴴ * Uᴴ * E) * (Eᴴ * U * E)) - ((2 : ℂ) + 2 - 1) • (Eᴴ * U * E) by
          norm_num, sub_smul, add_smul, one_smul]
      abel
    rw [h4, neg_one_smul, neg_sub]
  rw [e, hneg, one_mul, one_mul] at h2
  exact h2.mono (by ring_nf; omega) (by omega)

end HasBlock

/-! ### Products of many blocks, sums of two blocks and series -/

namespace HasBlock
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {d d₁ d₂ w w₁ w₂ : ℕ}
  {α α₁ α₂ : ℝ} {A A₁ A₂ : Op V q}

/-- **Products of many blocks**, each with its own work. -/
theorem list_prod {ι : Type*} {l : List ι} {D W : ι → ℕ} {β : ι → ℝ} {B : ι → Op V q}
    (h : ∀ i ∈ l, HasBlock (D i) (W i) (β i) (B i)) :
    HasBlock (l.map D).sum (l.map W).sum (l.map β).prod (l.map B).prod := by
  induction l with
  | nil => exact one
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

/-- **Products with reuse of the work, in terms of the number of factors.** For `n` factors the number of
work spins is the largest one plus the logarithm of `n`, as in Section 4.2. -/
theorem list_prod_log (hq : 2 ≤ q) {ι : Type*} {l : List ι} {D : ι → ℕ} {β : ι → ℝ} {B : ι → Op V q}
    (h : ∀ i ∈ l, HasBlock (D i) w (β i) (B i)) :
    HasBlock ((l.map D).sum + 2 * l.length * (2 * (w + Nat.clog 2 l.length) ^ 2 + 2))
      (w + Nat.clog 2 l.length) (l.map β).prod (l.map B).prod := by
  refine (list_prod_reuse hq _ (Nat.le_pow_clog (by norm_num) _) h).mono ?_ le_rfl
  refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
  rcases Nat.lt_or_ge l.length 2 with hl | hl
  · rw [Nat.clog_of_right_le_one (by omega)]; omega
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < l.length by omega)
    have h2 : 0 < Nat.clog 2 l.length := Nat.clog_pos (by norm_num) hl
    have h3 : 2 ^ Nat.clog 2 l.length = 2 * 2 ^ (Nat.clog 2 l.length).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
    omega

/-- **Powers with reuse of the work.** -/
theorem pow (hq : 2 ≤ q) (h : HasBlock d w α A) {n k : ℕ} (hn : n ≤ 2 ^ k) :
    HasBlock (prodDepth w k (n * d)) (w + k) (α ^ n) (A ^ n) := by
  have := list_prod_reuse hq (D := fun _ : Unit => d) (β := fun _ => α) (B := fun _ => A) k
    (l := List.replicate n ()) (by simpa using hn) fun _ _ => h
  simpa using this

/-- The sum of two blocks. The index register has two spins. -/
theorem add (hq : 2 ≤ q) (h₁ : HasBlock d₁ w₁ α₁ A₁) (h₂ : HasBlock d₂ w₂ α₂ A₂) :
    HasBlock (sumDepth q 2 (Fintype.card V + max w₁ w₂) (d₁ + d₂)) (max w₁ w₂ + 2) (α₁ + α₂)
      (A₁ + A₂) := by
  have h := sum hq (ι := Fin 2) (D := ![d₁, d₂]) (β := ![α₁, α₂]) (B := ![A₁, A₂]) (w := max w₁ w₂)
    (fun i => by
      fin_cases i
      · exact h₁.mono le_rfl (le_max_left _ _)
      · exact h₂.mono le_rfl (le_max_right _ _)) (c := fun _ => 1) (add_pos h₁.pos h₂.pos)
    (by simp [Fin.sum_univ_two]) (m := 2) (by simp)
  simpa [Fin.sum_univ_two] using h

/-- The difference of two blocks. -/
theorem sub (hq : 2 ≤ q) (h₁ : HasBlock d₁ w₁ α₁ A₁) (h₂ : HasBlock d₂ w₂ α₂ A₂) :
    HasBlock (sumDepth q 2 (Fintype.card V + max w₁ w₂) (d₁ + d₂)) (max w₁ w₂ + 2) (α₁ + α₂)
      (A₁ - A₂) := by
  have h := sum hq (ι := Fin 2) (D := ![d₁, d₂]) (β := ![α₁, α₂]) (B := ![A₁, A₂]) (w := max w₁ w₂)
    (fun i => by
      fin_cases i
      · exact h₁.mono le_rfl (le_max_left _ _)
      · exact h₂.mono le_rfl (le_max_right _ _)) (c := ![1, -1]) (add_pos h₁.pos h₂.pos)
    (by simp [Fin.sum_univ_two]) (m := 2) (by simp)
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using h

/-- **Partial sums of a series.** The blocks use the same work. -/
theorem partialSum (hq : 2 ≤ q) {n m : ℕ} (hm : n + 2 ≤ 2 ^ m) {B : ℕ → Op V q} {D : ℕ → ℕ} {β : ℕ → ℝ}
    (h : ∀ i < n, HasBlock (D i) w (β i) (B i)) {c : ℕ → ℂ} (hα : 0 < α)
    (hc : ∑ i ∈ range n, ‖c i‖ * β i ≤ α) :
    HasBlock (sumDepth q m (Fintype.card V + w) (∑ i ∈ range n, D i)) (w + m) α
      (∑ i ∈ range n, c i • B i) := by
  have h2 := sum hq (fun i : Fin n => h i i.2) (c := fun i : Fin n => c i) hα
    (by rwa [← sum_range fun i => ‖c i‖ * β i]) (m := m) (by simpa using hm)
  rwa [← sum_range fun i => c i • B i, ← sum_range D] at h2

/-- **Polynomials of a block.** The scale is `∑ |c_i| α^i` or any larger number. The powers use `k` further
work spins and the sum uses `m`. -/
theorem powerSum (hq : 2 ≤ q) (h : HasBlock d w α A) {n k m : ℕ} (hk : n ≤ 2 ^ k) (hm : n + 2 ≤ 2 ^ m)
    (c : ℕ → ℂ) {β : ℝ} (hβ : 0 < β) (hc : ∑ i ∈ range n, ‖c i‖ * α ^ i ≤ β) :
    HasBlock (sumDepth q m (Fintype.card V + (w + k)) (n * prodDepth w k (n * d))) (w + k + m) β
      (∑ i ∈ range n, c i • A ^ i) := by
  have h1 (i : ℕ) (hi : i < n) : HasBlock (prodDepth w k (n * d)) (w + k) (α ^ i) (A ^ i) :=
    (h.pow hq (hi.le.trans hk)).mono (Nat.add_le_add_right (Nat.mul_le_mul_right d hi.le) _) le_rfl
  have h2 := partialSum hq hm h1 hβ hc
  rwa [sum_const, card_range, smul_eq_mul] at h2

/-- **The tail of a convergent series of blocks** is bounded by the scales. -/
theorem series_tail {B : ℕ → Op V q} {D W : ℕ → ℕ} {β : ℕ → ℝ} (h : ∀ i, HasBlock (D i) (W i) (β i) (B i))
    {c : ℕ → ℂ} (hc : Summable fun i => ‖c i‖ * β i) :
    Summable (fun i => c i • B i) ∧
      ∀ n, ‖∑' i, c i • B i - ∑ i ∈ range n, c i • B i‖ ≤ ∑' i, ‖c (i + n)‖ * β (i + n) := by
  have hn (i : ℕ) : ‖c i • B i‖ ≤ ‖c i‖ * β i := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h i).norm_le (norm_nonneg _)
  have hs : Summable fun i => c i • B i := .of_norm_bounded hc hn
  refine ⟨hs, fun n => ?_⟩
  rw [← hs.sum_add_tsum_nat_add n, add_sub_cancel_left]
  exact tsum_of_norm_bounded ((summable_nat_add_iff n).mpr hc).hasSum fun i => hn (i + n)

/-- The tail of a power series in a block. -/
theorem powerSeries_tail (h : HasBlock d w α A) {c : ℕ → ℂ} (hc : Summable fun i => ‖c i‖ * α ^ i) :
    Summable (fun i => c i • A ^ i) ∧
      ∀ n, ‖∑' i, c i • A ^ i - ∑ i ∈ range n, c i • A ^ i‖ ≤ ∑' i, ‖c (i + n)‖ * α ^ (i + n) := by
  have h1 (i : ℕ) : HasBlock ((List.replicate i ()).map fun _ => d).sum
      ((List.replicate i ()).map fun _ => w).sum (α ^ i) (A ^ i) := by
    have := list_prod (l := List.replicate i ()) (D := fun _ => d) (W := fun _ => w) (β := fun _ => α)
      (B := fun _ => A) fun _ _ => h
    simpa using this
  exact series_tail h1 hc

end HasBlock

/-! ### Polynomial costs of sums and series -/

namespace Blocks.PolyBound
variable {ι : Type*} {s fv fd fw fn : ι → ℕ}

theorem prodDepth (hw : PolyBound s fw) (hn : PolyBound s fn) (hd : PolyBound s fd) :
    PolyBound s fun i => GibbsDepth.prodDepth (fw i) (Blocks.indexSize (fn i)) (fd i) :=
  hd.add ((hn.two_pow_indexSize.mono fun _ => Nat.sub_le _ 1).mul
    (((PolyBound.const 2).mul ((hw.add hn.indexSize).pow 2)).add (.const 2)))

theorem sumDepth (q : ℕ) (hn : PolyBound s fn) (hv : PolyBound s fv) (hd : PolyBound s fd) :
    PolyBound s fun i => GibbsDepth.sumDepth q (Blocks.indexSize (fn i)) (fv i) (fd i) :=
  ((PolyBound.const 2).mul (hn.synthDepth q 0)).add
    (hd.mul ((hv.add (.const 1)).mul (hn.synthDepth q 2)))

theorem amplifyDepth (α : ℝ) (hd : PolyBound s fd) (hw : PolyBound s fw) :
    PolyBound s fun i => GibbsDepth.amplifyDepth α (fd i) (2 * (fw i + 1) ^ 2 + 1) :=
  (((PolyBound.const (2 * ⌈α⌉₊ + 1)).mul (hd.add (.const 1))).add ((PolyBound.const (2 * ⌈α⌉₊)).mul
    (((PolyBound.const 2).mul ((hw.add (.const 1)).pow 2)).add (.const 1)))).add (.const 1)

end Blocks.PolyBound

namespace HasBlock

/-- **Sums of blocks with polynomial cost.** The constants depend only on `q`. -/
theorem sum_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (ι : Type v) [Fintype ι] (T : ι → ℕ) (β : ι → ℝ) (B : ι → Op V q) (c : ι → ℂ) (α : ℝ),
    (∀ i, HasBlock (T i) (T i) (β i) (B i)) → 0 < α → ∑ i, ‖c i‖ * β i ≤ α →
    HasBlock (C * (Fintype.card V + Fintype.card ι + ∑ i, T i + 1) ^ K)
      (C * (Fintype.card V + Fintype.card ι + ∑ i, T i + 1) ^ K) α (∑ i, c i • B i) := by
  let s : ℕ × ℕ × ℕ → ℕ := fun p => p.1 + p.2.1 + p.2.2
  have key : PolyBound s fun p =>
      sumDepth q (indexSize p.2.1) (p.1 + p.2.2) p.2.2 + (p.2.2 + indexSize p.2.1) := by
    have h1 : PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
    have h2 : PolyBound s fun p => p.2.1 := .of_le fun p => by simp only [s]; omega
    have h3 : PolyBound s fun p => p.2.2 := .of_le fun p => by simp only [s]; omega
    exact (h2.sumDepth q (h1.add h3) h3).add (h3.add h2.indexSize)
  obtain ⟨C, K, key⟩ := key
  refine ⟨C, K, fun V _ _ ι _ T β B c α h hα hc => ?_⟩
  have hk := key (Fintype.card V, Fintype.card ι, ∑ i, T i)
  have h1 := HasBlock.sum hq (w := ∑ i, T i) (fun i => (h i).mono le_rfl
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))) (c := c) hα hc
    (m := indexSize (Fintype.card ι)) (indexSize_spec _)
  exact h1.mono ((Nat.le_add_right _ _).trans hk) ((Nat.le_add_left _ _).trans hk)

/-- **Convergent series of blocks with polynomial cost.** If the scales `|c_i| β_i` are summable, then the
partial sums have blocks at the sum of all scales, and the scales bound the tail. The constants depend only
on `q`. -/
theorem series_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (T : ℕ → ℕ) (β : ℕ → ℝ) (B : ℕ → Op V q) (c : ℕ → ℂ) (α : ℝ),
    (∀ i, HasBlock (T i) (T i) (β i) (B i)) → (Summable fun i => ‖c i‖ * β i) → 0 < α →
    ∑' i, ‖c i‖ * β i ≤ α → ∀ n : ℕ,
    HasBlock (C * (Fintype.card V + n + ∑ i ∈ range n, T i + 1) ^ K)
      (C * (Fintype.card V + n + ∑ i ∈ range n, T i + 1) ^ K) α (∑ i ∈ range n, c i • B i) ∧
    ‖∑' i, c i • B i - ∑ i ∈ range n, c i • B i‖ ≤ ∑' i, ‖c (i + n)‖ * β (i + n) := by
  obtain ⟨C, K, key⟩ := sum_poly.{u, 0} q hq
  refine ⟨C, K, fun V _ _ T β B c α h hc hα hcα n => ⟨?_, (series_tail h hc).2 n⟩⟩
  have h1 := key V (Fin n) (fun i => T i) (fun i => β i) (fun i => B i) (fun i => c i) α (fun i => h i) hα (by
    rw [← sum_range fun i => ‖c i‖ * β i]
    exact (hc.sum_le_tsum _ fun i _ => mul_nonneg (norm_nonneg _) (h i).pos.le).trans hcα)
  rwa [← sum_range fun i => c i • B i, ← sum_range T, Fintype.card_fin] at h1

/-- **Polynomials of a block with polynomial cost.** For `n` terms the scale is `∑ |c_i| α^i` or any larger
number. The constants depend only on `q`. -/
theorem powerSum_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) [Fintype V]
    [DecidableEq V] (T : ℕ) (α : ℝ) (A : Op V q), HasBlock T T α A → ∀ (n : ℕ) (c : ℕ → ℂ) (β : ℝ),
    0 < β → ∑ i ∈ range n, ‖c i‖ * α ^ i ≤ β →
    HasBlock (C * (Fintype.card V + T + n + 1) ^ K) (C * (Fintype.card V + T + n + 1) ^ K) β
      (∑ i ∈ range n, c i • A ^ i) := by
  let s : ℕ × ℕ × ℕ → ℕ := fun p => p.1 + p.2.1 + p.2.2
  have key : PolyBound s fun p => sumDepth q (indexSize p.2.2) (p.1 + (p.2.1 + indexSize p.2.2))
      (p.2.2 * prodDepth p.2.1 (indexSize p.2.2) (p.2.2 * p.2.1)) +
        (p.2.1 + indexSize p.2.2 + indexSize p.2.2) := by
    have h1 : PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
    have h2 : PolyBound s fun p => p.2.1 := .of_le fun p => by simp only [s]; omega
    have h3 : PolyBound s fun p => p.2.2 := .of_le fun p => by simp only [s]; omega
    exact (h3.sumDepth q (h1.add (h2.add h3.indexSize)) (h3.mul (h2.prodDepth h3 (h3.mul h2)))).add
      ((h2.add h3.indexSize).add h3.indexSize)
  obtain ⟨C, K, key⟩ := key
  refine ⟨C, K, fun V _ _ T α A h n c β hβ hc => ?_⟩
  have hk := key (Fintype.card V, T, n)
  have h1 := h.powerSum hq (n := n) (k := indexSize n) (m := indexSize n)
    ((Nat.le_add_right n 2).trans (indexSize_spec n)) (indexSize_spec n) c hβ hc
  exact h1.mono ((Nat.le_add_right _ _).trans hk) ((Nat.le_add_left _ _).trans hk)

end HasBlock

/-! ### Composition of approximate circuits -/

section Compose
variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype X]
  [DecidableEq X] {q : ℕ} [NeZero q] {d d' d₁ d₂ w w' : ℕ} {α δ δ' δ₁ δ₂ : ℝ}

/-- **Composition.** The work is returned blank and is used again. Depths and errors add. -/
theorem ApproxIso.comp {e : V ↪ W} {f : W ↪ X} {U₁ : Matrix (Word W q) (Word V q) ℂ}
    {U₂ : Matrix (Word X q) (Word W q) ℂ} (h₂ : ApproxIso d₂ w δ₂ f U₂) (h₁ : ApproxIso d₁ w δ₁ e U₁)
    (hU₁ : ‖U₁‖ ≤ 1) : ApproxIso (d₂ + d₁) w (δ₂ + δ₁) (e.trans f) (U₂ * U₁) := by
  obtain ⟨S₁, hS₁, h₁⟩ := h₁
  obtain ⟨S₂, hS₂, h₂⟩ := h₂
  let g : W ⊕ Fin w ↪ X ⊕ Fin w := f.sumMap (Function.Embedding.refl _)
  refine ⟨S₂ * extendOp g S₁, hS₂.mul (hS₁.along g), ?_⟩
  have e1 : (addWord ((e.trans f).trans Function.Embedding.inl) 0 :
      Matrix (Word (X ⊕ Fin w) q) (Word V q) ℂ) =
      addWord g 0 * addWord (e.trans Function.Embedding.inl) 0 :=
    addWord_zero_trans (e.trans Function.Embedding.inl) g
  have e2 : (addWord (f.trans Function.Embedding.inl) 0 : Matrix (Word (X ⊕ Fin w) q) (Word W q) ℂ) =
      addWord g 0 * blankIn w := addWord_zero_trans Function.Embedding.inl g
  have h3 : ‖S₂‖ ≤ 1 := norm_isometry_le (Unitary.mem_iff.mp hS₂.unitary).1
  have h4 : ‖addWord g (0 : Word (X ⊕ Fin w) q)‖ ≤ 1 := norm_addWord_le g 0
  rw [e2] at h₂
  rw [e1]
  have h5 : extendOp g S₁ * addWord g 0 = addWord g 0 * S₁ := extendOp_mul_addWord g 0 S₁
  generalize addWord g (0 : Word (X ⊕ Fin w) q) = b at h₂ h4 h5 ⊢
  generalize (addWord (e.trans Function.Embedding.inl) 0 : Matrix (Word (W ⊕ Fin w) q) (Word V q) ℂ) = a
    at h₁ ⊢
  generalize (blankIn w : Matrix (Word (W ⊕ Fin w) q) (Word W q) ℂ) = c at h₁ h₂ ⊢
  have e3 : S₂ * extendOp g S₁ * (b * a) - blankIn w * (U₂ * U₁) =
      S₂ * (b * (S₁ * a - c * U₁)) + (S₂ * (b * c) - blankIn w * U₂) * U₁ := by
    have : S₂ * extendOp g S₁ * (b * a) = S₂ * (b * (S₁ * a)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ b, h5]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  have h6 : ‖S₂ * (b * (S₁ * a - c * U₁))‖ ≤ δ₁ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h3).trans ?_)
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h4).trans h₁)
  have h7 : ‖(S₂ * (b * c) - blankIn w * U₂) * U₁‖ ≤ δ₂ :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hU₁).trans h₂)
  linarith

namespace ApproxOn
variable {U U₁ U₂ : Op V q}

/-- A circuit implements itself exactly. -/
theorem of_circuit (h : FreeDepth d U) : ApproxOn d 0 0 U := by
  refine ⟨extendOp Function.Embedding.inl U, h.along _, le_of_eq ?_⟩
  rw [blankIn, extendOp_mul_addWord, sub_self, norm_zero]

theorem mono (h : ApproxOn d w δ U) (hd : d ≤ d') (hw : w ≤ w') (hδ : δ ≤ δ') :
    ApproxOn d' w' δ' U := by
  obtain ⟨S, hS, h⟩ := h
  exact .of_embedding Function.Embedding.inl (by simpa using hw) (hS.mono_depth hd) (h.trans hδ)

/-- The target may be changed at the cost of the difference. -/
theorem congr (h : ApproxOn d w δ₁ U₁) (hU : ‖U₁ - U₂‖ ≤ δ₂) : ApproxOn d w (δ₁ + δ₂) U₂ := by
  obtain ⟨S, hS, h⟩ := h
  refine ⟨S, hS, ?_⟩
  have e : S * blankIn w - blankIn w * U₂ = (S * blankIn w - blankIn w * U₁) + blankIn w * (U₁ - U₂) := by
    rw [Matrix.mul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h ((Matrix.l2_opNorm_mul _ _).trans ?_))
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_addWord_le _ _)).trans hU

/-- **Composition of approximate circuits.** Depths and errors add, and the work is used again. -/
theorem mul (h₁ : ApproxOn d₁ w δ₁ U₁) (h₂ : ApproxOn d₂ w δ₂ U₂) (hU₂ : ‖U₂‖ ≤ 1) :
    ApproxOn (d₁ + d₂) w (δ₁ + δ₂) (U₁ * U₂) :=
  ApproxIso.comp (e := Function.Embedding.refl V) (f := Function.Embedding.refl V) h₁ h₂ hU₂

theorem list_prod {ι : Type*} {l : List ι} {U : ι → Op V q} {D : ι → ℕ} {η : ι → ℝ}
    (h : ∀ i ∈ l, ApproxOn (D i) w (η i) (U i)) (hU : ∀ i ∈ l, ‖U i‖ ≤ 1) :
    ApproxOn (l.map D).sum w (l.map η).sum (l.map U).prod := by
  have hprod : ∀ l' : List ι, (∀ i ∈ l', ‖U i‖ ≤ 1) → ‖(l'.map U).prod‖ ≤ 1 := by
    intro l' h'
    induction l' with
    | nil => exact norm_isometry_le (by simp)
    | cons i l' ih =>
      rw [List.map_cons, List.prod_cons]
      exact (norm_mul_le _ _).trans (mul_le_one₀ (h' i (by simp)) (norm_nonneg _)
        (ih fun j hj => h' j (by simp [hj])))
  induction l with
  | nil => exact (of_circuit (.one _ 0)).mono le_rfl (Nat.zero_le _) le_rfl
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, List.sum_cons]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])) fun j hj => hU j (by simp [hj]))
      (hprod l fun j hj => hU j (by simp [hj]))

/-- Powers of an approximate circuit. -/
theorem pow (h : ApproxOn d w δ U) (hU : ‖U‖ ≤ 1) (n : ℕ) : ApproxOn (n * d) w (n * δ) (U ^ n) := by
  have := list_prod (l := List.replicate n ()) (U := fun _ => U) (D := fun _ => d) (η := fun _ => δ)
    (fun _ _ => h) fun _ _ => hU
  simpa using this

/-- The adjoint of a unitary. -/
theorem conjTranspose (h : ApproxOn d w δ U) (hU : U ∈ unitary (Op V q)) : ApproxOn d w δ Uᴴ := by
  obtain ⟨S, hS, h⟩ := h
  refine ⟨Sᴴ, hS.conjTranspose, ?_⟩
  have h1 := Unitary.mem_iff.mp hS.unitary
  have h2 := Unitary.mem_iff.mp hU
  rw [star_eq_conjTranspose] at h1 h2
  generalize (blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ) = E at h ⊢
  have e : Sᴴ * E - E * Uᴴ = -(Sᴴ * (S * E - E * U) * Uᴴ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc Sᴴ S, h1.1, Matrix.one_mul,
      Matrix.mul_assoc Sᴴ, Matrix.mul_assoc E, h2.2, Matrix.mul_one]
    abel
  rw [e, norm_neg]
  refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_)
  · rw [Matrix.l2_opNorm_conjTranspose]
    exact norm_isometry_le h2.1
  · refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans h)
    rw [Matrix.l2_opNorm_conjTranspose]
    exact norm_isometry_le h1.1

/-- More spins, on which the unitary acts as the identity. -/
theorem extend (h : ApproxOn d w δ U) (e : V ↪ W) : ApproxOn d w δ (extendOp e U) := by
  obtain ⟨S, hS, h⟩ := h
  exact ⟨_, hS.along (e.sumMap (Function.Embedding.refl _)), by rwa [norm_defect_extend hS.unitary]⟩

/-- The matrix element of an approximate circuit between blank work is an exact block at scale one. -/
theorem exists_block (h : ApproxOn d w δ U) : ∃ A : Op V q, HasBlock d w 1 A ∧ ‖A - U‖ ≤ δ := by
  obtain ⟨S, hS, h⟩ := h
  refine ⟨(blankIn w)ᴴ * S * blankIn w, ⟨one_pos, S, hS, by rw [Complex.ofReal_one, inv_one, one_smul]⟩, ?_⟩
  have h1 := norm_blankIn_star_le (V := V) (q := q) w
  have h2 := blankIn_star_mul_self (V := V) (q := q) w
  generalize (blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ) = E at h h1 h2 ⊢
  have e : Eᴴ * S * E - U = Eᴴ * (S * E - E * U) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc _ E U, h2, Matrix.one_mul, Matrix.mul_assoc]
  rw [e]
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h1).trans h)

end ApproxOn

end Compose

/-! ### Sums and choices in low depth -/

section Low
variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q]
  {w n k : ℕ} {α : ℝ}

/-- An exact circuit with clean work is a block at scale one. -/
theorem ApproxOn.toBlock {d : ℕ} {U : Op V q} (h : ApproxOn d w 0 U) : HasBlock d w 1 U := by
  obtain ⟨A, hA, h⟩ := h.exists_block
  rwa [sub_eq_zero.mp (norm_le_zero_iff.mp h)] at hA

/-- The circuits are selected one after the other with copies of the control. The helper spins are returned
blank and are used again. -/
theorem Blocks.exists_select_low (hq : 2 ≤ q) {ι : Type*} (x : ι ↪ Word B q) {U : ι → Op V q} {D : ι → ℕ}
    (hU : ∀ i, FreeDepth (D i) (U i)) (hn : Fintype.card V + 1 ≤ n) (hk : n ≤ 2 ^ k) (s : Finset ι) :
    ∃ S : Op (V ⊕ B) q, ApproxOn ((∑ i ∈ s, D i) * synthDepth q 3 +
        #s * (2 * (synthDepth q (Fintype.card B + 1) + k))) n 0 S ∧ ‖S‖ ≤ 1 ∧
      (∀ i ∈ s, S * addWord Function.Embedding.inl (Sum.elim 0 (x i)) =
        addWord Function.Embedding.inl (Sum.elim 0 (x i)) * U i) ∧
      ∀ a, (∀ i ∈ s, x i ≠ a) → S * addWord Function.Embedding.inl (Sum.elim 0 a) =
        addWord Function.Embedding.inl (Sum.elim 0 a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, (ApproxOn.of_circuit (.one _ 0)).mono (Nat.zero_le _) (Nat.zero_le _) le_rfl,
      norm_isometry_le (by simp), by simp, fun a _ => Matrix.one_mul _⟩
  | insert j s hj ih =>
    obtain ⟨S, hS, hS', h1, h2⟩ := ih
    let P : Word (V ⊕ B) q → Prop := fun w => (fun b => w (Sum.inr b)) = x j
    have hP : ReadsOn (univ.map (Function.Embedding.inr : B ↪ V ⊕ B)) P := fun w w' hw => by
      have : (fun b => w (Sum.inr b)) = fun b => w' (Sum.inr b) :=
        funext fun b => hw _ (mem_map_of_mem _ (mem_univ b))
      change _ = _ ↔ _ = _
      rw [this]
    have hd : Disjoint (univ.map (Function.Embedding.inr : B ↪ V ⊕ B))
        (univ.map (Function.Embedding.inl : V ↪ V ⊕ B)) := by
      rw [disjoint_left]
      intro y hy hy'
      obtain ⟨b, -, rfl⟩ := mem_map.mp hy
      obtain ⟨v, -, h⟩ := mem_map.mp hy'
      cases h
    have hUj := (hU j).extend (Function.Embedding.inl : V ↪ V ⊕ B)
    obtain ⟨C, hC, hC'⟩ := hUj.exists_controlled hq hP hd (n := n) (k := k)
      (by rwa [card_map, card_univ]) hk
    rw [card_map, card_univ] at hC
    have hC1 : ApproxOn (D j * synthDepth q 3 + 2 * (synthDepth q (Fintype.card B + 1) + k)) n 0
        (controlled P (extendOp Function.Embedding.inl (U j))) :=
      ⟨C, hC, by rw [hC', sub_self, norm_zero]⟩
    have hC2 : ‖controlled P (extendOp (Function.Embedding.inl : V ↪ V ⊕ B) (U j))‖ ≤ 1 :=
      norm_isometry_le (Unitary.mem_iff.mp (controlled_unitary hP hUj.supportedOn hd hUj.unitary)).1
    have key (a : Word B q) := controlled_mul_addWord (e := (Function.Embedding.inl : V ↪ V ⊕ B))
      (c := Sum.elim 0 a) (P := P) (p := a = x j) (fun w => by
        change (fun b => fillWord _ _ w (Sum.inr b)) = x j ↔ _
        rw [fillWord_inl]; rfl) (extendOp_mul_addWord Function.Embedding.inl (Sum.elim 0 a) (U j))
    refine ⟨controlled P (extendOp Function.Embedding.inl (U j)) * S, ?_, ?_, fun i hi => ?_, fun a ha => ?_⟩
    · refine (hC1.mul hS hS').mono (le_of_eq ?_) le_rfl (by simp)
      rw [sum_insert hj, card_insert_of_notMem hj]
      ring
    · exact (norm_mul_le _ _).trans (mul_le_one₀ hC2 (norm_nonneg _) hS')
    · rcases mem_insert.mp hi with rfl | hi
      · rw [Matrix.mul_assoc, h2 (x i) fun k hk h => hj (by rwa [← x.injective h]), (key _).1 rfl]
      · have hij : x i ≠ x j := fun h => hj (x.injective h ▸ hi)
        rw [Matrix.mul_assoc, h1 i hi, ← Matrix.mul_assoc, (key _).2 hij]
    · rw [Matrix.mul_assoc, h2 a fun i hi => ha i (mem_insert_of_mem hi),
        (key a).2 fun h => ha j (mem_insert_self j s) h.symm]

/-- **Sums of blocks in low depth.** With `n` further blank spins the controls are copied. The depth has no
factor that depends on the number of spins. For `c` terms it is `C (∑ D_i + c log n)` and the depth of the
preparation of the index. -/
theorem HasBlock.sum_low (hq : 2 ≤ q) {ι : Type*} [Fintype ι] {B : ι → Op V q} {D : ι → ℕ} {β : ι → ℝ}
    (h : ∀ i, HasBlock (D i) w (β i) (B i)) {c : ι → ℂ} (hα : 0 < α) (hc : ∑ i, ‖c i‖ * β i ≤ α) {m : ℕ}
    (hm : Fintype.card ι + 2 ≤ 2 ^ m) (hn : Fintype.card V + w + 1 ≤ n) (hk : n ≤ 2 ^ k) :
    HasBlock (lowSumDepth q m k (Fintype.card ι) (∑ i, D i)) (w + (m + n)) α (∑ i, c i • B i) := by
  refine sum_of_circuits h hα hc fun U γ hU hγ => sum_of_select hq hm (fun x => ?_) hγ
  obtain ⟨S, hS, -, h1, h2⟩ := exists_select_low hq x hU (by rwa [Fintype.card_sum, Fintype.card_fin]) hk univ
  rw [Fintype.card_fin, card_univ] at hS
  exact ⟨S, hS.toBlock, fun i => h1 i (mem_univ i), fun a ha => h2 a fun i _ => ha i⟩

/-- **Choice of blocks in low depth**, with `n` further blank spins for copies of the control. -/
theorem HasBlock.choice_low (hq : 2 ≤ q) {A : Word B q → Op V q} {D : Word B q → ℕ} (hα : 0 < α)
    (h : ∀ a, HasBlock (D a) w α (A a)) (hn : Fintype.card V + w + 1 ≤ n) (hk : n ≤ 2 ^ k) :
    HasBlock ((∑ a, D a) * synthDepth q 3 +
      q ^ Fintype.card B * (2 * (synthDepth q (Fintype.card B + 1) + k))) (w + n) α
        (GibbsDepth.choice A) := by
  choose _ U hU hUA using h
  obtain ⟨S, hS, -, h1, -⟩ := exists_select_low hq (Function.Embedding.refl (Word B q)) hU
    (by rwa [Fintype.card_sum, Fintype.card_fin]) hk univ
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hS
  exact choice_of_select hα hUA hS.toBlock fun a => h1 a (mem_univ a)

end Low

/-! ### Parallel composition -/

section Parallel
variable {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
  [DecidableEq V₂] {q : ℕ} [NeZero q] {d w₁ w₂ : ℕ} {α₁ α₂ δ₁ δ₂ : ℝ}

/-- **Parallel composition of blocks** on disjoint sets of spins. Scales multiply, the work adds, and the
depth does not grow. -/
theorem HasBlock.par {A₁ : Op V₁ q} {A₂ : Op V₂ q} (h₁ : HasBlock d w₁ α₁ A₁) (h₂ : HasBlock d w₂ α₂ A₂)
    (e₁ : V₁ ↪ V) (e₂ : V₂ ↪ V) (he : ∀ x y, e₁ x ≠ e₂ y) :
    HasBlock d (w₁ + w₂) (α₁ * α₂) (extendOp e₁ A₁ * extendOp e₂ A₂) := by
  obtain ⟨hα₁, S₁, hS₁, h₁⟩ := h₁
  obtain ⟨hα₂, S₂, hS₂, h₂⟩ := h₂
  refine .of_embedding (Function.Embedding.inl.trans (reg₁ V w₁ w₂)) (by simp [add_assoc])
    (mul_pos hα₁ hα₂) (par_circuits hS₁ hS₂ e₁ e₂ he) ?_
  rw [mul_element, blankIn_extend, blankIn_extend, h₁, h₂, map_smul, map_smul, smul_mul_smul_comm,
    Complex.ofReal_mul, mul_inv]

/-- **Parallel composition of approximate circuits** on disjoint sets of spins. The errors add and the depth
does not grow. -/
theorem ApproxOn.par {U₁ : Op V₁ q} {U₂ : Op V₂ q} (h₁ : ApproxOn d w₁ δ₁ U₁) (h₂ : ApproxOn d w₂ δ₂ U₂)
    (hU₂ : ‖U₂‖ ≤ 1) (e₁ : V₁ ↪ V) (e₂ : V₂ ↪ V) (he : ∀ x y, e₁ x ≠ e₂ y) :
    ApproxOn d (w₁ + w₂) (δ₁ + δ₂) (extendOp e₁ U₁ * extendOp e₂ U₂) := by
  obtain ⟨S₁, hS₁, h₁⟩ := h₁
  obtain ⟨S₂, hS₂, h₂⟩ := h₂
  refine .of_embedding (Function.Embedding.inl.trans (reg₁ V w₁ w₂)) (by simp [add_assoc])
    (par_circuits hS₁ hS₂ e₁ e₂ he) ?_
  rw [← norm_defect_extend hS₁.unitary e₁] at h₁
  rw [← norm_defect_extend hS₂.unitary e₂] at h₂
  have hT₁ := norm_isometry_le (Unitary.mem_iff.mp (extendOp_unitary (reg₁ V w₁ w₂)
    (extendOp_unitary (e₁.sumMap (Function.Embedding.refl _)) hS₁.unitary))).1
  have hE₁ : (addWord (Function.Embedding.inl.trans (reg₁ V w₁ w₂)) 0 :
      Matrix (Word ((V ⊕ Fin w₁) ⊕ Fin w₂) q) (Word V q) ℂ) = addWord (reg₁ V w₁ w₂) 0 * blankIn w₁ :=
    addWord_zero_trans _ _
  have hE₂ : (addWord (Function.Embedding.inl.trans (reg₁ V w₁ w₂)) 0 :
      Matrix (Word ((V ⊕ Fin w₁) ⊕ Fin w₂) q) (Word V q) ℂ) = addWord (reg₂ V w₁ w₂) 0 * blankIn w₂ :=
    addWord_zero_trans Function.Embedding.inl (reg₂ V w₁ w₂)
  rw [hE₁]
  exact par_defect (extendOp_mul_addWord _ 0 _) (extendOp_mul_addWord _ 0 _) (hE₁.symm.trans hE₂) hT₁
    (norm_addWord_le _ _) (norm_addWord_le _ _) (by rwa [norm_extendOp]) h₁ h₂

variable {ι : Type*} {R : ι → Finset V} {W : ι → ℕ}

/-- **Parallel composition of many blocks** on pairwise disjoint sets of spins. -/
theorem HasBlock.parallel {l : List ι} (hR : l.Pairwise fun i j => Disjoint (R i) (R j)) {β : ι → ℝ}
    {A : ∀ i, Op (R i) q} (h : ∀ i ∈ l, HasBlock d (W i) (β i) (A i)) :
    HasBlock d (l.map W).sum (l.map β).prod
      (l.map fun i => extendOp (Function.Embedding.subtype (· ∈ R i)) (A i)).prod := by
  suffices ∀ Λ : Finset V, (∀ i ∈ l, R i ⊆ Λ) → ∃ B : Op Λ q,
      extendOp (Function.Embedding.subtype (· ∈ Λ)) B =
        (l.map fun i => extendOp (Function.Embedding.subtype (· ∈ R i)) (A i)).prod ∧
      HasBlock d (l.map W).sum (l.map β).prod B by
    obtain ⟨B, hB, h⟩ := this univ fun i _ => subset_univ _
    rw [← hB]
    exact h.extend _
  induction l with
  | nil => exact fun Λ _ => ⟨1, map_one _, HasBlock.one.mono (Nat.zero_le _) le_rfl⟩
  | cons i l ih =>
    intro Λ hΛ
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hR
    obtain ⟨B, hB, h3⟩ := ih h2 (fun j hj => h j (by simp [hj])) (Λ \ R i) fun j hj x hx =>
      mem_sdiff.mpr ⟨hΛ j (by simp [hj]) hx, fun hx' => disjoint_left.mp (h1 j hj) hx' hx⟩
    let e₁ : R i ↪ Λ := Subtype.impEmbedding _ _ (hΛ i (by simp))
    let e₂ : (Λ \ R i : Finset V) ↪ Λ := Subtype.impEmbedding _ _ sdiff_subset
    refine ⟨extendOp e₁ (A i) * extendOp e₂ B, ?_, ?_⟩
    · rw [map_mul, ← extendOp_trans, ← extendOp_trans, List.map_cons, List.prod_cons, ← hB]
      rfl
    · rw [List.map_cons, List.map_cons, List.sum_cons, List.prod_cons]
      exact (h i (by simp)).par h3 e₁ e₂ fun x y hxy =>
        (mem_sdiff.mp y.2).2 (by rw [← show (e₁ x : V) = y from congrArg Subtype.val hxy]; exact x.2)

/-- **Parallel composition of many approximate circuits** on pairwise disjoint sets of spins. -/
theorem ApproxOn.parallel {l : List ι} (hR : l.Pairwise fun i j => Disjoint (R i) (R j)) {η : ι → ℝ}
    {U : ∀ i, Op (R i) q} (h : ∀ i ∈ l, ApproxOn d (W i) (η i) (U i)) (hU : ∀ i ∈ l, ‖U i‖ ≤ 1) :
    ApproxOn d (l.map W).sum (l.map η).sum
      (l.map fun i => extendOp (Function.Embedding.subtype (· ∈ R i)) (U i)).prod := by
  suffices ∀ Λ : Finset V, (∀ i ∈ l, R i ⊆ Λ) → ∃ B : Op Λ q,
      extendOp (Function.Embedding.subtype (· ∈ Λ)) B =
        (l.map fun i => extendOp (Function.Embedding.subtype (· ∈ R i)) (U i)).prod ∧ ‖B‖ ≤ 1 ∧
      ApproxOn d (l.map W).sum (l.map η).sum B by
    obtain ⟨B, hB, -, h⟩ := this univ fun i _ => subset_univ _
    rw [← hB]
    exact h.extend _
  induction l with
  | nil =>
    exact fun Λ _ => ⟨1, map_one _, norm_isometry_le (by simp),
      (ApproxOn.of_circuit (.one _ 0)).mono (Nat.zero_le _) le_rfl le_rfl⟩
  | cons i l ih =>
    intro Λ hΛ
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hR
    obtain ⟨B, hB, hB1, h3⟩ := ih h2 (fun j hj => h j (by simp [hj])) (fun j hj => hU j (by simp [hj]))
      (Λ \ R i) fun j hj x hx =>
        mem_sdiff.mpr ⟨hΛ j (by simp [hj]) hx, fun hx' => disjoint_left.mp (h1 j hj) hx' hx⟩
    let e₁ : R i ↪ Λ := Subtype.impEmbedding _ _ (hΛ i (by simp))
    let e₂ : (Λ \ R i : Finset V) ↪ Λ := Subtype.impEmbedding _ _ sdiff_subset
    refine ⟨extendOp e₁ (U i) * extendOp e₂ B, ?_, ?_, ?_⟩
    · rw [map_mul, ← extendOp_trans, ← extendOp_trans, List.map_cons, List.prod_cons, ← hB]
      rfl
    · refine (norm_mul_le _ _).trans (mul_le_one₀ ?_ (norm_nonneg _) ?_)
      · rw [norm_extendOp]; exact hU i (by simp)
      · rwa [norm_extendOp]
    · rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      exact (h i (by simp)).par h3 hB1 e₁ e₂ fun x y hxy =>
        (mem_sdiff.mp y.2).2 (by rw [← show (e₁ x : V) = y from congrArg Subtype.val hxy]; exact x.2)

end Parallel

/-! ### Proposition 4: amplification -/

section Amplification
variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype X]
  [DecidableEq X] {q : ℕ} [NeZero q] {d d' d₁ d₂ w w' : ℕ} {α δ δ' δ₁ δ₂ : ℝ}

theorem ApproxIso.of_embedding {e : V ↪ W} {U₀ : Matrix (Word W q) (Word V q) ℂ} (g : W ↪ X)
    (hX : Fintype.card X ≤ Fintype.card W + w) {U : Op X q} (hU : FreeDepth d U)
    (h : ‖U * addWord (e.trans g) 0 - addWord g 0 * U₀‖ ≤ δ) : ApproxIso d w δ e U₀ := by
  obtain ⟨f, hf⟩ := exists_numbering g hX
  refine ⟨extendOp f U, hU.along f, ?_⟩
  have h1 : extendOp f U * addWord (e.trans Function.Embedding.inl) 0 - blankIn w * U₀ =
      addWord f 0 * (U * addWord (e.trans g) 0 - addWord g 0 * U₀) := by
    rw [blankIn, ← hf, show e.trans (g.trans f) = (e.trans g).trans f from rfl, addWord_zero_trans,
      addWord_zero_trans g f,
      ← Matrix.mul_assoc, extendOp_mul_addWord, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
  rw [h1]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_addWord_le f 0)).trans h

theorem ApproxIso.mono {e : V ↪ W} {U₀ : Matrix (Word W q) (Word V q) ℂ} (h : ApproxIso d w δ e U₀)
    (hd : d ≤ d') (hw : w ≤ w') (hδ : δ ≤ δ') : ApproxIso d' w' δ' e U₀ := by
  obtain ⟨S, hS, h⟩ := h
  exact .of_embedding Function.Embedding.inl (by simpa using hw) (hS.mono_depth hd) (h.trans hδ)

/-- **Proposition 4 (Amplification) with circuits, general form.** Let `A` have a block of scale `α`, and let
`A` be within `δ ≤ 1/4` of an isometry `U₀` on the inputs that are blank off the spins of `V`. Then a circuit
with `O(1 + α)` calls to the block implements `U₀` with error at most `11 δ`, including the return of the
work. One work spin adjusts the scale as in Eq. (39). The reflections are given: they have depth `g` and use
`n` blank helper spins, which are returned blank. -/
theorem HasBlock.amplify_of_reflections (hq : 2 ≤ q) {A : Op W q} (h : HasBlock d w α A) (e : V ↪ W)
    {U₀ : Matrix (Word W q) (Word V q) ℂ} (hU₀ : U₀ᴴ * U₀ = 1) (hA : ‖A * addWord e 0 - U₀‖ ≤ δ)
    (hδ : δ ≤ 1 / 4) {n g : ℕ}
    (hG : ∀ S : Finset (W ⊕ Fin (w + 1)), #S ≤ Fintype.card W - Fintype.card V + w + 1 →
      ∃ G : Op ((W ⊕ Fin (w + 1)) ⊕ Fin n) q, FreeDepth g G ∧ G * addWord Function.Embedding.inl 0 =
        addWord Function.Embedding.inl 0 * phase (letterProj S 0) (-1)) :
    ApproxIso (amplifyDepth α d g) (w + 1 + n) (11 * δ) e U₀ := by
  obtain ⟨hs0, hs1⟩ := scale_bound h.pos
  set j := ⌈α⌉₊ with hj
  have hj1 : 1 ≤ j := Nat.one_le_ceil_iff.mpr h.pos
  set s := Real.sin (Real.pi / (4 * (j : ℝ) + 2)) with hs
  obtain ⟨-, U, hU, hUA⟩ := h.mono_scale hq hs1
  rw [Complex.ofReal_inv, inv_inv] at hUA
  -- the input and output spaces
  set F : Matrix (Word (W ⊕ Fin (w + 1)) q) (Word W q) ℂ := blankIn (w + 1) with hF
  have hFF : Fᴴ * F = 1 := addWord_star_mul_self _ _
  have hE : addWord (e.trans Function.Embedding.inl) 0 = F * addWord e 0 :=
    addWord_zero_trans e (Function.Embedding.inl : W ↪ W ⊕ Fin (w + 1))
  set E : Matrix (Word (W ⊕ Fin (w + 1)) q) (Word V q) ℂ :=
    addWord (e.trans Function.Embedding.inl) 0 with hE'
  have hEE : Eᴴ * E = 1 := addWord_star_mul_self _ _
  have hblock : Fᴴ * U * E = ((s : ℝ) : ℂ) • (A * addWord e 0) := by
    rw [hE, ← Matrix.mul_assoc, hUA, Matrix.smul_mul]
  have hamp := amplification hU.unitary hEE hFF hj1 hblock hU₀ hA hδ
  -- the reflections with the helper spins
  let i : W ⊕ Fin (w + 1) ↪ (W ⊕ Fin (w + 1)) ⊕ Fin n := Function.Embedding.inl
  have hneg : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  have hc₁ : #(univ.map (e.trans (Function.Embedding.inl : W ↪ W ⊕ Fin (w + 1))))ᶜ =
      Fintype.card W - Fintype.card V + w + 1 := by
    have := Fintype.card_le_of_embedding e
    rw [card_compl, card_map, card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨G₁, hG₁, hG₁'⟩ := hG _ hc₁.le
  obtain ⟨G₂, hG₂, hG₂'⟩ := hG (univ.map (Function.Embedding.inl : W ↪ W ⊕ Fin (w + 1)))ᶜ
    (by rw [card_work]; omega)
  have hU' := hU.along i
  have hround := ((hU'.mul hG₁).mul hU'.conjTranspose).mul hG₂
  have htot := ((hround.pow j).mul hU').smul (z := (-1) ^ j) (by rw [norm_pow, hneg, one_pow])
  refine ApproxIso.of_embedding (X := (W ⊕ Fin (w + 1)) ⊕ Fin n) (Function.Embedding.inl.trans i)
    (by simp [add_assoc]) (htot.mono_depth ?_) ?_
  · rw [amplifyDepth, ← hj]
    apply le_of_eq
    ring
  · -- the circuit with the helper spins acts as the ideal one
    have h1 : extendOp i U * addWord i 0 = addWord i 0 * U := extendOp_mul_addWord i 0 U
    have h2 : (extendOp i U)ᴴ * addWord i 0 = addWord i 0 * Uᴴ := by
      rw [← extendOp_star]; exact extendOp_mul_addWord i 0 Uᴴ
    have h3 : (extendOp i U * G₁ * (extendOp i U)ᴴ * G₂) * addWord i 0 =
        addWord i 0 * (U * refl E * Uᴴ * refl F) := by
      have r1 : refl E = -phase (letterProj (univ.map (e.trans (Function.Embedding.inl :
          W ↪ W ⊕ Fin (w + 1))))ᶜ 0) (-1) := refl_addWord _ 0
      have r2 : refl F = -phase (letterProj (univ.map (Function.Embedding.inl :
          W ↪ W ⊕ Fin (w + 1)))ᶜ 0) (-1) := refl_addWord _ 0
      rw [r1, r2, Matrix.mul_assoc, hG₂', ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (addWord i 0), h2,
        ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (addWord i 0), hG₁', ← Matrix.mul_assoc, h1]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      exact (neg_neg _).symm
    have h4 := pow_mul_addWord h3 j
    have e1 : ((-1 : ℂ) ^ j • ((extendOp i U * G₁ * (extendOp i U)ᴴ * G₂) ^ j * extendOp i U)) *
          addWord (e.trans (Function.Embedding.inl.trans i)) 0 -
        addWord (Function.Embedding.inl.trans i) 0 * U₀ =
        addWord i 0 * ((-1 : ℂ) ^ j • ((U * refl E * Uᴴ * refl F) ^ j * U * E) - F * U₀) := by
      rw [show e.trans (Function.Embedding.inl.trans i) = (e.trans Function.Embedding.inl).trans i from rfl,
        addWord_zero_trans, addWord_zero_trans Function.Embedding.inl i, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul]
      congr 1
      · congr 1
        rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (extendOp i U), h1, ← Matrix.mul_assoc, h4]
        simp only [Matrix.mul_assoc]
        rfl
      · rw [Matrix.mul_assoc]; rfl
    rw [e1]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_addWord_le i 0)).trans hamp

/-- **Proposition 4 (Amplification) with circuits, for isometries.** The reflections use one more work spin,
and their depth is quadratic in the number of blank spins. -/
theorem HasBlock.amplify_isometry (hq : 2 ≤ q) {A : Op W q} (h : HasBlock d w α A) (e : V ↪ W)
    {U₀ : Matrix (Word W q) (Word V q) ℂ} (hU₀ : U₀ᴴ * U₀ = 1) (hA : ‖A * addWord e 0 - U₀‖ ≤ δ)
    (hδ : δ ≤ 1 / 4) :
    ApproxIso (amplifyDepth α d (2 * (Fintype.card W - Fintype.card V + w + 1) ^ 2 + 1)) (w + 2) (11 * δ)
      e U₀ := by
  refine h.amplify_of_reflections hq e hU₀ hA hδ (n := 1) fun S hS => ?_
  obtain ⟨G, hG, hG'⟩ := exists_phase_circuit (Function.Embedding.inl : W ⊕ Fin (w + 1) ↪ _ ⊕ Fin 1)
    (h := Sum.inr 0) S 0 hq (fun v h => by cases h) (z := -1) (by rw [norm_neg, norm_one])
  exact ⟨G, hG.free.mono_depth (by gcongr), hG'⟩

/-- **Proposition 4 (Amplification) in low depth.** With `n ≥ 2 ^ (k + 1) - 1` further work spins the
reflections have depth `C (k + 1)`, where `2 ^ k` is at least the number of the blank spins. -/
theorem HasBlock.amplify_isometry_low (hq : 2 ≤ q) {A : Op W q} (h : HasBlock d w α A) (e : V ↪ W)
    {U₀ : Matrix (Word W q) (Word V q) ℂ} (hU₀ : U₀ᴴ * U₀ = 1) (hA : ‖A * addWord e 0 - U₀‖ ≤ δ)
    (hδ : δ ≤ 1 / 4) {n k : ℕ} (hk : Fintype.card W - Fintype.card V + w + 1 ≤ 2 ^ k)
    (hn : 2 ^ (k + 1) ≤ n + 1) :
    ApproxIso (amplifyDepth α d (2 * ((k + 1) * synthDepth q 3) + 1)) (w + 1 + n) (11 * δ) e U₀ := by
  refine h.amplify_of_reflections hq e hU₀ hA hδ fun S hS => ?_
  obtain ⟨G, hG, hG'⟩ := exists_phase_circuit_low hq
    (Function.Embedding.inl : W ⊕ Fin (w + 1) ↪ (W ⊕ Fin (w + 1)) ⊕ Fin n) S 0
    (H := univ.map Function.Embedding.inr) (fun v => by simp) (hS.trans hk)
    (by rwa [card_map, card_univ, Fintype.card_fin]) (z := -1) (by rw [norm_neg, norm_one])
  exact ⟨G, hG.free, hG'⟩

omit [DecidableEq V] [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] in
theorem Blocks.addWord_refl :
    (addWord (Function.Embedding.refl V) 0 : Matrix (Word V q) (Word V q) ℂ) = 1 := by
  rw [addWord, show fillWord (Function.Embedding.refl V) 0 = (id : Word V q → Word V q) from
    funext (fillWord_refl 0), submatrix_id_id]

/-- **Proposition 4 (Amplification) with circuits.** Let `A` have a block of scale `α`, and let `A` be within
`δ ≤ 1/4` of a unitary `U₀`. Then a circuit with `O(1 + α)` calls to the block implements `U₀` with error at
most `11 δ`, including the return of the work. -/
theorem HasBlock.amplify (hq : 2 ≤ q) {A U₀ : Op V q} (h : HasBlock d w α A)
    (hU₀ : U₀ ∈ unitary (Op V q)) (hA : ‖A - U₀‖ ≤ δ) (hδ : δ ≤ 1 / 4) :
    ApproxOn (amplifyDepth α d (2 * (w + 1) ^ 2 + 1)) (w + 2) (11 * δ) U₀ := by
  have h2 := h.amplify_isometry hq (Function.Embedding.refl V) (Unitary.mem_iff.mp hU₀).1
    (by rw [addWord_refl, Matrix.mul_one]; exact hA) hδ
  rwa [Nat.sub_self, zero_add] at h2

/-- **Proposition 4 for unitaries in low depth.** -/
theorem HasBlock.amplify_low (hq : 2 ≤ q) {A U₀ : Op V q} (h : HasBlock d w α A)
    (hU₀ : U₀ ∈ unitary (Op V q)) (hA : ‖A - U₀‖ ≤ δ) (hδ : δ ≤ 1 / 4) {n k : ℕ} (hk : w + 1 ≤ 2 ^ k)
    (hn : 2 ^ (k + 1) ≤ n + 1) :
    ApproxOn (amplifyDepth α d (2 * ((k + 1) * synthDepth q 3) + 1)) (w + 1 + n) (11 * δ) U₀ :=
  h.amplify_isometry_low hq (Function.Embedding.refl V) (Unitary.mem_iff.mp hU₀).1
    (by rw [addWord_refl, Matrix.mul_one]; exact hA) hδ (by rwa [Nat.sub_self, zero_add]) hn

variable {T : ℕ}

theorem Blocks.amplifyDepth_le (hα : 0 < α) (T b : ℕ) :
    (amplifyDepth α T (2 * (b + T + 1) ^ 2 + 1) : ℝ) ≤ 10 * (1 + α) * (T + b + 1) ^ 2 := by
  have h1 : (⌈α⌉₊ : ℝ) ≤ α + 1 := (Nat.ceil_lt_add_one hα.le).le
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have ha : (0 : ℝ) ≤ ⌈α⌉₊ := Nat.cast_nonneg _
  rw [amplifyDepth]
  push_cast
  rw [show (b : ℝ) + T + 1 = T + b + 1 by ring]
  generalize (⌈α⌉₊ : ℝ) = a at h1 ha ⊢
  have h2 : (T : ℝ) + 1 ≤ T + b + 1 := by linarith
  have h2' : (1 : ℝ) ≤ T + 1 := by linarith
  generalize (T : ℝ) + b + 1 = X at h2 ⊢
  generalize (T : ℝ) + 1 = Y at h2 h2' ⊢
  have h3 : Y ≤ X ^ 2 := by nlinarith
  have h4 : 1 ≤ X ^ 2 := by nlinarith
  have h5 : (2 * a + 1) * Y ≤ (2 * (α + 1) + 1) * X ^ 2 :=
    mul_le_mul (by linarith) h3 (by linarith) (by linarith)
  have h6 : 2 * a * (2 * X ^ 2 + 1) ≤ 2 * (α + 1) * (3 * X ^ 2) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  nlinarith

/-- **Proposition 4 for isometries with polynomial cost.** The constants are absolute. -/
theorem HasBlock.amplify_isometry_poly (hq : 2 ≤ q) {A : Op W q} (h : HasBlock T T α A) (e : V ↪ W)
    {U₀ : Matrix (Word W q) (Word V q) ℂ} (hU₀ : U₀ᴴ * U₀ = 1) (hA : ‖A * addWord e 0 - U₀‖ ≤ δ)
    (hδ : δ ≤ 1 / 4) :
    ApproxIso ⌈10 * (1 + α) * (T + (Fintype.card W - Fintype.card V : ℕ) + 1) ^ 2⌉₊
      ⌈10 * (1 + α) * (T + (Fintype.card W - Fintype.card V : ℕ) + 1) ^ 2⌉₊ (11 * δ) e U₀ := by
  have hα := h.pos
  obtain ⟨U, hU, hUA⟩ := h.amplify_isometry hq e hU₀ hA hδ
  generalize Fintype.card W - Fintype.card V = b at hU ⊢
  refine .of_embedding Function.Embedding.inl ?_ (hU.mono_depth ?_) hUA
  · rw [Fintype.card_sum, Fintype.card_fin]
    have h2 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have h2' : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have : ((T + 2 : ℕ) : ℝ) ≤ 10 * (1 + α) * (T + b + 1) ^ 2 := by
      push_cast
      have h3 : 1 * (T + b + 1) ^ 2 ≤ (1 + α) * ((T : ℝ) + b + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith [mul_nonneg h2 h2']
    exact Nat.add_le_add_left (by exact_mod_cast this.trans (Nat.le_ceil _)) _
  · have := (amplifyDepth_le hα T b).trans (Nat.le_ceil _)
    exact_mod_cast this

/-- **Proposition 4 with polynomial cost.** The constants are absolute. -/
theorem HasBlock.amplify_poly (hq : 2 ≤ q) {A U₀ : Op V q} (h : HasBlock T T α A)
    (hU₀ : U₀ ∈ unitary (Op V q)) (hA : ‖A - U₀‖ ≤ δ) (hδ : δ ≤ 1 / 4) :
    ApproxOn ⌈10 * (1 + α) * (T + 1) ^ 2⌉₊ ⌈10 * (1 + α) * (T + 1) ^ 2⌉₊ (11 * δ) U₀ := by
  have h2 := h.amplify_isometry_poly hq (Function.Embedding.refl V) (Unitary.mem_iff.mp hU₀).1
    (by rw [addWord_refl, Matrix.mul_one]; exact hA) hδ
  rwa [Nat.sub_self, Nat.cast_zero, add_zero] at h2

end Amplification

/-! ### Section 4.1 with circuits: one angle for a deterministic update -/

section Update
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {d d₀ w : ℕ} {α : ℝ} {M V₀ : Op V q}

/-- **Section 4.1 with circuits.** A circuit `V₀` prepares the vector `ψ` from blank spins, and `M` has a
block of scale `α`. If `‖M ψ‖ ≥ α / 2` then the normalized vector `M ψ / ‖M ψ‖` is prepared exactly, up to a
number of modulus one, with three uses of the block and of `V₀` and two phases on words. The work is returned
blank. -/
theorem HasBlock.update (hq : 2 ≤ q) (h : HasBlock d w α M) (hV₀ : FreeDepth d₀ V₀)
    (hc : α / 2 ≤ vnorm (M *ᵥ (V₀ *ᵥ Pi.single 0 1))) :
    ∃ (Q : Op (V ⊕ Fin (w + 1)) q) (ζ : ℂ),
      FreeDepth (3 * (d + d₀) + (2 * (Fintype.card V + w) ^ 2 + 1) + (2 * w ^ 2 + 1)) Q ∧ ‖ζ‖ = 1 ∧
      Q *ᵥ Pi.single 0 1 = ζ • (blankIn (w + 1) *ᵥ
        ((vnorm (M *ᵥ (V₀ *ᵥ Pi.single 0 1)) : ℂ)⁻¹ • (M *ᵥ (V₀ *ᵥ Pi.single 0 1)))) := by
  obtain ⟨hα, U, hU, hUM⟩ := h
  set ψ : Word V q → ℂ := V₀ *ᵥ Pi.single 0 1 with hψ
  set N := vnorm (M *ᵥ ψ) with hN
  have hN0 : 0 < N := lt_of_lt_of_le (by linarith) hc
  let i₀ : V ↪ V ⊕ Fin w := Function.Embedding.inl
  let i : V ⊕ Fin w ↪ (V ⊕ Fin w) ⊕ Fin 1 := Function.Embedding.inl
  have hi : ∀ v, i v ≠ Sum.inr 0 := fun v h => by cases h
  set S : Op (V ⊕ Fin w) q := U * extendOp i₀ V₀ with hS
  have hSd : FreeDepth (d + d₀) S := hU.mul (hV₀.along i₀)
  set e₀ : Word (V ⊕ Fin w) q → ℂ := Pi.single 0 1 with he₀
  have he₀1 : vnorm e₀ = 1 := by
    have h1 : vnorm e₀ ^ 2 = 1 := by
      rw [vnorm_sq, sum_eq_single 0 (fun j _ hj => by rw [he₀, Pi.single_eq_of_ne hj]; simp)
        fun h => absurd (mem_univ _) h, he₀, Pi.single_eq_same]
      simp
    exact (pow_eq_one_iff_of_nonneg (vnorm_nonneg _) two_ne_zero).mp h1
  have hE₀ : (blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ) *ᵥ Pi.single 0 1 = e₀ := by
    rw [blankIn, addWord_mulVec_single, fillWord_zero]
  -- the selected component
  set P : Op (V ⊕ Fin w) q := letterProj (univ.map (Function.Embedding.inl : V ↪ V ⊕ Fin w))ᶜ 0 with hP
  have hPS : P *ᵥ (S *ᵥ e₀) = (α : ℂ)⁻¹ • (blankIn w *ᵥ (M *ᵥ ψ)) := by
    have h1 : extendOp i₀ V₀ * blankIn w = blankIn w * V₀ := extendOp_mul_addWord _ 0 V₀
    rw [hP, ← blankIn_mul_star, ← hE₀, mulVec_mulVec, mulVec_mulVec, hS]
    rw [show (blankIn w * (blankIn w)ᴴ * (U * extendOp i₀ V₀) * blankIn w :
        Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ) = blankIn w * (((blankIn w)ᴴ * U * blankIn w) * V₀) by
      rw [Matrix.mul_assoc _ (U * _), Matrix.mul_assoc U, h1]; simp only [Matrix.mul_assoc], hUM]
    rw [hψ, mulVec_mulVec, mulVec_mulVec, ← smul_mulVec, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  clear_value S
  have hnorm : vnorm (P *ᵥ (S *ᵥ e₀)) = N / α := by
    have h1 : vnorm (blankIn w *ᵥ (M *ᵥ ψ)) = N := by
      have := vnorm_eq_of_gram_eq (X := (blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ))
        (Y := (blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ)) rfl (M *ᵥ ψ)
      have h2 := vnorm_mulVec_sq (blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ) (M *ᵥ ψ)
      rw [blankIn_star_mul_self, one_mulVec, star_dotProduct_self] at h2
      have h3 : vnorm (blankIn w *ᵥ (M *ᵥ ψ)) ^ 2 = N ^ 2 := by exact_mod_cast h2
      exact (pow_left_inj₀ (vnorm_nonneg _) hN0.le two_ne_zero).mp h3
    rw [hPS, vnorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le, h1]
    ring
  have hc' : 1 / 2 ≤ N / α := by rw [le_div_iff₀ hα]; linarith
  obtain ⟨z, hz, hz1⟩ := exists_angle hc'
  have hne : P *ᵥ (S *ᵥ e₀) ≠ 0 := fun h => by
    rw [h, vnorm_zero] at hnorm
    linarith
  have hcirc := one_angle_circuit hSd.unitary (letterProj_isProj _ _) he₀1 hz hne (by rw [hnorm]; exact hz1)
  rw [he₀, ket_single, ← he₀] at hcirc
  -- the two phases with one blank helper
  obtain ⟨G₁, hG₁, hG₁'⟩ := exists_phase_circuit i univ 0 hq hi hz
  obtain ⟨G₂, hG₂, hG₂'⟩ := exists_phase_circuit i (univ.map (Function.Embedding.inl : V ↪ V ⊕ Fin w))ᶜ 0
    hq hi hz
  rw [card_univ, Fintype.card_sum, Fintype.card_fin] at hG₁
  rw [card_work] at hG₂
  have hSi := hSd.along i
  have h1 : extendOp i S * addWord i 0 = addWord i 0 * S := extendOp_mul_addWord i 0 S
  have h2 : (extendOp i S)ᴴ * addWord i 0 = addWord i 0 * Sᴴ := by
    rw [← extendOp_star]; exact extendOp_mul_addWord i 0 Sᴴ
  have h3 : (extendOp i S * G₁ * (extendOp i S)ᴴ * G₂ * extendOp i S) * addWord i 0 =
      addWord i 0 * (S * phase (letterProj univ 0) z * Sᴴ * phase P z * S) := by
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (addWord i 0), hG₂',
      ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (addWord i 0), h2, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ (addWord i 0), hG₁', ← Matrix.mul_assoc, h1]
    simp only [Matrix.mul_assoc]
    rfl
  obtain ⟨f, hf⟩ := exists_numbering (w := w + 1) (i₀.trans i) (by simp [add_assoc])
  have hb : (blankIn (w + 1) : Matrix (Word (V ⊕ Fin (w + 1)) q) (Word V q) ℂ) =
      addWord f 0 * (addWord i 0 * blankIn w) := by
    rw [blankIn, ← hf, addWord_zero_trans, addWord_zero_trans]; rfl
  refine ⟨extendOp f (extendOp i S * G₁ * (extendOp i S)ᴴ * G₂ * extendOp i S), (z - 1) * (N / α : ℝ),
    ?_, ?_, ?_⟩
  · refine (((((hSi.mul hG₁.free).mul hSi.conjTranspose).mul hG₂.free).mul hSi).along f).mono_depth ?_
    omega
  · rw [norm_mul, hz1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  · have h4 : (Pi.single 0 1 : Word (V ⊕ Fin (w + 1)) q → ℂ) = addWord f 0 *ᵥ (addWord i 0 *ᵥ e₀) := by
      rw [he₀, addWord_mulVec_single, fillWord_zero, addWord_mulVec_single, fillWord_zero]
    rw [h4, mulVec_mulVec, extendOp_mul_addWord, ← mulVec_mulVec, mulVec_mulVec _ _ (addWord i 0), h3,
      ← mulVec_mulVec, hcirc, hPS, hb]
    simp only [mulVec_smul, smul_smul, ← mulVec_mulVec]
    congr 1
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    push_cast
    field_simp

end Update

/-! ### Hamiltonian simulation -/

section Evolution
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {d w : ℕ} {α δ : ℝ} {A : Op V q}

/-- **Hamiltonian simulation, explicit form.** The time is divided into `r ≥ 4 α |t|` pieces, and the
exponential of one piece is a Taylor polynomial of degree below `n`, with scale at most two. Each piece is
amplified, and the pieces use the same work. -/
theorem HasBlock.evolution (hq : 2 ≤ q) (h : HasBlock d w α A) (hA : A.IsHermitian) (t : ℝ) {r n k m : ℕ}
    (hr : 0 < r) (hrt : 4 * (α * |t|) ≤ r) (hn : 22 * r * (1 / 4 : ℝ) ^ n ≤ δ) (hδ : δ ≤ 1)
    (hk : n ≤ 2 ^ k) (hm : n + 2 ≤ 2 ^ m) :
    ApproxOn (r * amplifyDepth 2 (sumDepth q m (Fintype.card V + (w + k)) (n * prodDepth w k (n * d)))
        (2 * (w + k + m + 1) ^ 2 + 1))
      (w + k + m + 2) δ (NormedSpace.exp ((Complex.I * t) • A)) := by
  have hα := h.pos
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set τ : ℝ := t / r with hτ
  have hατ : α * |τ| ≤ 1 / 4 := by
    rw [hτ, abs_div, abs_of_pos hr0, ← mul_div_assoc, div_le_iff₀ hr0]
    linarith
  have hz : ‖Complex.I * (τ : ℂ)‖ = |τ| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  -- the Taylor polynomial has scale at most two
  let c : ℕ → ℂ := fun i => (i.factorial : ℂ)⁻¹ * (Complex.I * τ) ^ i
  have hc : ∑ i ∈ range n, ‖c i‖ * α ^ i ≤ 2 := by
    have h1 (i : ℕ) : ‖c i‖ * α ^ i ≤ (1 / 4) ^ i := by
      have h2 : ‖(i.factorial : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv, Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr i.factorial_ne_zero)
      rw [norm_mul, norm_pow, hz, mul_assoc, ← mul_pow, mul_comm |τ|]
      exact (mul_le_of_le_one_left (by positivity) h2).trans
        (pow_le_pow_left₀ (by positivity) hατ i)
    refine (sum_le_sum fun i _ => h1 i).trans ?_
    have h3 := (hasSum_geometric_of_lt_one (r := (1 : ℝ) / 4) (by norm_num) (by norm_num))
    refine (sum_le_hasSum (range n) (fun i _ => by positivity) h3).trans (by norm_num)
  have hS := h.powerSum hq hk hm c two_pos hc
  have hB : ‖(Complex.I * τ) • A‖ ≤ 1 / 4 := by
    rw [norm_smul, hz, mul_comm]
    exact (mul_le_mul_of_nonneg_right h.norm_le (abs_nonneg τ)).trans hατ
  have hE := norm_exp_sub_taylor_le hB n
  have e1 : ∑ i ∈ range n, ((i.factorial : ℂ)⁻¹) • ((Complex.I * τ) • A) ^ i =
      ∑ i ∈ range n, c i • A ^ i := sum_congr rfl fun i _ => by rw [smul_pow, smul_smul]
  rw [e1] at hE
  have hη : 2 * (1 / 4 : ℝ) ^ n ≤ 1 / 4 := by
    have h1 : 22 * 1 * (1 / 4 : ℝ) ^ n ≤ 22 * r * (1 / 4) ^ n := by gcongr
    linarith
  have hU := exp_I_smul_mem_unitary hA τ
  have h1 := (hS.amplify hq hU hE hη).pow (norm_isometry_le (Unitary.mem_iff.mp hU).1) r
  have e2 : NormedSpace.exp ((Complex.I * τ) • A) ^ r = NormedSpace.exp ((Complex.I * t) • A) := by
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 2
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [hτ, Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp
  rw [e2] at h1
  exact h1.mono le_rfl le_rfl (by linarith)

end Evolution

/-- **Hamiltonian simulation (end of Section 4).** Let the Hermitian operator `A` have a block at scale `α`
and cost `T`. Then `exp(i t A)` is implemented with error at most `δ`, including the return of the work, at
a cost that is polynomial in `1 + α |t|`, in `T + |V| + 1` and in `1 + log (1 / δ)`. The constants depend
only on `q`. -/
theorem HasBlock.evolution_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) [Fintype V]
    [DecidableEq V] (T : ℕ) (α : ℝ) (A : Op V q), A.IsHermitian → HasBlock T T α A → ∀ t δ : ℝ, 0 < δ →
    δ ≤ 1 →
    ApproxOn
      ⌈C * ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊
      ⌈C * ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊ δ
      (NormedSpace.exp ((Complex.I * t) • A)) := by
  let s : ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2
  have key : PolyBound s fun p => p.2.2.1 * amplifyDepth 2 (sumDepth q (indexSize p.2.2.2)
      (p.1 + (p.2.1 + indexSize p.2.2.2)) (p.2.2.2 * prodDepth p.2.1 (indexSize p.2.2.2) (p.2.2.2 * p.2.1)))
        (2 * (p.2.1 + indexSize p.2.2.2 + indexSize p.2.2.2 + 1) ^ 2 + 1) +
        (p.2.1 + indexSize p.2.2.2 + indexSize p.2.2.2 + 2) := by
    have h1 : PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
    have h2 : PolyBound s fun p => p.2.1 := .of_le fun p => by simp only [s]; omega
    have h3 : PolyBound s fun p => p.2.2.1 := .of_le fun p => by simp only [s]; omega
    have h4 : PolyBound s fun p => p.2.2.2 := .of_le fun p => by simp only [s]; omega
    have hw := (h2.add h4.indexSize).add h4.indexSize
    exact (h3.mul ((h4.sumDepth q (h1.add (h2.add h4.indexSize)) (h4.mul (h2.prodDepth h4
      (h4.mul h2)))).amplifyDepth 2 hw)).add (hw.add (.const 2))
  obtain ⟨C, K, key⟩ := key
  refine ⟨C * 140 ^ K, K, fun V _ _ T α A hA h t δ hδ hδ1 => ?_⟩
  have ha : 0 ≤ α * |t| := mul_nonneg h.pos.le (abs_nonneg t)
  set r := ⌈4 * (α * |t|)⌉₊ + 1 with hr
  set n := ⌈Real.log (22 * (r : ℝ) / δ)⌉₊ with hn
  have hr0 : 0 < r := Nat.succ_pos _
  have h1 := h.evolution hq hA t (r := r) (n := n) (k := indexSize n) (m := indexSize n) hr0
    (by rw [hr]; push_cast; linarith [Nat.le_ceil (4 * (α * |t|))])
    (taylor_bound (by exact_mod_cast hr0) hδ) hδ1 ((Nat.le_add_right n 2).trans (indexSize_spec n))
    (indexSize_spec n)
  have hk := key (Fintype.card V, T, r, n)
  have hM : (1 : ℝ) ≤ T + Fintype.card V + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) T, Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have hp := parameter_bound ha hδ hδ1 hM
  rw [← hr, ← hn] at hp
  have hb : ((C * (s (Fintype.card V, T, r, n) + 1) ^ K : ℕ) : ℝ) ≤ ((C * 140 ^ K : ℕ) : ℝ) *
      ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K := by
    push_cast
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_) hp) K)
      (Nat.cast_nonneg C)
    simp only [s]
    push_cast
    ring
  have hN := hb.trans (Nat.le_ceil _)
  have hN' : C * (s (Fintype.card V, T, r, n) + 1) ^ K ≤ ⌈((C * 140 ^ K : ℕ) : ℝ) *
      ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊ := by exact_mod_cast hN
  dsimp only at hk
  exact h1.mono (((Nat.le_add_right _ _).trans hk).trans hN') (((Nat.le_add_left _ _).trans hk).trans hN')
    le_rfl

/-! ### Weighted partial traces -/

namespace HasBlock
variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q]
  {d w : ℕ} {α : ℝ} {A : Op (V ⊕ B) q}

/-- **Weighted partial traces.** For an operator `a ≠ 0` on the spins of `B`, the partial trace of
`(1 ⊗ a) A` over these spins has scale at most `‖a‖₁` times the scale of `A`. The block is used once. For a
density `a` the scale does not change. -/
theorem traceMul (h : HasBlock d w α A) {a : Op B q} (ha : 0 < CkgGap.trNorm a) :
    HasBlock (d + 2 * synthDepth q (2 * Fintype.card B)) (2 * Fintype.card B + w) (CkgGap.trNorm a * α)
      (of fun i j => ∑ x, ∑ y, a x y * A (Sum.elim i y) (Sum.elim j x)) := by
  obtain ⟨X, Y, hXY, hX, hY⟩ := exists_hs_factors a
  set N := CkgGap.trNorm a with hN
  have hs0 : ((√N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ha).ne'
  have hs1 : ((√N : ℝ) : ℂ) * ((√N : ℝ) : ℂ) = N := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha.le]
  let f : V ⊕ B ↪ V ⊕ (B ⊕ B) := (Function.Embedding.refl V).sumMap Function.Embedding.inl
  -- sums over the words on two copies of `B`
  have hsum {M : Type} [AddCommMonoid M] (F : Word (B ⊕ B) q → M) :
      ∑ c, F c = ∑ x : Word B q, ∑ k : Word B q, F (Sum.elim x k) := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow B B (Fin q)) _ _ fun c => by
      congr 1
      exact ((Equiv.sumArrowEquivProdArrow B B (Fin q)).symm_apply_apply c).symm)
  have hn (Z : Op B q) (hZ : ∑ i, ∑ k, ‖Z i k‖ ^ 2 = N) :
      ∑ c : Word (B ⊕ B) q,
        ‖((√N : ℝ) : ℂ)⁻¹ * Z (fun b => c (Sum.inl b)) fun b => c (Sum.inr b)‖ ^ 2 = 1 := by
    rw [hsum]
    simp only [Sum.elim_inl, Sum.elim_inr, norm_mul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg N), inv_pow, Real.sq_sqrt ha.le]
    simp only [← mul_sum]
    rw [hZ, inv_mul_cancel₀ ha.ne']
  have h1 := (h.extend f).vectorElement (hn Y hY) (hn X hX)
  rw [Fintype.card_sum, ← two_mul] at h1
  have h2 := h1.smul_pos ha
  convert h2 using 1
  ext i j
  have hA (x k y l : Word B q) : extendOp f A (Sum.elim i (Sum.elim y k)) (Sum.elim j (Sum.elim x l)) =
      if k = l then A (Sum.elim i y) (Sum.elim j x) else 0 := by
    rw [extendOp_apply]
    have e1 (i : Word V q) (y k : Word B q) :
        (fun v => (Sum.elim i (Sum.elim y k) : Word (V ⊕ (B ⊕ B)) q) (f v)) = Sum.elim i y := by
      funext v; rcases v with v | v <;> rfl
    rw [e1, e1]
    refine if_congr ⟨fun H => funext fun b => ?_, fun H z hz => ?_⟩ rfl rfl
    · refine H (Sum.inr (Sum.inr b)) fun h' => ?_
      obtain ⟨v, -, hv⟩ := mem_map.mp h'
      rcases v with v | v <;> cases hv
    · rcases z with v | b | b
      · exact absurd (mem_map.mpr ⟨Sum.inl v, mem_univ _, rfl⟩) hz
      · exact absurd (mem_map.mpr ⟨Sum.inr b, mem_univ _, rfl⟩) hz
      · exact congrFun H b
  rw [smul_apply, of_apply, of_apply, hsum]
  simp only [hsum, Sum.elim_inl, Sum.elim_inr, hA, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq,
    mem_univ, if_true]
  rw [sum_comm, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, hXY, mul_apply, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [conjTranspose_apply, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← hs1]
  field_simp

end HasBlock

/-! ### Blocks in the lattice -/

section Lattice

variable {V : Type*} [Fintype V] [DecidableEq V] {q L : ℕ} [NeZero q] [NeZero L] {a b : ZMod L}
  {n₁ n₂ d w : ℕ} {α δ : ℝ} {A U₀ : Op V q}

theorem Blocks.work_eq (w : ℕ) (e : V ⊕ Fin w ↪ Site L) :
    letterProj (univ.map (Function.Embedding.inr.trans e)) 0 =
      extendOp e ((blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ) * (blankIn w)ᴴ) := by
  have h : (univ.map (Function.Embedding.inl : V ↪ V ⊕ Fin w))ᶜ = univ.map Function.Embedding.inr := by
    ext x
    rcases x with x | x <;> simp
  rw [blankIn_mul_star, h, ← Finset.map_map]
  exact (extendOp_letterProj e _ 0).symm

/-- **Blocks in the lattice.** The spins of `V` and the work spins are sites of an `n₁ × n₂` box. A block of
depth `d` gives a nearest-neighbor circuit of depth `d (4 (n₁ + n₂) + 2)` inside the box. With `P` the test
that the work is blank, `P U P = α⁻¹ A P`. All other sites are spectators. -/
theorem HasBlock.on_box (h : HasBlock d w α A) (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) (h₁' : 0 < n₁) (h₂' : 0 < n₂)
    (e : V ⊕ Fin w ↪ Site L) (he : ∀ x, e x ∈ box a b n₁ n₂) :
    ∃ U : Op (Site L) q, DepthOn (box a b n₁ n₂) (d * (4 * (n₁ + n₂) + 2)) U ∧
      letterProj (univ.map (Function.Embedding.inr.trans e)) 0 * U *
          letterProj (univ.map (Function.Embedding.inr.trans e)) 0 =
        (α : ℂ)⁻¹ • (extendOp (Function.Embedding.inl.trans e) A *
          letterProj (univ.map (Function.Embedding.inr.trans e)) 0) := by
  obtain ⟨-, S, hS, h⟩ := h
  refine ⟨extendOp e S, FreeDepthOn.depthOn_box_along h₁ h₂ h₁' h₂' e he hS, ?_⟩
  have h1 : extendOp Function.Embedding.inl A * blankIn w = blankIn w * A := extendOp_mul_addWord _ 0 A
  rw [work_eq, extendOp_trans, ← map_mul, ← map_mul, ← map_mul, ← map_smul]
  congr 1
  generalize (blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ) = E at h h1 ⊢
  calc E * Eᴴ * S * (E * Eᴴ) = E * (Eᴴ * S * E) * Eᴴ := by simp only [Matrix.mul_assoc]
    _ = (α : ℂ)⁻¹ • (E * A * Eᴴ) := by rw [h, Matrix.mul_smul, Matrix.smul_mul]
    _ = (α : ℂ)⁻¹ • (extendOp Function.Embedding.inl A * (E * Eᴴ)) := by rw [← h1, Matrix.mul_assoc]

/-- **Approximate circuits in the lattice.** On all states with blank work the circuit acts as `U₀` up to an
error `δ` in norm. The work is returned blank and all other sites are spectators. -/
theorem ApproxOn.on_box (h : ApproxOn d w δ U₀) (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) (h₁' : 0 < n₁) (h₂' : 0 < n₂)
    (e : V ⊕ Fin w ↪ Site L) (he : ∀ x, e x ∈ box a b n₁ n₂) :
    ∃ U : Op (Site L) q, DepthOn (box a b n₁ n₂) (d * (4 * (n₁ + n₂) + 2)) U ∧
      ‖U * letterProj (univ.map (Function.Embedding.inr.trans e)) 0 -
        extendOp (Function.Embedding.inl.trans e) U₀ *
          letterProj (univ.map (Function.Embedding.inr.trans e)) 0‖ ≤ δ := by
  obtain ⟨S, hS, h⟩ := h
  refine ⟨extendOp e S, FreeDepthOn.depthOn_box_along h₁ h₂ h₁' h₂' e he hS, ?_⟩
  have h1 : extendOp Function.Embedding.inl U₀ * blankIn w = blankIn w * U₀ := extendOp_mul_addWord _ 0 U₀
  have h2 := norm_blankIn_star_le (V := V) (q := q) w
  rw [work_eq, extendOp_trans, ← map_mul, ← map_mul, ← map_sub, norm_extendOp]
  generalize (blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ) = E at h h1 h2 ⊢
  have h3 : S * (E * Eᴴ) - extendOp Function.Embedding.inl U₀ * (E * Eᴴ) = (S * E - E * U₀) * Eᴴ := by
    rw [Matrix.sub_mul, ← h1]; simp only [Matrix.mul_assoc]
  rw [h3]
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h2).trans h)

end Lattice

end GibbsDepth
