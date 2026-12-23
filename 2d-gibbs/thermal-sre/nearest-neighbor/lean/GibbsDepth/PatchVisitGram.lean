import GibbsDepth.PatchVisitDefs

/-!
# One visit on a patch: Gram matrices of the operators

The operators `stepOp` of a visit act on the register `R` of the new message and the patch `V`. This file
connects them with the columns `LocalReplacement.cols I v` with an environment, and with operators on `V`.

* `envIn R I`: the isometry `|y⟩ ⊗ |env⟩ ↦ |y⟩ ⊗ |0⟩_I ⊗ |env⟩`. `colOpV_eq`, `stepOp_eq`: the operators
  through the columns.
* `stepOp_gram`: the Gram matrix of `stepOp` at `t`, with the conjugate point for the bra, is that of the
  columns for the operator `gramT`. `stepOp_blank`: the region `I` is blank before, the register `R` after.
* `exists_patch`, `factor_cols`: a factorization `M = B W L` with factors off the register gives the
  factorization of the columns on the patch.
* `hasBlock_patch`, `norm_patch_sub_le`, `approxOn_patch`: blocks and circuits on `V`, with the register as
  work.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace PatchVisit
open Transport ProductLaws LocalReplacement ExactCodes GradedTransport GradedGram CircuitVisits CodeBlocks
  WordPhase QuantumCode

/-! ### Operators of columns -/

section Region
variable {q : ℕ} [NeZero q] {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [Fintype R] [DecidableEq R]
  (I : Finset V)

/-- The isometry `|y⟩ ⊗ |env⟩ ↦ |y⟩ ⊗ |0⟩_I ⊗ |env⟩`. -/
def envIn (R : Type*) [Fintype R] [DecidableEq R] (I : Finset V) :
    Matrix (Word (R ⊕ V) q) (Word R q × Out I q) ℂ :=
  (1 : Op (R ⊕ V) q).submatrix id fun p => Sum.elim p.1 (split I (0, p.2))

theorem envIn_apply (i : Word (R ⊕ V) q) (p : Word R q × Out I q) :
    envIn R I i p = if i = Sum.elim p.1 (split I (0, p.2)) then 1 else 0 := by
  rw [envIn, submatrix_apply, id, one_apply]

theorem envWord_injective : Function.Injective fun p : Word R q × Out I q =>
    (Sum.elim p.1 (split I (0, p.2)) : Word (R ⊕ V) q) := by
  rintro ⟨y, o⟩ ⟨y', o'⟩ h
  have h1 : y = y' := funext fun r => congrFun h (Sum.inl r)
  have h2 : split I ((0 : I → Fin q), o) = split I (0, o') := funext fun x => congrFun h (Sum.inr x)
  rw [h1, ((split_inj I).mp h2).2]

theorem envIn_star_mul_self : (envIn (q := q) R I)ᴴ * envIn (q := q) R I = 1 := by
  rw [envIn, conjTranspose_submatrix, conjTranspose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.one_mul, submatrix_one _ (envWord_injective I)]

theorem addWord_mul_apply {W X m : Type*} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] (e : X ↪ W)
    (C : Matrix (Word X q) m ℂ) (i : Word W q) (j : m) :
    ((addWord e 0 : Matrix (Word W q) (Word X q) ℂ) * C) i j =
      if AgreeOff (univ.map e) i 0 then C (fun x => i (e x)) j else 0 := by
  rw [mul_apply]
  have h (k : Word X q) : (addWord e 0 : Matrix (Word W q) (Word X q) ℂ) i k * C k j =
      if k = fun x => i (e x) then (if AgreeOff (univ.map e) i 0 then C k j else 0) else 0 := by
    rw [addWord, submatrix_apply, id, one_apply]
    by_cases hk : k = fun x => i (e x)
    · rw [if_pos hk]
      by_cases hc : AgreeOff (univ.map e) i 0
      · rw [if_pos ((fillWord_eq_iff e 0 _ i).mpr ⟨hc, hk.symm⟩), if_pos hc, one_mul]
      · rw [if_neg fun h => hc ((fillWord_eq_iff e 0 _ i).mp h).1, if_neg hc, zero_mul]
    · rw [if_neg fun h => hk ((fillWord_eq_iff e 0 _ i).mp h).2.symm, if_neg hk, zero_mul]
  rw [sum_congr rfl fun k _ => h k, sum_ite_eq' univ, if_pos (mem_univ _)]

theorem agreeOff_inr {Y X : Type*} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]
    (i j : Word (Y ⊕ X) q) : AgreeOff (univ.map (Function.Embedding.inr : X ↪ Y ⊕ X)) i j ↔
      ∀ y, i (Sum.inl y) = j (Sum.inl y) := by
  refine ⟨fun h y => h _ (by simp), fun h x hx => ?_⟩
  rcases x with y | x
  · exact h y
  · exact absurd (mem_map_of_mem _ (mem_univ x)) hx

theorem agreeOff_inl {Y X : Type*} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]
    (i j : Word (Y ⊕ X) q) : AgreeOff (univ.map (Function.Embedding.inl : Y ↪ Y ⊕ X)) i j ↔
      ∀ x, i (Sum.inr x) = j (Sum.inr x) := by
  refine ⟨fun h y => h _ (by simp), fun h x hx => ?_⟩
  rcases x with y | x
  · exact absurd (mem_map_of_mem _ (mem_univ y)) hx
  · exact h x

theorem transferOp_apply {Y X : Type*} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]
    (C : Matrix (Word X q) (Word Y q) ℂ) (i j : Word (Y ⊕ X) q) : transferOp C i j =
      if (∀ y, i (Sum.inl y) = 0) ∧ ∀ x, j (Sum.inr x) = 0 then
        C (fun x => i (Sum.inr x)) fun y => j (Sum.inl y) else 0 := by
  set A : Matrix (Word (Y ⊕ X) q) (Word Y q) ℂ := addWord (Function.Embedding.inr : X ↪ Y ⊕ X) 0 * C with hA
  have h1 : transferOp C i j = star (((addWord (Function.Embedding.inl : Y ↪ Y ⊕ X) 0 :
      Matrix (Word (Y ⊕ X) q) (Word Y q) ℂ) * Aᴴ) j i) := by
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
    rfl
  rw [h1, addWord_mul_apply, conjTranspose_apply, hA, addWord_mul_apply]
  simp only [agreeOff_inl, agreeOff_inr, Pi.zero_apply]
  by_cases h2 : ∀ x, j (Sum.inr x) = 0 <;> by_cases h3 : ∀ y, i (Sum.inl y) = 0 <;> simp [h2, h3]

/-- The entries of the operator of a family of columns. -/
theorem colOpV_apply (v : Word R q → Word I q → ℂ) (i j : Word (R ⊕ V) q) : colOpV I v i j =
    if ((∀ y, i (Sum.inl y) = 0) ∧ ∀ x ∈ I, j (Sum.inr x) = 0) ∧ ∀ x ∉ I, i (Sum.inr x) = j (Sum.inr x) then
      v (fun y => j (Sum.inl y)) fun x => i (Sum.inr x) else 0 := by
  rw [colOpV, extendOp_apply, transferOp_apply, ← ite_and]
  refine WordPhase.ite_congr' ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, fun x hx => h3 ⟨x, hx⟩⟩, fun x hx => h1 _ ?_⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun x hx => ?_, h1, fun x => h2 x x.2⟩⟩ rfl rfl
  · intro h
    obtain ⟨y, -, hy⟩ := mem_map.mp h
    rcases y with y | y
    · cases hy
    · exact hx (by cases hy; exact y.2)
  · rcases x with y | x
    · exact absurd (mem_map.mpr ⟨Sum.inl y, mem_univ _, rfl⟩) hx
    · exact h3 x fun h => hx (mem_map.mpr ⟨Sum.inr ⟨x, h⟩, mem_univ _, rfl⟩)

/-- **The operator of the columns through the columns with an environment** (`LocalReplacement.cols`). -/
theorem colOpV_eq (v : Word R q → Word I q → ℂ) : colOpV I v =
    addWord (Function.Embedding.inr : V ↪ R ⊕ V) 0 * cols I v * (envIn R I)ᴴ := by
  ext i j
  let p₀ : Word R q × Out I q := (fun y => j (Sum.inl y), fun x => j (Sum.inr (x : V)))
  have h (p : Word R q × Out I q) : ((addWord (Function.Embedding.inr : V ↪ R ⊕ V) 0 :
      Matrix (Word (R ⊕ V) q) (Word V q) ℂ) * cols I v) i p * (envIn (q := q) R I)ᴴ p j =
      if p = p₀ then colOpV I v i j else 0 := by
    rw [conjTranspose_apply, envIn_apply, addWord_mul_apply, colOpV_apply]
    simp only [agreeOff_inr, Pi.zero_apply]
    by_cases hp : j = Sum.elim p.1 (split I (0, p.2))
    · have h1 : p = p₀ := by
        refine Prod.ext (funext fun y => ?_) (funext fun x => ?_)
        · change p.1 y = j (Sum.inl y)
          rw [hp]; rfl
        · change p.2 x = j (Sum.inr (x : V))
          rw [hp]
          exact (split_apply_notMem (mem_compl.mp x.2)).symm
      have h2 : ∀ x ∈ I, j (Sum.inr x) = 0 := fun x hx => by
        rw [hp]; exact split_apply_mem hx
      rw [if_pos hp, if_pos h1, star_one, mul_one, cols, of_apply]
      simp only [mul_ite, mul_one, mul_zero, ← ite_and]
      refine WordPhase.ite_congr' ⟨fun ⟨h4, h5⟩ => ⟨⟨h4, h2⟩, fun x hx => ?_⟩,
        fun ⟨⟨h4, _⟩, h5⟩ => ⟨h4, ?_⟩⟩ (by rw [h1]; rfl) rfl
      · have h6 := congrFun h5 ⟨x, mem_compl.mpr hx⟩
        rw [h1] at h6
        exact h6
      · rw [h1]
        exact funext fun x => h5 x (mem_compl.mp x.2)
    · rw [if_neg hp, star_zero, mul_zero]
      split_ifs with h1 h2
      · refine absurd ?_ hp
        funext x
        rcases x with y | x
        · rw [h1]; rfl
        · rw [h1]
          by_cases hx : x ∈ I
          · have h3 := split_apply_mem (a := (0 : I → Fin q)) (c := p₀.2) hx
            exact (h2.1.2 x hx).trans h3.symm
          · exact (split_apply_notMem (a := (0 : I → Fin q)) (c := p₀.2) hx).symm
      · rfl
      · rfl
  rw [mul_apply, sum_congr rfl fun p _ => h p, sum_ite_eq' univ, if_pos (mem_univ _)]

/-! ### Gram matrices and the blank registers -/

variable {E : Type*} (gate : E → Gate V q) (len : E → ℕ) (X : ℕ) (l : List E)

/-- The operators of a visit through the columns with an environment. -/
theorem stepOp_eq (v : ℂ → Word R q → Word I q → ℂ) (t : ℂ) : stepOp gate len X l I v t =
    addWord (Function.Embedding.inr : V ↪ R ⊕ V) 0 * (gopT gate len X l t * cols I (v t)) * (envIn R I)ᴴ := by
  rw [stepOp, colOpV_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, extendOp_mul_addWord, Matrix.mul_assoc _ _
    (cols I (v t))]

/-- On the blank region the operators of a visit are the products of the gates after the columns. -/
theorem stepOp_mul_envIn (v : ℂ → Word R q → Word I q → ℂ) (t : ℂ) : stepOp gate len X l I v t * envIn R I =
    addWord (Function.Embedding.inr : V ↪ R ⊕ V) 0 * (gopT gate len X l t * cols I (v t)) := by
  rw [stepOp_eq, Matrix.mul_assoc _ (envIn R I)ᴴ, envIn_star_mul_self, Matrix.mul_one]

/-- **The Gram matrices** of the operators of a visit, with the conjugate point for the bra. -/
theorem stepOp_gram (v : ℂ → Word R q → Word I q → ℂ) (t : ℂ) :
    (stepOp gate len X l I v (star t))ᴴ * stepOp gate len X l I v t =
      envIn R I * ((cols I (v (star t)))ᴴ * gramT gate len X l t * cols I (v t)) * (envIn R I)ᴴ := by
  rw [stepOp_eq, stepOp_eq, gramT]
  have h := addWord_star_mul_self (Function.Embedding.inr : V ↪ R ⊕ V) (0 : Word (R ⊕ V) q)
  generalize (addWord (Function.Embedding.inr : V ↪ R ⊕ V) 0 : Matrix (Word (R ⊕ V) q) (Word V q) ℂ) = Z at *
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  calc _ = envIn R I * ((cols I (v (star t)))ᴴ * (gopT gate len X l (star t))ᴴ * (Zᴴ * Z) *
        (gopT gate len X l t * cols I (v t))) * (envIn R I)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- The operators of a visit need a blank region and return a blank register. -/
theorem stepOp_blank (v : ℂ → Word R q → Word I q → ℂ) (t : ℂ) : stepOp gate len X l I v t =
    letterProj (univ.map Function.Embedding.inl) 0 * stepOp gate len X l I v t *
      letterProj (I.map Function.Embedding.inr) 0 := by
  have h1 : colOpV I (v t) = colOpV I (v t) * letterProj (I.map (Function.Embedding.inr : V ↪ R ⊕ V)) 0 := by
    have h2 := Blocks.extendOp_letterProj (q := q) (regionEmb R I) (univ.map Function.Embedding.inr) 0
    have h3 : (univ.map (Function.Embedding.inr : I ↪ R ⊕ I)).map (regionEmb R I) =
        I.map (Function.Embedding.inr : V ↪ R ⊕ V) := by
      ext x
      simp only [mem_map, mem_univ, true_and, exists_exists_eq_and]
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨y, y.2, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
    rw [h3] at h2
    have h4 := transferOp_eq (of fun w y => v t y w : Matrix (Word I q) (Word R q) ℂ)
    have h5 : ∀ (P T Q : Op (R ⊕ I) q), Q * Q = Q → P * T * Q * Q = P * T * Q := fun P T Q hQ => by
      rw [Matrix.mul_assoc _ Q Q, hQ]
    rw [colOpV, ← h2, ← map_mul]
    congr 1
    conv_lhs => rw [h4]
    conv_rhs => rw [h4]
    exact (h5 _ _ _ (letterProj_isProj _ _).sq).symm
  have h6 : (letterProj (univ.map Function.Embedding.inl) 0 : Op (R ⊕ V) q) *
      addWord (Function.Embedding.inr : V ↪ R ⊕ V) 0 = addWord (Function.Embedding.inr : V ↪ R ⊕ V) 0 := by
    rw [proj_message, Matrix.mul_assoc, addWord_star_mul_self, Matrix.mul_one]
  have h7 : stepOp gate len X l I v t = letterProj (univ.map Function.Embedding.inl) 0 *
      stepOp gate len X l I v t := by
    rw [stepOp_eq]
    simp only [← Matrix.mul_assoc]
    rw [h6]
  conv_lhs => rw [h7, stepOp, h1]
  rw [stepOp]
  simp only [Matrix.mul_assoc]

/-! ### From the register and the patch back to the patch -/

omit [NeZero q] in
theorem compl_register : ((univ.map (Function.Embedding.inl : R ↪ R ⊕ V))ᶜ : Finset (R ⊕ V)) =
    univ.map Function.Embedding.inr := by
  ext x
  rcases x with x | x <;> simp

/-- An operator off the register acts on the patch. -/
theorem exists_patch {B : Op (R ⊕ V) q}
    (hB : SupportedOn (univ.map (Function.Embedding.inl : R ↪ R ⊕ V))ᶜ B) :
    ∃ B₀ : Op V q, extendOp (Function.Embedding.inr : V ↪ R ⊕ V) B₀ = B := by
  rw [compl_register] at hB
  obtain ⟨B₀, -, h⟩ := exists_extendOp _ hB
  exact ⟨B₀, h⟩

/-- **The factorization of the columns** from that of the operators of a visit. -/
theorem factor_cols {l' : List E} {v v' : ℂ → Word R q → Word I q → ℂ} {t : ℂ} {B W : Op V q}
    (h : stepOp gate len X l I v t = extendOp (Function.Embedding.inr : V ↪ R ⊕ V) B *
      extendOp (Function.Embedding.inr : V ↪ R ⊕ V) W * stepOp gate len X l' I v' t) :
    gopT gate len X l t * cols I (v t) = B * W * (gopT gate len X l' t * cols I (v' t)) := by
  have h1 := congrArg (· * envIn (q := q) R I) h
  simp only [Matrix.mul_assoc _ _ (envIn R I), stepOp_mul_envIn] at h1
  have h2 := congrArg ((addWord (Function.Embedding.inr : V ↪ R ⊕ V) 0 :
    Matrix (Word (R ⊕ V) q) (Word V q) ℂ)ᴴ * ·) h1
  simp only [← map_mul, ← Matrix.mul_assoc _ (addWord _ _), extendOp_mul_addWord] at h2
  simpa only [← Matrix.mul_assoc, addWord_star_mul_self, Matrix.one_mul] using h2

/-- A block on the register and the patch gives one on the patch. The register becomes work. -/
theorem hasBlock_patch {d w : ℕ} {α : ℝ} {B' : Op (R ⊕ V) q} (h : HasBlock d w α B') :
    HasBlock d (Fintype.card R + w) α ((addWord (Function.Embedding.inr : V ↪ R ⊕ V) 0)ᴴ * B' *
      addWord (Function.Embedding.inr : V ↪ R ⊕ V) 0) :=
  h.compress _ (by rw [Fintype.card_sum, add_comm])

/-- The distance of the matrix elements between blank letters on the register. -/
theorem norm_patch_sub_le (B' : Op (R ⊕ V) q) (B : Op V q) :
    ‖(addWord (Function.Embedding.inr : V ↪ R ⊕ V) 0)ᴴ * B' * addWord (Function.Embedding.inr : V ↪ R ⊕ V) 0 -
      B‖ ≤ ‖B' - extendOp (Function.Embedding.inr : V ↪ R ⊕ V) B‖ := by
  have h : (addWord (Function.Embedding.inr : V ↪ R ⊕ V) 0 : Matrix (Word (R ⊕ V) q) (Word V q) ℂ)ᴴ * B' *
      addWord (Function.Embedding.inr : V ↪ R ⊕ V) 0 - B =
      (B' - extendOp (Function.Embedding.inr : V ↪ R ⊕ V) B).submatrix
        (fillWord (Function.Embedding.inr : V ↪ R ⊕ V) 0)
          (fillWord (Function.Embedding.inr : V ↪ R ⊕ V) 0) := by
    rw [← addWord_star_mul_mul, Matrix.mul_sub, Matrix.sub_mul, addWord_star_mul_extendOp,
      Matrix.mul_assoc B, addWord_star_mul_self, Matrix.mul_one]
  rw [h]
  exact norm_submatrix_le _ (fillWord_injective _ _) (fillWord_injective _ _)

/-- An approximate circuit on the register and the patch, for an operator on the patch. -/
theorem approxOn_patch {d w : ℕ} {ε : ℝ} {W : Op V q}
    (h : ApproxOn d w ε (extendOp (Function.Embedding.inr : V ↪ R ⊕ V) W)) :
    ApproxOn d (Fintype.card R + w) ε W := by
  obtain ⟨U, hU, h1⟩ := h
  refine ApproxOn.of_embedding ((Function.Embedding.inr : V ↪ R ⊕ V).trans Function.Embedding.inl)
    (by rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]; omega) hU ?_
  have h2 : U * addWord ((Function.Embedding.inr : V ↪ R ⊕ V).trans Function.Embedding.inl) 0 -
      addWord ((Function.Embedding.inr : V ↪ R ⊕ V).trans Function.Embedding.inl) 0 * W =
      (U * blankIn w - blankIn w * extendOp (Function.Embedding.inr : V ↪ R ⊕ V) W) *
        addWord (Function.Embedding.inr : V ↪ R ⊕ V) 0 := by
    rw [Blocks.addWord_zero_trans, Matrix.sub_mul, blankIn, Matrix.mul_assoc _ (extendOp _ W),
      extendOp_mul_addWord]
    simp only [Matrix.mul_assoc]
  rw [h2]
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_addWord_le _ _)).trans
    h1)

end Region

end PatchVisit
end GibbsDepth
