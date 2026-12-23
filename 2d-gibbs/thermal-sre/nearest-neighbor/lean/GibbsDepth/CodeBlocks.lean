import GibbsDepth.CodeCircuits
import GibbsDepth.GradedGram

/-!
# Blocks for the columns of the codes

The columns of a code are used in the change of scale as an operator on the message register `Y` and the tile
`V`: `transferOp C` maps `|y⟩ ⊗ |0⟩` to `|0⟩ ⊗ v_y`, and all words that are not blank on the tile to zero.

* `transferOp_gram`, `transferOp_eq`, `cols_gram`: for unit one-site vectors it is a partial isometry from the
  space with a blank tile to the space with a blank message register.
* `hasBlock_transferOp`: a block for arbitrary one-site vectors, for instance at complex values of the formal
  parameter. The scale is the product of the bounds for the one-site vectors. `hasBlock_transferOp_unit`: for
  unit vectors the scale is one.
* `hasBlock_transferOp_sub`: a small block for the difference of two families of columns.
* `letterProj_transferOp`, `conj_mul_eq_zero`, `flagFrame`: a pure letter at one site as a flag.
* `differentiableAt_transferOp`, `differentiableAt_conj`: the operator is holomorphic in the parameters.

**The columns of the change of scale** (`GradedGram.gradedFrame`), in the namespace `GradedGram.GradedData`:
* `hasBlock_cols`: blocks for complex `t` at the scale `∏ x, (1 + τ |η x| 2 q³)`.
* `hasBlock_cols_real`: scale one and a partial isometry at real `t`.
* `hasBlock_cols_sub`: the difference between `t = 1` and `t = 0` has a block at the scale `∑ x, |η x| 2 q³`.
* `flag`: a partial isometry with an exact block and a range orthogonal to that of the columns at `t = 0`.
* `differentiableAt_cols`: the columns are holomorphic on the disc.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

namespace GibbsDepth
namespace CodeBlocks
open ExactCodes CodeCircuits GradedGram Blocks WordPhase QuantumCode

/-! ### Transfer operators -/

section Transfer
variable {q : ℕ} [NeZero q] {Y V : Type*} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]

/-- **The transfer operator** of a family of columns. On the message register `Y` and the tile `V` it maps
`|y⟩ ⊗ |0⟩` to `|0⟩ ⊗ v_y`, and all words that are not blank on the tile to zero. -/
def transferOp (C : Matrix (Word V q) (Word Y q) ℂ) : Op (Y ⊕ V) q :=
  addWord (Function.Embedding.inr : V ↪ Y ⊕ V) 0 * C * (addWord (Function.Embedding.inl : Y ↪ Y ⊕ V) 0)ᴴ

omit [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] in
theorem compl_map_inl [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] :
    ((univ.map (Function.Embedding.inl : Y ↪ Y ⊕ V))ᶜ : Finset (Y ⊕ V)) = univ.map
      Function.Embedding.inr := by
  ext x
  rcases x with x | x <;> simp

theorem compl_map_inr : ((univ.map (Function.Embedding.inr : V ↪ Y ⊕ V))ᶜ : Finset (Y ⊕ V)) =
    univ.map Function.Embedding.inl := by
  ext x
  rcases x with x | x <;> simp

/-- The tile is blank. -/
theorem proj_tile : (letterProj (univ.map Function.Embedding.inr) 0 : Op (Y ⊕ V) q) =
    addWord (Function.Embedding.inl : Y ↪ Y ⊕ V) 0 * (addWord (Function.Embedding.inl : Y ↪ Y ⊕ V) 0)ᴴ := by
  rw [addWord_mul_star, compl_map_inl]

/-- The message register is blank. -/
theorem proj_message : (letterProj (univ.map Function.Embedding.inl) 0 : Op (Y ⊕ V) q) =
    addWord (Function.Embedding.inr : V ↪ Y ⊕ V) 0 * (addWord (Function.Embedding.inr : V ↪ Y ⊕ V) 0)ᴴ := by
  rw [addWord_mul_star, compl_map_inr]

theorem transferOp_conj_mul (C' C : Matrix (Word V q) (Word Y q) ℂ) : (transferOp C')ᴴ * transferOp C =
    addWord (Function.Embedding.inl : Y ↪ Y ⊕ V) 0 * (C'ᴴ * C) *
      (addWord (Function.Embedding.inl : Y ↪ Y ⊕ V) 0)ᴴ := by
  rw [transferOp, transferOp, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc _ = addWord (Function.Embedding.inl : Y ↪ Y ⊕ V) 0 * (C'ᴴ *
        ((addWord (Function.Embedding.inr : V ↪ Y ⊕ V) 0)ᴴ * addWord (Function.Embedding.inr : V ↪ Y ⊕ V) 0) *
          C) *
          (addWord (Function.Embedding.inl : Y ↪ Y ⊕ V) 0)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [addWord_star_mul_self, Matrix.mul_one]

/-- For orthonormal columns the transfer operator is a partial isometry. -/
theorem transferOp_gram {C : Matrix (Word V q) (Word Y q) ℂ} (h : Cᴴ * C = 1) :
    (transferOp C)ᴴ * transferOp C = letterProj (univ.map Function.Embedding.inr) 0 := by
  rw [transferOp_conj_mul, h, Matrix.mul_one, proj_tile]

/-- The transfer operator needs a blank tile, and it returns a blank message register. -/
theorem transferOp_eq (C : Matrix (Word V q) (Word Y q) ℂ) : transferOp C =
    letterProj (univ.map Function.Embedding.inl) 0 * transferOp C * letterProj
      (univ.map Function.Embedding.inr) 0 := by
  have h1 : ∀ (P : Matrix (Word (Y ⊕ V) q) (Word V q) ℂ) (Q : Matrix (Word (Y ⊕ V) q) (Word Y q) ℂ),
      Pᴴ * P = 1 → Qᴴ * Q = 1 → P * C * Qᴴ = P * Pᴴ * (P * C * Qᴴ) * (Q * Qᴴ) := fun P Q hP hQ => by
    calc P * C * Qᴴ = P * (Pᴴ * P) * C * (Qᴴ * Q) * Qᴴ := by rw [hP, hQ, Matrix.mul_one, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [proj_tile, proj_message]
  exact h1 _ _ (addWord_star_mul_self _ _) (addWord_star_mul_self _ _)

/-- A circuit with blank work that maps the message to its vector is a block of the transfer operator. -/
theorem transferOp_of_encoder {n : ℕ} {E : Op ((Y ⊕ V) ⊕ Fin n) q} {C : Matrix (Word V q) (Word Y q) ℂ}
    (h : E * addWord (Function.Embedding.inl.trans Function.Embedding.inl : Y ↪ (Y ⊕ V) ⊕ Fin n) 0 =
      addWord (Function.Embedding.inr.trans Function.Embedding.inl : V ↪ (Y ⊕ V) ⊕ Fin n) 0 * C) :
    (addWord (Function.Embedding.inl : Y ⊕ V ↪ (Y ⊕ V) ⊕ Fin n) 0)ᴴ * E *
        addWord (Function.Embedding.inl : Y ⊕ V ↪ (Y ⊕ V) ⊕ Fin n) 0 *
      letterProj (univ.map Function.Embedding.inr) 0 = transferOp C := by
  rw [addWord_zero_trans, addWord_zero_trans] at h
  have hZ := addWord_star_mul_self (Function.Embedding.inl : Y ⊕ V ↪ (Y ⊕ V) ⊕ Fin n)
      (0 : Word ((Y ⊕ V) ⊕ Fin n) q)
  rw [proj_tile, transferOp]
  generalize (addWord (Function.Embedding.inl : Y ⊕ V ↪ (Y ⊕ V) ⊕ Fin n) 0 :
    Matrix (Word ((Y ⊕ V) ⊕ Fin n) q) (Word (Y ⊕ V) q) ℂ) = Z at *
  generalize (addWord (Function.Embedding.inl : Y ↪ Y ⊕ V) 0 : Matrix (Word (Y ⊕ V) q) (Word Y q) ℂ) = Q at *
  generalize (addWord (Function.Embedding.inr : V ↪ Y ⊕ V) 0 : Matrix (Word (Y ⊕ V) q) (Word V q) ℂ) = P at *
  calc Zᴴ * E * Z * (Q * Qᴴ) = Zᴴ * (E * (Z * Q)) * Qᴴ := by simp only [Matrix.mul_assoc]
    _ = Zᴴ * Z * P * C * Qᴴ := by rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hZ, Matrix.one_mul]

end Transfer

/-! ### Blocks of the columns of a code -/

section Blocks
variable {q : ℕ} [NeZero q] {V D Y : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    [DecidableEq D] [Fintype Y]
  [DecidableEq Y] {J m : ℕ} {U : Finset V} {good : Finset V → Prop}

/-- The depth of the block of the columns, for a tile with `v` sites and `a` digits of seed and message. -/
def colDepth (q J m v a : ℕ) : ℕ :=
  a * (v + 1) + v * (2 * siteDepth J m a + synthDepth q (J + 6)) + 1 + (2 * v ^ 2 + 2)

/-- **Blocks of the columns.** For one-site vectors of norm at most `b x`, which may be nonunitary, the
columns have a block at the scale `∏ x, b x`. -/
theorem hasBlock_transferOp (hq : 2 ≤ q) (c : Code q V D Y J U good) (p : Word D q)
    (r : V × Fin (J + 1) → ZMod q) (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q)
    (t : V → Fin (m + 2) → ZMod q) {F : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ}
    (hU : ∀ x ∈ U, ∀ z, F x z = store) {b : V → ℝ} (hb : ∀ x, 0 < b x) (hF : ∀ x z u, vnorm (F x z u) ≤ b x) :
    HasBlock (colDepth q J m (Fintype.card V) (Fintype.card D + Fintype.card Y))
      (encWork J m (Fintype.card D) + Fintype.card V + 1) (∏ x, b x) (transferOp (c.cols p r M a t F)) := by
  obtain ⟨e, A, B, K, hA, hB, hK, h⟩ := exists_encoder_factors hq c p r M a t
    (n := encWork J m (Fintype.card D)) le_rfl
  let P : V → Op (Unit ⊕ Ctl J) q := fun x =>
    prepOp fun κ => F x (ctlLabel (a x) fun i => κ (.inr i)) fun j => κ (.inl j)
  have h1 := transferOp_of_encoder (h F P hU fun x => prepares_prepOp _)
  have h2 : ∀ x, HasBlock (synthDepth q (J + 6)) 1 (b x) (P x) := fun x => by
    have h3 := HasBlock.of_norm_le hq (A := P x) (Z := univ) (SupportedOn.univ _) (hb x)
      (norm_prepOp_le (hb x).le fun κ => hF x _ _)
    have h4 : #(univ : Finset (Unit ⊕ Ctl J)) + 1 = J + 6 := by
      simp only [card_univ, Fintype.card_sum, Fintype.card_unit, Ctl, Fintype.card_fin]
      omega
    rwa [h4] at h3
  have h3 := fun x => ((HasBlock.of_circuit (hK x).conjTranspose).mul ((h2 x).extend (gateEmb e x))).mul
    (HasBlock.of_circuit (hK x))
  have h4 := HasBlock.list_prod (l := (univ : Finset V).toList) fun x _ => h3 x
  have h5 := ((HasBlock.of_circuit hB).mul h4).mul (HasBlock.of_circuit hA)
  have h6 := (h5.compress (Function.Embedding.inl : Y ⊕ V ↪ (Y ⊕ V) ⊕ Fin (encWork J m (Fintype.card D)))
    (b := encWork J m (Fintype.card D)) (by simp)).mul
      (HasBlock.of_letterProj hq (univ.map (Function.Embedding.inr : V ↪ Y ⊕ V)) 0)
  rw [h1] at h6
  have h7 : 1 * ((univ : Finset V).toList.map fun x => 1 * b x * 1).prod * 1 * 1 = ∏ x, b x := by
    simp only [one_mul, mul_one]
    exact prod_map_toList univ b
  rw [h7] at h6
  refine h6.mono ?_ ?_
  · rw [List.map_const', List.sum_replicate, length_toList, card_univ, card_map, card_univ,
      smul_eq_mul, colDepth]
    have h8 : (Fintype.card D + Fintype.card Y) * (#U + 1) ≤
        (Fintype.card D + Fintype.card Y) * (Fintype.card V + 1) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_succ (card_le_univ U))
    have h9 : ∀ s y : ℕ, s + y + s = 2 * s + y := fun s y => by ring
    rw [h9]
    omega
  · rw [List.map_const', List.sum_replicate, length_toList, card_univ, smul_eq_mul]
    omega

/-- **Blocks of the columns, unit vectors.** For unit vectors the scale is one, and the work is that of the
encoder. -/
theorem hasBlock_transferOp_unit (hq : 2 ≤ q) (c : Code q V D Y J U good) (p : Word D q)
    (r : V × Fin (J + 1) → ZMod q) (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q)
    (t : V → Fin (m + 2) → ZMod q) {F : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ}
    (hU : ∀ x ∈ U, ∀ z, F x z = store) (hF : ∀ x z u, vnorm (F x z u) = 1) :
    HasBlock (encDepth q J m (Fintype.card V) (Fintype.card D + Fintype.card Y) +
      (2 * Fintype.card V ^ 2 + 2))
      (encWork J m (Fintype.card D) + 1) 1 (transferOp (c.cols p r M a t F)) := by
  obtain ⟨E, hE, h⟩ := exists_encoder hq c p r M a t (n := encWork J m (Fintype.card D)) le_rfl hU hF
  have h6 := ((HasBlock.of_circuit hE).compress (Function.Embedding.inl : Y ⊕ V ↪ _ ⊕ Fin
      (encWork J m (Fintype.card D)))
    (b := encWork J m (Fintype.card D)) (by simp)).mul
      (HasBlock.of_letterProj hq (univ.map (Function.Embedding.inr : V ↪ Y ⊕ V)) 0)
  rw [transferOp_of_encoder h, mul_one, card_map, card_univ] at h6
  exact h6

/-! ### Orthonormal columns -/

/-- For unit vectors at all sites the vectors of the messages are orthonormal. -/
theorem vec_inner (c : Code q V D Y J U good) (p : Word D q) (r : V × Fin (J + 1) → ZMod q)
    {f : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ} (hU : ∀ y, ∀ x ∈ U, f y x = store)
    (hf : ∀ y x u, vnorm (f y x u) = 1) (y y' : Word Y q) :
    star (c.vec p r f y) ⬝ᵥ c.vec p r f y' = if y = y' then 1 else 0 := by
  have h1 : ∀ y (u : V → Word (Fin (J + 1)) q), star (prodVec fun x => f y x (u x)) ⬝ᵥ
      ((1 : Op V q) *ᵥ prodVec fun x => f y x (u x)) = 1 := fun y u => by
    rw [one_mulVec, star_prodVec_dotProduct]
    exact prod_eq_one fun x _ => by rw [star_dotProduct_self, hf, one_pow, Complex.ofReal_one]
  have h2 := c.form_vec p r hU hU (T := ∅) (B := ∅) (by rw [empty_inter]; exact c.good_empty) c.good_empty
    (SupportedOn.one ∅) y y' fun _ u u' _ => (h1 y u).trans (h1 y u').symm
  rw [one_mulVec] at h2
  rw [h2]
  split_ifs
  · rw [sum_congr rfl fun u _ => h1 y u, sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm (J + 1)]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne q)))
  · rfl

theorem cols_gram (c : Code q V D Y J U good) (p : Word D q) (r : V × Fin (J + 1) → ZMod q)
    (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q) (t : V → Fin (m + 2) → ZMod q)
    {F : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ} (hU : ∀ x ∈ U, ∀ z, F x z = store)
    (hF : ∀ x z u, vnorm (F x z u) = 1) : (c.cols p r M a t F)ᴴ * c.cols p r M a t F = 1 := by
  ext y y'
  rw [one_apply, ← vec_inner c p r (f := fun y x => F x (shortLabel M a (digits y) t x))
    (fun y x hx => hU x hx _) (fun y x u => hF x _ u) y y']
  rfl

/-- The vectors have the letter `b` at the site `x`, if all one-site vectors at this site are this letter. -/
theorem cols_eq_zero (c : Code q V D Y J U good) (p : Word D q) (r : V × Fin (J + 1) → ZMod q)
    (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q) (t : V → Fin (m + 2) → ZMod q)
    {F : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ} {x : V} {b : Fin q}
    (hx : ∀ z u, F x z u = Pi.single b 1) {w : Word V q} (y : Word Y q) (hw : w x ≠ b) :
    c.cols p r M a t F w y = 0 := by
  rw [Code.cols, of_apply, Code.vec, Pi.smul_apply, Finset.sum_apply, sum_eq_zero fun s _ => ?_, smul_zero]
  rw [Pi.smul_apply, prodVec_apply, prod_eq_zero (mem_univ x) (by rw [hx, Pi.single_apply, if_neg hw]),
      smul_zero]

/-- The transfer operator has the letter `b` at the site `x`, if all one-site vectors at this site are this
letter. -/
theorem letterProj_transferOp (c : Code q V D Y J U good) (p : Word D q) (r : V × Fin (J + 1) → ZMod q)
    (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q) (t : V → Fin (m + 2) → ZMod q)
    {F : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ} {x : V} {b : Fin q}
    (hx : ∀ z u, F x z u = Pi.single b 1) : letterProj {.inr x} (fun _ => b) * transferOp (c.cols p r M a t F)
      =
      transferOp (c.cols p r M a t F) := by
  have h1 := fun w y hw => cols_eq_zero c p r M a t hx (w := w) y hw
  ext i j
  rw [letterProj, diagonal_mul]
  split_ifs with h
  · rw [one_mul]
  · rw [zero_mul, transferOp, mul_apply, sum_eq_zero fun y _ => ?_]
    rw [mul_apply, sum_eq_zero fun w _ => ?_, zero_mul]
    by_cases hw : w x = b
    · -- the word on the tile is not that of `i`
      have h2 : addWord (Function.Embedding.inr : V ↪ Y ⊕ V) 0 i w = 0 := by
        rw [addWord, submatrix_apply, id, one_apply, if_neg]
        rintro rfl
        refine h fun s hs => ?_
        rw [mem_singleton.mp hs]
        exact (fillWord_apply _ _ _ x).trans hw
      rw [h2, zero_mul]
    · rw [h1 w y hw, mul_zero]

/-- Operators whose ranges have different letters at one site have orthogonal ranges. -/
theorem conj_mul_eq_zero {W : Type*} [Fintype W] [DecidableEq W] {A B : Op W q} {x : W}
    {a b : Fin q} (hab : a ≠ b)
    (hA : letterProj {x} (fun _ => a) * A = A) (hB : letterProj {x} (fun _ => b) * B = B) : Aᴴ * B = 0 := by
  have h1 : (letterProj {x} (fun _ => a) : Op W q)ᴴ * letterProj {x} (fun _ => b) = 0 := by
    rw [(letterProj_isProj _ _).adj, letterProj, letterProj, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1
    funext i
    by_cases h : i x = a
    · have h1 : ¬ AgreeOn {x} i fun _ => b := fun h' => hab (h.symm.trans (h' x (mem_singleton_self x)))
      rw [if_neg h1, mul_zero]
    · have h1 : ¬ AgreeOn {x} i fun _ => a := fun h' => h (h' x (mem_singleton_self x))
      rw [if_neg h1, zero_mul]
  rw [← hA, ← hB, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ B, h1, Matrix.zero_mul,
      Matrix.mul_zero]

/-- **The flag.** The vectors of `F` with the letter `b` at the site `x`. -/
def flagFrame (F : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ) (x : V) (b : Fin q) :
    V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ := fun x' z u => if x' = x then Pi.single b
      1 else F x' z u

theorem flagFrame_store {F : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ} (hU : ∀ x ∈ U, ∀ z,
    F x z = store)
    {x : V} (hx : x ∉ U) (b : Fin q) : ∀ x' ∈ U, ∀ z, flagFrame F x b x' z = store := fun x' hx' z => by
  have h1 : x' ≠ x := fun h => hx (h ▸ hx')
  funext u
  rw [flagFrame, if_neg h1, hU x' hx' z]

theorem vnorm_flagFrame {F : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ}
    (hF : ∀ x z u, vnorm (F x z u) = 1)
    (x : V) (b : Fin q) (x' : V) (z : Fin q × Fin q) (u : Word (Fin (J + 1)) q) : vnorm
      (flagFrame F x b x' z u) = 1 := by
  rw [flagFrame]
  split_ifs
  · exact (isFrame_const 0 b).unit fun i => i.elim0
  · exact hF x' z u

/-! ### The difference of two families -/

theorem prodVec_sub_at {φ ψ χ : V → Fin q → ℂ} {x₀ : V} (h : ∀ x, x ≠ x₀ → φ x = χ x ∧ ψ x = χ x)
    (h0 : φ x₀ - ψ x₀ = χ x₀) : prodVec φ - prodVec ψ = prodVec χ := by
  have h1 : ∀ (φ' : V → Fin q → ℂ) w, prodVec φ' w = φ' x₀ (w x₀) * ∏ x ∈ univ.erase x₀, φ' x (w x) :=
      fun φ' w => by
    rw [prodVec_apply, mul_prod_erase univ (fun x => φ' x (w x)) (mem_univ x₀)]
  have h2 : ∀ w : Word V q, ∏ x ∈ univ.erase x₀, φ x (w x) = ∏ x ∈ univ.erase x₀, χ x (w x) := fun w =>
    prod_congr rfl fun x hx => by rw [(h x (ne_of_mem_erase hx)).1]
  have h3 : ∀ w : Word V q, ∏ x ∈ univ.erase x₀, ψ x (w x) = ∏ x ∈ univ.erase x₀, χ x (w x) := fun w =>
    prod_congr rfl fun x hx => by rw [(h x (ne_of_mem_erase hx)).2]
  funext w
  rw [Pi.sub_apply, h1, h1, h1, h2, h3, ← sub_mul, ← h0]
  rfl

theorem cols_sub_at (c : Code q V D Y J U good) (p : Word D q) (r : V × Fin (J + 1) → ZMod q)
    (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q) (t : V → Fin (m + 2) → ZMod q)
    {F F' G : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ} {x₀ : V}
    (h : ∀ x, x ≠ x₀ → F x = G x ∧ F' x = G x) (h0 : F x₀ - F' x₀ = G x₀) :
    c.cols p r M a t F - c.cols p r M a t F' = c.cols p r M a t G := by
  ext w y
  rw [Matrix.sub_apply, Code.cols, Code.cols, Code.cols, of_apply, of_apply, of_apply, ← Pi.sub_apply,
      Code.vec, Code.vec,
    Code.vec, ← smul_sub, ← sum_sub_distrib]
  have h1 : ∀ {u v : Word V q → ℂ} (z : ℂ), u = v → (z • u) w = (z • v) w := fun z h => by rw [h]
  refine h1 _ (sum_congr rfl fun s _ => ?_)
  rw [← smul_sub]
  congr 1
  exact prodVec_sub_at (x₀ := x₀) (fun x hx => ⟨by rw [(h x hx).1], by rw [(h x hx).2]⟩) (by rw [← h0]; rfl)

/-- The difference of two families of columns, site by site. -/
theorem exists_telescope (c : Code q V D Y J U good) (p : Word D q) (r : V × Fin (J + 1) → ZMod q)
    (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q) (t : V → Fin (m + 2) → ZMod q)
    (F F' : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ) (S : Finset V) :
    ∃ A : V → Finset V, c.cols p r M a t (fun x => if x ∈ S then F x else F' x) - c.cols p r M a t F' =
      ∑ x ∈ S, c.cols p r M a t fun x' => if x' = x then F x - F' x else if x' ∈ A x then F x'
        else F' x' := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | insert x₀ S hx₀ ih =>
    obtain ⟨A, hA⟩ := ih
    refine ⟨Function.update A x₀ S, ?_⟩
    rw [sum_insert hx₀, ← sub_add_sub_cancel _ (c.cols p r M a t fun x => if x ∈ S then F x else F' x), hA]
    congr 1
    · refine cols_sub_at c p r M a t (x₀ := x₀) (fun x hx => ?_) ?_
      · rw [if_neg hx, Function.update_self]
        refine ⟨if_congr ?_ rfl rfl, rfl⟩
        rw [mem_insert, or_iff_right hx]
      · rw [if_pos rfl, if_pos (mem_insert_self _ _), if_neg hx₀]
    · refine sum_congr rfl fun x hx => ?_
      have h1 : x ≠ x₀ := fun h => hx₀ (h ▸ hx)
      rw [Function.update_of_ne h1]

/-- `transferOp` as a linear map. -/
def transferLin (q : ℕ) [NeZero q] (Y V : Type*) [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] :
    Matrix (Word V q) (Word Y q) ℂ →ₗ[ℂ] Op (Y ⊕ V) q where
  toFun := transferOp
  map_add' C C' := by simp only [transferOp, Matrix.mul_add, Matrix.add_mul]
  map_smul' z C := by simp only [transferOp, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- **A small block for the change of the one-site vectors.** For unit vectors `F` and `F'` that differ by at
most `ε x` at the sites off `U`, the difference of the columns has a block at the scale `∑ x, ε x`. -/
theorem hasBlock_transferOp_sub (hq : 2 ≤ q) (c : Code q V D Y J U good) (p : Word D q)
    (r : V × Fin (J + 1) → ZMod q) (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q)
    (t : V → Fin (m + 2) → ZMod q) {F F' : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ}
    (hU : ∀ x ∈ U, ∀ z, F x z = store) (hU' : ∀ x ∈ U, ∀ z, F' x z = store)
      (hF : ∀ x z u, vnorm (F x z u) = 1)
    (hF' : ∀ x z u, vnorm (F' x z u) = 1) {ε : V → ℝ} (hε : ∀ x, 0 ≤ ε x)
    (hd : ∀ x ∉ U, ∀ z u, vnorm (F x z u - F' x z u) ≤ ε x) {α : ℝ} (hα : 0 < α) (hs : ∑ x, ε x ≤ α) {l : ℕ}
    (hl : Fintype.card V + 2 ≤ 2 ^ l) :
    HasBlock (sumDepth q l (Fintype.card (Y ⊕ V) + (encWork J m (Fintype.card D) + Fintype.card V + 1))
        (Fintype.card V * colDepth q J m (Fintype.card V) (Fintype.card D + Fintype.card Y)))
      (encWork J m (Fintype.card D) + Fintype.card V + 1 + l) α
      (transferOp (c.cols p r M a t F) - transferOp (c.cols p r M a t F')) := by
  -- the sites where the vectors differ
  let S : Finset V := {x | x ∉ U ∧ 0 < ε x}
  have hmix : (fun x => if x ∈ S then F x else F' x) = F := funext fun x => by
    by_cases hx : x ∈ S
    · rw [if_pos hx]
    · rw [if_neg hx]
      by_cases hxU : x ∈ U
      · funext z; rw [hU x hxU, hU' x hxU]
      · have h1 : ε x = 0 := le_antisymm (not_lt.mp fun h => hx (mem_filter.mpr ⟨mem_univ x, hxU, h⟩)) (hε x)
        funext z u
        have h2 := hd x hxU z u
        rw [h1] at h2
        exact (sub_eq_zero.mp (vnorm_eq_zero.mp (le_antisymm h2 (vnorm_nonneg _)))).symm
  obtain ⟨A, hA⟩ := exists_telescope c p r M a t F F' S
  rw [hmix] at hA
  let G : V → V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ := fun x x' =>
    if x' = x then F x - F' x else if x' ∈ A x then F x' else F' x'
  let i : V → ℝ := fun x => if x ∈ S then ε x else 1
  have h1 : ∀ x : V, HasBlock (colDepth q J m (Fintype.card V) (Fintype.card D + Fintype.card Y))
      (encWork J m (Fintype.card D) + Fintype.card V + 1) (if x ∈ S then ε x else 1)
      (if x ∈ S then transferOp (c.cols p r M a t (G x)) else transferOp (c.cols p r M a t F)) := fun x => by
    by_cases hx : x ∈ S
    · obtain ⟨-, hxU, hεx⟩ := mem_filter.mp hx
      rw [if_pos hx, if_pos hx]
      have h2 := hasBlock_transferOp hq c p r M a t (F := G x) (b := fun x' => if x' = x then ε x else 1)
        (fun x' hx' z => ?_) (fun x' => ?_) fun x' z u => ?_
      · rwa [prod_ite_eq' univ x, if_pos (mem_univ x)] at h2
      · have h3 : x' ≠ x := fun h => hxU (h ▸ hx')
        simp only [G, h3, if_false]
        split_ifs
        · exact hU x' hx' z
        · exact hU' x' hx' z
      · dsimp only
        split_ifs
        · exact hεx
        · exact one_pos
      · by_cases h3 : x' = x
        · subst h3
          simp only [G, if_true]
          exact hd x' hxU z u
        · simp only [G, h3, if_false]
          split_ifs
          · exact (hF x' z u).le
          · exact (hF' x' z u).le
    · rw [if_neg hx, if_neg hx]
      have h2 := hasBlock_transferOp hq c p r M a t (F := F) (b := fun _ => 1) hU (fun _ => one_pos)
        fun x z u => (hF x z u).le
      rwa [prod_const_one] at h2
  have h4 := HasBlock.sum hq h1 (c := fun x => if x ∈ S then 1 else 0) hα (by
    refine le_trans (sum_le_sum fun x _ => ?_) hs
    by_cases hx : x ∈ S
    · simp only [hx, if_true, norm_one, one_mul, le_refl]
    · simp only [hx, if_false, norm_zero, zero_mul]
      exact hε x) hl
  have h5 : ∑ x, (if x ∈ S then (1 : ℂ) else 0) • (if x ∈ S then transferOp (c.cols p r M a t (G x))
      else transferOp (c.cols p r M a t F)) =
        transferOp (c.cols p r M a t F) - transferOp (c.cols p r M a t F') := by
    have h6 := congrArg (transferLin q Y V) hA
    rw [map_sub, map_sum] at h6
    refine Eq.trans ?_ h6.symm
    rw [← sum_filter_add_sum_filter_not univ (· ∈ S), sum_eq_zero (s := univ.filter fun x => x ∉ S)
      fun x hx => by
      rw [if_neg (mem_filter.mp hx).2, zero_smul], add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun x hx => ?_
    rw [if_pos hx, if_pos hx, one_smul]
    rfl
  rw [h5, sum_const, card_univ, smul_eq_mul] at h4
  exact h4

end Blocks

/-! ### The columns of the change of scale -/

section Holomorphic

/-- A matrix-valued function with holomorphic entries is holomorphic. -/
theorem differentiableAt_of_entries {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {M : ℂ → Matrix m n ℂ} {t : ℂ} (h : ∀ i j, DifferentiableAt ℂ (fun t => M t i j) t) :
      DifferentiableAt ℂ M t := by
  have h1 : M = fun t => ∑ i, ∑ j, M t i j • Matrix.single i j (1 : ℂ) := funext fun t => by
    conv_lhs => rw [matrix_eq_sum_single (M t)]
    simp only [smul_single, smul_eq_mul, mul_one]
  rw [h1]
  exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => (h i j).smul_const _

theorem differentiableAt_entry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {M : ℂ → Matrix m n ℂ} {t : ℂ} (h : DifferentiableAt ℂ M t) (i : m) (j : n) :
    DifferentiableAt ℂ (fun t => M t i j) t := by
  let e : Matrix m n ℂ →ₗ[ℂ] ℂ := ⟨⟨fun A => A i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact (LinearMap.toContinuousLinearMap e).differentiableAt.comp t h

/-- The adjoint at the conjugate point is holomorphic. -/
theorem differentiableAt_conj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {M : ℂ → Matrix m n ℂ} {t : ℂ} (h : DifferentiableAt ℂ M (conj t)) :
    DifferentiableAt ℂ (fun t => (M (conj t))ᴴ) t := by
  refine differentiableAt_of_entries fun i j => ?_
  have h1 := (differentiableAt_entry h j i).conj_conj
  rwa [Complex.conj_conj] at h1

variable {q : ℕ} [NeZero q] {V D Y : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    [DecidableEq D] [Fintype Y]
  [DecidableEq Y] {J m : ℕ} {U : Finset V} {good : Finset V → Prop}

/-- The transfer operator is holomorphic if the one-site vectors are. -/
theorem differentiableAt_transferOp (c : Code q V D Y J U good) (p : Word D q) (r : V × Fin (J + 1) → ZMod q)
    (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q) (s : V → Fin (m + 2) → ZMod q)
    {F : ℂ → V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ} {t : ℂ}
    (hF : ∀ x z u i, DifferentiableAt ℂ (fun t => F t x z u i) t) :
    DifferentiableAt ℂ (fun t => transferOp (c.cols p r M a s (F t))) t := by
  have h1 : DifferentiableAt ℂ (fun t => c.cols p r M a s (F t)) t :=
      differentiableAt_of_entries fun w y => by
    simp only [Code.cols, of_apply, Code.vec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, prodVec_apply]
    exact (DifferentiableAt.fun_sum fun _ _ => (DifferentiableAt.fun_finset_prod fun x _ =>
      hF x _ _ (w x)).const_mul _).const_mul _
  exact (LinearMap.toContinuousLinearMap (transferLin q Y V)).differentiableAt.comp t h1

end Holomorphic

end CodeBlocks

namespace GradedGram.GradedData
open ExactCodes CodeCircuits CodeBlocks LetterFrames Blocks WordPhase

variable {q : ℕ} [NeZero q] {V D Y : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    [DecidableEq D] [Fintype Y]
  [DecidableEq Y] {m : ℕ} {U : Finset V} {good : Finset V → Prop} {w : V → Fin q} {η : V → ℝ}
  {R₀ R₁ : V → Fin q × Fin q → Matrix (Fin q) (Fin q) ℂ} {τ : ℝ} (h : GradedData U w η R₀ R₁ τ)
  (c : Code q V D Y 5 U good) (p : Word D q) (r : V × Fin 6 → ZMod q)
  (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q) (s : V → Fin (m + 2) → ZMod q)

omit [Fintype V] in
theorem store_eq (t : ℂ) : ∀ x ∈ U, ∀ z, gradedFrame U w η R₀ R₁ t x z = store := fun x hx z => by
  rw [gradedFrame, if_pos hx]

omit [Fintype V] in
/-- At `t = 0` the vectors are pure letters off `U`. -/
theorem frame_zero {x : V} (hx : x ∉ U) (z : Fin q × Fin q) (u : Word (Fin 6) q) :
    gradedFrame U w η R₀ R₁ 0 x z u = Pi.single (w x) 1 := by
  rw [gradedFrame, if_neg hx, letterFrame, zero_mul, zero_smul, add_zero]

/-- The columns at `t = 0` have the letter `w x` at every site `x` off `U`. -/
theorem letterProj_cols_zero {x : V} (hx : x ∉ U) : letterProj {.inr x} (fun _ => w x) *
    transferOp (c.cols p r M a s (gradedFrame U w η R₀ R₁ 0)) =
      transferOp (c.cols p r M a s (gradedFrame U w η R₀ R₁ 0)) :=
  letterProj_transferOp c p r M a s fun z u => frame_zero hx z u

include h

/-- **The columns for complex `t`** have blocks at a scale close to one. -/
theorem hasBlock_cols (hq : 2 ≤ q) {t : ℂ} (ht : ‖t‖ ≤ τ) :
    HasBlock (colDepth q 5 m (Fintype.card V) (Fintype.card D + Fintype.card Y))
      (encWork 5 m (Fintype.card D) + Fintype.card V + 1) (∏ x, (1 + τ * |η x| * (2 * (q : ℝ) ^ 3)))
      (transferOp (c.cols p r M a s (gradedFrame U w η R₀ R₁ t))) := by
  have hτ : 0 ≤ τ := (norm_nonneg t).trans ht
  refine hasBlock_transferOp hq c p r M a s (store_eq t) (fun x => by positivity) fun x z u => ?_
  by_cases hx : x ∈ U
  · rw [store_eq t x hx z, (isFrame_store 5 q).unit]
    exact le_add_of_nonneg_right (by positivity)
  · refine (h.vnorm_le hq ht hx z u).trans (add_le_add_right ?_ 1)
    gcongr

/-- **The columns at real `t`** have a block at scale one, and the transfer operator is a partial isometry. -/
theorem hasBlock_cols_real (hq : 2 ≤ q) {t : ℝ} (ht : |t| ≤ τ) :
    HasBlock (encDepth q 5 m (Fintype.card V) (Fintype.card D + Fintype.card Y) +
      (2 * Fintype.card V ^ 2 + 2))
        (encWork 5 m (Fintype.card D) + 1) 1 (transferOp (c.cols p r M a s (gradedFrame U w η R₀ R₁ t))) ∧
      (transferOp (c.cols p r M a s (gradedFrame U w η R₀ R₁ t)))ᴴ *
        transferOp (c.cols p r M a s (gradedFrame U w η R₀ R₁ t)) = letterProj
          (univ.map Function.Embedding.inr) 0 :=
  have h1 := fun x z u => (h.isFrame hq ht x z).unit u
  ⟨hasBlock_transferOp_unit hq c p r M a s (store_eq _) h1, transferOp_gram
      (cols_gram c p r M a s (store_eq _) h1)⟩

/-- **The columns at `t = 1` and at `t = 0`** differ by an operator with a block at a small scale. -/
theorem hasBlock_cols_sub (hq : 2 ≤ q) (hτ : 1 ≤ τ) {α : ℝ} (hα : 0 < α)
    (hs : ∑ x, |η x| * (2 * (q : ℝ) ^ 3) ≤ α)
    {l : ℕ} (hl : Fintype.card V + 2 ≤ 2 ^ l) :
    HasBlock (sumDepth q l (Fintype.card (Y ⊕ V) + (encWork 5 m (Fintype.card D) + Fintype.card V + 1))
        (Fintype.card V * colDepth q 5 m (Fintype.card V) (Fintype.card D + Fintype.card Y)))
      (encWork 5 m (Fintype.card D) + Fintype.card V + 1 + l) α
      (transferOp (c.cols p r M a s (gradedFrame U w η R₀ R₁ 1)) -
        transferOp (c.cols p r M a s (gradedFrame U w η R₀ R₁ 0))) := by
  have h1 : ∀ x z u, vnorm (gradedFrame U w η R₀ R₁ 1 x z u) = 1 := fun x z u => by
    simpa using (h.isFrame hq (s := 1) (by simpa using hτ) x z).unit u
  have h0 : ∀ x z u, vnorm (gradedFrame U w η R₀ R₁ 0 x z u) = 1 := fun x z u => by
    simpa using (h.isFrame hq (s := 0) (by simpa using zero_le_one.trans hτ) x z).unit u
  refine hasBlock_transferOp_sub hq c p r M a s (store_eq 1) (store_eq 0) h1 h0 (fun x => by positivity)
    (fun x hx z u => ?_) hα hs hl
  rw [frame_zero hx, gradedFrame, if_neg hx, letterFrame, add_sub_cancel_left, one_mul, vnorm_smul,
      Complex.norm_real,
    Real.norm_eq_abs]
  have h2 := h.near (t := 1) (by simpa using hτ) hx z
  rw [one_mul] at h2
  exact mul_le_mul_of_nonneg_left (vnorm_letterPart_le hq h2 u) (abs_nonneg _)

/-- **The flag.** The columns at `t = 0` with a different letter `b` at one site `x` off `U` form a partial
isometry with an exact block. Its range is orthogonal to all operators whose range has the letter `w x` at `x`
(`conj_mul_eq_zero`), in particular to the range of the columns at `t = 0`. -/
theorem flag (hq : 2 ≤ q) (hτ : 0 ≤ τ) {x : V} (hx : x ∉ U) {b : Fin q} (hb : b ≠ w x) :
    HasBlock (encDepth q 5 m (Fintype.card V) (Fintype.card D + Fintype.card Y) +
      (2 * Fintype.card V ^ 2 + 2))
        (encWork 5 m (Fintype.card D) + 1) 1
        (transferOp (c.cols p r M a s (flagFrame (gradedFrame U w η R₀ R₁ 0) x b))) ∧
      (transferOp (c.cols p r M a s (flagFrame (gradedFrame U w η R₀ R₁ 0) x b)))ᴴ *
        transferOp (c.cols p r M a s (flagFrame (gradedFrame U w η R₀ R₁ 0) x b)) =
          letterProj (univ.map Function.Embedding.inr) 0 ∧
      letterProj {.inr x} (fun _ => b) *
          transferOp (c.cols p r M a s (flagFrame (gradedFrame U w η R₀ R₁ 0) x b)) =
        transferOp (c.cols p r M a s (flagFrame (gradedFrame U w η R₀ R₁ 0) x b)) ∧
      (transferOp (c.cols p r M a s (flagFrame (gradedFrame U w η R₀ R₁ 0) x b)))ᴴ *
        transferOp (c.cols p r M a s (gradedFrame U w η R₀ R₁ 0)) = 0 := by
  have h0 : ∀ x z u, vnorm (gradedFrame U w η R₀ R₁ 0 x z u) = 1 := fun x z u => by
    simpa using (h.isFrame hq (s := 0) (by simpa using hτ) x z).unit u
  have h1 := flagFrame_store (store_eq (w := w) (η := η) (R₀ := R₀) (R₁ := R₁) 0) hx b
  have h2 := vnorm_flagFrame h0 x b
  have h3 := letterProj_transferOp c p r M a s (F := flagFrame (gradedFrame U w η R₀ R₁ 0) x b)
      (x := x) (b := b)
    fun z u => by rw [flagFrame, if_pos rfl]
  exact ⟨hasBlock_transferOp_unit hq c p r M a s h1 h2, transferOp_gram (cols_gram c p r M a s h1 h2), h3,
    conj_mul_eq_zero hb h3 (letterProj_cols_zero c p r M a s hx)⟩

/-- The transfer operator of the columns is holomorphic on the disc. -/
theorem differentiableAt_cols (hq : 2 ≤ q) {t : ℂ} (ht : ‖t‖ ≤ τ) :
    DifferentiableAt ℂ (fun t => transferOp (c.cols p r M a s (gradedFrame U w η R₀ R₁ t))) t :=
  differentiableAt_transferOp c p r M a s fun x z u i => h.differentiableAt_frame hq ht x z u i

end GradedGram.GradedData
end GibbsDepth
