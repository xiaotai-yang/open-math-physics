import GibbsDepth.CodeBlocks

/-!
# The final stage: exact unitaries with exact circuits

After the last visit the state of a tile is the uniform mixture of the vectors `v_y` of a code over all
messages `y`. For the exact codes these vectors are orthonormal. So the mixture is an average over unitaries
of a product state with one maximally mixed spin (`exists_final_unitary`). The unitary of the fixed digits `l`
maps the word with the letter `d` at the site `x₀`, and the letters of `w` at all other sites, to the vector
of the message with the digits of `l` and the digit `d` at `i₀`.

The circuits for these unitaries are exact on all inputs, not only on the words above.
* `exists_final_circuit`: a circuit for the isometry, from the encoder of the code.
* `swapOp`: for isometries `A` and `C` with orthogonal ranges, `1 - (A - C)(A - C)†` is unitary and exchanges
  `A` and `C`.
* The ranges are orthogonal if the code has a pure letter at one site, and `w` has a different letter there.
  Then the unitary has an exact block at the scale `5`, and the amplification without error gives an exact
  circuit.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace FinalCode
open ExactCodes CodeCircuits CodeBlocks Blocks WordPhase QuantumCode

/-! ### Two kinds of layers -/

section Layers
variable {q : ℕ} [NeZero q]

/-- The addition of a constant word is one layer. -/
theorem freeLayerOn_addConst {W : Type*} [Fintype W] [DecidableEq W] (v : Word W q) :
    FreeLayerOn univ (wordOp (Equiv.addRight v) : Op W q) := by
  have h : (wordOp (Equiv.addRight v) : Op W q) = productOp fun x => siteShift (v x) := by
    ext i j
    rw [wordOp_apply, productOp_apply]
    simp only [siteShift, of_apply, Fintype.prod_ite_zero, prod_const_one]
    exact if_congr funext_iff rfl rfl
  rw [h]
  exact freeLayerOn_productOp fun x => siteShift_mem_unitary _

/-- The exchange of the letters at two spins is one layer. -/
theorem freeLayerOn_swap {W : Type*} [Fintype W] [DecidableEq W] (a b : W) :
    FreeLayerOn univ (wordOp (Equiv.arrowCongr (Equiv.swap a b) (Equiv.refl (Fin q))) : Op W q) := by
  have hap : ∀ (w : Word W q) x, Equiv.arrowCongr (Equiv.swap a b) (Equiv.refl (Fin q)) w x =
      w (Equiv.swap a b x) := fun w x => by simp [Equiv.arrowCongr_apply]
  refine (FreeLayerOn.gate (Z := {a, b}) card_le_two (wordOp_supportedOn (fun w x hx => ?_) fun w w' h x hx =>
      ?_)
    (wordOp_unitary _)).mono (subset_univ _)
  · rw [mem_insert, mem_singleton, not_or] at hx
    rw [hap, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  · rw [hap, hap]
    refine h _ ?_
    rcases mem_insert.mp hx with rfl | hx
    · rw [Equiv.swap_apply_left]; simp
    · rw [mem_singleton.mp hx, Equiv.swap_apply_right]; simp

end Layers

/-! ### Exchange of two isometries -/

section Swap
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {A C : Matrix n m ℂ}

/-- The exchange of the ranges of two isometries. -/
def swapOp (A C : Matrix n m ℂ) : Matrix n n ℂ := 1 - (A - C) * (A - C)ᴴ

theorem swapOp_eq (hA : Aᴴ * A = 1) :
    swapOp A C = 1 - A * Aᴴ + C * Aᴴ + (C * Aᴴ)ᴴ - C * Aᴴ * (C * Aᴴ)ᴴ := by
  have h1 : C * Aᴴ * (C * Aᴴ)ᴴ = C * Cᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc C * Aᴴ * (A * Cᴴ) = C * (Aᴴ * A) * Cᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA, Matrix.mul_one]
  rw [h1, swapOp, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub, Matrix.sub_mul,
      Matrix.mul_sub,
    Matrix.mul_sub]
  abel

theorem swapOp_mul (hA : Aᴴ * A = 1) (h : Cᴴ * A = 0) : swapOp A C * A = C := by
  have h1 : (A - C)ᴴ * A = 1 := by rw [conjTranspose_sub, Matrix.sub_mul, hA, h, sub_zero]
  rw [swapOp, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one, sub_sub_cancel]

theorem swapOp_mem_unitary (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1) (h : Cᴴ * A = 0) :
    swapOp A C ∈ unitary (Matrix n n ℂ) := by
  have h' : Aᴴ * C = 0 := by
    have := congrArg conjTranspose h
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this
  have h1 : (A - C)ᴴ * (A - C) = (2 : ℂ) • 1 := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hA, hC, h, h', two_smul]
    abel
  have h2 : (swapOp A C)ᴴ = swapOp A C := by
    rw [swapOp, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have h3 : swapOp A C * swapOp A C = 1 := by
    have h4 : (A - C) * (A - C)ᴴ * ((A - C) * (A - C)ᴴ) = (2 : ℂ) • ((A - C) * (A - C)ᴴ) := by
      calc _ = (A - C) * ((A - C)ᴴ * (A - C)) * (A - C)ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [swapOp, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h4, two_smul]
    abel
  rw [Unitary.mem_iff, star_eq_conjTranspose, h2]
  exact ⟨h3, h3⟩

end Swap

/-! ### The words with one free letter -/

section Line
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The columns of the words with the letters of `w`, except for a free letter at `x₀`. -/
def lineCols (w : Word V q) (x₀ : V) : Matrix (Word V q) (Fin q) ℂ := of fun k d => if k = Function.update w
    x₀ d then 1 else 0

theorem lineCols_mulVec (w : Word V q) (x₀ : V) (d : Fin q) :
    lineCols w x₀ *ᵥ Pi.single d 1 = Pi.single (Function.update w x₀ d) 1 := by
  funext k
  rw [mulVec_single_one, col_apply, lineCols, of_apply, Pi.single_apply]

theorem mul_lineCols {n : Type*} (E : Matrix n (Word V q) ℂ) (w : Word V q) (x₀ : V) (i : n) (d : Fin q) :
    (E * lineCols w x₀) i d = E i (Function.update w x₀ d) := by
  rw [mul_apply, sum_eq_single (Function.update w x₀ d) (fun k _ hk => by simp [lineCols, hk]) (by simp)]
  simp [lineCols]

theorem lineCols_gram (w : Word V q) (x₀ : V) : (lineCols w x₀)ᴴ * lineCols w x₀ = 1 := by
  ext d d'
  rw [mul_lineCols, conjTranspose_apply, lineCols, of_apply, one_apply]
  have h1 : Function.update w x₀ d' = Function.update w x₀ d ↔ d = d' :=
    ⟨fun h => by simpa using (congrFun h x₀).symm, fun h => by rw [h]⟩
  rw [if_congr h1 rfl rfl]
  split_ifs <;> simp

theorem lineCols_mul (w : Word V q) (x₀ : V) : lineCols w x₀ * (lineCols w x₀)ᴴ = letterProj {x₀}ᶜ w := by
  ext i j
  rw [letterProj, diagonal_apply, mul_apply]
  have h1 : ∀ d, lineCols w x₀ i d * (lineCols w x₀)ᴴ d j =
      if d = i x₀ then (if i = j ∧ AgreeOn {x₀}ᶜ i w then 1 else 0) else 0 := fun d => by
    rw [conjTranspose_apply, lineCols, of_apply, of_apply]
    by_cases hi : i = Function.update w x₀ d
    · have h2 : d = i x₀ := by rw [hi, Function.update_self]
      have h3 : AgreeOn {x₀}ᶜ i w := fun x hx => by
        rw [hi, Function.update_of_ne (by simpa using hx)]
      rw [if_pos hi, if_pos h2, one_mul]
      by_cases hij : i = j
      · rw [if_pos (hij ▸ hi), if_pos ⟨hij, h3⟩, star_one]
      · rw [if_neg fun h => hij (hi.trans h.symm), if_neg fun h => hij h.1, star_zero]
    · rw [if_neg hi, zero_mul]
      split_ifs with h2 h3
      · refine absurd (funext fun x => ?_) hi
        by_cases hx : x = x₀
        · rw [hx, Function.update_self, h2]
        · rw [Function.update_of_ne hx]
          exact h3.2 x (by simpa using hx)
      · rfl
      · rfl
  rw [sum_congr rfl fun d _ => h1 d, sum_ite_eq' univ, if_pos (mem_univ _)]
  by_cases hij : i = j <;> by_cases ha : AgreeOn {x₀}ᶜ i w <;> simp [hij, ha]

variable [NeZero q]

/-- The density with one maximally mixed spin at `x₀`. -/
theorem inputDens_singleton (w : Word V q) (x₀ : V) :
    inputDens w {x₀} = (q : ℂ)⁻¹ • (lineCols w x₀ * (lineCols w x₀)ᴴ) := by
  rw [lineCols_mul]
  ext i j
  rw [inputDens, productOp_apply, Matrix.smul_apply, letterProj, diagonal_apply, smul_eq_mul,
    ← mul_prod_erase univ _ (mem_univ x₀), if_pos (mem_singleton_self x₀), Matrix.smul_apply,
      smul_eq_mul, mul_assoc]
  congr 1
  have h1 : ∏ x ∈ univ.erase x₀, (if x ∈ ({x₀} : Finset V) then (q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ)
      else
      Matrix.single (w x) (w x) 1) (i x) (j x) =
        if ∀ x ∈ univ.erase x₀, w x = i x ∧ w x = j x then 1 else 0 := by
    refine (prod_congr rfl fun x hx => ?_).trans ((prod_ite_zero (s := univ.erase x₀)
      (p := fun x => w x = i x ∧ w x = j x) (f := fun _ => (1 : ℂ))).trans (by
        rw [prod_const_one]; congr))
    rw [if_neg (by simpa using ne_of_mem_erase hx), single_apply]
  rw [h1, one_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, one_mul, if_pos rfl]
    refine if_congr ⟨fun h x hx => ?_, fun h x hx => ?_⟩ rfl rfl
    · exact (h x (mem_erase.mpr ⟨by simpa using hx, mem_univ x⟩)).1.symm
    · have := h x (by simpa using ne_of_mem_erase hx)
      exact ⟨this.symm, this.symm⟩
  · rw [if_neg hij]
    split_ifs with h2 h3
    · refine absurd (funext fun x => ?_) hij
      by_cases hx : x = x₀
      · rw [hx, h2]
      · have := h3 x (mem_erase.mpr ⟨hx, mem_univ x⟩)
        exact this.1.symm.trans this.2
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [mul_zero]

/-- The final input of `TileCodes.lean`. -/
theorem pointDens_eq (x₀ : V) : (TileCodes.pointDens x₀ : Op V q) = inputDens 0 {x₀} := by
  rw [TileCodes.pointDens, inputDens]
  congr 1
  funext x
  exact if_congr mem_singleton.symm rfl rfl

end Line

/-! ### The final stage -/

section Final
variable {q : ℕ} [NeZero q] {V D Y : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    [DecidableEq D] [Fintype Y]
  [DecidableEq Y] {J m : ℕ} {U : Finset V} {good : Finset V → Prop}

/-- The vectors of the messages with the digits of `l` and a free digit at `i₀`. -/
def digitCols (C : Matrix (Word V q) (Word Y q) ℂ) (l : Word Y q) (i₀ : Y) : Matrix (Word V q) (Fin q) ℂ :=
  of fun k d => C k (Function.update l i₀ d)

/-- **The isometry of the final stage.** One digit `i₀` of the message is free, and the other digits are those
of `l`. The free digit is the letter at the site `x₀` of the tile, and all other sites have the letters of
`w`. A circuit with two more layers than the encoder maps this word to the vector of the message. All work
spins are returned blank. -/
theorem exists_final_circuit (hq : 2 ≤ q) (c : Code q V D Y J U good) (p : Word D q)
    (r : V × Fin (J + 1) → ZMod q) (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q)
    (t : V → Fin (m + 2) → ZMod q) {n : ℕ} (hn : encWork J m (Fintype.card D) ≤ n)
    {F : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ} (hU : ∀ x ∈ U, ∀ z, F x z = store)
    (hF : ∀ x z u, vnorm (F x z u) = 1) (i₀ : Y) (x₀ : V) (l : Word Y q) (w : Word V q) :
    ∃ E : Op ((Y ⊕ V) ⊕ Fin n) q,
      FreeDepth (encDepth q J m (Fintype.card V) (Fintype.card D + Fintype.card Y) + 2) E ∧
        E * (addWord (Function.Embedding.inr.trans Function.Embedding.inl : V ↪ (Y ⊕ V) ⊕ Fin n)
            (0 : Word ((Y ⊕ V) ⊕ Fin n) q) * lineCols w x₀) =
          addWord (Function.Embedding.inr.trans Function.Embedding.inl : V ↪ (Y ⊕ V) ⊕ Fin n) 0 *
            digitCols (c.cols p r M a t F) l i₀ := by
  obtain ⟨E, hE, h⟩ := exists_encoder hq c p r M a t hn hU hF
  let ιY : Y ↪ (Y ⊕ V) ⊕ Fin n := Function.Embedding.inl.trans Function.Embedding.inl
  let ιV : V ↪ (Y ⊕ V) ⊕ Fin n := Function.Embedding.inr.trans Function.Embedding.inl
  -- write the known digits, remove the letters of `w`, and move the free digit
  let v : Word ((Y ⊕ V) ⊕ Fin n) q := Sum.elim (Sum.elim (Function.update l i₀ 0) (-Function.update w x₀ 0)) 0
  let S : Equiv.Perm (Word ((Y ⊕ V) ⊕ Fin n) q) :=
    Equiv.arrowCongr (Equiv.swap (.inl (.inl i₀)) (.inl (.inr x₀))) (Equiv.refl (Fin q))
  refine ⟨E * (wordOp (Equiv.addRight v) * wordOp S),
    hE.mul ((FreeDepthOn.layer (freeLayerOn_addConst v)).mul (.layer (freeLayerOn_swap _ _))),
    ext_of_mulVec_single fun d => ?_⟩
  have h1 : (Equiv.addRight v) (S (fillWord ιV 0 (Function.update w x₀ d))) = fillWord ιY 0
      (Function.update l i₀ d) := by
    funext ρ
    have h2 : (Equiv.addRight v) (S (fillWord ιV 0 (Function.update w x₀ d))) ρ =
        fillWord ιV 0 (Function.update w x₀ d) (Equiv.swap (.inl (.inl i₀)) (.inl (.inr x₀)) ρ) + v ρ := by
      simp [S, Equiv.arrowCongr_apply]
    have hV : ∀ x, fillWord ιV 0 (Function.update w x₀ d) (.inl (.inr x)) = Function.update w x₀ d x :=
      fun x =>
      fillWord_apply ιV 0 _ x
    have hY : ∀ i, fillWord ιV 0 (Function.update w x₀ d) (.inl (.inl i)) = 0 := fun i =>
      fillWord_off ιV 0 _ fun v hv => by simp [ιV] at hv
    have hW : ∀ i, fillWord ιV 0 (Function.update w x₀ d) (.inr i) = 0 := fun i =>
      fillWord_off ιV 0 _ fun v hv => by simp [ιV] at hv
    have hY' : ∀ i, fillWord ιY 0 (Function.update l i₀ d) (.inl (.inl i)) = Function.update l i₀ d i :=
      fun i =>
      fillWord_apply ιY 0 _ i
    have hV' : ∀ x, fillWord ιY 0 (Function.update l i₀ d) (.inl (.inr x)) = 0 := fun x =>
      fillWord_off ιY 0 _ fun v hv => by simp [ιY] at hv
    have hW' : ∀ i, fillWord ιY 0 (Function.update l i₀ d) (.inr i) = 0 := fun i =>
      fillWord_off ιY 0 _ fun v hv => by simp [ιY] at hv
    have hv1 : ∀ i, v (.inl (.inl i)) = Function.update l i₀ 0 i := fun _ => rfl
    have hv2 : ∀ x, v (.inl (.inr x)) = -Function.update w x₀ 0 x := fun _ => rfl
    have hv3 : ∀ i, v (.inr i) = 0 := fun _ => rfl
    rw [h2]
    rcases ρ with (i | x) | i
    · by_cases hi : i = i₀
      · rw [hi, Equiv.swap_apply_left, hV, hY', hv1, Function.update_self, Function.update_self,
          Function.update_self,
          add_zero]
      · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hi) (by simp), hY, hY', hv1,
          Function.update_of_ne hi,
          Function.update_of_ne hi, zero_add]
    · by_cases hx : x = x₀
      · rw [hx, Equiv.swap_apply_right, hY, hV', hv2, Function.update_self, neg_zero, add_zero]
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hx), hV, hV', hv2,
          Function.update_of_ne hx,
          Function.update_of_ne hx, add_neg_cancel]
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), hW, hW', hv3, add_zero]
  have hL : (addWord ιV (0 : Word ((Y ⊕ V) ⊕ Fin n) q) * lineCols w x₀) *ᵥ Pi.single d 1 =
      addWord ιV 0 *ᵥ Pi.single (Function.update w x₀ d) 1 := by rw [← mulVec_mulVec, lineCols_mulVec]
  have hR : (addWord ιV (0 : Word ((Y ⊕ V) ⊕ Fin n) q) * digitCols (c.cols p r M a t F) l i₀) *ᵥ
      Pi.single d 1 =
      addWord ιV 0 *ᵥ (c.cols p r M a t F *ᵥ Pi.single (Function.update l i₀ d) 1) := by
    rw [← mulVec_mulVec]
    congr 1
    rw [mulVec_single_one, mulVec_single_one]
    rfl
  change (E * _ * (addWord ιV 0 * _)) *ᵥ _ = (addWord ιV 0 * _) *ᵥ _
  rw [← mulVec_mulVec, hL, hR, addWord_mulVec_single, ← mulVec_mulVec, ← mulVec_mulVec, wordOp_mulVec_single,
    wordOp_mulVec_single, h1, ← addWord_mulVec_single, mulVec_mulVec, h, ← mulVec_mulVec]

/-- The work of the exact circuit of the final stage, for `d` digits of the seed and `y` digits of the
message. -/
def finalWork (J m d y : ℕ) : ℕ := 2 * (y + encWork J m d + 1) + 5

/-- The depth of the exact circuit of the final stage, for a tile with `v` sites. -/
def finalDepth (q J m v d y : ℕ) : ℕ :=
  amplifyDepth 5 (sumDepth q 3 (v + 2 * (y + encWork J m d + 1))
    (5 * (2 * (encDepth q J m v (d + y) + 2 + (2 * v ^ 2 + 2)))))
      (2 * (2 * (y + encWork J m d + 1) + 3 + 1) ^ 2 + 1) + 1

/-- The mixture of orthonormal vectors as an average over unitaries. -/
theorem codeDensity_eq_average {C : Matrix (Word V q) (Word Y q) ℂ} (i₀ : Y) {x₀ : V} {w : Word V q}
    {W : Word Y q → Op V q} (hW : ∀ l, W l * lineCols w x₀ = digitCols C l i₀) :
    codeDensity (fun y k => C k y) = ((q : ℂ) ^ Fintype.card Y)⁻¹ • ∑ l, W l * inputDens w {x₀} * (W l)ᴴ := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  -- the projectors of one choice of the other digits
  have h1 : ∀ l, W l * inputDens w {x₀} * (W l)ᴴ =
      (q : ℂ)⁻¹ • ∑ d, ket (fun k => C k (Function.update l i₀ d)) := fun l => by
    have h3 : W l * (lineCols w x₀ * (lineCols w x₀)ᴴ) * (W l)ᴴ = digitCols C l i₀ * (digitCols C l i₀)ᴴ := by
      rw [← hW l, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [inputDens_singleton, Matrix.mul_smul, Matrix.smul_mul, h3]
    congr 1
    ext k k'
    simp [digitCols, mul_apply, Matrix.sum_apply, ket, vecMulVec_apply]
  -- every message occurs `q` times
  have h5 : ∀ f : Word Y q → Op V q, ∑ l : Word Y q, ∑ d, f (Function.update l i₀ d) = (q : ℂ) • ∑ L, f L :=
      fun f => by
    let e := Equiv.funSplitAt i₀ (Fin q)
    have h6 : ∀ (l : Word Y q) d, Function.update l i₀ d = e.symm (d, (e l).2) := fun l d => by
      funext i
      by_cases hi : i = i₀
      · subst hi; simp [e]
      · simp [e, hi]
    simp only [h6]
    rw [← e.symm.sum_comp (fun l => ∑ d, f (e.symm (d, (e l).2))), ← e.symm.sum_comp f, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, sum_const, card_univ, Fintype.card_fin]
    rw [sum_comm, ← Nat.cast_smul_eq_nsmul ℂ]
  simp only [h1]
  rw [← smul_sum, h5 fun L => ket fun k => C k L, smul_smul (q : ℂ)⁻¹, inv_mul_cancel₀ hq,
      one_smul, codeDensity,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rfl

/-- The storage letters of a word that is not a codeword: the shift `r`, changed at the site `x₁`. -/
def flagWord (U : Finset V) (r : V × Fin (J + 1) → ZMod q) (x₁ : V) : Word V q := fun x =>
  if x ∈ U then (ZMod.finEquiv q).symm (r (x, 0) + if x = x₁ then 1 else 0) else 0

/-- **The flag of the final stage.** The storage letters of all vectors of the code are codewords, up to the
shift `r`. By the distance of the code, no vector has the storage letters of `flagWord U r x₁`. -/
theorem cols_eq_zero_of_flag (hq : 2 ≤ q) (c : Code q V D Y J U good) (p : Word D q)
    (r : V × Fin (J + 1) → ZMod q) (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q)
    (t : V → Fin (m + 2) → ZMod q) {F : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ}
    (hU : ∀ x ∈ U, ∀ z, F x z = store) {x₁ : V} (hx₁ : x₁ ∈ U) (hg : good {x₁}) {k : Word V q}
    (hk : ∀ x ∈ U, k x = flagWord U r x₁ x) (y : Word Y q) : c.cols p r M a t F k y = 0 := by
  rw [Code.cols, of_apply, Code.vec, Pi.smul_apply, Finset.sum_apply, sum_eq_zero fun s _ => ?_, smul_zero]
  rw [Pi.smul_apply, prodVec_apply]
  by_contra hne
  -- then the letters at all storage sites are those of `k`
  have h1 : ∀ x ∈ U, c.letters r s y x 0 = flagWord U r x₁ x := fun x hx => by
    have h2 := (prod_ne_zero_iff.mp (right_ne_zero_of_smul hne)) x (mem_univ x)
    rw [hU x hx, store, Pi.single_apply] at h2
    rw [← hk x hx]
    by_contra h3
    exact h2 (if_neg fun h => h3 h.symm)
  have h2 : ∀ x ∈ U, (c.G *ᵥ Sum.elim (digits s) (digits y)) (x, 0) = if x = x₁ then 1 else 0 :=
      fun x hx => by
    have h3 := congrArg (ZMod.finEquiv q) (h1 x hx)
    change digits (c.letters r s y x) 0 = _ at h3
    rw [Code.letters, Equiv.apply_symm_apply, flagWord, if_pos hx, RingEquiv.apply_symm_apply, Pi.add_apply,
      add_comm] at h3
    exact add_left_cancel h3
  -- a nonzero string has a second nonzero storage letter
  haveI : Fact (1 < q) := ⟨hq⟩
  have h3 : Sum.elim (digits s) (digits y) ≠ 0 := fun h0 => by
    have h4 := h2 x₁ hx₁
    rw [h0, mulVec_zero, if_pos rfl] at h4
    exact zero_ne_one h4
  obtain ⟨x, hx, hxT, h4⟩ := c.far _ hg _ h3
  exact h4 ((h2 x hx).trans (if_neg fun h => hxT (mem_singleton.mpr h)))

/-- The density with one maximally mixed spin at `x₀` and zeros elsewhere, after the shift by `w`. -/
theorem shift_pointDens (w : Word V q) (x₀ : V) (hw : w x₀ = 0) :
    (wordOp (Equiv.addRight w) : Op V q) * lineCols 0 x₀ = lineCols w x₀ := by
  refine ext_of_mulVec_single fun d => ?_
  rw [← mulVec_mulVec, lineCols_mulVec, lineCols_mulVec, wordOp_mulVec_single]
  congr 1
  funext x
  by_cases hx : x = x₀
  · rw [hx, Function.update_self]
    simp [hw]
  · rw [Function.update_of_ne hx]
    simp [hx]

/-- **The final stage.** The uniform mixture of the vectors of all messages is an average over unitaries `W l`
of the product density with one maximally mixed spin at `x₀` and zeros elsewhere (`x₀` is not a storage site).
The unitaries have exact circuits (`ApproxOn` with error zero) on all inputs. The one-site vectors off `U` are
arbitrary unit vectors; they may depend on the message through the labels. -/
theorem exists_final_unitary (hq : 2 ≤ q) (c : Code q V D Y J U good) (p : Word D q)
    (r : V × Fin (J + 1) → ZMod q) (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q)
    (t : V → Fin (m + 2) → ZMod q) {F : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ}
    (hU : ∀ x ∈ U, ∀ z, F x z = store) (hF : ∀ x z u, vnorm (F x z u) = 1) {x₁ : V} (hx₁ : x₁ ∈ U)
    (hg : good {x₁}) (i₀ : Y) {x₀ : V} (hx₀ : x₀ ∉ U) :
    ∃ W : Word Y q → Op V q, (∀ l, W l ∈ unitary (Op V q)) ∧
      (∀ l, ApproxOn (finalDepth q J m (Fintype.card V) (Fintype.card D) (Fintype.card Y))
        (finalWork J m (Fintype.card D) (Fintype.card Y)) 0 (W l)) ∧
      (∀ l, W l * lineCols 0 x₀ = digitCols (c.cols p r M a t F) l i₀) ∧
      codeDensity (fun y k => c.cols p r M a t F k y) =
        ((q : ℂ) ^ Fintype.card Y)⁻¹ • ∑ l, W l * TileCodes.pointDens x₀ * (W l)ᴴ := by
  rw [pointDens_eq]
  set C := c.cols p r M a t F with hC
  set w := flagWord U r x₁ with hwdef
  have hA := lineCols_gram (q := q) w x₀
  -- the vectors of the messages are orthonormal
  have hN : ∀ l, (digitCols C l i₀)ᴴ * digitCols C l i₀ = 1 := fun l => by
    ext d d'
    have h1 : ((digitCols C l i₀)ᴴ * digitCols C l i₀) d d' =
        (Cᴴ * C) (Function.update l i₀ d) (Function.update l i₀ d') := by
      simp [digitCols, mul_apply]
    rw [h1, hC, cols_gram c p r M a t hU hF, one_apply, one_apply]
    exact if_congr ⟨fun h => by simpa using congrFun h i₀, fun h => by rw [h]⟩ rfl rfl
  have h0 : ∀ l, (digitCols C l i₀)ᴴ * lineCols w x₀ = 0 := fun l => by
    ext d d'
    have h1 : C (Function.update w x₀ d') (Function.update l i₀ d) = 0 :=
      cols_eq_zero_of_flag hq c p r M a t hU hx₁ hg (fun x hx => by
        have h2 : x ≠ x₀ := fun h => hx₀ (h ▸ hx)
        rw [Function.update_of_ne h2]) _
    rw [mul_lineCols, conjTranspose_apply, digitCols, of_apply, h1, star_zero]
    rfl
  -- the shift to the letters of `w`
  let S : Op V q := wordOp (Equiv.addRight w)
  have hS : FreeDepth 1 S := FreeDepthOn.layer (freeLayerOn_addConst w)
  have hSA : S * lineCols 0 x₀ = lineCols w x₀ := shift_pointDens w x₀ (by rw [hwdef, flagWord, if_neg hx₀])
  have hWA : ∀ l, swapOp (lineCols w x₀) (digitCols C l i₀) * S * lineCols 0 x₀ = digitCols C l i₀ :=
      fun l => by
    rw [Matrix.mul_assoc, hSA, swapOp_mul hA (h0 l)]
  refine ⟨fun l => swapOp (lineCols w x₀) (digitCols C l i₀) * S,
    fun l => mul_mem (swapOp_mem_unitary hA (hN l) (h0 l)) hS.unitary, fun l => ?_, hWA,
      codeDensity_eq_average i₀ hWA⟩
  -- the block of the isometry
  obtain ⟨E, hE, h⟩ := exists_final_circuit hq c p r M a t (n := encWork J m (Fintype.card D)) le_rfl
      hU hF i₀ x₀ l w
  let ιV : V ↪ (Y ⊕ V) ⊕ Fin (encWork J m (Fintype.card D)) :=
      Function.Embedding.inr.trans Function.Embedding.inl
  have hP := HasBlock.of_letterProj hq ({x₀}ᶜ : Finset V) w
  have hT := ((HasBlock.of_circuit hE).compress ιV (b := Fintype.card Y + encWork J m (Fintype.card D)) (by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega)).mul hP
  set Z : Matrix (Word ((Y ⊕ V) ⊕ Fin (encWork J m (Fintype.card D))) q) (Word V q) ℂ := addWord ιV 0 with hZ
  have hZ1 : Zᴴ * Z = 1 := addWord_star_mul_self _ _
  change E * (Z * lineCols w x₀) = Z * digitCols C l i₀ at h
  have hT1 : Zᴴ * E * Z * letterProj ({x₀}ᶜ : Finset V) w = digitCols C l i₀ * (lineCols w x₀)ᴴ := by
    rw [← lineCols_mul]
    calc Zᴴ * E * Z * (lineCols w x₀ * (lineCols w x₀)ᴴ) = Zᴴ * (E * (Z * lineCols w x₀)) *
      (lineCols w x₀)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Zᴴ * Z * digitCols C l i₀ * (lineCols w x₀)ᴴ := by rw [h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hZ1, Matrix.one_mul]
  rw [hT1, mul_one] at hT
  -- the sum of five blocks
  set d := encDepth q J m (Fintype.card V) (Fintype.card D + Fintype.card Y) + 2 +
      (2 * Fintype.card V ^ 2 + 2) with hd
  set k := Fintype.card Y + encWork J m (Fintype.card D) + 1 with hk
  have hcard : #({x₀}ᶜ : Finset V) ≤ Fintype.card V := card_le_univ _
  have hP' : HasBlock (2 * d) (2 * k) 1 (letterProj ({x₀}ᶜ : Finset V) w) := hP.mono (by
    have : #({x₀}ᶜ : Finset V) ^ 2 ≤ Fintype.card V ^ 2 := Nat.pow_le_pow_left hcard 2
    omega) (by omega)
  have hT' : HasBlock d k 1 (digitCols C l i₀ * (lineCols w x₀)ᴴ) := hT.mono (by
    have : #({x₀}ᶜ : Finset V) ^ 2 ≤ Fintype.card V ^ 2 := Nat.pow_le_pow_left hcard 2
    omega) (by omega)
  have hT2 : HasBlock (2 * d) (2 * k) 1 (digitCols C l i₀ * (lineCols w x₀)ᴴ) :=
      hT'.mono (by omega) (by omega)
  have hTT := hT'.mul hT'.conjTranspose
  rw [← two_mul, ← two_mul, mul_one] at hTT
  have hsum := HasBlock.sum hq (ι := Fin 5) (w := 2 * k) (D := fun _ => 2 * d) (β := fun _ => 1)
    (B := ![1, letterProj ({x₀}ᶜ : Finset V) w, digitCols C l i₀ * (lineCols w x₀)ᴴ,
      (digitCols C l i₀ * (lineCols w x₀)ᴴ)ᴴ,
      digitCols C l i₀ * (lineCols w x₀)ᴴ * (digitCols C l i₀ * (lineCols w x₀)ᴴ)ᴴ]) (fun i => by
        fin_cases i
        · exact HasBlock.one.mono (by omega) (by omega)
        · exact hP'
        · exact hT2
        · exact hT2.conjTranspose
        · exact hTT) (c := ![1, -1, 1, 1, -1]) (α := 5) (by norm_num) (by
          simp [Fin.sum_univ_five]; norm_num) (m := 3) (by simp)
  have hW : ∑ i, (![1, -1, 1, 1, -1] : Fin 5 → ℂ) i • (![1, letterProj ({x₀}ᶜ : Finset V) w,
      digitCols C l i₀ * (lineCols w x₀)ᴴ, (digitCols C l i₀ * (lineCols w x₀)ᴴ)ᴴ,
      digitCols C l i₀ * (lineCols w x₀)ᴴ * (digitCols C l i₀ * (lineCols w x₀)ᴴ)ᴴ] : Fin 5 → Op V q) i =
        swapOp (lineCols w x₀) (digitCols C l i₀) := by
    rw [swapOp_eq hA, lineCols_mul, Fin.sum_univ_five]
    simp only [Matrix.cons_val, one_smul, neg_smul]
    abel
  rw [hW, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have h9 := hsum.amplify hq (swapOp_mem_unitary hA (hN l) (h0 l)) (δ := 0) (by rw [sub_self, norm_zero])
      (by norm_num)
  have h10 := h9.mul ((ApproxOn.of_circuit hS).mono le_rfl (Nat.zero_le _) le_rfl)
      (Words.norm_le_one_of_unitary hS.unitary)
  rw [mul_zero, add_zero] at h10
  exact h10

end Final

/-! ### All costs are polynomial -/

/-- **The depths are polynomials** in the number of label digits `m`, of sites `v`, and of digits `d` of the
seed and `y` of the message, for fixed `q` and `J`: the encoder, the block of the columns, the block of the
difference of two families of columns (with `l = indexSize v` in `hasBlock_transferOp_sub`), and the exact
circuit of the final stage. The work (`encWork`, `finalWork`) is linear. -/
theorem exists_cost_bound (q J : ℕ) : ∃ C K : ℕ, ∀ m v d y : ℕ,
    encDepth q J m v (d + y) + colDepth q J m v (d + y) +
      sumDepth q (indexSize v) (y + v + (encWork J m d + v + 1)) (v * colDepth q J m v (d + y)) +
        finalDepth q J m v d y ≤ C * (m + v + d + y + 1) ^ K := by
  let s : ℕ × ℕ × ℕ × ℕ → ℕ := fun i => i.1 + i.2.1 + i.2.2.1 + i.2.2.2
  have hm : PolyBound s fun i => i.1 := .of_le fun i => by simp only [s]; omega
  have hv : PolyBound s fun i => i.2.1 := .of_le fun i => by simp only [s]; omega
  have hd : PolyBound s fun i => i.2.2.1 := .of_le fun i => by simp only [s]; omega
  have hy : PolyBound s fun i => i.2.2.2 := .of_le fun i => by simp only [s]; omega
  have hc := fun c => PolyBound.const (s := s) c
  have ha := hd.add hy
  have hsite : PolyBound s fun i => siteDepth J i.1 (i.2.2.1 + i.2.2.2) :=
    (((hc 2).mul (hm.pow 2)).add (hc 1)).add ((((hc J).add (hc 1)).add (hm.add (hc 2))).mul (ha.add (hc 1)))
  have henc : PolyBound s fun i => encDepth q J i.1 i.2.1 (i.2.2.1 + i.2.2.2) :=
    ((ha.mul (hv.add (hc 1))).add (hv.mul (((hc 2).mul hsite).add (hc _)))).add (hc 1)
  have hcol : PolyBound s fun i => colDepth q J i.1 i.2.1 (i.2.2.1 + i.2.2.2) :=
    (((ha.mul (hv.add (hc 1))).add (hv.mul (((hc 2).mul hsite).add (hc _)))).add (hc 1)).add
      (((hc 2).mul (hv.pow 2)).add (hc 2))
  have hwork : PolyBound s fun i => encWork J i.1 i.2.2.1 :=
    hd.add (((hc J).add (hc 1)).add ((hm.add (hc 2)).add (hc 1)))
  have hsub : PolyBound s fun i => sumDepth q (indexSize i.2.1) (i.2.2.2 + i.2.1 +
      (encWork J i.1 i.2.2.1 + i.2.1 + 1))
      (i.2.1 * colDepth q J i.1 i.2.1 (i.2.2.1 + i.2.2.2)) :=
    PolyBound.sumDepth q hv ((hy.add hv).add ((hwork.add hv).add (hc 1))) (hv.mul hcol)
  have hk : PolyBound s fun i => 2 * (i.2.2.2 + encWork J i.1 i.2.2.1 + 1) :=
    (hc 2).mul ((hy.add hwork).add (hc 1))
  have hsum : PolyBound s fun i => sumDepth q 3 (i.2.1 + 2 * (i.2.2.2 + encWork J i.1 i.2.2.1 + 1))
      (5 * (2 * (encDepth q J i.1 i.2.1 (i.2.2.1 + i.2.2.2) + 2 + (2 * i.2.1 ^ 2 + 2)))) :=
    ((hc 2).mul (hc _)).add
      (((hc 5).mul ((hc 2).mul ((henc.add (hc 2)).add (((hc 2).mul (hv.pow 2)).add (hc 2))))).mul
      (((hv.add hk).add (hc 1)).mul (hc _)))
  have hfin : PolyBound s fun i => finalDepth q J i.1 i.2.1 i.2.2.1 i.2.2.2 :=
    (PolyBound.amplifyDepth 5 hsum (hk.add (hc 3))).add (hc 1)
  obtain ⟨C, K, h⟩ := ((henc.add hcol).add hsub).add hfin
  exact ⟨C, K, fun m v d y => h (m, v, d, y)⟩

end FinalCode
end GibbsDepth
