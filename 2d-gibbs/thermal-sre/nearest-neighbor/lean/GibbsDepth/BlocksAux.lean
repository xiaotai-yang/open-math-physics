import GibbsDepth.FreeCircuits
import GibbsDepth.Amplify
import GibbsDepth.GramMatch
import GibbsDepth.Evolution
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Technical lemmas for blocks

This file collects the facts about circuits with blank work that `Blocks.lean` needs.

* `exists_numbering`: the work spins can be any added spins.
* `exists_rotation`, `exists_dilation`: one more spin gives every number in `[0, 1]` and every contraction
  as the matrix element of a unitary.
* `select_eq`, `exists_select`, `exists_amplitudes`: coherent selection of circuits by an index register.
* `exists_adder`: one layer adds the letters of a register, as needed for normalized partial traces.
* `refl_addWord`: the reflections in Proposition 4 are phases on a word.
* `PolyBound`: costs that are bounded by a polynomial in a size.
* `norm_exp_sub_taylor_le`, `parameter_bound`: the Taylor polynomial and the choice of its degree.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
namespace Blocks

/-! ### Work spins in any position -/

section Position
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] {q : ℕ} [NeZero q]
  {d w : ℕ}

omit [DecidableEq V] in
/-- The spins that are added to `V` in `X` can be numbered. -/
theorem exists_numbering (e : V ↪ X) (h : Fintype.card X ≤ Fintype.card V + w) :
    ∃ f : X ↪ V ⊕ Fin w, e.trans f = Function.Embedding.inl := by
  classical
  have h1 : Fintype.card {x // ¬ x ∈ Set.range e} ≤ Fintype.card (Fin w) := by
    rw [Fintype.card_subtype_compl, ← Fintype.card_congr (Equiv.ofInjective e e.injective),
      Fintype.card_fin]
    omega
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le h1
  refine ⟨(Equiv.sumCompl (· ∈ Set.range e)).symm.toEmbedding.trans
    ((Equiv.ofInjective e e.injective).symm.toEmbedding.sumMap k), Function.Embedding.ext fun v => ?_⟩
  have h2 : (Equiv.sumCompl (· ∈ Set.range e)).symm (e v) = Sum.inl ⟨e v, v, rfl⟩ :=
    Equiv.sumCompl_symm_apply_of_pos ⟨v, rfl⟩
  change Sum.map _ _ ((Equiv.sumCompl (· ∈ Set.range e)).symm (e v)) = Sum.inl v
  rw [h2]
  exact congrArg Sum.inl (Equiv.ofInjective_symm_apply e.injective v)

omit [Fintype V] [DecidableEq V] [DecidableEq X] in
theorem addWord_zero_trans {W : Type*} [Fintype W] [DecidableEq W] (e : V ↪ W) (f : W ↪ X) :
    (addWord (e.trans f) 0 : Matrix (Word X q) (Word V q) ℂ) = addWord f 0 * addWord e 0 :=
  addWord_trans e f 0

end Position

/-! ### Matrix elements of products -/

section Algebra
variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq m]
  [DecidableEq n]

omit [Fintype l] [DecidableEq l] [DecidableEq m] [DecidableEq n] in
theorem conj_comp (E : Matrix m l ℂ) (F : Matrix n m ℂ) (U : Matrix n n ℂ) :
    (F * E)ᴴ * U * (F * E) = Eᴴ * (Fᴴ * U * F) * E := by
  rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

omit [DecidableEq l] [DecidableEq m] [DecidableEq n] in
theorem conj_comp_mul {E : Matrix m l ℂ} {F : Matrix n m ℂ} {U₁' U₂' : Matrix n n ℂ} {U₁ B' : Matrix m m ℂ}
    {B : Matrix l l ℂ} (h₁ : Fᴴ * U₁' = U₁ * Fᴴ) (h₂ : Fᴴ * U₂' * F = B') (h₃ : B' * E = E * B) :
    (F * E)ᴴ * (U₁' * U₂') * (F * E) = Eᴴ * U₁ * E * B := by
  calc (F * E)ᴴ * (U₁' * U₂') * (F * E) = Eᴴ * (Fᴴ * U₁') * U₂' * F * E := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Eᴴ * U₁ * (Fᴴ * U₂' * F) * E := by rw [h₁]; simp only [Matrix.mul_assoc]
    _ = Eᴴ * U₁ * E * B := by
        rw [h₂, Matrix.mul_assoc (Eᴴ * U₁), h₃]; simp only [Matrix.mul_assoc]

end Algebra

/-! ### One more spin -/

section OneSpin
open Synth WordPhase CkgGap
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- A rotation of one blank spin has the cosine as its matrix element. -/
theorem exists_rotation (hq : 2 ≤ q) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∃ G : Op (V ⊕ Fin 1) q, FreeDepth 1 G ∧ (blankIn 1)ᴴ * G * blankIn 1 = (r : ℂ) • (1 : Op V q) := by
  classical
  have h01 : (0 : Fin q) ≠ 1 := (one_ne_zero_letter hq).symm
  have hh : ∀ v : V, (Function.Embedding.inl : V ↪ V ⊕ Fin 1) v ≠ Sum.inr 0 := fun v h => by
    cases h
  refine ⟨ctl (Sum.inr 0) ∅ 0 (duo false 0 1 (Real.arccos r)), ?_, ?_⟩
  · have := (freeDepthOn_ctl_duo h01 false (Real.arccos r) (notMem_empty (Sum.inr 0 : V ⊕ Fin 1)) 0).free
    simpa using this
  · have hR : duo false (0 : Fin q) 1 (Real.arccos r) 0 0 = r := by
      have := two_mulVec h01 (g := rot (Real.arccos r)) (Pi.single 0 1) 0
      rw [mulVec_single_one, col_apply] at this
      refine this.trans ?_
      rw [if_pos rfl, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, mul_one, mul_zero, add_zero]
      change (Real.cos (Real.arccos r) : ℂ) = r
      rw [Real.cos_arccos (by linarith) h1]
    ext i j
    rw [blankIn, addWord_star_mul_mul, submatrix_apply, ctl, mux_apply, fillWord_off _ 0 i hh,
      fillWord_off _ 0 j hh, if_pos fun _ hy => absurd hy (notMem_empty _), smul_apply, one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    refine ite_congr' ⟨fun H => funext fun v => ?_, fun H => H ▸ fun _ _ => rfl⟩ hR rfl
    have := H (Sum.inl v) (by simp)
    rwa [fillWord_inl, fillWord_inl] at this

/-- **Unitary dilation.** A contraction is the matrix element of a unitary with one more spin. -/
theorem exists_dilation (hq : 2 ≤ q) {A : Op V q} (hA : ‖A‖ ≤ 1) :
    ∃ U ∈ unitary (Op (V ⊕ Fin 1) q), (blankIn 1)ᴴ * U * blankIn 1 = A := by
  have hG := isHermitian_gram A
  set S := hermFn hG fun x => √(1 - x) with hS
  have hSh : Sᴴ = S := (hermFn_isHermitian hG _).eq
  have hSS : Aᴴ * A + S * S = 1 := by
    have h1 : S * S = 1 - Aᴴ * A := by
      rw [hS, hermFn_mul, hermFn_congr_eig hG (g := fun x => 1 - x) fun i => ?_, hermFn_sub, hermFn_one]
      · exact congrArg (1 - ·) (hermFn_eq_spectral hG)
      refine Real.mul_self_sqrt ?_
      rw [← quad_eigvec hG i, quad_gram]
      have h2 := vnorm_mulVec_le A (eigvec hG i)
      rw [vnorm_eigvec, mul_one] at h2
      have h3 := vnorm_nonneg (A *ᵥ eigvec hG i)
      nlinarith
    rw [h1]; abel
  set E₀ : Matrix (Word (V ⊕ Fin 1) q) (Word V q) ℂ := blankIn 1 with hE₀
  set E₁ : Matrix (Word (V ⊕ Fin 1) q) (Word V q) ℂ := addWord Function.Embedding.inl 1 with hE₁
  have h00 : E₀ᴴ * E₀ = 1 := addWord_star_mul_self _ _
  have h11 : E₁ᴴ * E₁ = 1 := addWord_star_mul_self _ _
  have h01 : E₀ᴴ * E₁ = 0 := addWord_star_mul_of_ne _ _ _ (y := Sum.inr 0) (fun v h => by cases h)
    (one_ne_zero_letter hq).symm
  have h10 : E₁ᴴ * E₀ = 0 := addWord_star_mul_of_ne _ _ _ (y := Sum.inr 0) (fun v h => by cases h)
    (one_ne_zero_letter hq)
  have hY : (E₀ * A + E₁ * S)ᴴ * (E₀ * A + E₁ * S) = 1 := by
    calc (E₀ * A + E₁ * S)ᴴ * (E₀ * A + E₁ * S)
        = Aᴴ * (E₀ᴴ * E₀) * A + Aᴴ * (E₀ᴴ * E₁) * S + Sᴴ * (E₁ᴴ * E₀) * A + Sᴴ * (E₁ᴴ * E₁) * S := by
          rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
            Matrix.mul_add]
          simp only [Matrix.mul_assoc]
          abel
      _ = 1 := by
          rw [h00, h11, h01, h10, hSh]
          simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]
          exact hSS
  obtain ⟨U, hU, h⟩ := exists_unitary_of_gram_eq (h00.trans hY.symm)
  refine ⟨U, hU, ?_⟩
  rw [Matrix.mul_assoc, h, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h00, h01,
    Matrix.one_mul, Matrix.zero_mul, add_zero]

end OneSpin

/-! ### The projector onto blank work -/

section BlankWork
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ}

theorem addWord_mul_star (e : V ↪ W) (c : Word W q) :
    addWord e c * (addWord e c)ᴴ = letterProj (univ.map e)ᶜ c := by
  ext i j
  have h (k : Word V q) : addWord e c i k * star (addWord e c j k) =
      if k = fun v => i (e v) then (if AgreeOff (univ.map e) i c ∧ i = j then 1 else 0) else 0 := by
    have e1 : addWord e c i k = if i = fillWord e c k then 1 else 0 := one_apply
    have e2 : addWord e c j k = if j = fillWord e c k then 1 else 0 := one_apply
    rw [e1, e2, apply_ite star, star_one, star_zero]
    by_cases hi : i = fillWord e c k
    · obtain ⟨h1, h2⟩ := (fillWord_eq_iff e c k i).mp hi
      rw [if_pos hi, if_pos h2.symm, one_mul]
      exact if_congr ⟨fun h => ⟨h1, hi.trans h.symm⟩, fun h => h.2.symm.trans hi⟩ rfl rfl
    · rw [if_neg hi, zero_mul]
      by_cases hk : k = fun v => i (e v)
      · rw [if_pos hk, if_neg fun h => hi ((fillWord_eq_iff e c k i).mpr ⟨h.1, hk.symm⟩)]
      · rw [if_neg hk]
  rw [mul_apply]
  simp only [conjTranspose_apply]
  rw [sum_congr rfl fun k _ => h k, sum_ite_eq' univ, if_pos (mem_univ _), letterProj, diagonal_apply]
  by_cases hij : i = j
  · rw [if_pos hij]
    exact WordPhase.ite_congr' (by rw [agreeOn_compl, and_iff_left hij]) rfl rfl
  · rw [if_neg hij, if_neg fun h => hij h.2]

/-- The projector onto blank work. -/
theorem blankIn_mul_star [NeZero q] (w : ℕ) :
    (blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ) * (blankIn w)ᴴ =
      letterProj (univ.map Function.Embedding.inl)ᶜ 0 := addWord_mul_star _ _

theorem card_work (w : ℕ) : #(univ.map (Function.Embedding.inl : V ↪ V ⊕ Fin w))ᶜ = w := by
  rw [card_compl, card_map, card_univ, Fintype.card_sum, Fintype.card_fin, Nat.add_sub_cancel_left]

end BlankWork

/-! ### Coherent selection -/

section Select
variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q]

/-- A unitary on blank spins prepares its first column. -/
theorem extendOp_inr_mul_addWord (P : Op B q) :
    extendOp (Function.Embedding.inr : B ↪ X ⊕ B) P * addWord Function.Embedding.inl 0 =
      ∑ a, P a 0 • addWord Function.Embedding.inl (Sum.elim 0 a) := by
  ext i j
  have h (a : Word B q) : (P a 0 • (addWord Function.Embedding.inl (Sum.elim 0 a) :
      Matrix (Word (X ⊕ B) q) (Word X q) ℂ)) i j =
      if a = fun b => i (Sum.inr b) then (if (fun x => i (Sum.inl x)) = j then P a 0 else 0) else 0 := by
    have e1 : (addWord Function.Embedding.inl (Sum.elim 0 a) : Matrix (Word (X ⊕ B) q) (Word X q) ℂ) i j =
        if i = fillWord Function.Embedding.inl (Sum.elim 0 a) j then 1 else 0 := one_apply
    rw [smul_apply, e1, fillWord_inl, smul_eq_mul, mul_ite, mul_one, mul_zero, ← ite_and]
    refine if_congr ⟨fun H => ⟨?_, ?_⟩, fun H => ?_⟩ rfl rfl
    · rw [H]; rfl
    · rw [H]; rfl
    · funext x
      rcases x with x | b
      · exact congrFun H.2 x
      · exact (congrFun H.1 b).symm
  rw [mul_addWord, submatrix_apply, Matrix.sum_apply, sum_congr rfl fun a _ => h a, sum_ite_eq' univ,
    if_pos (mem_univ _), id, fillWord_inl, extendOp_apply]
  refine if_congr ⟨fun H => funext fun x => H (Sum.inl x) (by simp), fun H y hy => ?_⟩ rfl rfl
  rcases y with x | b
  · exact congrFun H x
  · exact absurd (mem_map_of_mem _ (mem_univ b)) hy

theorem addWord_inl_star_mul (a b : Word B q) :
    (addWord (Function.Embedding.inl : X ↪ X ⊕ B) (Sum.elim 0 a))ᴴ *
      addWord Function.Embedding.inl (Sum.elim 0 b) = if a = b then (1 : Op X q) else 0 := by
  split_ifs with h
  · rw [h, addWord_star_mul_self]
  · obtain ⟨y, hy⟩ := Function.ne_iff.mp h
    exact addWord_star_mul_of_ne _ _ _ (y := Sum.inr y) (fun v h => by cases h) hy

omit [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] in
/-- The matrix element of a block diagonal operator between two superpositions of the blocks. -/
theorem superposition {ι m n : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n]
    {E : Matrix n m ℂ} {Q Q' S : Matrix n n ℂ} {F : ι → Matrix n m ℂ} {U : ι → Matrix m m ℂ}
    {c c' : ι → ℂ} (h1 : Q * E = ∑ a, c a • F a) (h2 : Q' * E = ∑ a, c' a • F a)
    (hF : ∀ a b, (F a)ᴴ * F b = if a = b then 1 else 0) (h : ∀ a, S * F a = F a * U a) :
    Eᴴ * (Q'ᴴ * S * Q) * E = ∑ a, (star (c' a) * c a) • U a := by
  have e2 := congrArg Matrix.conjTranspose h2
  rw [conjTranspose_mul, conjTranspose_sum] at e2
  calc Eᴴ * (Q'ᴴ * S * Q) * E = (Eᴴ * Q'ᴴ) * (S * (Q * E)) := by simp only [Matrix.mul_assoc]
    _ = ∑ a, ∑ b, (star (c' a) * c b) • ((if a = b then (1 : Matrix m m ℂ) else 0) * U b) := by
        rw [h1, e2, Matrix.mul_sum, Matrix.sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [← hF, conjTranspose_smul, Matrix.mul_smul, h, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.mul_assoc]
    _ = ∑ a, (star (c' a) * c a) • U a := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_eq_single a (fun b _ hb => by rw [if_neg hb.symm, Matrix.zero_mul, smul_zero])
          fun h => absurd (mem_univ a) h, if_pos rfl, Matrix.one_mul]

/-- **Coherent selection.** If `S` applies `U a` when the control spins have the word `a`, then the
preparation of the controls by `P`, the operator `S` and the inverse of the preparation `P'` have the
weighted sum of the `U a` as matrix element between blank controls. -/
theorem select_eq {S : Op (X ⊕ B) q} {U : Word B q → Op X q}
    (h : ∀ a, S * addWord Function.Embedding.inl (Sum.elim 0 a) =
      addWord Function.Embedding.inl (Sum.elim 0 a) * U a) (P P' : Op B q) :
    (addWord (Function.Embedding.inl : X ↪ X ⊕ B) 0)ᴴ * ((extendOp Function.Embedding.inr P')ᴴ * S *
      extendOp Function.Embedding.inr P) * addWord Function.Embedding.inl 0 =
        ∑ a, (star (P' a 0) * P a 0) • U a :=
  superposition (extendOp_inr_mul_addWord P) (extendOp_inr_mul_addWord P') addWord_inl_star_mul h

/-- The matrix element of any operator between two superpositions of words on the spins of `B`. -/
theorem element_eq (A : Op (X ⊕ B) q) (P P' : Op B q) :
    (addWord (Function.Embedding.inl : X ↪ X ⊕ B) 0)ᴴ * ((extendOp Function.Embedding.inr P')ᴴ * A *
      extendOp Function.Embedding.inr P) * addWord Function.Embedding.inl 0 =
        of fun i j => ∑ a, ∑ b, star (P' a 0) * A (Sum.elim i a) (Sum.elim j b) * P b 0 := by
  have e1 := extendOp_inr_mul_addWord (X := X) P
  have e2 := extendOp_inr_mul_addWord (X := X) P'
  generalize extendOp (Function.Embedding.inr : B ↪ X ⊕ B) P = Q at e1 ⊢
  generalize extendOp (Function.Embedding.inr : B ↪ X ⊕ B) P' = Q' at e2 ⊢
  generalize hE : (addWord (Function.Embedding.inl : X ↪ X ⊕ B) 0 : Matrix (Word (X ⊕ B) q) (Word X q) ℂ) = E
    at e1 e2 ⊢
  have e3 : Eᴴ * (Q'ᴴ * A * Q) * E = (Q' * E)ᴴ * A * (Q * E) := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [e3, e1, e2, conjTranspose_sum]
  ext i j
  rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_apply, of_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_apply]
  refine sum_congr rfl fun b _ => ?_
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, addWord_star_mul_mul,
    smul_apply, smul_apply, submatrix_apply, fillWord_inl, fillWord_inl, smul_eq_mul, smul_eq_mul]
  change star (P' a 0) * (P b 0 * A (Sum.elim i a) (Sum.elim j b)) = _
  ring

/-- Every unit vector is the first column of a unitary. -/
theorem exists_unitary_col {n : Type*} [Fintype n] [DecidableEq n] (i₀ : n) {v : n → ℂ}
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) : ∃ P ∈ unitary (Matrix n n ℂ), ∀ i, P i i₀ = v i := by
  let Y : Matrix n Unit ℂ := of fun i _ => v i
  let Z : Matrix n Unit ℂ := of fun i _ => if i = i₀ then 1 else 0
  have hY : Yᴴ * Y = 1 := by
    ext a b
    rw [mul_apply, show (1 : Matrix Unit Unit ℂ) a b = 1 from one_apply_eq _]
    have : ∀ i, Yᴴ a i * Y i b = ((‖v i‖ ^ 2 : ℝ) : ℂ) := fun i => by
      change star (v i) * v i = _
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    rw [sum_congr rfl fun i _ => this i, ← Complex.ofReal_sum, hv, Complex.ofReal_one]
  have hZ : Zᴴ * Z = 1 := by
    ext a b
    rw [mul_apply, show (1 : Matrix Unit Unit ℂ) a b = 1 from one_apply_eq _]
    have : ∀ i, Zᴴ a i * Z i b = if i = i₀ then 1 else 0 := fun i => by
      change star (if i = i₀ then (1 : ℂ) else 0) * (if i = i₀ then 1 else 0) = _
      split_ifs <;> simp
    rw [sum_congr rfl fun i _ => this i, sum_ite_eq' univ, if_pos (mem_univ _)]
  obtain ⟨P, hP, h⟩ := exists_unitary_of_gram_eq (hZ.trans hY.symm)
  refine ⟨P, hP, fun i => ?_⟩
  have := congrFun (congrFun h i) ()
  rw [mul_apply] at this
  rw [← show Y i () = v i from rfl, ← this]
  change P i i₀ = ∑ j, P i j * (if j = i₀ then 1 else 0)
  simp

/-- Numbers with absolute sum at most one are the products of the entries of two unit vectors, if there
are two more entries. The sum over the other entries vanishes. -/
theorem exists_amplitudes {ι : Type*} [Fintype ι] {γ : ι → ℂ} (hγ : ∑ i, ‖γ i‖ ≤ 1) :
    ∃ u v : Option (Option ι) → ℂ, ∑ o, ‖u o‖ ^ 2 = 1 ∧ ∑ o, ‖v o‖ ^ 2 = 1 ∧
      star (u none) * v none = 0 ∧ star (u (some none)) * v (some none) = 0 ∧
      ∀ i, star (u (some (some i))) * v (some (some i)) = γ i := by
  have hr : 0 ≤ 1 - ∑ i, ‖γ i‖ := by linarith
  have hn (x : ℝ) (hx : 0 ≤ x) : ‖((√x : ℝ) : ℂ)‖ ^ 2 = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x), Real.sq_sqrt hx]
  refine ⟨fun o => o.elim (√(1 - ∑ i, ‖γ i‖) : ℝ) fun o => o.elim 0 fun i => (√‖γ i‖ : ℝ),
    fun o => o.elim 0 fun o => o.elim (√(1 - ∑ i, ‖γ i‖) : ℝ) fun i => γ i / (√‖γ i‖ : ℝ),
    ?_, ?_, by simp, by simp, fun i => ?_⟩
  · rw [Fintype.sum_option, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    rw [hn _ hr, sum_congr rfl fun i _ => hn _ (norm_nonneg (γ i))]
    simp
  · rw [Fintype.sum_option, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    have h (i : ι) : ‖γ i / ((√‖γ i‖ : ℝ) : ℂ)‖ ^ 2 = ‖γ i‖ := by
      rw [norm_div, div_pow, hn _ (norm_nonneg _), sq, mul_self_div_self]
    rw [hn _ hr, sum_congr rfl fun i _ => h i]
    simp
  · simp only [Option.elim_some]
    by_cases h : γ i = 0
    · simp [h]
    · have h1 : ((√‖γ i‖ : ℝ) : ℂ) ≠ 0 := by
        have := Real.sqrt_pos.mpr (norm_pos_iff.mpr h)
        exact_mod_cast this.ne'
      rw [Complex.star_def, Complex.conj_ofReal, mul_div_cancel₀ _ h1]

omit [NeZero q] in
/-- A control that depends only on the added letters. -/
theorem controlled_mul_addWord {W : Type*} [Fintype W] [DecidableEq W] {e : X ↪ W} {c : Word W q}
    {P : Word W q → Prop} {p : Prop} (hP : ∀ w, P (fillWord e c w) ↔ p) {M : Op W q} {A : Op X q}
    (hM : M * addWord e c = addWord e c * A) :
    (p → controlled P M * addWord e c = addWord e c * A) ∧
      (¬ p → controlled P M * addWord e c = addWord e c) := by
  have h0 (i : Word W q) (h : ∀ w, i ≠ fillWord e c w) (j : Word X q) :
      (addWord e c * A) i j = 0 ∧ addWord e c i j = 0 := by
    have (k : Word X q) : addWord e c i k = 0 := one_apply_ne (h k)
    exact ⟨by rw [mul_apply]; exact sum_eq_zero fun k _ => by rw [this, zero_mul], this j⟩
  have h1 (i : Word W q) (j : Word X q) : (controlled P M * addWord e c) i j =
      controlled P M i (fillWord e c j) := by rw [mul_addWord]; rfl
  have h2 (i : Word W q) (j : Word X q) : M i (fillWord e c j) = (addWord e c * A) i j := by
    rw [← hM, mul_addWord]; rfl
  constructor <;> intro hp <;> ext i j <;> rw [h1]
  · by_cases h : P i
    · rw [controlled_of_pos h, h2]
    · have hi : ∀ w, i ≠ fillWord e c w := fun w hw => h (hw ▸ (hP w).mpr hp)
      rw [controlled_of_neg h, (h0 i hi j).1, one_apply_ne (hi j)]
  · by_cases h : P i
    · have hi : ∀ w, i ≠ fillWord e c w := fun w hw => hp ((hP w).mp (hw ▸ h))
      rw [controlled_of_pos h, h2, (h0 i hi j).1, (h0 i hi j).2]
    · rw [controlled_of_neg h]; rfl

/-- The circuit that applies `U i` if the control spins have the word `x i`. -/
theorem exists_select {ι : Type*} (x : ι ↪ Word B q) {U : ι → Op X q} {D : ι → ℕ}
    (hU : ∀ i, FreeDepth (D i) (U i)) (s : Finset ι) :
    ∃ S : Op (X ⊕ B) q, FreeDepth ((∑ i ∈ s, D i) *
        ((Fintype.card X + 1) * WordPhase.synthDepth q (Fintype.card B + 2))) S ∧
      (∀ i ∈ s, S * addWord Function.Embedding.inl (Sum.elim 0 (x i)) =
        addWord Function.Embedding.inl (Sum.elim 0 (x i)) * U i) ∧
      ∀ a, (∀ i ∈ s, x i ≠ a) → S * addWord Function.Embedding.inl (Sum.elim 0 a) =
        addWord Function.Embedding.inl (Sum.elim 0 a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, .one _ _, by simp, fun a _ => Matrix.one_mul _⟩
  | insert j s hj ih =>
    obtain ⟨S, hS, h1, h2⟩ := ih
    let P : Word (X ⊕ B) q → Prop := fun w => (fun b => w (Sum.inr b)) = x j
    have hP : ReadsOn (univ.map (Function.Embedding.inr : B ↪ X ⊕ B)) P := fun w w' hw => by
      have : (fun b => w (Sum.inr b)) = fun b => w' (Sum.inr b) :=
        funext fun b => hw _ (mem_map_of_mem _ (mem_univ b))
      change _ = _ ↔ _ = _
      rw [this]
    have hd : Disjoint (univ.map (Function.Embedding.inr : B ↪ X ⊕ B))
        (univ.map (Function.Embedding.inl : X ↪ X ⊕ B)) := by
      rw [disjoint_left]
      intro y hy hy'
      obtain ⟨b, -, rfl⟩ := mem_map.mp hy
      obtain ⟨v, -, h⟩ := mem_map.mp hy'
      cases h
    have hc := (((hU j).extend (Function.Embedding.inl : X ↪ X ⊕ B)).controlled hP hd).free
    rw [card_map, card_map, card_univ, card_univ] at hc
    have key (a : Word B q) := controlled_mul_addWord (e := (Function.Embedding.inl : X ↪ X ⊕ B))
      (c := Sum.elim 0 a) (P := P) (p := a = x j) (fun w => by
        change (fun b => fillWord _ _ w (Sum.inr b)) = x j ↔ _
        rw [fillWord_inl]; rfl) (extendOp_mul_addWord Function.Embedding.inl (Sum.elim 0 a) (U j))
    refine ⟨controlled P (extendOp Function.Embedding.inl (U j)) * S, ?_, fun i hi => ?_, fun a ha => ?_⟩
    · rw [sum_insert hj, add_mul]
      exact hc.mul hS
    · rcases mem_insert.mp hi with rfl | hi
      · rw [Matrix.mul_assoc, h2 (x i) fun k hk h => hj (by rwa [← x.injective h]), (key _).1 rfl]
      · have hij : x i ≠ x j := fun h => hj (x.injective h ▸ hi)
        rw [Matrix.mul_assoc, h1 i hi, ← Matrix.mul_assoc, (key _).2 hij]
    · rw [Matrix.mul_assoc, h2 a fun i hi => ha i (mem_insert_of_mem hi),
        (key a).2 fun h => ha j (mem_insert_self j s) h.symm]

/-! ### A register of random letters -/

omit [NeZero q] in
theorem wordOp_mul_addWord {W : Type*} [Fintype W] [DecidableEq W] {e : X ↪ W} {c c' : Word W q}
    {σ : Equiv.Perm (Word W q)} {τ : Equiv.Perm (Word X q)}
    (h : ∀ w, σ (fillWord e c w) = fillWord e c' (τ w)) :
    wordOp σ * addWord e c = addWord e c' * wordOp τ := by
  ext i j
  rw [mul_addWord, submatrix_apply, id, wordOp_apply, h, mul_apply, sum_eq_single (τ j)]
  · rw [wordOp_apply, if_pos rfl, mul_one]
    exact (one_apply).symm
  · intro k _ hk
    rw [wordOp_apply, if_neg hk, mul_zero]
  · exact fun h => absurd (mem_univ _) h

/-- One layer adds the letters of a register to the letters at the spins of `B`. -/
theorem exists_adder : ∃ C : Op ((X ⊕ B) ⊕ B) q, FreeDepth 1 C ∧
    ∀ a : Word B q, C * addWord Function.Embedding.inl (Sum.elim 0 a) =
      addWord Function.Embedding.inl (Sum.elim 0 a) *
        wordOp (Equiv.addRight (Sum.elim 0 a : Word (X ⊕ B) q)) := by
  let p : (X ⊕ B) ⊕ B → (X ⊕ B) ⊕ B :=
    Sum.elim (Sum.elim (fun v => Sum.inl (Sum.inl v)) Sum.inr) Sum.inr
  let T : Finset ((X ⊕ B) ⊕ B) := univ.map (Function.Embedding.inr.trans Function.Embedding.inl)
  have hT (s : (X ⊕ B) ⊕ B) : s ∈ T ↔ ∃ b, Sum.inl (Sum.inr b) = s := by
    simp only [T, mem_map, mem_univ, true_and]; rfl
  have h1 : Set.InjOn p T := fun s hs t ht h => by
    obtain ⟨b, rfl⟩ := (hT s).mp hs
    obtain ⟨b', rfl⟩ := (hT t).mp ht
    exact congrArg (fun b => Sum.inl (Sum.inr b)) (Sum.inr_injective h)
  have h2 : ∀ s ∈ T, p s ∉ T := fun s hs h => by
    obtain ⟨b, rfl⟩ := (hT s).mp hs
    obtain ⟨b', h'⟩ := (hT _).mp h
    cases h'
  refine ⟨_, .layer ((freeLayerOn_shear h1 h2).mono (subset_univ _)), fun a => wordOp_mul_addWord fun w => ?_⟩
  funext s
  rw [fillWord_inl, fillWord_inl, WordPhase.shear_apply]
  rcases s with (v | b) | b
  · rw [if_neg fun h => by obtain ⟨b, h⟩ := (hT _).mp h; cases h]
    exact (add_zero (w (Sum.inl v))).symm
  · rw [if_pos ((hT _).mpr ⟨b, rfl⟩), WordPhase.zeroOn_of_notMem (h2 _ ((hT _).mpr ⟨b, rfl⟩))]
    rfl
  · rw [if_neg fun h => by obtain ⟨b, h⟩ := (hT _).mp h; cases h]
    rfl

theorem wordOp_addRight_mul_addWord (a : Word B q) :
    wordOp (Equiv.addRight (Sum.elim 0 a : Word (X ⊕ B) q)) * addWord Function.Embedding.inl 0 =
      addWord Function.Embedding.inl (Sum.elim 0 a) := by
  have h := wordOp_mul_addWord (e := (Function.Embedding.inl : X ↪ X ⊕ B)) (c := 0) (c' := Sum.elim 0 a)
    (σ := Equiv.addRight (Sum.elim 0 a : Word (X ⊕ B) q)) (τ := 1) fun w => by
      funext s
      rw [fillWord_inl, Equiv.Perm.one_apply, fillWord_inl]
      rcases s with v | b
      · exact add_zero (w v)
      · exact zero_add (a b)
  rwa [wordOp_one, Matrix.mul_one] at h

omit [DecidableEq B] in
/-- The uniform superposition of all words is prepared in one layer. -/
theorem fourier_col (a : Word B q) : star (productOp (fun _ : B => WordPhase.fourier q) a 0) *
    productOp (fun _ : B => WordPhase.fourier q) a 0 = ((q : ℂ) ^ Fintype.card B)⁻¹ := by
  have h (k : Fin q) : star (WordPhase.fourier q k 0) * WordPhase.fourier q k 0 = (q : ℂ)⁻¹ := by
    have e : WordPhase.fourier q k 0 = ((√(q : ℝ) : ℝ) : ℂ)⁻¹ := by
      rw [WordPhase.fourier, of_apply, Fin.val_zero, mul_zero, pow_zero, mul_one]
    rw [e, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
  rw [productOp_apply, star_prod, ← prod_mul_distrib]
  simp only [Pi.zero_apply]
  rw [prod_congr rfl fun b _ => h (a b), prod_const, card_univ, inv_pow]

end Select

/-! ### Reflections about blank letters -/

section Reflections
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- The reflection about the range of `addWord e c` is a phase on a word, up to the sign. -/
theorem refl_addWord (e : V ↪ X) (c : Word X q) :
    refl (addWord e c) = -phase (letterProj (univ.map e)ᶜ c) (-1) := by
  rw [refl, addWord_mul_star, phase, show (-1 : ℂ) - 1 = -2 by norm_num, neg_smul]
  abel

/-- Exact circuits with one blank helper spin compose. -/
theorem pow_mul_addWord {Y : Type*} [Fintype Y] [DecidableEq Y] {i : X ↪ Y} {M : Op Y q} {M₀ : Op X q}
    (h : M * addWord i 0 = addWord i 0 * M₀) (n : ℕ) : M ^ n * addWord i 0 = addWord i 0 * M₀ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
  | succ n ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- The number of rounds in Eq. (39). -/
theorem scale_bound {α : ℝ} (hα : 0 < α) :
    0 < Real.sin (Real.pi / (4 * (⌈α⌉₊ : ℝ) + 2)) ∧
      α ≤ (Real.sin (Real.pi / (4 * (⌈α⌉₊ : ℝ) + 2)))⁻¹ := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hj : α ≤ ⌈α⌉₊ := Nat.le_ceil α
  have h1 : (0 : ℝ) < 4 * (⌈α⌉₊ : ℝ) + 2 := by positivity
  have h2 : 0 < Real.pi / (4 * (⌈α⌉₊ : ℝ) + 2) := by positivity
  have h3 : Real.pi / (4 * (⌈α⌉₊ : ℝ) + 2) < Real.pi := by
    rw [div_lt_iff₀ h1]
    have : (0 : ℝ) ≤ ⌈α⌉₊ := by positivity
    nlinarith
  have h4 := Real.sin_pos_of_pos_of_lt_pi h2 h3
  refine ⟨h4, ?_⟩
  rw [le_inv_comm₀ hα h4]
  refine (Real.sin_le h2.le).trans ?_
  rw [div_le_iff₀ h1, inv_mul_eq_div, le_div_iff₀ hα]
  nlinarith

end Reflections

/-! ### The defect of a circuit -/

section Defect
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]

theorem blankIn_star_mul_self (w : ℕ) :
    (blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ)ᴴ *
      (blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ) = 1 := by
  rw [blankIn]
  exact addWord_star_mul_self _ _

theorem norm_blankIn_le (w : ℕ) : ‖(blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ)‖ ≤ 1 :=
  norm_isometry_le (blankIn_star_mul_self w)

theorem norm_blankIn_star_le (w : ℕ) :
    ‖(blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ)ᴴ‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_conjTranspose]
  exact norm_blankIn_le w

/-- The defect of a circuit is determined by its matrix element between blank work. -/
theorem defect_gram {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {E : Matrix n m ℂ} {S : Matrix n n ℂ} (hE : Eᴴ * E = 1) (hS : Sᴴ * S = 1) (U : Matrix m m ℂ) :
    (S * E - E * U)ᴴ * (S * E - E * U) =
      1 - (Eᴴ * S * E)ᴴ * U - Uᴴ * (Eᴴ * S * E) + Uᴴ * U := by
  have e1 : (S * E)ᴴ * (S * E) = 1 := isometry_mul hS hE
  have e2 : (E * U)ᴴ * (E * U) = Uᴴ * U := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul]
  have e3 : (S * E)ᴴ * (E * U) = (Eᴴ * S * E)ᴴ * U := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have e4 : (E * U)ᴴ * (S * E) = Uᴴ * (Eᴴ * S * E) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e1, e2, e3, e4]
  abel

/-- The matrix element of a circuit that acts on some of the spins and on the work. -/
theorem blankIn_extend (e : V ↪ W) (w : ℕ) (S : Op (V ⊕ Fin w) q) :
    (blankIn w)ᴴ * extendOp (e.sumMap (Function.Embedding.refl (Fin w))) S * blankIn w =
      extendOp e ((blankIn w)ᴴ * S * blankIn w) := by
  refine addWord_base_change Function.Embedding.inl (e.sumMap (Function.Embedding.refl _)) e
    Function.Embedding.inl (fun s => rfl) (fun v y hvy => ?_) 0 S
  rcases y with y | y
  · exact ⟨y, (Sum.inl_injective hvy).symm, rfl⟩
  · exact absurd hvy (by simp [Function.Embedding.sumMap])

end Defect

/-! ### Two work registers -/

section TwoRegisters
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {w₁ w₂ : ℕ}

/-- The first of two work registers. -/
def reg₁ (V : Type*) (w₁ w₂ : ℕ) : V ⊕ Fin w₁ ↪ (V ⊕ Fin w₁) ⊕ Fin w₂ := Function.Embedding.inl

/-- The second of two work registers. -/
def reg₂ (V : Type*) (w₁ w₂ : ℕ) : V ⊕ Fin w₂ ↪ (V ⊕ Fin w₁) ⊕ Fin w₂ :=
  Function.Embedding.inl.sumMap (Function.Embedding.refl _)

/-- Circuits with separate work registers: the matrix elements between blank work multiply. -/
theorem mul_element (S₁ : Op (V ⊕ Fin w₁) q) (S₂ : Op (V ⊕ Fin w₂) q) :
    (addWord (Function.Embedding.inl.trans (reg₁ V w₁ w₂)) 0)ᴴ *
        (extendOp (reg₁ V w₁ w₂) S₁ * extendOp (reg₂ V w₁ w₂) S₂) *
        addWord (Function.Embedding.inl.trans (reg₁ V w₁ w₂)) 0 =
      ((blankIn w₁)ᴴ * S₁ * blankIn w₁) * ((blankIn w₂)ᴴ * S₂ * blankIn w₂) := by
  have h3 : (addWord (reg₁ V w₁ w₂) 0)ᴴ * extendOp (reg₂ V w₁ w₂) S₂ * addWord (reg₁ V w₁ w₂) 0 =
      extendOp Function.Embedding.inl ((blankIn w₂)ᴴ * S₂ * blankIn w₂) := by
    refine addWord_base_change (reg₁ V w₁ w₂) (reg₂ V w₁ w₂) Function.Embedding.inl Function.Embedding.inl
      (fun s => rfl) (fun v y hvy => ?_) 0 S₂
    rcases y with y | y
    · exact ⟨y, (Sum.inl_injective hvy).symm, rfl⟩
    · exact absurd hvy (by simp [reg₁, reg₂, Function.Embedding.sumMap])
  rw [addWord_zero_trans, conj_comp_mul (addWord_star_mul_extendOp (reg₁ V w₁ w₂) 0 S₁) h3
    (extendOp_mul_addWord _ 0 _)]
  rfl

end TwoRegisters

/-- Circuits on disjoint sets of spins with separate work run at the same time. -/
theorem par_circuits {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {q d w₁ w₂ : ℕ} {S₁ : Op (V₁ ⊕ Fin w₁) q}
    {S₂ : Op (V₂ ⊕ Fin w₂) q} (h₁ : FreeDepth d S₁) (h₂ : FreeDepth d S₂) (e₁ : V₁ ↪ V) (e₂ : V₂ ↪ V)
    (he : ∀ x y, e₁ x ≠ e₂ y) :
    FreeDepth d (extendOp (reg₁ V w₁ w₂) (extendOp (e₁.sumMap (Function.Embedding.refl _)) S₁) *
      extendOp (reg₂ V w₁ w₂) (extendOp (e₂.sumMap (Function.Embedding.refl _)) S₂)) := by
  rw [← extendOp_trans, ← extendOp_trans]
  refine ((h₁.extend _).par ?_ (h₂.extend _)).free
  rw [disjoint_left]
  intro y hy hy'
  obtain ⟨x, -, rfl⟩ := mem_map.mp hy
  obtain ⟨x', -, h⟩ := mem_map.mp hy'
  rcases x with x | x <;> rcases x' with x' | x'
  · exact he x x' (Sum.inl_injective (Sum.inl_injective h)).symm
  · cases h
  · exact absurd (Sum.inl_injective h) (by simp [Function.Embedding.sumMap])
  · cases h

/-- The defects of two circuits with separate work add. -/
theorem par_defect {l m₁ m₂ n : Type*} [Fintype l] [DecidableEq l] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n] [DecidableEq n] {δ₁ δ₂ : ℝ} {Q₁ Q₂ : Matrix n n ℂ}
    {F₁ : Matrix n m₁ ℂ} {F₂ : Matrix n m₂ ℂ} {T₁ : Matrix m₁ m₁ ℂ} {T₂ : Matrix m₂ m₂ ℂ}
    {E₁ : Matrix m₁ l ℂ} {E₂ : Matrix m₂ l ℂ} {u₁ u₂ : Matrix l l ℂ} (c₁ : Q₁ * F₁ = F₁ * T₁)
    (c₂ : Q₂ * F₂ = F₂ * T₂) (hE : F₁ * E₁ = F₂ * E₂) (hQ : ‖Q₁‖ ≤ 1) (hF₁ : ‖F₁‖ ≤ 1) (hF₂ : ‖F₂‖ ≤ 1)
    (hu : ‖u₂‖ ≤ 1) (h₁ : ‖T₁ * E₁ - E₁ * u₁‖ ≤ δ₁) (h₂ : ‖T₂ * E₂ - E₂ * u₂‖ ≤ δ₂) :
    ‖Q₁ * Q₂ * (F₁ * E₁) - F₁ * E₁ * (u₁ * u₂)‖ ≤ δ₁ + δ₂ := by
  have e3 : Q₁ * Q₂ * (F₁ * E₁) - F₁ * E₁ * (u₁ * u₂) =
      Q₁ * (F₂ * (T₂ * E₂ - E₂ * u₂)) + F₁ * (T₁ * E₁ - E₁ * u₁) * u₂ := by
    have a1 : Q₁ * Q₂ * (F₁ * E₁) = Q₁ * (F₂ * (T₂ * E₂)) := by
      rw [hE, Matrix.mul_assoc, ← Matrix.mul_assoc Q₂, c₂]; simp only [Matrix.mul_assoc]
    have a2 : Q₁ * (F₂ * (E₂ * u₂)) = F₁ * (T₁ * E₁) * u₂ := by
      rw [← Matrix.mul_assoc F₂, ← hE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c₁]
      simp only [Matrix.mul_assoc]
    have a3 : F₁ * E₁ * (u₁ * u₂) = F₁ * (E₁ * u₁) * u₂ := by simp only [Matrix.mul_assoc]
    rw [a1, a3, Matrix.mul_sub, Matrix.mul_sub, a2, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  have h6 : ‖Q₁ * (F₂ * (T₂ * E₂ - E₂ * u₂))‖ ≤ δ₂ :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans
      ((Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hF₂).trans h₂)))
  have h7 : ‖F₁ * (T₁ * E₁ - E₁ * u₁) * u₂‖ ≤ δ₁ :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans
      ((Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hF₁).trans h₁)))
  linarith

/-- The defect of a circuit does not change if other spins are added. -/
theorem norm_defect_extend {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ}
    [NeZero q] {w : ℕ} {S : Op (V ⊕ Fin w) q} (hS : S ∈ unitary (Op (V ⊕ Fin w) q)) (e : V ↪ W)
    (U : Op V q) :
    ‖extendOp (e.sumMap (Function.Embedding.refl (Fin w))) S * blankIn w - blankIn w * extendOp e U‖ =
      ‖S * blankIn w - blankIn w * U‖ := by
  have h1 := (Unitary.mem_iff.mp (extendOp_unitary (e.sumMap (Function.Embedding.refl (Fin w))) hS)).1
  have h2 := (Unitary.mem_iff.mp hS).1
  rw [star_eq_conjTranspose] at h1 h2
  have h3 := defect_gram (blankIn_star_mul_self (V := W) (q := q) w) h1 (extendOp e U)
  have h4 := defect_gram (blankIn_star_mul_self (V := V) (q := q) w) h2 U
  rw [blankIn_extend, ← extendOp_star, ← extendOp_star, ← map_mul, ← map_mul, ← map_mul,
    ← map_one (extendOp (q := q) e), ← map_sub, ← map_sub, ← map_add, ← h4] at h3
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [sq, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self, h3,
    norm_extendOp]

/-! ### Polynomial bounds -/

/-- The cost `f` is bounded by a polynomial in the size `s`. -/
def PolyBound {ι : Type*} (s f : ι → ℕ) : Prop := ∃ C K : ℕ, ∀ i, f i ≤ C * (s i + 1) ^ K

namespace PolyBound
variable {ι : Type*} {s f g : ι → ℕ}

theorem mono (h : PolyBound s g) (hf : ∀ i, f i ≤ g i) : PolyBound s f := by
  obtain ⟨C, K, h⟩ := h
  exact ⟨C, K, fun i => (hf i).trans (h i)⟩

theorem const (c : ℕ) : PolyBound s fun _ => c := ⟨c, 0, fun i => by simp⟩

theorem of_le (h : ∀ i, f i ≤ s i) : PolyBound s f :=
  ⟨1, 1, fun i => by rw [one_mul, pow_one]; exact (h i).trans (Nat.le_succ _)⟩

theorem add (hf : PolyBound s f) (hg : PolyBound s g) : PolyBound s fun i => f i + g i := by
  obtain ⟨C, K, hf⟩ := hf
  obtain ⟨C', K', hg⟩ := hg
  refine ⟨C + C', K + K', fun i => (Nat.add_le_add (hf i) (hg i)).trans ?_⟩
  have h1 : (s i + 1) ^ K ≤ (s i + 1) ^ (K + K') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (s i + 1) ^ K' ≤ (s i + 1) ^ (K + K') := Nat.pow_le_pow_right (by omega) (by omega)
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left C h1) (Nat.mul_le_mul_left C' h2)

theorem mul (hf : PolyBound s f) (hg : PolyBound s g) : PolyBound s fun i => f i * g i := by
  obtain ⟨C, K, hf⟩ := hf
  obtain ⟨C', K', hg⟩ := hg
  refine ⟨C * C', K + K', fun i => (Nat.mul_le_mul (hf i) (hg i)).trans (le_of_eq ?_)⟩
  rw [pow_add]; ring

theorem pow (hf : PolyBound s f) (n : ℕ) : PolyBound s fun i => f i ^ n := by
  induction n with
  | zero => simpa using const (s := s) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

end PolyBound

/-- The number of spins of an index register for `n` values. -/
def indexSize (n : ℕ) : ℕ := Nat.clog 2 (n + 2)

theorem indexSize_spec (n : ℕ) : n + 2 ≤ 2 ^ indexSize n := Nat.le_pow_clog (by norm_num) _

theorem indexSize_le (n : ℕ) : indexSize n ≤ n + 1 := by
  refine Nat.clog_le_of_le_pow ?_
  have h : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  omega

theorem two_pow_indexSize_le (n : ℕ) : 2 ^ indexSize n ≤ 2 * (n + 2) := by
  have h : 2 ^ (Nat.clog 2 (n + 2)).pred < n + 2 := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have h1 : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have h2 : 2 ^ indexSize n = 2 * 2 ^ (Nat.clog 2 (n + 2)).pred := by
    rw [indexSize, ← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h1]
  omega

/-- Synthesis on an index register has polynomial depth. -/
theorem synthDepth_indexSize_le (q n c : ℕ) :
    WordPhase.synthDepth q (indexSize n + c) ≤
      (144 * q ^ 2) ^ c * (2 * (n + 2)) ^ Nat.clog 2 (144 * q ^ 2) := by
  rw [WordPhase.synthDepth, pow_add, mul_comm]
  refine Nat.mul_le_mul_left _ ?_
  calc (144 * q ^ 2) ^ indexSize n ≤ (2 ^ Nat.clog 2 (144 * q ^ 2)) ^ indexSize n :=
        Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) _
    _ = (2 ^ indexSize n) ^ Nat.clog 2 (144 * q ^ 2) := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (two_pow_indexSize_le n) _

namespace PolyBound
variable {ι : Type*} {s f g : ι → ℕ}

theorem indexSize (hf : PolyBound s f) : PolyBound s fun i => Blocks.indexSize (f i) :=
  (hf.add (const 1)).mono fun i => indexSize_le (f i)

theorem two_pow_indexSize (hf : PolyBound s f) : PolyBound s fun i => 2 ^ Blocks.indexSize (f i) :=
  ((const 2).mul (hf.add (const 2))).mono fun i => two_pow_indexSize_le (f i)

theorem synthDepth (q c : ℕ) (hf : PolyBound s f) :
    PolyBound s fun i => WordPhase.synthDepth q (Blocks.indexSize (f i) + c) :=
  ((const _).mul (((const 2).mul (hf.add (const 2))).pow _)).mono fun i =>
    synthDepth_indexSize_le q (f i) c

end PolyBound

/-! ### The Taylor polynomial of the exponential -/

section Taylor
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Taylor polynomial of the exponential of a small matrix. -/
theorem norm_exp_sub_taylor_le {B : Matrix n n ℂ} (hB : ‖B‖ ≤ 1 / 4) (N : ℕ) :
    ‖∑ i ∈ range N, ((i.factorial : ℂ)⁻¹) • B ^ i - NormedSpace.exp B‖ ≤ 2 * (1 / 4) ^ N := by
  have hs : HasSum (fun i => ((i.factorial : ℂ)⁻¹) • B ^ i) (NormedSpace.exp B) :=
    NormedSpace.exp_series_hasSum_exp' B
  have hn (i : ℕ) : ‖((i.factorial : ℂ)⁻¹) • B ^ i‖ ≤ (1 / 4) ^ i := by
    have h1 : ‖B ^ i‖ ≤ (1 / 4) ^ i := by
      induction i with
      | zero => exact norm_isometry_le (by simp)
      | succ i ih =>
        rw [pow_succ, pow_succ]
        exact (norm_mul_le _ _).trans (mul_le_mul ih hB (norm_nonneg _) (by positivity))
    have h2 : ‖(i.factorial : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr i.factorial_ne_zero)
    rw [norm_smul]
    exact (mul_le_mul h2 h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hg : HasSum (fun i : ℕ => ((1 : ℝ) / 4) ^ (i + N)) ((1 / 4) ^ N * (4 / 3)) := by
    have := (hasSum_geometric_of_lt_one (r := (1 : ℝ) / 4) (by norm_num) (by norm_num)).mul_left ((1 / 4) ^ N)
    convert this using 1
    · funext i; rw [pow_add, mul_comm]
    · norm_num
  rw [norm_sub_rev, ← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  refine (tsum_of_norm_bounded hg fun i => hn (i + N)).trans ?_
  have : (0 : ℝ) ≤ (1 / 4) ^ N := by positivity
  nlinarith

end Taylor

/-- The number of terms in the Taylor polynomial. -/
theorem taylor_bound {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    22 * r * (1 / 4 : ℝ) ^ ⌈Real.log (22 * r / δ)⌉₊ ≤ δ := by
  set n := ⌈Real.log (22 * r / δ)⌉₊ with hn
  have h1 : Real.log (22 * r / δ) ≤ n := Nat.le_ceil _
  have hpos : 0 < 22 * r / δ := by positivity
  have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h3 : (1 / 4 : ℝ) ^ n ≤ δ / (22 * r) := by
    calc (1 / 4 : ℝ) ^ n ≤ Real.exp (-1) ^ n := pow_le_pow_left₀ (by norm_num) h2 n
      _ = Real.exp (-n) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (22 * r / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / (22 * r) := by rw [Real.exp_neg, Real.exp_log hpos, inv_div]
  calc 22 * r * (1 / 4 : ℝ) ^ n ≤ 22 * r * (δ / (22 * r)) := by gcongr
    _ = δ := by field_simp

/-- All parameters of the simulation are at most linear in the product of the natural quantities. -/
theorem parameter_bound {a δ M : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 1 ≤ M) :
    M + ((⌈4 * a⌉₊ + 1 : ℕ) : ℝ) + (⌈Real.log (22 * ((⌈4 * a⌉₊ + 1 : ℕ) : ℝ) / δ)⌉₊ : ℝ) ≤
      140 * ((1 + a) * M * (1 + Real.log (1 / δ))) := by
  set r : ℝ := ((⌈4 * a⌉₊ + 1 : ℕ) : ℝ) with hr
  have hr1 : 1 ≤ r := by rw [hr]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈4 * a⌉₊]
  have hr2 : r ≤ 4 * a + 2 := by
    rw [hr]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 4 * a by linarith)]
  set L := Real.log (1 / δ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have h1 : Real.log (22 * r / δ) ≤ 22 * r - 1 + L := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 22 * r by linarith)]
  have h2 : 0 ≤ Real.log (22 * r / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have h3 : (⌈Real.log (22 * r / δ)⌉₊ : ℝ) ≤ 22 * r + L := by
    linarith [Nat.ceil_lt_add_one h2]
  have hX1 : M ≤ (1 + a) * M * (1 + L) := by
    nlinarith [mul_nonneg ha hL0, mul_nonneg ha (zero_le_one.trans hM)]
  have hX2 : 1 + a ≤ (1 + a) * M * (1 + L) := by
    have : (1 + a) * 1 ≤ (1 + a) * (M * (1 + L)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith
    linarith [mul_assoc (1 + a) M (1 + L)]
  have hX3 : L ≤ (1 + a) * M * (1 + L) := by
    have h4 : 1 ≤ (1 + a) * M := by nlinarith
    nlinarith
  linarith

/-! ### Basis vectors -/

section Vectors
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]

omit [DecidableEq W] [NeZero q] in
theorem addWord_mulVec_single (e : V ↪ W) (c : Word W q) (k : Word V q) :
    addWord e c *ᵥ Pi.single k 1 = Pi.single (fillWord e c k) 1 := by
  funext i
  rw [mulVec_single_one, col_apply, Pi.single_apply]
  exact one_apply

omit [DecidableEq V] [Fintype W] in
theorem fillWord_zero (e : V ↪ W) : fillWord e (0 : Word W q) 0 = 0 := by
  funext y
  by_cases hy : ∃ v, e v = y
  · obtain ⟨v, rfl⟩ := hy
    rw [fillWord_apply]; rfl
  · push Not at hy
    rw [fillWord_off e 0 0 hy]

omit [NeZero q] in
theorem ket_single (k : Word V q) : ket (Pi.single k 1 : Word V q → ℂ) = letterProj univ k := by
  rw [letterProj_univ, wordState]
  ext i j
  rw [ket, vecMulVec_apply, single_apply, Pi.star_apply, Pi.single_apply, Pi.single_apply]
  by_cases h1 : i = k <;> by_cases h2 : j = k
  · simp [h1, h2]
  · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]
  · simp [h1, Ne.symm h1]

end Vectors

/-! ### Tests of letters and factors of a matrix -/

/-- A test of letters moves along an injection of the spins. -/
theorem extendOp_letterProj {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ}
    (e : V ↪ W) (S : Finset V) (c : Word W q) :
    extendOp e (letterProj S fun v => c (e v)) = letterProj (S.map e) c := by
  ext i j
  rw [extendOp_apply, letterProj, letterProj, diagonal_apply, diagonal_apply, ← ite_and, ← ite_and,
    ← ite_and]
  refine WordPhase.ite_congr' ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨?_, ?_⟩,
    fun ⟨h1, h2⟩ => ⟨⟨?_, ?_⟩, fun v hv => ?_⟩⟩ rfl rfl
  · funext y
    by_cases hy : ∃ v, e v = y
    · obtain ⟨v, rfl⟩ := hy
      exact congrFun h2 v
    · exact h1 y (by simpa using hy)
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact h3 v hv
  · rw [h1]; exact fun _ _ => rfl
  · rw [h1]
  · exact h2 _ (mem_map_of_mem e hv)

/-- A matrix is a product of two matrices whose squared Hilbert–Schmidt norms are its trace norm. -/
theorem exists_hs_factors {n : Type*} [Fintype n] [DecidableEq n] (a : Matrix n n ℂ) :
    ∃ X Y : Matrix n n ℂ, a = X * Yᴴ ∧ ∑ i, ∑ k, ‖X i k‖ ^ 2 = CkgGap.trNorm a ∧
      ∑ i, ∑ k, ‖Y i k‖ ^ 2 = CkgGap.trNorm a := by
  obtain ⟨U, hU, h1, -⟩ := CkgGap.exists_polar_decomp a
  have hP := CkgGap.matAbs_posSemidef a
  set S := CkgGap.hermFn hP.1 Real.sqrt with hS
  have hSS : S * S = CkgGap.matAbs a := CkgGap.hermFn_sqrt_sq hP
  have hSh : Sᴴ = S := (CkgGap.hermFn_isHermitian hP.1 _).eq
  have hs (M : Matrix n n ℂ) (hM : Mᴴ * M = CkgGap.matAbs a) :
      ∑ i, ∑ k, ‖M i k‖ ^ 2 = CkgGap.trNorm a := by
    have h2 : ((∑ i, ∑ k, ‖M i k‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
      rw [trace, sum_comm]
      push_cast
      refine sum_congr rfl fun k _ => ?_
      rw [diag_apply, mul_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul']
    rw [hM, ← CkgGap.trNorm_eq_trace_matAbs] at h2
    exact_mod_cast h2
  have hU' : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  refine ⟨U * S, S, ?_, hs _ ?_, hs _ ?_⟩
  · rw [hSh, Matrix.mul_assoc, hSS]; exact h1
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU', Matrix.one_mul, hSh, hSS]
  · rw [hSh, hSS]

end Blocks
end GibbsDepth
