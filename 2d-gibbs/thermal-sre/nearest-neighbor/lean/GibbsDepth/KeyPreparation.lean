import GibbsDepth.BlockRegisters

/-!
# Keys with a preparation circuit

A linear combination with many terms is executed as an average over a classical key: a register of digits is
prepared in a superposition, the operator that belongs to the key is applied, and the preparation is undone
(`HasBlock.key_average`). Only the law of the key matters, and further spins of the preparation may end in any
state. This file collects laws with circuits of low depth.

**Definitions.**
* `KeyLaw d w p`: a circuit of depth `d` on the digits `K` and `w` further spins maps the blank word to a
  superposition in which the digits have the law `p`.
* `slotLaw lam p`: the law of `n` independent slots. A slot has a flag, which is one with probability
  `lam / (1 + lam)`, and an independent record with the law `p`.

**Rules for laws.** `KeyLaw.of_embedding`: the digits and the further spins can be any spins.
* `KeyLaw.of_synthesis`: any law on few digits. `KeyLaw.product`, `KeyLaw.uniform`, `KeyLaw.geometric`:
  independent digits, uniform digits, and the digits of a number with a geometric law, in one layer.
* `KeyLaw.prod`, `KeyLaw.pi`: independent groups of digits, in parallel. `KeyLaw.reindex`, `KeyLaw.marginal`.
* `KeyLaw.compute`: digits that are computed from the key. `KeyLaw.flagged`: digits that are prepared if a
  flag is one, and are blank otherwise.

**Keys with slots.** `keyLaw_slotLaw`: the key of `n` slots has the depth of one record. `sum_slotLaw`: the
average over the slots of a function that vanishes unless the used slots are an initial segment is the sum
over all lists of at most `n` records, divided by `(1 + lam) ^ n`. So no register for the number of used
slots is needed, and the digits of unused slots may be random.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase Blocks

namespace KeyPreparation

/-- Sums over the words on two groups of spins. -/
theorem sum_word {M A B : Type*} [AddCommMonoid M] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {q : ℕ} (F : Word (A ⊕ B) q → M) : ∑ x, F x = ∑ a : Word A q, ∑ b : Word B q, F (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B (Fin q)) _ _ fun x => by
    congr 1
    exact ((Equiv.sumArrowEquivProdArrow A B (Fin q)).symm_apply_apply x).symm

theorem elim_eta {A B : Type*} {q : ℕ} (x : Word (A ⊕ B) q) :
    (Sum.elim (fun i => x (Sum.inl i)) fun i => x (Sum.inr i) : Word (A ⊕ B) q) = x := by
  funext i
  rcases i with i | i <;> rfl

section OutLaw
variable {K X Y : Type*} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {q : ℕ} [NeZero q] {d w : ℕ}

/-- The law of the letters at the spins `e i` after the circuit `P` on the blank word. -/
def outLaw (e : K ↪ X) (P : Op X q) (κ : Word K q) : ℝ := ∑ x with (fun i => x (e i)) = κ, ‖P x 0‖ ^ 2

theorem outLaw_inl {B : Type*} [Fintype B] [DecidableEq B] (P : Op (K ⊕ B) q) (κ : Word K q) :
    outLaw Function.Embedding.inl P κ = ∑ g : Word B q, ‖P (Sum.elim κ g) 0‖ ^ 2 := by
  rw [outLaw, sum_filter, sum_word, sum_eq_single κ]
  · exact sum_congr rfl fun g _ => if_pos rfl
  · exact fun κ' _ h => sum_eq_zero fun g _ => if_neg h
  · exact fun h => absurd (mem_univ _) h

omit [DecidableEq K] in
/-- Further blank spins do not change the law. -/
theorem outLaw_extendOp (e : K ↪ X) (f : X ↪ Y) (P : Op X q) :
    outLaw (e.trans f) (extendOp f P) = outLaw e P := by
  funext κ
  rw [outLaw, outLaw, sum_filter, sum_filter]
  refine (Fintype.sum_of_injective (fillWord f (0 : Word Y q)) (fillWord_injective f 0) _ _
    (fun y hy => ?_) fun x => ?_).symm
  · have h : extendOp f P y 0 = 0 := if_neg fun h =>
      hy ⟨fun x => y (f x), ((fillWord_eq_iff f 0 _ y).mpr ⟨h, rfl⟩).symm⟩
    simp [h]
  · have h1 : (fun i => fillWord f (0 : Word Y q) x ((e.trans f) i)) = fun i => x (e i) :=
      funext fun i => fillWord_apply f 0 x (e i)
    have h2 : extendOp f P (fillWord f 0 x) 0 = P x 0 := by
      have h3 : AgreeOff (univ.map f) (fillWord f 0 x) (0 : Word Y q) := fun y hy =>
        fillWord_off f 0 x (by simpa using hy)
      rw [extendOp_apply, if_pos h3, show (fun v => fillWord f (0 : Word Y q) x (f v)) = x from
        funext fun v => fillWord_apply f 0 x v]
      rfl
    rw [h1, h2]

/-- The law of a part of the letters. -/
theorem outLaw_trans {K' : Type*} [Fintype K'] [DecidableEq K'] (e' : K' ↪ K) (e : K ↪ X) (P : Op X q)
    (κ' : Word K' q) : outLaw (e'.trans e) P κ' = ∑ κ with (fun i => κ (e' i)) = κ', outLaw e P κ := by
  simp only [outLaw, sum_filter]
  have h (κ : Word K q) : (if (fun i => κ (e' i)) = κ' then ∑ x, if (fun i => x (e i)) = κ then ‖P x 0‖ ^ 2
      else 0 else 0) = ∑ x, if (fun i => x (e i)) = κ then (if (fun i => κ (e' i)) = κ' then ‖P x 0‖ ^ 2
        else 0) else 0 := by
    split_ifs with h
    · rfl
    · exact (sum_eq_zero fun x _ => ite_self _).symm
  rw [sum_congr rfl fun κ _ => h κ, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq univ, if_pos (mem_univ _)]
  rfl

omit [DecidableEq K] in
/-- Helper spins that are returned blank do not change the law. -/
theorem outLaw_of_blankIn {n : ℕ} (e : K ↪ X) {C : Op (X ⊕ Fin n) q} {A : Op X q}
    (h : C * blankIn n = blankIn n * A) : outLaw (e.trans Function.Embedding.inl) C = outLaw e A := by
  funext κ
  have h1 (x : Word X q) (g : Word (Fin n) q) : C (Sum.elim x g) 0 = if g = 0 then A x 0 else 0 := by
    have h2 := congrFun (congrFun h (Sum.elim x g)) 0
    have h3 : (Sum.elim (0 : Word X q) (0 : Word (Fin n) q)) = 0 := by
      funext i; rcases i with i | i <;> rfl
    rw [blankIn, mul_addWord, submatrix_apply, id, fillWord_inl, mul_apply] at h2
    change C (Sum.elim x g) (Sum.elim 0 (0 : Word (Fin n) q)) = _ at h2
    rw [h3] at h2
    rw [h2, sum_eq_single x]
    · rw [← blankIn, blankIn_apply]
      by_cases hg : g = 0
      · rw [if_pos hg, hg, if_pos rfl, one_mul]
      · rw [if_neg hg, if_neg, zero_mul]
        exact fun h => hg (funext fun i => congrFun h (Sum.inr i))
    · intro y _ hy
      rw [← blankIn, blankIn_apply, if_neg, zero_mul]
      exact fun h => hy (funext fun i => (congrFun h (Sum.inl i)).symm)
    · exact fun h => absurd (mem_univ _) h
  rw [outLaw, outLaw, sum_filter, sum_filter, sum_word]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single 0]
  · rw [h1, if_pos rfl]; rfl
  · intro g _ hg
    rw [h1, if_neg hg]; simp
  · exact fun h => absurd (mem_univ _) h

/-- The first column of a product, if the second factor acts on some of the spins. -/
theorem mul_extendOp_apply_zero (f : X ↪ Y) (A : Op Y q) (P : Op X q) (y : Word Y q) :
    (A * extendOp f P) y 0 = ∑ x, A y (fillWord f 0 x) * P x 0 := by
  have h1 : (A * extendOp f P) y 0 =
      (A * extendOp f P * addWord f 0 : Matrix (Word Y q) (Word X q) ℂ) y 0 := by
    rw [mul_addWord, submatrix_apply, id, fillWord_zero]
  rw [h1, Matrix.mul_assoc, extendOp_mul_addWord, ← Matrix.mul_assoc, mul_addWord, mul_apply]
  rfl

omit [NeZero q] in
/-- The entries of a tensor product. -/
theorem tensor_apply (A : Op X q) (B : Op Y q) (x x' : Word X q) (y y' : Word Y q) :
    (extendOp Function.Embedding.inl A * extendOp Function.Embedding.inr B : Op (X ⊕ Y) q) (Sum.elim x y)
      (Sum.elim x' y') = A x x' * B y y' := by
  have h1 (a : Word X q) (b : Word Y q) : extendOp (Function.Embedding.inl : X ↪ X ⊕ Y) A (Sum.elim x y)
      (Sum.elim a b) = if y = b then A x a else 0 := by
    rw [extendOp_apply]
    refine WordPhase.ite_congr' ⟨fun h => funext fun i => h (Sum.inr i) (by simp), fun h i hi => ?_⟩ rfl rfl
    rcases i with i | i
    · exact absurd (mem_map_of_mem _ (mem_univ i)) hi
    · exact congrFun h i
  have h2 (a : Word X q) (b : Word Y q) : extendOp (Function.Embedding.inr : Y ↪ X ⊕ Y) B (Sum.elim a b)
      (Sum.elim x' y') = if a = x' then B b y' else 0 := by
    rw [extendOp_apply]
    refine WordPhase.ite_congr' ⟨fun h => funext fun i => h (Sum.inl i) (by simp), fun h i hi => ?_⟩ rfl rfl
    rcases i with i | i
    · exact congrFun h i
    · exact absurd (mem_map_of_mem _ (mem_univ i)) hi
  rw [mul_apply, sum_word, sum_eq_single x', sum_eq_single y]
  · rw [h1, h2, if_pos rfl, if_pos rfl]
  · intro b _ hb
    rw [h1, if_neg hb.symm, zero_mul]
  · exact fun h => absurd (mem_univ _) h
  · intro a _ ha
    refine sum_eq_zero fun b _ => ?_
    rw [h2, if_neg ha, mul_zero]
  · exact fun h => absurd (mem_univ _) h

theorem elim_zero {A B : Type*} : (Sum.elim (0 : Word A q) (0 : Word B q)) = 0 := by
  funext i; rcases i with i | i <;> rfl

end OutLaw
end KeyPreparation

section KeyLaw
open KeyPreparation
variable {K K' ι B V : Type*} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] [Fintype ι]
  [DecidableEq ι] [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
  {d d' d₁ d₂ w w' w₁ w₂ n k : ℕ}

/-- **Laws with a preparation circuit.** A circuit of depth at most `d` on the digits `K` and on `w` further
spins maps the blank word to a superposition in which the digits have the law `p`. The further spins may end
in any state, since the circuit is undone at the end. -/
def KeyLaw (d w : ℕ) (p : Word K q → ℝ) : Prop :=
  ∃ P : Op (K ⊕ Fin w) q, FreeDepth d P ∧ ∀ κ, p κ = ∑ g : Word (Fin w) q, ‖P (Sum.elim κ g) 0‖ ^ 2

namespace KeyLaw
variable {p : Word K q → ℝ} {p' : Word K' q → ℝ}

/-- The digits and the further spins can be any spins. -/
theorem of_embedding {X : Type*} [Fintype X] [DecidableEq X] (e : K ↪ X)
    (hX : Fintype.card X ≤ Fintype.card K + w) {P : Op X q} (hP : FreeDepth d P)
    (h : ∀ κ, p κ = outLaw e P κ) : KeyLaw d w p := by
  obtain ⟨f, hf⟩ := exists_numbering e hX
  exact ⟨extendOp f P, hP.along f, fun κ => by rw [← outLaw_inl, ← hf, outLaw_extendOp, h]⟩

theorem exists_outLaw (h : KeyLaw d w p) : ∃ P : Op (K ⊕ Fin w) q, FreeDepth d P ∧
    outLaw Function.Embedding.inl P = p := by
  obtain ⟨P, hP, h⟩ := h
  exact ⟨P, hP, funext fun κ => by rw [outLaw_inl, h]⟩

theorem nonneg (h : KeyLaw d w p) (κ : Word K q) : 0 ≤ p κ := by
  obtain ⟨P, -, h⟩ := h
  rw [h]
  exact sum_nonneg fun g _ => sq_nonneg _

theorem sum_eq_one (h : KeyLaw d w p) : ∑ κ, p κ = 1 := by
  obtain ⟨P, hP, h⟩ := h
  have h1 := congrFun (congrFun (Unitary.mem_iff.mp hP.unitary).1 0) 0
  rw [star_eq_conjTranspose, mul_apply, one_apply_eq] at h1
  have h2 : ∀ x, Pᴴ 0 x * P x 0 = ((‖P x 0‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul']; push_cast; rfl
  rw [sum_congr rfl fun x _ => h2 x, ← Complex.ofReal_sum, sum_word] at h1
  rw [sum_congr rfl fun κ _ => h κ]
  exact_mod_cast h1

theorem mono (h : KeyLaw d w p) (hd : d ≤ d') (hw : w ≤ w') : KeyLaw d' w' p := by
  obtain ⟨P, hP, h⟩ := h.exists_outLaw
  exact .of_embedding Function.Embedding.inl (by simpa using hw) (hP.mono_depth hd) fun κ => by rw [h]

theorem congr {p' : Word K q → ℝ} (h : KeyLaw d w p) (hp : ∀ κ, p κ = p' κ) : KeyLaw d w p' := by
  rwa [show p = p' from funext hp] at h

/-- A circuit without further spins. -/
theorem of_circuit {P : Op K q} (hP : FreeDepth d P) (h : ∀ κ, p κ = ‖P κ 0‖ ^ 2) : KeyLaw d 0 p := by
  refine .of_embedding (Function.Embedding.refl K) (by simp) hP fun κ => ?_
  rw [h, outLaw, sum_filter]
  exact ((Finset.sum_ite_eq' univ κ fun x => ‖P x 0‖ ^ 2).trans (if_pos (mem_univ _))).symm

/-- Laws on few digits, by exact synthesis. -/
theorem of_synthesis (h0 : ∀ κ, 0 ≤ p κ) (h1 : ∑ κ, p κ = 1) :
    KeyLaw (synthDepth q (Fintype.card K)) 0 p := by
  have h2 (κ : Word K q) : ‖((√(p κ) : ℝ) : ℂ)‖ ^ 2 = p κ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (h0 κ)]
  obtain ⟨P, hP, h⟩ := exists_unitary_col (0 : Word K q) (v := fun κ => ((√(p κ) : ℝ) : ℂ))
    (by rw [← h1]; exact sum_congr rfl fun κ _ => h2 κ)
  exact .of_circuit (freeDepthOn_of_unitary hP (SupportedOn.univ P)).free fun κ => by rw [h, h2]

/-- **Independent digits** cost one layer. -/
theorem product {p : K → Fin q → ℝ} (h0 : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1) :
    KeyLaw 1 0 fun κ : Word K q => ∏ i, p i (κ i) := by
  have h2 (i : K) (a : Fin q) : ‖((√(p i a) : ℝ) : ℂ)‖ ^ 2 = p i a := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (h0 i a)]
  choose M hM hMv using fun i => exists_unitary_col (0 : Fin q) (v := fun a => ((√(p i a) : ℝ) : ℂ))
    (by rw [← h1 i]; exact sum_congr rfl fun a _ => h2 i a)
  refine .of_circuit (.layer (freeLayerOn_productOp hM)) fun κ => ?_
  rw [productOp_apply, norm_prod, ← prod_pow]
  exact prod_congr rfl fun i _ => by rw [Pi.zero_apply, hMv, h2]

/-- The uniform law. -/
theorem uniform : KeyLaw 1 0 fun _ : Word K q => ((q : ℝ) ^ Fintype.card K)⁻¹ := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  refine (product (K := K) (p := fun _ (_ : Fin q) => (q : ℝ)⁻¹) (fun _ _ => by positivity)
    fun _ => ?_).congr fun κ => ?_
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hq]
  · rw [prod_const, card_univ, inv_pow]

theorem reindex (h : KeyLaw d w p) (e : K ≃ K') : KeyLaw d w fun κ : Word K' q => p fun i => κ (e i) := by
  obtain ⟨P, hP, h⟩ := h.exists_outLaw
  refine .of_embedding (e.symm.toEmbedding.trans Function.Embedding.inl) (by simp [Fintype.card_congr e]) hP
    fun κ => ?_
  rw [← h, outLaw, outLaw, sum_filter, sum_filter]
  refine sum_congr rfl fun x _ => if_congr ⟨fun H => ?_, fun H => ?_⟩ rfl rfl
  · funext i
    have := congrFun H (e.symm i)
    rwa [e.apply_symm_apply] at this
  · funext i
    have := congrFun H (e i)
    change x (Sum.inl (e.symm (e i))) = _ at this
    rwa [e.symm_apply_apply] at this

/-- A part of the digits. -/
theorem marginal {p : Word (K ⊕ K') q → ℝ} (h : KeyLaw d w p) :
    KeyLaw d (Fintype.card K' + w) fun κ : Word K q => ∑ κ', p (Sum.elim κ κ') := by
  obtain ⟨P, hP, h⟩ := h.exists_outLaw
  refine .of_embedding (Function.Embedding.inl.trans Function.Embedding.inl) (by simp [add_assoc]) hP
    fun κ => ?_
  rw [outLaw_trans, h, sum_filter, sum_word, sum_eq_single κ]
  · exact sum_congr rfl fun κ' _ => (if_pos rfl).symm
  · exact fun x _ hx => sum_eq_zero fun y _ => if_neg hx
  · exact fun h => absurd (mem_univ _) h

/-- Two independent groups of digits. -/
theorem prod (h : KeyLaw d w p) (h' : KeyLaw d w' p') :
    KeyLaw d (w + w') fun κ : Word (K ⊕ K') q => p (fun i => κ (Sum.inl i)) * p' fun i => κ (Sum.inr i) := by
  obtain ⟨P, hP, h⟩ := h.exists_outLaw
  obtain ⟨P', hP', h'⟩ := h'.exists_outLaw
  let e : K ⊕ K' ↪ (K ⊕ Fin w) ⊕ (K' ⊕ Fin w') := Function.Embedding.inl.sumMap Function.Embedding.inl
  have hd : Disjoint (univ.map (Function.Embedding.inl : K ⊕ Fin w ↪ (K ⊕ Fin w) ⊕ (K' ⊕ Fin w')))
      (univ.map Function.Embedding.inr) := by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨x, -, rfl⟩ := mem_map.mp hy
    obtain ⟨x', -, h⟩ := mem_map.mp hy'
    cases h
  refine .of_embedding e (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    ((hP.extend Function.Embedding.inl).par hd (hP'.extend Function.Embedding.inr)).free fun κ => ?_
  rw [← h, ← h', outLaw, outLaw, outLaw, sum_filter, sum_filter, sum_filter,
    sum_word (A := K ⊕ Fin w) (B := K' ⊕ Fin w'), sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have h1 : (fun i => (Sum.elim x y : Word ((K ⊕ Fin w) ⊕ (K' ⊕ Fin w')) q) (e i)) = κ ↔
      (fun i => x (Sum.inl i)) = (fun i => κ (Sum.inl i)) ∧
        (fun i => y (Sum.inl i)) = fun i => κ (Sum.inr i) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext i
      rcases i with i | i
      · exact congrFun h1 i
      · exact congrFun h2 i
  have h2 : (extendOp Function.Embedding.inl P * extendOp Function.Embedding.inr P' :
      Op ((K ⊕ Fin w) ⊕ (K' ⊕ Fin w')) q) (Sum.elim x y) 0 = P x 0 * P' y 0 := by
    rw [← tensor_apply, elim_zero]
  rw [h2, norm_mul, mul_pow, ite_zero_mul_ite_zero]
  exact if_congr h1.symm rfl rfl

/-- **Many independent groups of digits**, in parallel. -/
theorem pi {p : ι → Word K q → ℝ} (h : ∀ i, KeyLaw d w (p i)) :
    KeyLaw d (Fintype.card ι * w) fun κ : Word (ι × K) q => ∏ i, p i fun k => κ (i, k) := by
  have key : ∀ (n : ℕ) (p : Fin n → Word K q → ℝ), (∀ i, KeyLaw d w (p i)) →
      KeyLaw d (n * w) fun κ : Word (Fin n × K) q => ∏ i, p i fun k => κ (i, k) := by
    intro n
    induction n with
    | zero =>
      refine fun p _ => (of_circuit (.one univ d) fun κ => ?_).mono le_rfl (Nat.zero_le _)
      have h1 : κ = 0 := funext fun i => i.1.elim0
      rw [h1, one_apply_eq]; simp
    | succ n ih =>
      intro p h
      let e : K ⊕ (Fin n × K) ≃ Fin (n + 1) × K :=
        (((finSuccEquiv n).prodCongr (Equiv.refl K)).trans optionProdEquiv).symm
      have h1 := ((h 0).prod (ih (fun i => p i.succ) fun i => h i.succ)).reindex e
      rw [show (n + 1) * w = w + n * w by ring]
      refine h1.congr fun κ => ?_
      rw [Fin.prod_univ_succ]
      rfl
  let e := Fintype.equivFin ι
  refine ((key _ (fun i => p (e.symm i)) fun i => h _).reindex (e.symm.prodCongr (Equiv.refl K))).congr
    fun κ => ?_
  exact Fintype.prod_equiv e.symm _ _ fun i => rfl

/-- **Computed digits.** A circuit that computes `f κ` on blank digits, with any further letters `g κ`, adds
the digits `f κ` to the key. -/
theorem compute (h : KeyLaw d w p) {f : Word K q → Word K' q} {g : Word K q → Word (Fin w') q}
    {C : Op ((K ⊕ K') ⊕ Fin w') q} (hC : FreeDepth d' C)
    (hf : ∀ κ, C *ᵥ Pi.single (Sum.elim (Sum.elim κ 0) 0) 1 =
      Pi.single (Sum.elim (Sum.elim κ (f κ)) (g κ)) 1) :
    KeyLaw (d' + d) (w + w') fun κ : Word (K ⊕ K') q =>
      if (fun i => κ (Sum.inr i)) = f (fun i => κ (Sum.inl i)) then p fun i => κ (Sum.inl i) else 0 := by
  obtain ⟨P, hP, h⟩ := h
  let j : K ⊕ Fin w ↪ ((K ⊕ K') ⊕ Fin w') ⊕ Fin w :=
    (Function.Embedding.inl.trans Function.Embedding.inl).sumMap (Function.Embedding.refl _)
  refine .of_embedding (Function.Embedding.inl.trans Function.Embedding.inl)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    ((hC.along Function.Embedding.inl).mul (hP.along j)) fun κ => ?_
  have hfill (x : Word (K ⊕ Fin w) q) : fillWord j 0 x =
      Sum.elim (Sum.elim (Sum.elim (fun i => x (Sum.inl i)) 0) 0) fun i => x (Sum.inr i) := by
    funext i
    rcases i with ((i | i) | i) | i
    · exact fillWord_apply j 0 x (Sum.inl i)
    · exact fillWord_off j 0 x fun v hv => by rcases v with v | v <;> cases hv
    · exact fillWord_off j 0 x fun v hv => by rcases v with v | v <;> cases hv
    · exact fillWord_apply j 0 x (Sum.inr i)
  have hCe (a b : Word ((K ⊕ K') ⊕ Fin w') q) (u v : Word (Fin w) q) :
      extendOp (Function.Embedding.inl : _ ↪ ((K ⊕ K') ⊕ Fin w') ⊕ Fin w) C (Sum.elim a u) (Sum.elim b v) =
        if u = v then C a b else 0 := by
    have := tensor_apply C (1 : Op (Fin w) q) a b u v
    rwa [map_one, Matrix.mul_one, one_apply, mul_ite, mul_one, mul_zero] at this
  have hC' (κ₁ : Word K q) (a : Word ((K ⊕ K') ⊕ Fin w') q) : C a (Sum.elim (Sum.elim κ₁ 0) 0) =
      if a = Sum.elim (Sum.elim κ₁ (f κ₁)) (g κ₁) then 1 else 0 := by
    have := congrFun (hf κ₁) a
    rwa [mulVec_single_one, col_apply, Pi.single_apply] at this
  -- the first column of the whole circuit
  have key (κ₁ : Word K q) (κ₂ : Word K' q) (a : Word (Fin w') q) (u : Word (Fin w) q) :
      (extendOp Function.Embedding.inl C * extendOp j P : Op (((K ⊕ K') ⊕ Fin w') ⊕ Fin w) q)
        (Sum.elim (Sum.elim (Sum.elim κ₁ κ₂) a) u) 0 =
        if κ₂ = f κ₁ ∧ a = g κ₁ then P (Sum.elim κ₁ u) 0 else 0 := by
    rw [mul_extendOp_apply_zero, sum_word, sum_eq_single κ₁, sum_eq_single u]
    · rw [hfill, hCe]
      simp only [Sum.elim_inl, Sum.elim_inr, if_true]
      change C _ (Sum.elim (Sum.elim κ₁ 0) 0) * _ = _
      rw [hC', ite_mul, one_mul, zero_mul]
      refine if_congr ⟨fun H => ⟨funext fun i => ?_, funext fun i => ?_⟩, fun H => by rw [H.1, H.2]⟩ rfl rfl
      · exact congrFun H (Sum.inl (Sum.inr i))
      · exact congrFun H (Sum.inr i)
    · intro v _ hv
      rw [hfill, hCe]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [if_neg hv.symm, zero_mul]
    · exact fun h => absurd (mem_univ _) h
    · intro κ₃ _ hκ
      refine sum_eq_zero fun v _ => ?_
      rw [hfill, hCe]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hC', if_neg fun H => hκ (funext fun i => (congrFun H (Sum.inl (Sum.inl i))).symm), ite_self,
        zero_mul]
    · exact fun h => absurd (mem_univ _) h
  rw [outLaw_trans, sum_filter, sum_word, sum_eq_single κ]
  · have h1 (a : Word (Fin w') q) : (if (fun i => (Sum.elim κ a : Word ((K ⊕ K') ⊕ Fin w') q)
        (Function.Embedding.inl i)) = κ then outLaw Function.Embedding.inl
          (extendOp Function.Embedding.inl C * extendOp j P) (Sum.elim κ a) else 0) =
        if a = g (fun i => κ (Sum.inl i)) then
        (if (fun i => κ (Sum.inr i)) = f (fun i => κ (Sum.inl i)) then p fun i => κ (Sum.inl i) else 0)
          else 0 := by
      rw [if_pos (show (fun i => (Sum.elim κ a : Word ((K ⊕ K') ⊕ Fin w') q) (Function.Embedding.inl i)) = κ
        from rfl), outLaw_inl]
      have h2 (u : Word (Fin w) q) := key (fun i => κ (Sum.inl i)) (fun i => κ (Sum.inr i)) a u
      rw [elim_eta] at h2
      simp only [h2, h]
      by_cases ha : a = g fun i => κ (Sum.inl i) <;> by_cases hb : (fun i => κ (Sum.inr i)) =
        f fun i => κ (Sum.inl i) <;> simp [ha, hb]
    rw [sum_congr rfl fun a _ => h1 a, sum_ite_eq' univ, if_pos (mem_univ _)]
  · exact fun x _ hx => sum_eq_zero fun y _ => if_neg hx
  · exact fun h => absurd (mem_univ _) h

/-- **Geometric laws.** The digits of a number `m < q ^ l` with the weights `lam ^ m` are independent. -/
theorem geometric {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (l : ℕ) : KeyLaw 1 0 fun κ : Word (Fin l) q =>
    lam ^ (∑ i, (κ i : ℕ) * q ^ (i : ℕ)) * ((1 - lam) / (1 - lam ^ q ^ l)) := by
  have hq : 0 < q := NeZero.pos q
  have hlt (i : ℕ) : lam ^ q ^ i < 1 := pow_lt_one₀ h0 h1 (pow_pos hq i).ne'
  have hpos (i : ℕ) : 0 < 1 - lam ^ q ^ i := sub_pos.mpr (hlt i)
  refine (product (K := Fin l) (p := fun i (a : Fin q) => lam ^ ((a : ℕ) * q ^ (i : ℕ)) *
    ((1 - lam ^ q ^ (i : ℕ)) / (1 - lam ^ q ^ ((i : ℕ) + 1)))) (fun i a => ?_) fun i => ?_).congr fun κ => ?_
  · exact mul_nonneg (pow_nonneg h0 _) (div_nonneg (hpos _).le (hpos _).le)
  · rw [← sum_mul, Fin.sum_univ_eq_sum_range fun a => lam ^ (a * q ^ (i : ℕ))]
    have h2 (a : ℕ) : lam ^ (a * q ^ (i : ℕ)) = (lam ^ q ^ (i : ℕ)) ^ a := by rw [← pow_mul, mul_comm]
    rw [sum_congr rfl fun a _ => h2 a, geom_sum_eq (hlt i).ne, ← pow_mul, ← pow_succ, ← neg_div_neg_eq,
      neg_sub, neg_sub, div_mul_div_cancel₀ (hpos _).ne', div_self (hpos _).ne']
  · rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    congr 1
    rw [Fin.prod_univ_eq_prod_range fun i => (1 - lam ^ q ^ i) / (1 - lam ^ q ^ (i + 1))]
    induction l with
    | zero => rw [prod_range_zero, pow_zero, pow_one, div_self (sub_pos.mpr h1).ne']
    | succ l ih => rw [prod_range_succ, ih fun i => 0, div_mul_div_cancel₀ (hpos _).ne']

/-- **Digits prepared under the condition of a flag.** The flag `a` has the law `p₀`. If `a = 1`, then the
other digits have the law `p`, and otherwise they are blank. The circuit for `p` is controlled by copies of
the flag on `n` blank helper spins. -/
theorem flagged (hq : 2 ≤ q) {p₀ : Fin q → ℝ} (h0 : ∀ a, 0 ≤ p₀ a) (h1 : ∑ a, p₀ a = 1) (h : KeyLaw d w p)
    (hn : Fintype.card K + w + 1 ≤ n) (hk : n ≤ 2 ^ k) :
    KeyLaw (d * synthDepth q 3 + 2 * (synthDepth q 2 + k) + 1) (w + n) fun κ : Word (Option K) q =>
      p₀ (κ none) * if κ none = 1 then p fun i => κ (some i)
        else if (fun i => κ (some i)) = 0 then 1 else 0 := by
  obtain ⟨P, hP, h⟩ := h
  let j : K ⊕ Fin w ↪ Option K ⊕ Fin w := Function.Embedding.some.sumMap (Function.Embedding.refl _)
  let s : Unit ↪ Option K ⊕ Fin w := ⟨fun _ => Sum.inl none, fun _ _ _ => rfl⟩
  let cond : Word (Option K ⊕ Fin w) q → Prop := fun x => x (Sum.inl none) = 1
  have hj (x) (hx : x ≠ Sum.inl none) : ∃ y, j y = x := by
    rcases x with (_ | x) | x
    · exact absurd rfl hx
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr x, rfl⟩
  have hj' (y) : j y ≠ Sum.inl none := by rcases y with y | y <;> intro h <;> cases h
  have hcond : ReadsOn {(Sum.inl none : Option K ⊕ Fin w)} cond := fun x x' hx => by
    change _ = _ ↔ _ = _
    rw [hx _ (mem_singleton_self _)]
  obtain ⟨C, hC, hC'⟩ := (hP.extend j).exists_controlled hq hcond (by
    rw [disjoint_singleton_left]
    intro hy
    obtain ⟨y, -, hy⟩ := mem_map.mp hy
    exact hj' y hy) (n := n) (k := k) (by rwa [card_map, card_univ, Fintype.card_sum, Fintype.card_fin]) hk
  rw [card_singleton] at hC
  -- the flag
  have h2 (a : Fin q) : ‖((√(p₀ a) : ℝ) : ℂ)‖ ^ 2 = p₀ a := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (h0 a)]
  obtain ⟨M, hM, hMv⟩ := exists_unitary_col (0 : Fin q) (v := fun a => ((√(p₀ a) : ℝ) : ℂ))
    (by rw [← h1]; exact sum_congr rfl fun a _ => h2 a)
  have hF : FreeDepth 1 (extendOp s (productOp fun _ : Unit => M)) :=
    (FreeDepthOn.layer (freeLayerOn_productOp fun _ => hM)).along s
  set F := extendOp s (productOp fun _ : Unit => M) with hFdef
  have htot : C * extendOp Function.Embedding.inl F * blankIn n =
      blankIn n * (controlled cond (extendOp j P) * F) := by
    have h3 : extendOp Function.Embedding.inl F * blankIn n = blankIn n * F := extendOp_mul_addWord _ 0 F
    rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, hC', Matrix.mul_assoc]
  refine .of_embedding (Function.Embedding.inl.trans Function.Embedding.inl)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) (hC.mul (hF.along Function.Embedding.inl))
    fun κ => ?_
  rw [outLaw_of_blankIn _ htot, outLaw_inl]
  -- the first column of the circuit
  have hs (x : Word Unit q) (y : Option K ⊕ Fin w) :
      fillWord s 0 x y = if y = Sum.inl none then x () else 0 := by
    split_ifs with hy
    · subst hy; exact fillWord_apply s 0 x ()
    · exact fillWord_off s 0 x fun v hv => hy hv.symm
  have key (y : Word (Option K ⊕ Fin w) q) : (controlled cond (extendOp j P) * F) y 0 =
      M (y (Sum.inl none)) 0 * if y (Sum.inl none) = 1 then P (fun v => y (j v)) 0 else
        if (fun v => y (j v)) = 0 then 1 else 0 := by
    rw [hFdef, mul_extendOp_apply_zero, sum_eq_single fun _ => y (Sum.inl none)]
    · rw [productOp_apply, Fintype.prod_unique, mul_comm]
      congr 1
      by_cases hy : y (Sum.inl none) = 1
      · rw [controlled_of_pos (P := cond) hy, if_pos hy, extendOp_apply, if_pos]
        · congr 1
          funext v
          rw [hs, if_neg (hj' v)]; rfl
        · intro x hx
          rw [hs, if_pos]
          · congr 1
            by_contra hne
            obtain ⟨v, hv⟩ := hj x fun h => hne h
            exact hx (mem_map.mpr ⟨v, mem_univ _, hv⟩)
          · by_contra hne
            obtain ⟨v, hv⟩ := hj x hne
            exact hx (mem_map.mpr ⟨v, mem_univ _, hv⟩)
      · rw [controlled_of_neg (P := cond) hy, if_neg hy, one_apply]
        refine if_congr ⟨fun H => funext fun v => ?_, fun H => funext fun x => ?_⟩ rfl rfl
        · rw [H, hs, if_neg (hj' v)]; rfl
        · rw [hs]
          split_ifs with hx
          · rw [hx]
          · obtain ⟨v, rfl⟩ := hj x hx
            exact congrFun H v
    · intro x _ hx
      have hx' : y (Sum.inl none) ≠ x () := fun h => hx (funext fun _ => h.symm)
      have hz : controlled cond (extendOp j P) y (fillWord s 0 x) = 0 := by
        have hne : y (Sum.inl none) ≠ fillWord s (0 : Word (Option K ⊕ Fin w) q) x (Sum.inl none) := by
          rwa [hs, if_pos rfl]
        by_cases hy : y (Sum.inl none) = 1
        · rw [controlled_of_pos (P := cond) hy, extendOp_apply, if_neg]
          refine fun H => hne (H _ fun hm => ?_)
          obtain ⟨v, -, hv⟩ := mem_map.mp hm
          exact hj' v hv
        · rw [controlled_of_neg (P := cond) hy]
          exact one_apply_ne fun H => hne (congrFun H _)
      rw [hz, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  have hv (g : Word (Fin w) q) : (fun v => (Sum.elim κ g : Word (Option K ⊕ Fin w) q) (j v)) =
      Sum.elim (fun i => κ (some i)) g := by
    funext v; rcases v with v | v <;> rfl
  simp only [key, hv, Sum.elim_inl, norm_mul, mul_pow, hMv, h2, ← mul_sum]
  congr 1
  split_ifs with h3 h4
  · exact h _
  · rw [h4, sum_eq_single 0]
    · rw [if_pos elim_zero]; simp
    · intro g _ hg
      rw [if_neg fun H => hg (funext fun i => congrFun H (Sum.inr i))]; simp
    · exact fun h => absurd (mem_univ _) h
  · refine (sum_eq_zero fun g _ => ?_).symm
    rw [if_neg fun H => h4 (funext fun i => congrFun H (Sum.inl i))]; simp

end KeyLaw

/-- **Averages over a key.** The key is prepared, the family is applied, and the preparation is undone. -/
theorem HasBlock.key_average {A : Word K q → Op V q} {α : ℝ} {p : Word K q → ℝ}
    (h : HasBlock d w α (GibbsDepth.choice A)) (hp : KeyLaw d' w' p) :
    HasBlock (d + 2 * d') (Fintype.card K + w' + w) α (∑ κ, (p κ : ℂ) • A κ) := by
  obtain ⟨P, hP, hp⟩ := hp
  have h1 := (h.extend ((Function.Embedding.refl V).sumMap (Function.Embedding.inl : K ↪ K ⊕ Fin w'))).select
    (extendOp_choice_mul_addWord Function.Embedding.inl A) hP hP
  rw [Fintype.card_sum, Fintype.card_fin] at h1
  have e : ∑ κ, (p κ : ℂ) • A κ = ∑ a : Word (K ⊕ Fin w') q, (star (P a 0) * P a 0) •
      A fun b => a (Function.Embedding.inl b) := by
    rw [sum_word]
    refine sum_congr rfl fun κ _ => ?_
    rw [hp, Complex.ofReal_sum, sum_smul]
    refine sum_congr rfl fun g _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [e]
  exact h1.mono (by omega) le_rfl

end KeyLaw

/-! ### Keys with slots -/

section Slots
variable {B : Type*} [Fintype B] [DecidableEq B] {q n : ℕ} [NeZero q] {d w : ℕ}

/-- The law of the flag of a slot. The flag is one, and the slot is used, with probability `lam / (1 + lam)`.
Otherwise it is zero. -/
def flagLaw (lam : ℝ) (a : Fin q) : ℝ := if a = 1 then lam / (1 + lam) else if a = 0 then 1 / (1 + lam) else 0

/-- **The law of `n` independent slots.** A slot has a flag, the digit `none`, and a record of digits `B`
with the law `p`. The flag and the record are independent, so the record of an unused slot is random. -/
def slotLaw (lam : ℝ) (p : Word B q → ℝ) (κ : Word (Fin n × Option B) q) : ℝ :=
  ∏ i, flagLaw lam (κ (i, none)) * p fun b => κ (i, some b)

/-- The record in a slot. -/
def slotRecord (κ : Word (Fin n × Option B) q) (i : Fin n) : Word B q := fun b => κ (i, some b)

/-- The used slots are the first `m` slots. -/
def UsesFirst (m : ℕ) (κ : Word (Fin n × Option B) q) : Prop :=
  ∀ i : Fin n, κ (i, none) = if (i : ℕ) < m then 1 else 0

theorem flagLaw_nonneg {lam : ℝ} (h : 0 ≤ lam) (a : Fin q) : 0 ≤ flagLaw lam a := by
  unfold flagLaw
  split_ifs <;> positivity

theorem sum_flagLaw (hq : 2 ≤ q) {lam : ℝ} (h : 0 ≤ lam) : ∑ a : Fin q, flagLaw lam a = 1 := by
  have h10 := one_ne_zero_letter hq
  have h1 (a : Fin q) : flagLaw lam a = (if a = 1 then lam / (1 + lam) else 0) +
      if a = 0 then 1 / (1 + lam) else 0 := by
    unfold flagLaw
    by_cases h2 : a = 1
    · rw [if_pos h2, if_pos h2, if_neg (by rw [h2]; exact h10), add_zero]
    · rw [if_neg h2, if_neg h2, zero_add]
  rw [sum_congr rfl fun a _ => h1 a, sum_add_distrib, sum_ite_eq' univ, sum_ite_eq' univ, if_pos (mem_univ _),
    if_pos (mem_univ _), ← add_div, add_comm, div_self (by positivity)]

/-- The key of `n` slots has the depth of one record. -/
theorem keyLaw_slotLaw (hq : 2 ≤ q) {lam : ℝ} (hlam : 0 ≤ lam) {p : Word B q → ℝ} (h : KeyLaw d w p)
    (hd : 1 ≤ d) : KeyLaw d (n * w) (slotLaw lam p : Word (Fin n × Option B) q → ℝ) := by
  have h1 : KeyLaw 1 0 fun κ : Word Unit q => ∏ i, flagLaw lam (κ i) :=
    .product (fun _ => flagLaw_nonneg hlam) fun _ => sum_flagLaw hq hlam
  have h2 := ((h1.mono hd le_rfl).prod h).reindex
    ((Equiv.sumComm Unit B).trans (Equiv.optionEquivSumPUnit B).symm)
  rw [zero_add] at h2
  have h3 := KeyLaw.pi (ι := Fin n) fun _ => h2
  rw [Fintype.card_fin] at h3
  refine h3.congr fun κ => prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_unique]
  rfl

omit [Fintype B] [DecidableEq B] in
theorem UsesFirst.unique (hq : 2 ≤ q) {m m' : ℕ} (hm : m ≤ n) (hm' : m' ≤ n) {κ : Word (Fin n × Option B) q}
    (h : UsesFirst m κ) (h' : UsesFirst m' κ) : m = m' := by
  have h10 := one_ne_zero_letter hq
  by_contra hne
  wlog hlt : m < m' generalizing m m'
  · exact this hm' hm h' h (Ne.symm hne) (by omega)
  · have h1 := h ⟨m, by omega⟩
    have h2 := h' ⟨m, by omega⟩
    rw [if_neg (lt_irrefl m)] at h1
    rw [if_pos hlt, h1] at h2
    exact h10 h2.symm

/-- **The average over the slots is a sum over lists of records.** Let `W κ = F (r₁, …, r_m)` if the used
slots are the first `m` ones and contain the records `r₁, …, r_m`, and `W κ = 0` if the used slots are not an
initial segment. Then the average of `W` is the sum of `lam ^ m ∏ p (r i) F (r₁, …, r_m)` over all lists of at
most `n` records, divided by `(1 + lam) ^ n`. -/
theorem sum_slotLaw {E : Type*} [AddCommGroup E] [Module ℝ E] (hq : 2 ≤ q) (lam : ℝ) {p : Word B q → ℝ}
    (hp : ∑ r, p r = 1) {W : Word (Fin n × Option B) q → E} {F : List (Word B q) → E}
    (h1 : ∀ m ≤ n, ∀ κ, UsesFirst m κ → W κ = F ((List.ofFn (slotRecord κ)).take m))
    (h2 : ∀ κ, (∀ i, κ (i, none) = 0 ∨ κ (i, none) = 1) → (∀ m ≤ n, ¬ UsesFirst m κ) → W κ = 0) :
    ∑ κ, slotLaw lam p κ • W κ = ((1 + lam) ^ n)⁻¹ • ∑ m ∈ range (n + 1), lam ^ m •
      ∑ r : Fin m → Word B q, (∏ j, p (r j)) • F (List.ofFn r) := by
  classical
  have h10 := one_ne_zero_letter hq
  -- the number of used slots
  have e1 (κ : Word (Fin n × Option B) q) : slotLaw lam p κ • W κ = ∑ m ∈ range (n + 1),
      if UsesFirst m κ then slotLaw lam p κ • F ((List.ofFn (slotRecord κ)).take m) else 0 := by
    by_cases h : ∃ m ≤ n, UsesFirst m κ
    · obtain ⟨m, hm, h⟩ := h
      rw [sum_eq_single m, if_pos h, h1 m hm κ h]
      · intro m' hm' hne
        exact if_neg fun h' => hne (h'.unique hq (Nat.lt_succ_iff.mp (mem_range.mp hm')) hm h)
      · exact fun h' => absurd (mem_range.mpr (Nat.lt_succ_of_le hm)) h'
    · push Not at h
      rw [sum_eq_zero fun m hm => if_neg (h m (Nat.lt_succ_iff.mp (mem_range.mp hm)))]
      by_cases h' : ∀ i, κ (i, none) = 0 ∨ κ (i, none) = 1
      · rw [h2 κ h' h, smul_zero]
      · push Not at h'
        obtain ⟨i, hi, hi'⟩ := h'
        have : slotLaw lam p κ = 0 := prod_eq_zero (mem_univ i) (by
          rw [flagLaw, if_neg hi', if_neg hi, zero_mul])
        rw [this, zero_smul]
  rw [sum_congr rfl fun κ _ => e1 κ, sum_comm, smul_sum]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hm))
  clear h1 h2 e1 hm
  -- flags and records
  let e : (Fin (m + k) → Fin q) × (Fin (m + k) → Word B q) ≃ Word (Fin (m + k) × Option B) q :=
    { toFun := fun x i => i.2.elim (x.1 i.1) (x.2 i.1)
      invFun := fun κ => (fun i => κ (i, none), fun i b => κ (i, some b))
      left_inv := fun x => rfl
      right_inv := fun κ => funext fun i => by obtain ⟨i, _ | b⟩ := i <;> rfl }
  let a₀ : Fin (m + k) → Fin q := fun i => if (i : ℕ) < m then 1 else 0
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_eq_single a₀]
  · have h3 : ∏ i, flagLaw lam (a₀ i) = ((1 + lam) ^ (m + k))⁻¹ * lam ^ m := by
      rw [Fin.prod_univ_add]
      have h4 (i : Fin m) : flagLaw lam (a₀ (Fin.castAdd k i)) = lam / (1 + lam) := by
        simp [a₀, flagLaw]
      have h5 (i : Fin k) : flagLaw lam (a₀ (Fin.natAdd m i)) = 1 / (1 + lam) := by
        simp [a₀, flagLaw, h10.symm]
      rw [prod_congr rfl fun i _ => h4 i, prod_congr rfl fun i _ => h5 i, prod_const, prod_const, card_univ,
        card_univ, Fintype.card_fin, Fintype.card_fin, div_pow, div_pow, one_pow, pow_add, mul_inv]
      ring
    have h6 (r : Fin (m + k) → Word B q) : (if UsesFirst m (e (a₀, r)) then slotLaw lam p (e (a₀, r)) •
        F ((List.ofFn (slotRecord (e (a₀, r)))).take m) else 0) =
          (((1 + lam) ^ (m + k))⁻¹ * lam ^ m) • ((∏ i, p (r i)) • F ((List.ofFn r).take m)) := by
      rw [if_pos (show UsesFirst m (e (a₀, r)) from fun i => rfl), ← h3, smul_smul, ← prod_mul_distrib]
      rfl
    rw [sum_congr rfl fun r _ => h6 r, ← smul_sum, smul_smul]
    congr 1
    rw [← (Fin.appendEquiv m k).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    have h7 (r' : Fin k → Word B q) : (∏ i, p (Fin.appendEquiv m k (r, r') i)) •
        F ((List.ofFn (Fin.appendEquiv m k (r, r'))).take m) =
          (∏ i, p (r' i)) • ((∏ i, p (r i)) • F (List.ofFn r)) := by
      rw [show Fin.appendEquiv m k (r, r') = Fin.append r r' from rfl, List.ofFn_fin_append,
        List.take_left' (List.length_ofFn), Fin.prod_univ_add, smul_smul, mul_comm]
      simp
    rw [sum_congr rfl fun r' _ => h7 r', ← sum_smul]
    have h8 : ∑ r' : Fin k → Word B q, ∏ i, p (r' i) = 1 := by
      have := (prod_univ_sum (fun _ : Fin k => (univ : Finset (Word B q))) fun _ r => p r).symm
      rw [Fintype.piFinset_univ] at this
      rw [this, hp, prod_const_one]
    rw [h8, one_smul]
  · intro a _ ha
    refine sum_eq_zero fun r _ => if_neg fun h => ha (funext fun i => h i)
  · exact fun h => absurd (mem_univ _) h

end Slots

end GibbsDepth
