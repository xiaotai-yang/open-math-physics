import GibbsDepth.Twirl
import GibbsDepth.BlockRegisters

/-!
# Label cuts (step E3 of the executor)

An operator `W` on a finite set `V` of spins is a combination of the Weyl operators,
`W = ∑_P c_P(W) P` with `c_P(W) = tr(P† W) / q^|V|`, `|c_P(W)| ≤ ‖W‖`, and
`c_P(W) = ⟨Φ| (P† W ⊗ 1) |Φ⟩` for the maximally entangled vector `Φ` on two copies of `V`.
So the coefficient is a number that a private circuit computes, and the data only sees the
Weyl operator `P`.

* `Label V q`: a shift and a clock frequency at every spin. `weylAll_mul`: products of Weyl
  operators are Weyl operators up to the phase `ω ^ weylPhase w w'`, both computed letterwise.
  `heisOp`, `heisMul`, `heisProd`: labels with a phase digit form a monoid (the Heisenberg group),
  so the label and the phase of a product of many Weyl operators are computed by a tree.
* `weylAll_eq_prod_cells`: a Weyl operator is the product of its restrictions to the cells of a
  partition.
* `labelCoeff`, `sum_labelCoeff_smul`, `norm_labelCoeff_le`, `labelCoeff_eq_bell`.
* `list_prod_eq_sum_labels`: `W₀ ⋯ W_{m-1} = ∑_{P} (∏ c_{P_i}(W_i)) • ω^φ(P) weyl(∑ P_i)`.
* Blocks. `HasBlock.weylFamily`, `HasBlock.heisFamily`: the Weyl operators chosen by a label
  register are circuits of depth two and three. `HasFamily.labelCoeff`: the coefficients of a
  family with a block are a family of numbers with a block on private spins.
  `HasFamily.label_cut`, `HasFamily.prod_label_cut`: the product `W₀ ⋯ W_{m-1}` is `q^{2 m |V|}`
  times the uniform average over the labels of [the numbers `c_{P_i}(W_i)`, computed in parallel
  on private spins] times [one Weyl operator with a phase on the data].
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

/-! ### Labels and products of Weyl operators -/

namespace LabelCut
variable {q : ℕ}

theorem clockRoot_pow_q [NeZero q] : clockRoot q ^ q = 1 :=
  (Complex.isPrimitiveRoot_exp q (NeZero.ne q)).pow_eq_one

/-- Powers of `ω` only depend on the exponent mod `q`. -/
theorem clockRoot_pow_eq [NeZero q] {a b : ℕ} (h : a ≡ b [MOD q]) : clockRoot q ^ a = clockRoot q ^ b := by
  rw [← Nat.mod_add_div a q, ← Nat.mod_add_div b q, pow_add, pow_add, pow_mul, pow_mul, clockRoot_pow_q,
    one_pow, one_pow, h]

theorem val_add_modEq (a b : Fin q) : ((a + b : Fin q) : ℕ) ≡ (a : ℕ) + b [MOD q] := by
  rw [Fin.val_add]; exact Nat.mod_modEq _ _

theorem val_mul_modEq (a b : Fin q) : ((a * b : Fin q) : ℕ) ≡ (a : ℕ) * b [MOD q] := by
  rw [Fin.val_mul]; exact Nat.mod_modEq _ _

theorem val_sum_modEq [NeZero q] {ι : Type*} (s : Finset ι) (f : ι → Fin q) :
    ((∑ i ∈ s, f i : Fin q) : ℕ) ≡ ∑ i ∈ s, (f i : ℕ) [MOD q] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (val_add_modEq _ _).trans (Nat.ModEq.add_left _ ih)

/-- Products of sums in a noncommutative semiring: one term for every choice of summands. -/
theorem list_ofFn_prod_sum {R α : Type*} [Semiring R] [Fintype α] :
    ∀ {m : ℕ} (f : Fin m → α → R),
      (List.ofFn fun i => ∑ a, f i a).prod = ∑ g : Fin m → α, (List.ofFn fun i => f i (g i)).prod
  | 0, f => by simp
  | m + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, list_ofFn_prod_sum, Finset.sum_mul_sum,
      ← (Fin.consEquiv fun _ : Fin (m + 1) => α).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun g _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ]

/-- Scalars come out of a product. -/
theorem list_ofFn_prod_smul {R : Type*} [Ring R] [Algebra ℂ R] :
    ∀ {m : ℕ} (c : Fin m → ℂ) (M : Fin m → R),
      (List.ofFn fun i => c i • M i).prod = (∏ i, c i) • (List.ofFn M).prod
  | 0, c, M => by simp
  | m + 1, c, M => by
    rw [List.ofFn_succ, List.prod_cons, list_ofFn_prod_smul, smul_mul_smul_comm, Fin.prod_univ_succ,
      List.ofFn_succ, List.prod_cons]

end LabelCut

open LabelCut

/-- A label: a shift and a clock frequency at every spin. -/
abbrev Label (V : Type*) (q : ℕ) := V → Fin q × Fin q

section Labels
variable {V : Type*} [Fintype V] {q : ℕ} [NeZero q]

/-- The exponent of the phase of a product of two Weyl operators: `∑_x b_x a'_x mod q`. -/
def weylPhase (w w' : Label V q) : Fin q := ∑ x, (w x).2 * (w' x).1

/-- Product of two one-site Weyl operators. -/
theorem siteWeyl_mul (p p' : Fin q × Fin q) :
    siteWeyl p * siteWeyl p' = clockRoot q ^ ((p.2 * p'.1 : Fin q) : ℕ) • siteWeyl (p + p') := by
  ext k l
  rw [mul_apply, Finset.sum_eq_single (l + p'.1)]
  · simp only [siteWeyl_apply, Matrix.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, ↓reduceIte]
    by_cases hk : k = l + p'.1 + p.1
    · rw [if_pos hk, if_pos (show k = l + (p.1 + p'.1) by rw [hk, add_assoc, add_comm p'.1]),
        ← pow_add, ← pow_add]
      apply clockRoot_pow_eq
      have h1 := val_add_modEq l p'.1
      have h2 := val_mul_modEq p.2 p'.1
      have h3 := val_add_modEq p.2 p'.2
      calc (p.2 : ℕ) * ((l + p'.1 : Fin q) : ℕ) + (p'.2 : ℕ) * l
          ≡ (p.2 : ℕ) * ((l : ℕ) + p'.1) + (p'.2 : ℕ) * l [MOD q] := (h1.mul_left _).add_right _
        _ = (p.2 : ℕ) * p'.1 + ((p.2 : ℕ) + p'.2) * l := by ring
        _ ≡ ((p.2 * p'.1 : Fin q) : ℕ) + ((p.2 + p'.2 : Fin q) : ℕ) * l [MOD q] :=
          h2.symm.add (h3.symm.mul_right _)
    · rw [if_neg hk, if_neg (show ¬ k = l + (p.1 + p'.1) by rwa [← add_assoc, add_right_comm]),
        zero_mul, mul_zero]
  · intro j _ hj
    rw [siteWeyl_apply p' j l, if_neg hj, mul_zero]
  · simp

theorem siteWeyl_zero : siteWeyl (0 : Fin q × Fin q) = 1 := by
  ext k l
  rw [siteWeyl_apply, one_apply]
  simp

/-- Scalars at the sites come out of a tensor product. -/
theorem productOp_smul [DecidableEq V] (c : V → ℂ) (M : V → Matrix (Fin q) (Fin q) ℂ) :
    productOp (fun x => c x • M x) = (∏ x, c x) • productOp M := by
  ext i j
  simp only [productOp_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]

/-- A tensor product with the identity off `Z` is supported on `Z`. -/
theorem supportedOn_productOp {Z : Finset V} {M : V → Matrix (Fin q) (Fin q) ℂ} (h : ∀ x, x ∉ Z → M x = 1) :
    SupportedOn Z (productOp M) := by
  constructor
  · intro i j hij
    obtain ⟨x, hx, hne⟩ : ∃ x, x ∉ Z ∧ i x ≠ j x := by
      by_contra hc
      push_neg at hc
      exact hij hc
    rw [productOp_apply]
    exact prod_eq_zero (mem_univ x) (by rw [h x hx, one_apply, if_neg hne])
  · intro i j i' j' h1 h2 h3 h4
    rw [productOp_apply, productOp_apply]
    refine prod_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Z
    · rw [h3 x hx, h4 x hx]
    · rw [h x hx, one_apply, one_apply, h1 x hx, h2 x hx]
      simp

variable [DecidableEq V]

theorem weylAll_zero : weylAll (0 : Label V q) = 1 := by
  rw [weylAll, show (fun x => siteWeyl ((0 : Label V q) x)) = fun _ => 1 from funext fun _ => siteWeyl_zero,
    productOp_one]

/-- **Products of Weyl operators**: the labels add, and the phase is `ω ^ ∑_x b_x a'_x`. -/
theorem weylAll_mul (w w' : Label V q) :
    weylAll w * weylAll w' = clockRoot q ^ (weylPhase w w' : ℕ) • weylAll (w + w') := by
  rw [weylAll, weylAll, productOp_mul]
  simp only [siteWeyl_mul]
  rw [productOp_smul, weylAll, prod_pow_eq_pow_sum]
  congr 1
  exact clockRoot_pow_eq (val_sum_modEq _ _).symm

theorem weylPhase_add_left (w₁ w₂ w' : Label V q) :
    weylPhase (w₁ + w₂) w' = weylPhase w₁ w' + weylPhase w₂ w' := by
  simp only [weylPhase, Pi.add_apply, Prod.snd_add, add_mul, sum_add_distrib]

theorem weylPhase_add_right (w w₁ w₂ : Label V q) :
    weylPhase w (w₁ + w₂) = weylPhase w w₁ + weylPhase w w₂ := by
  simp only [weylPhase, Pi.add_apply, Prod.fst_add, mul_add, sum_add_distrib]

theorem weylPhase_zero_left (w : Label V q) : weylPhase 0 w = 0 := by
  simp [weylPhase]

/-- A Weyl operator with a phase digit. -/
def heisOp (x : Label V q × Fin q) : Op V q := clockRoot q ^ (x.2 : ℕ) • weylAll x.1

/-- The product of labels with phases (the Heisenberg group). -/
def heisMul (x y : Label V q × Fin q) : Label V q × Fin q :=
  (x.1 + y.1, x.2 + y.2 + weylPhase x.1 y.1)

theorem heisOp_mul (x y : Label V q × Fin q) : heisOp x * heisOp y = heisOp (heisMul x y) := by
  rw [heisOp, heisOp, heisOp, heisMul, smul_mul_smul_comm, weylAll_mul, smul_smul, ← pow_add, ← pow_add]
  congr 1
  refine clockRoot_pow_eq ?_
  exact (((val_add_modEq _ _).trans ((val_add_modEq _ _).add_right _))).symm

theorem heisMul_assoc (x y z : Label V q × Fin q) :
    heisMul (heisMul x y) z = heisMul x (heisMul y z) := by
  refine Prod.ext (add_assoc _ _ _) ?_
  simp only [heisMul, weylPhase_add_left, weylPhase_add_right]
  abel

theorem heisMul_zero_left (y : Label V q × Fin q) : heisMul (0, 0) y = y := by
  simp [heisMul, weylPhase_zero_left]

/-- The label with phase of the product of a list. -/
def heisProd (l : List (Label V q × Fin q)) : Label V q × Fin q := l.foldr heisMul (0, 0)

/-- The tree recursion for the label and the phase of a product. -/
theorem heisProd_append (l₁ l₂ : List (Label V q × Fin q)) :
    heisProd (l₁ ++ l₂) = heisMul (heisProd l₁) (heisProd l₂) := by
  induction l₁ with
  | nil => exact (heisMul_zero_left _).symm
  | cons a l ih =>
    change heisMul a (heisProd (l ++ l₂)) = heisMul (heisMul a (heisProd l)) (heisProd l₂)
    rw [ih, heisMul_assoc]

theorem list_prod_heisOp (l : List (Label V q × Fin q)) : (l.map heisOp).prod = heisOp (heisProd l) := by
  induction l with
  | nil =>
    change (1 : Op V q) = clockRoot q ^ ((0 : Fin q) : ℕ) • weylAll (0 : Label V q)
    rw [weylAll_zero, Fin.val_zero, pow_zero, one_smul]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, heisOp_mul]
    rfl

theorem heisProd_fst (l : List (Label V q × Fin q)) : (heisProd l).1 = (l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (heisMul a (heisProd l)).1 = _
    rw [List.map_cons, List.sum_cons, ← ih]
    rfl

/-! ### Cells -/

/-- Labels with disjoint supports: the Weyl operators commute and their product has no phase. -/
theorem weylAll_add_of_disjoint {w w' : Label V q} (h : ∀ x, w x = 0 ∨ w' x = 0) :
    weylAll (w + w') = weylAll w * weylAll w' := by
  have h0 : weylPhase w w' = 0 := sum_eq_zero fun x _ => by
    rcases h x with h1 | h1 <;> simp [h1]
  rw [weylAll_mul, h0, Fin.val_zero, pow_zero, one_smul]

/-- A label that vanishes off `Z` gives an operator on `Z`. -/
theorem supportedOn_weylAll {Z : Finset V} {w : Label V q} (h : ∀ x, x ∉ Z → w x = 0) :
    SupportedOn Z (weylAll w) :=
  supportedOn_productOp fun x hx => by rw [h x hx, siteWeyl_zero]

/-- **Cells.** A Weyl operator is the product of its restrictions to the cells of a partition. -/
theorem weylAll_eq_prod_cells {ι : Type*} [DecidableEq ι] (cell : V → ι) (s : List ι) (hs : s.Nodup)
    (hc : ∀ x, cell x ∈ s) (w : Label V q) :
    weylAll w = (s.map fun c => weylAll fun x => if cell x = c then w x else 0).prod := by
  have key : ∀ s : List ι, s.Nodup →
      weylAll (fun x => if cell x ∈ s then w x else 0) =
        (s.map fun c => weylAll fun x => if cell x = c then w x else 0).prod := by
    intro s hs
    induction s with
    | nil =>
      simp only [List.not_mem_nil, if_false, List.map_nil, List.prod_nil]
      exact weylAll_zero
    | cons c s ih =>
      obtain ⟨hc, hs'⟩ := List.nodup_cons.mp hs
      rw [List.map_cons, List.prod_cons, ← ih hs', ← weylAll_add_of_disjoint]
      · congr 1
        funext x
        by_cases h1 : cell x = c
        · simp [h1, hc]
        · simp [h1]
      · intro x
        by_cases h1 : cell x = c
        · right
          have h2 : cell x ∉ s := h1 ▸ hc
          simp [h2]
        · left
          simp [h1]
  rw [← key s hs]
  congr 1
  funext x
  rw [if_pos (hc x)]

/-! ### Coefficients -/

/-- The coefficient of `weylAll w` in the Weyl expansion of `A`: `c_w(A) = tr(P_w† A) / q^|V|`. -/
def labelCoeff (A : Op V q) (w : Label V q) : ℂ :=
  ((q : ℂ) ^ Fintype.card V)⁻¹ * trace ((weylAll w)ᴴ * A)

/-- **The Weyl expansion.** -/
theorem sum_labelCoeff_smul (A : Op V q) : ∑ w, labelCoeff A w • weylAll w = A := by
  have hq : ((q : ℂ) ^ Fintype.card V) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  simp only [labelCoeff, SemigroupAction.mul_smul]
  rw [← Finset.smul_sum, sum_trace_smul_weylAll, inv_smul_smul₀ hq]

theorem norm_labelCoeff_le (A : Op V q) (w : Label V q) : ‖labelCoeff A w‖ ≤ ‖A‖ :=
  (norm_normalized_trace_le _).trans_eq
    (CStarRing.norm_mem_unitary_mul A (Unitary.star_mem (weylAll_mem_unitary w)))

/-- The coefficient of the identity at the zero label is one. -/
theorem labelCoeff_one_zero : labelCoeff (1 : Op V q) 0 = 1 := by
  have hq : ((q : ℂ) ^ Fintype.card V) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [labelCoeff, weylAll_zero, conjTranspose_one, Matrix.one_mul, trace_one, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, inv_mul_cancel₀ hq]

/-- The maximally entangled vector on two copies of `V`. -/
def bellVec (V : Type*) [Fintype V] (q : ℕ) : Word (V ⊕ V) q → ℂ := fun i =>
  if (fun x => i (.inl x)) = (fun x => i (.inr x)) then ((Real.sqrt q ^ Fintype.card V : ℝ) : ℂ)⁻¹ else 0

/-- **The coefficient as a matrix element**: `c_w(A) = ⟨Φ| (P_w† A ⊗ 1) |Φ⟩`. -/
theorem labelCoeff_eq_bell (A : Op V q) (w : Label V q) :
    labelCoeff A w = star (bellVec V q) ⬝ᵥ
      (extendOp Function.Embedding.inl ((weylAll w)ᴴ * A) *ᵥ bellVec V q) := by
  set M := (weylAll w)ᴴ * A
  set c : ℂ := ((Real.sqrt q ^ Fintype.card V : ℝ) : ℂ)⁻¹ with hc
  have hc2 : star c * c = ((q : ℂ) ^ Fintype.card V)⁻¹ := by
    rw [hc, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, ← mul_pow,
      Real.mul_self_sqrt (Nat.cast_nonneg q)]
    push_cast; rfl
  have hΦ (a a' : Word V q) : bellVec V q (Sum.elim a a') = if a = a' then c else 0 := rfl
  have hE (a a' b b' : Word V q) :
      extendOp Function.Embedding.inl M (Sum.elim a a') (Sum.elim b b') = if a' = b' then M a b else 0 := by
    rw [extendOp_apply]
    refine if_congr ⟨fun h => funext fun x => h (.inr x) (by simp), fun h y hy => ?_⟩ rfl rfl
    rcases y with y | y
    · exact absurd (mem_map_of_mem _ (mem_univ y)) hy
    · exact congrFun h y
  have hsum (f : Word (V ⊕ V) q → ℂ) :
      ∑ i, f i = ∑ a : Word V q, ∑ a' : Word V q, f (Sum.elim a a') := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V V (Fin q)) _ _ fun x => by
      congr 1; exact ((Equiv.sumArrowEquivProdArrow V V (Fin q)).symm_apply_apply x).symm
  simp only [dotProduct, mulVec, Pi.star_apply]
  rw [hsum]
  simp only [hsum, hΦ, hE, apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_eq,
    sum_ite_eq', mem_univ, if_true]
  rw [labelCoeff, trace, ← hc2, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [diag_apply]
  ring

/-- **The product formula.** A product of operators is a combination of single Weyl operators with
phases; the coefficient is the product of the coefficients of the factors. -/
theorem list_prod_eq_sum_labels {m : ℕ} (W : Fin m → Op V q) :
    (List.ofFn W).prod = ∑ P : Fin m → Label V q,
      (∏ i, labelCoeff (W i) (P i)) • heisOp (heisProd (List.ofFn fun i => (P i, 0))) := by
  have h1 : (List.ofFn W).prod = (List.ofFn fun i => ∑ P, labelCoeff (W i) P • weylAll P).prod := by
    congr 1
    exact List.ofFn_inj.mpr (funext fun i => (sum_labelCoeff_smul (W i)).symm)
  rw [h1, list_ofFn_prod_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [list_ofFn_prod_smul, ← list_prod_heisOp, List.map_ofFn]
  congr 2
  exact List.ofFn_inj.mpr (funext fun i => by
    simp only [Function.comp_apply, heisOp, Fin.val_zero, pow_zero, one_smul])

end Labels

/-! ### Blocks -/

namespace LabelCut
variable {q : ℕ} [NeZero q]

/-- Two different spins as an embedding of `Fin 2`. -/
def pair {W : Type*} (u v : W) (h : u ≠ v) : Fin 2 ↪ W :=
  ⟨![u, v], fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at hij; exact absurd hij h) |
      (simp at hij; exact absurd hij.symm h)⟩

theorem pair_zero {W : Type*} (u v : W) (h : u ≠ v) : pair u v h 0 = u := rfl
theorem pair_one {W : Type*} (u v : W) (h : u ≠ v) : pair u v h 1 = v := rfl

theorem range_pair {W : Type*} [DecidableEq W] (u v : W) (h : u ≠ v) :
    (univ : Finset (Fin 2)).map (pair u v h) = {u, v} := by
  ext y
  simp only [mem_map, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- An operator along an injection of a diagonal operator is diagonal. -/
theorem extendOp_diagonal (e : V ↪ W) (c : Word V q → ℂ) :
    extendOp e (diagonal c) = diagonal fun i : Word W q => c fun v => i (e v) := by
  ext i j
  rw [extendOp_apply, diagonal_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos (show AgreeOff (univ.map e) i i from fun _ _ => rfl), if_pos rfl, if_pos rfl]
  · rw [if_neg hij]
    split_ifs with h1 h2
    · refine absurd (funext fun y => ?_) hij
      by_cases hy : y ∈ univ.map e
      · obtain ⟨v, -, rfl⟩ := mem_map.mp hy
        exact congrFun h2 v
      · exact h1 y hy
    · rfl
    · rfl

/-- Products of diagonal operators. -/
theorem list_prod_diagonal {ι R : Type*} [Fintype R] [DecidableEq R] (l : List ι) (g : ι → Word R q → ℂ) :
    (l.map fun a => diagonal (g a)).prod = diagonal fun i => (l.map fun a => g a i).prod := by
  induction l with
  | nil => simp [diagonal_one]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, diagonal_mul_diagonal]
    simp only [List.map_cons, List.prod_cons]

/-- Numbers chosen by a register, as a family on any spins. -/
theorem choice_smul_one {R X : Type*} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]
    (c : Word R q → ℂ) :
    GibbsDepth.choice (fun r => c r • (1 : Op X q)) = extendOp Function.Embedding.inr (diagonal c) := by
  refine (choice_ext fun v v' b b' => ?_).symm
  rw [extendOp_diagonal, diagonal_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases hb : b = b'
  · subst hb
    by_cases hv : v = v'
    · subst hv; simp
    · rw [if_neg (fun h => hv (BlockRegisters.elim_injective_iff.mp h).1), if_pos rfl, if_neg hv, mul_zero]
  · rw [if_neg (fun h => hb (BlockRegisters.elim_injective_iff.mp h).2), if_neg hb]

theorem diagonal_mem_unitary {R : Type*} [Fintype R] [DecidableEq R] {c : Word R q → ℂ}
    (hc : ∀ i, ‖c i‖ = 1) : diagonal c ∈ unitary (Op R q) := by
  refine mem_unitaryGroup_iff.mpr ?_
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj', hc i]
  simp

/-- A diagonal operator on two spins is one gate. -/
theorem freeDepthOn_diagonal_pair {u v : W} (h : u ≠ v) {c : Word (Fin 2) q → ℂ} (hc : ∀ i, ‖c i‖ = 1) :
    FreeDepthOn {u, v} 1 (extendOp (pair u v h) (diagonal c)) := by
  have h1 := FreeDepthOn.gate (Z := (univ : Finset (Fin 2)).map (pair u v h))
    (U := extendOp (pair u v h) (diagonal c))
    (by rw [card_map, card_univ, Fintype.card_fin])
    (supportedOn_extendOp _ (SupportedOn.univ _)) (extendOp_unitary _ (diagonal_mem_unitary hc))
  rwa [range_pair] at h1

end LabelCut

open LabelCut

section Blocks
variable {V K X : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype X]
  [DecidableEq X] {q : ℕ} [NeZero q] {d w : ℕ} {α : ℝ}

/-- The label stored on two digits per spin: the shift on `inl`, the clock frequency on `inr`. -/
def toLabel (x : Word (V ⊕ V) q) : Label V q := fun v => (x (.inl v), x (.inr v))

/-- The label register and the labels. -/
def labelEquiv : Word (V ⊕ V) q ≃ Label V q where
  toFun := toLabel
  invFun w := Sum.elim (fun v => (w v).1) fun v => (w v).2
  left_inv x := by funext y; rcases y with y | y <;> rfl
  right_inv w := rfl

theorem toLabel_bijective : Function.Bijective (toLabel : Word (V ⊕ V) q → Label V q) :=
  (labelEquiv (V := V) (q := q)).bijective

/-- **Weyl operators chosen by a label register** are a circuit of depth two: a controlled shift and
a controlled clock at every spin. -/
theorem HasBlock.weylFamily :
    HasBlock 2 0 1 (GibbsDepth.choice fun x : Word (V ⊕ V) q => weylAll (toLabel x)) := by
  classical
  -- the spins: data `inl v`, shift label `inr (inl v)`, clock label `inr (inr v)`
  let T : Finset (V ⊕ (V ⊕ V)) := univ.map Function.Embedding.inl
  let p : V ⊕ (V ⊕ V) → V ⊕ (V ⊕ V) := Sum.elim (fun v => .inr (.inl v)) Sum.inr
  have hT : ∀ s ∈ T, p s ∉ T := by
    intro s hs hps
    obtain ⟨v, -, rfl⟩ := mem_map.mp hs
    obtain ⟨v', -, h⟩ := mem_map.mp hps
    cases h
  have hp : Set.InjOn p T := by
    intro s hs s' hs' h
    obtain ⟨v, -, rfl⟩ := mem_map.mp hs
    obtain ⟨v', -, rfl⟩ := mem_map.mp hs'
    simpa [p] using h
  have hS := (FreeDepthOn.layer (freeLayerOn_shear (q := q) hp hT)).free
  -- the controlled clocks
  have hne (v : V) : (Sum.inl v : V ⊕ (V ⊕ V)) ≠ .inr (.inr v) := Sum.inl_ne_inr
  let g : Word (Fin 2) q → ℂ := fun a => clockRoot q ^ ((a 1 : ℕ) * (a 0 : ℕ))
  have hg : ∀ a, ‖g a‖ = 1 := fun a => by rw [norm_pow, norm_clockRoot, one_pow]
  have hD := FreeDepthOn.parallel_map (Λ := univ) (l := (univ : Finset V).toList)
    (R := fun v => {Sum.inl v, .inr (.inr v)}) (F := fun v => extendOp (pair _ _ (hne v)) (diagonal g))
    (by
      refine (nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => ?_
      rw [Finset.disjoint_left]
      intro y hy hy'
      simp only [mem_insert, mem_singleton] at hy hy'
      rcases hy with rfl | rfl <;> rcases hy' with h | h <;> simp_all)
    (fun _ _ => subset_univ _) (fun v _ => freeDepthOn_diagonal_pair (hne v) hg)
  have e : GibbsDepth.choice (fun x : Word (V ⊕ V) q => weylAll (toLabel x)) =
      wordOp (shear T fun w s => w (p s)) *
        ((univ : Finset V).toList.map fun v => extendOp (pair _ _ (hne v)) (diagonal g)).prod := by
    simp only [extendOp_diagonal, list_prod_diagonal]
    refine (choice_ext fun v v' r r' => ?_).symm
    rw [mul_diagonal, wordOp_apply, prod_map_toList]
    have hsh : shear T (fun w s => w (p s)) (Sum.elim v' r') =
        Sum.elim (fun x => v' x + r' (.inl x)) r' := by
      funext y
      rcases y with y | y
      · have hy : (Sum.inl y : V ⊕ (V ⊕ V)) ∈ T := mem_map_of_mem _ (mem_univ y)
        rw [shear_of_mem hy, zeroOn_of_notMem (hT _ hy)]
        rfl
      · rw [shear_of_notMem (fun h => by obtain ⟨v, -, h⟩ := mem_map.mp h; cases h)]
        rfl
    rw [hsh]
    simp only [weylAll, productOp_apply, siteWeyl_apply, toLabel]
    by_cases hr : r = r'
    · subst hr
      rw [if_pos rfl, Fintype.prod_ite_zero]
      by_cases hv : ∀ x, v x = v' x + r (.inl x)
      · rw [if_pos (by rw [show v = fun x => v' x + r (.inl x) from funext hv]), if_pos hv, one_mul]
        rfl
      · rw [if_neg hv, if_neg (fun h => hv fun x => congrFun (BlockRegisters.elim_injective_iff.mp h).1 x),
          zero_mul]
    · rw [if_neg hr, if_neg (fun h => hr (BlockRegisters.elim_injective_iff.mp h).2), zero_mul]
  rw [e]
  exact HasBlock.of_circuit (hS.mul hD.free)

/-- **Weyl operators with a phase digit** chosen by a register: depth three. -/
theorem HasBlock.heisFamily :
    HasBlock 3 0 1 (GibbsDepth.choice fun x : Word ((V ⊕ V) ⊕ Unit) q =>
      heisOp (toLabel fun y => x (.inl y), x (.inr ()))) := by
  -- the phase: one gate on the phase digit
  let f : Fin 1 ↪ (V ⊕ V) ⊕ Unit := ⟨fun _ => .inr (), fun i j _ => Subsingleton.elim i j⟩
  let g : Word (Fin 1) q → ℂ := fun a => clockRoot q ^ (a 0 : ℕ)
  have hg : ∀ a, ‖g a‖ = 1 := fun a => by rw [norm_pow, norm_clockRoot, one_pow]
  have h1 : FreeDepthOn ((univ : Finset (Fin 1)).map f) 1 (extendOp f (diagonal g)) :=
    FreeDepthOn.gate (by rw [card_map, card_univ, Fintype.card_fin]; omega)
      (supportedOn_extendOp _ (SupportedOn.univ _)) (extendOp_unitary _ (diagonal_mem_unitary hg))
  have h2 : HasBlock 1 0 1 (GibbsDepth.choice fun x : Word ((V ⊕ V) ⊕ Unit) q =>
      clockRoot q ^ (x (.inr ()) : ℕ) • (1 : Op V q)) := by
    rw [choice_smul_one, extendOp_diagonal]
    have := (HasBlock.of_circuit h1.free).extend
      (Function.Embedding.inr : (V ⊕ V) ⊕ Unit ↪ V ⊕ ((V ⊕ V) ⊕ Unit))
    rwa [extendOp_diagonal, extendOp_diagonal] at this
  have h3 := (HasBlock.weylFamily (V := V) (q := q)).hasFamily.reindex
    (Function.Embedding.inl : V ⊕ V ↪ (V ⊕ V) ⊕ Unit)
  have h4 := (h2.hasFamily.mul h3)
  refine hasFamily_zero_iff.mp (h4.of_eq le_rfl le_rfl (by ring) (by norm_num) fun x => ?_)
  rw [heisOp, smul_mul_assoc, Matrix.one_mul]
  rfl

/-- **Normalized traces** of the members of a family, as numbers chosen by the register. The spins of
`V` become private: half of a maximally entangled pair. -/
theorem HasFamily.normTrace {R : Type*} [Fintype R] [DecidableEq R] {B : Word R q → Op V q}
    (h : HasFamily d w α 0 B) :
    HasBlock (d + 4) (2 * Fintype.card V + w) α
      (diagonal fun r => ((q : ℂ) ^ Fintype.card V)⁻¹ * trace (B r)) := by
  have h1 := (hasFamily_zero_iff.mp h).extend (Equiv.sumComm V R).toEmbedding
  have h2 := h1.partialTrace
  convert h2 using 1
  ext i j
  rw [diagonal_apply, of_apply]
  have e (b : Word V q) : (fun v => (Sum.elim i b : Word (R ⊕ V) q) ((Equiv.sumComm V R).toEmbedding v)) =
      Sum.elim b i := by
    funext v; rcases v with v | v <;> rfl
  have e' (b : Word V q) : (fun v => (Sum.elim j b : Word (R ⊕ V) q) ((Equiv.sumComm V R).toEmbedding v)) =
      Sum.elim b j := by
    funext v; rcases v with v | v <;> rfl
  have hA (b : Word V q) : AgreeOff (univ.map (Equiv.sumComm V R).toEmbedding)
      (Sum.elim i b : Word (R ⊕ V) q) (Sum.elim j b) := fun y hy =>
    absurd (mem_map.mpr ⟨(Equiv.sumComm V R).symm y, mem_univ _, by simp⟩) hy
  simp only [extendOp_apply, if_pos (hA _), e, e', choice_elim]
  by_cases hij : i = j
  · subst hij
    simp [trace]
  · simp [hij]

/-- **The coefficients as numbers on private spins**, as a diagonal operator on the key and the label
register. -/
theorem HasFamily.labelCoeff_diag {A : Word K q → Op V q} (h : HasFamily d w α 0 A) :
    HasBlock (d + 6) (2 * Fintype.card V + w) α (diagonal fun x : Word (K ⊕ (V ⊕ V)) q =>
      labelCoeff (A fun k => x (.inl k)) (toLabel fun y => x (.inr y))) := by
  have hW := ((HasBlock.weylFamily (V := V) (q := q)).hasFamily.conjTranspose).reindex
    (Function.Embedding.inr : V ⊕ V ↪ K ⊕ (V ⊕ V))
  have hA := h.reindex (Function.Embedding.inl : K ↪ K ⊕ (V ⊕ V))
  have h0 := hW.mul hA
  rw [add_zero] at h0
  have h1 := h0.normTrace
  rw [zero_add, one_mul, show 2 + d + 4 = d + 6 by omega] at h1
  exact h1

/-- **The coefficients as numbers on private spins.** If the family `A` over the key `K` has a block,
then the numbers `c_P(A κ)`, chosen by the key and a label register, have a block at the same
scale. The spins of `V` become private: the circuit of `A` runs on one half of a maximally entangled
pair, and the data `X` is not touched. -/
theorem HasFamily.labelCoeff {A : Word K q → Op V q} (h : HasFamily d w α 0 A) :
    HasFamily (d + 6) (2 * Fintype.card V + w) α 0 fun x : Word (K ⊕ (V ⊕ V)) q =>
      labelCoeff (A fun k => x (.inl k)) (toLabel fun y => x (.inr y)) • (1 : Op X q) := by
  have h1 := h.labelCoeff_diag.extend (Function.Embedding.inr : K ⊕ (V ⊕ V) ↪ X ⊕ (K ⊕ (V ⊕ V)))
  rw [← choice_smul_one] at h1
  exact h1.hasFamily

/-- Sums over the label register are sums over the labels. -/
theorem sum_toLabel {M : Type*} [AddCommMonoid M] (f : Label V q → M) :
    ∑ x : Word (V ⊕ V) q, f (toLabel x) = ∑ P, f P :=
  (labelEquiv (V := V) (q := q)).sum_comp f

/-- **The label cut of one operator.** `A = q^{2|V|} · avg_P c_P(A) P`. -/
theorem HasFamily.label_cut {A : Word K q → Op V q} (h : HasFamily d w α 0 A) :
    HasFamily (d + 10) (4 * Fintype.card V + w) ((q : ℝ) ^ (2 * Fintype.card V) * α) 0 A := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h1 := (h.labelCoeff (X := V)).mul ((HasBlock.weylFamily (V := V) (q := q)).hasFamily.reindex
    (Function.Embedding.inr : V ⊕ V ↪ K ⊕ (V ⊕ V)))
  have h2 := h1.average_product (p := fun _ _ => (q : ℝ)⁻¹) (fun _ _ => by positivity) fun _ => by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hq.ne']
  have h3 := h2.smul_pos (c := (q : ℝ) ^ (2 * Fintype.card V)) (by positivity)
  refine h3.of_eq (by omega) (by rw [Fintype.card_sum]; omega) (by ring) (by norm_num) fun κ => ?_
  have e1 (y : Word (V ⊕ V) q) : ((∏ _g : V ⊕ V, (q : ℝ)⁻¹ : ℝ) : ℂ) •
      (GibbsDepth.labelCoeff (A fun k => (Sum.elim κ y : Word (K ⊕ (V ⊕ V)) q) (.inl k))
        (toLabel fun z => (Sum.elim κ y : Word (K ⊕ (V ⊕ V)) q) (.inr z)) • (1 : Op V q) *
          weylAll (toLabel fun z => (Sum.elim κ y : Word (K ⊕ (V ⊕ V)) q) (Function.Embedding.inr z))) =
      ((q : ℂ)⁻¹) ^ (2 * Fintype.card V) •
        (GibbsDepth.labelCoeff (A κ) (toLabel y) • weylAll (toLabel y)) := by
    rw [Matrix.smul_mul, Matrix.one_mul, prod_const, card_univ, Fintype.card_sum, ← two_mul]
    push_cast
    rfl
  simp only [e1]
  rw [← Finset.smul_sum, sum_toLabel (fun P => GibbsDepth.labelCoeff (A κ) P • weylAll P),
    sum_labelCoeff_smul,
    smul_smul, Complex.ofReal_pow, ← mul_pow, Complex.ofReal_natCast,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q)), one_pow, one_smul]

/-- The Weyl operators of `m` labels, applied one after the other: depth `2 m`. -/
theorem HasBlock.heisProd_seq (m : ℕ) :
    HasFamily (2 * m) 0 1 0 fun x : Word (Fin m × (V ⊕ V)) q =>
      heisOp (heisProd (List.ofFn fun i => (toLabel fun y => x (i, y), (0 : Fin q)))) := by
  have h := HasFamily.list_prod (l := List.finRange m) (D := fun _ => 2) (W := fun _ => 0) (β := fun _ => 1)
    (η := fun _ => 0) (A := fun i (x : Word (Fin m × (V ⊕ V)) q) => weylAll (toLabel fun y => x (i, y)))
    fun i _ => (HasBlock.weylFamily (V := V) (q := q)).hasFamily.reindex
      ⟨fun y => (i, y), fun a b h => (Prod.mk.inj h).2⟩
  refine h.of_eq (by simp; omega) (by simp) (by simp) (by simp) fun x => ?_
  rw [← list_prod_heisOp, List.map_ofFn]
  rw [← List.ofFn_eq_map]
  congr 1
  exact List.ofFn_inj.mpr (funext fun i => by
    simp only [Function.comp_apply, heisOp, Fin.val_zero, pow_zero, one_smul])

/-- Numbers on `m` copies of a register, in parallel. -/
theorem HasBlock.diagonal_parallel {R : Type*} [Fintype R] [DecidableEq R] {m : ℕ}
    {c : Fin m → Word R q → ℂ} (h : ∀ i, HasBlock d w α (diagonal (c i))) :
    HasBlock d (m * w) (α ^ m) (diagonal fun x : Word (Fin m × R) q => ∏ i, c i fun r => x (i, r)) := by
  classical
  let S : Fin m → Finset (Fin m × R) := fun i => univ.filter fun y => y.1 = i
  let f : ∀ i, R ↪ S i := fun i => ⟨fun r => ⟨(i, r), by simp [S]⟩, fun a b h => by
    simpa using congrArg (fun y : S i => (y : Fin m × R).2) h⟩
  have hR : (List.finRange m).Pairwise fun i j => Disjoint (S i) (S j) :=
    (List.nodup_finRange m).pairwise_of_forall_ne fun i _ j _ hij =>
      disjoint_filter.mpr fun y _ h1 h2 => hij (h1.symm.trans h2)
  have h1 := HasBlock.parallel (V := Fin m × R) (W := fun _ => w) (β := fun _ => α) hR
    (A := fun i => extendOp (f i) (diagonal (c i))) fun i _ => (h i).extend (f i)
  simp only [← extendOp_trans, extendOp_diagonal, list_prod_diagonal, List.map_const', List.sum_replicate,
    List.prod_replicate, List.length_finRange, smul_eq_mul] at h1
  convert h1 using 2

/-- **The label cut of a product** (step E3). Let `A i` be families over private copies `{i} × K` of the
key, and suppose the Weyl operators with phases of the products of `m` labels have a block of depth
`dW` (for example `HasBlock.heisProd_seq`, or a classical computation of `heisProd`). Then the product
`A 0 κ₀ ⋯ A (m-1) κ_{m-1}` has a block at the scale `q^{2 m |V|} α^m`, of depth `d + dW + 8`: the
coefficients of the factors are computed in parallel on private spins, and the data sees one Weyl
operator. -/
theorem HasFamily.prod_label_cut {m dW wW : ℕ} {A : Fin m → Word K q → Op V q}
    (h : ∀ i, HasFamily d w α 0 (A i))
    (hW : HasFamily dW wW 1 0 fun x : Word (Fin m × (V ⊕ V)) q =>
      heisOp (heisProd (List.ofFn fun i => (toLabel fun y => x (i, y), (0 : Fin q))))) :
    HasFamily (d + dW + 8) (m * (4 * Fintype.card V + w) + wW)
      ((q : ℝ) ^ (2 * m * Fintype.card V) * α ^ m) 0
      fun x : Word (Fin m × K) q => (List.ofFn fun i => A i fun k => x (i, k)).prod := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  -- the numbers of the factors, in parallel on private spins
  have h1 := HasBlock.diagonal_parallel (m := m) (R := K ⊕ (V ⊕ V)) fun i => (h i).labelCoeff_diag
  have h2 := h1.extend (Function.Embedding.inr : Fin m × (K ⊕ (V ⊕ V)) ↪ V ⊕ (Fin m × (K ⊕ (V ⊕ V))))
  rw [← choice_smul_one] at h2
  -- one Weyl operator on the data
  have h3 := hW.reindex (⟨fun p => (p.1, .inr p.2), fun a b hab => by
    simp only [Prod.mk.injEq, Sum.inr.injEq] at hab; exact Prod.ext hab.1 hab.2⟩ :
      Fin m × (V ⊕ V) ↪ Fin m × (K ⊕ (V ⊕ V)))
  have h4 := (h2.hasFamily.mul h3).reindex (Equiv.prodSumDistrib (Fin m) K (V ⊕ V)).toEmbedding
  -- the average over the labels
  have h5 := h4.average_product (p := fun _ _ => (q : ℝ)⁻¹)
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg q)) fun _ => by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q))]
  have h6 := h5.smul_pos (c := (q : ℝ) ^ (2 * m * Fintype.card V))
    (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))) _)
  refine h6.of_eq (by omega)
    (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; ring_nf; omega)
    (by ring) (by norm_num) fun κ => ?_
  rw [list_prod_eq_sum_labels, ← (((Equiv.curry (Fin m) (V ⊕ V) (Fin q)).trans
    (Equiv.piCongrRight fun _ => labelEquiv (V := V) (q := q)))).sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul, prod_const, card_univ, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_fin]
  have e : (((q : ℝ) ^ (2 * m * Fintype.card V) : ℝ) : ℂ) * (((q : ℝ)⁻¹ ^ (m * (Fintype.card V +
      Fintype.card V)) : ℝ) : ℂ) = 1 := by
    push_cast
    rw [show m * (Fintype.card V + Fintype.card V) = 2 * m * Fintype.card V by ring, ← mul_pow,
      mul_inv_cancel₀ hq, one_pow]
  rw [e, one_mul]
  rfl


end Blocks

end GibbsDepth
