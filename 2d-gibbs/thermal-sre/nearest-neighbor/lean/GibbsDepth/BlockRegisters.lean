import GibbsDepth.BlockRegistersAux

/-!
# Families of blocks with registers, and time-ordered exponentials

Real parameters and labels are stored on extra spins, the registers. A family of operators `A b`, indexed
by the words `b` on the registers, is one block-diagonal operator `choice A`. So no arithmetic circuits
are needed: a function of a register is a diagonal operator, an integral with an exponential weight is a
partial matrix element between product vectors, and a nested integral uses one register for each gap.

**Approximate families.** `HasFamily d w α ε A`: the members of the family `A` have norm at most `α`, and
up to the relative error `ε` the family is an operator with a block of depth `d`, work `w` and scale `α`.
* `mul`, `list_prod`, `conjTranspose`, `smul`, `add`, `sub`, `sum`, `sum_poly`: algebraic rules. In
  products the scales multiply and the relative errors add. `reindex`, `extend`, `curry`, `uncurry`: other
  registers and spins. `member`, `of_isEmpty`: a single member.
* `average`, `average_product`: averages over a part of the registers. `sum_register`: sums over a label,
  with coefficients that depend on a few other registers.
* `of_forall`, `switch`: case distinctions. `comm`: a commutator with a single call of the first factor.
* `evolution_poly`, `heisenberg`: the evolutions `e^{i t A_b}` of a Hermitian family.

**Real registers.** `HasBlock.regVal`, `HasBlock.exp_digitSum`, `HasFamily.exp_clock`: the stored number
and its exponentials. `exp_average`: averages with the weight `lam e^{-lam g}`. `time_integral`: integrals
over `[0, t]`. `step`: an integral over a gap together with a sum over a label.

**Nested averages.** `nested`: the recursion `X_{k+1}(s, b) = ∫_0^∞ e^{-(k+1) g} ∑_y c(b, y) F X_k(s + g,
y) F' dg`. Every level is called once by the next one, so the costs add, and the scale is that of an
exponential series. `nested_comm`: the version with commutators, for the expansions of Lieb and Robinson.

**Ordered exponentials.** `HasFamily.prop_poly`, `HasFamily.propInv_poly`, `HasBlock.prop_poly`: if the
generators `A(e^{-s})` have blocks at the scale `α`, then `prop A 1` and `propInv A 1` have blocks at the
scale `e^α`, and for `α ≤ 1` their differences from the identity have blocks at the small scale `2 α`.
`HasFamily.prop_clock_poly`: the propagators `prop A (e^{-s})` as a family over the clock `s`. The costs
are polynomial, with constants that depend only on `q`.
-/

noncomputable section
open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

universe u v x

namespace GibbsDepth
open WordPhase (synthDepth one_ne_zero_letter)
open BlockRegisters

/-! ### Approximate families -/

section HasFamily
variable {V W B B' : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype B]
  [DecidableEq B] [Fintype B'] [DecidableEq B'] {q : ℕ} [NeZero q]

/-- **Approximate families.** The family `A` of operators on `V`, indexed by the words on the registers
`B`, has norm at most `α`, and up to the relative error `ε` it is an operator with a block at scale `α`. -/
structure HasFamily (d w : ℕ) (α ε : ℝ) (A : Word B q → Op V q) : Prop where
  norm_le : ∀ b, ‖A b‖ ≤ α
  exists_block : ∃ S : Op (V ⊕ B) q, HasBlock d w α S ∧ ‖S - choice A‖ ≤ α * ε

variable {d d' d₁ d₂ w w' w₁ w₂ : ℕ} {α α' α₁ α₂ ε ε' ε₁ ε₂ : ℝ} {A A₁ A₂ : Word B q → Op V q}

theorem HasBlock.hasFamily (h : HasBlock d w α (GibbsDepth.choice A)) : HasFamily d w α 0 A :=
  ⟨fun b => (norm_le_norm_choice A b).trans h.norm_le, _, h, by rw [sub_self, norm_zero, mul_zero]⟩

/-- A family without error is a block of the block-diagonal operator. -/
theorem hasFamily_zero_iff {A : Word B q → Op V q} :
    HasFamily d w α 0 A ↔ HasBlock d w α (GibbsDepth.choice A) := by
  refine ⟨fun h => ?_, HasBlock.hasFamily⟩
  obtain ⟨S, hS, h2⟩ := h.exists_block
  rw [mul_zero] at h2
  rwa [← sub_eq_zero.mp (norm_le_zero_iff.mp h2)]

namespace HasFamily

theorem pos (h : HasFamily d w α ε A) : 0 < α := by
  obtain ⟨S, hS, -⟩ := h.exists_block
  exact hS.pos

theorem error_nonneg (h : HasFamily d w α ε A) : 0 ≤ ε := by
  obtain ⟨S, hS, h2⟩ := h.exists_block
  exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h2) hS.pos

theorem norm_choice_le (h : HasFamily d w α ε A) : ‖choice A‖ ≤ α :=
  GibbsDepth.norm_choice_le h.pos.le h.norm_le

theorem mono (h : HasFamily d w α ε A) (hd : d ≤ d') (hw : w ≤ w') (hε : ε ≤ ε') :
    HasFamily d' w' α ε' A := by
  obtain ⟨S, hS, h2⟩ := h.exists_block
  exact ⟨h.norm_le, S, hS.mono hd hw, h2.trans (mul_le_mul_of_nonneg_left hε hS.pos.le)⟩

/-- An operator with a block at distance `δ` of a family. -/
theorem of_approx (hq : 2 ≤ q) {S : Op (V ⊕ B) q} (h : HasBlock d w α S) {δ : ℝ} (hS : ‖S - choice A‖ ≤ δ) :
    HasFamily (d + 1) (w + 1) (α + δ) (δ / (α + δ)) A := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hS
  have hα := h.pos
  refine ⟨fun b => (norm_le_norm_choice A b).trans ?_, S, h.mono_scale hq (by linarith), ?_⟩
  · calc ‖choice A‖ = ‖S - (S - choice A)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖S‖ + ‖S - choice A‖ := norm_sub_le _ _
      _ ≤ α + δ := add_le_add h.norm_le hS
  · rwa [mul_div_cancel₀ _ (by positivity)]

/-- Families with a larger bound for the norm. -/
theorem of_approx' {S : Op (V ⊕ B) q} (h : HasBlock d w α S) {δ : ℝ} (hS : ‖S - choice A‖ ≤ δ)
    (hA : ∀ b, ‖A b‖ ≤ α) : HasFamily d w α (δ / α) A :=
  ⟨hA, S, h, by rwa [mul_div_cancel₀ _ h.pos.ne']⟩

theorem mono_scale (hq : 2 ≤ q) (h : HasFamily d w α ε A) (hα : α ≤ α') :
    HasFamily (d + 1) (w + 1) α' ε A := by
  obtain ⟨S, hS, h2⟩ := h.exists_block
  exact ⟨fun b => (h.norm_le b).trans hα, S, hS.mono_scale hq hα,
    h2.trans (mul_le_mul_of_nonneg_right hα h.error_nonneg)⟩

theorem congr (h : HasFamily d w α ε A₁) (hA : ∀ b, A₁ b = A₂ b) : HasFamily d w α ε A₂ := by
  rwa [show A₁ = A₂ from funext hA] at h

/-- A change of the family by a small amount. -/
theorem perturb (h : HasFamily d w α ε A₁) (hA : ∀ b, ‖A₂ b‖ ≤ α) (hd : ∀ b, ‖A₁ b - A₂ b‖ ≤ α * ε') :
    HasFamily d w α (ε + ε') A₂ := by
  obtain ⟨S, hS, h2⟩ := h.exists_block
  refine ⟨hA, S, hS, ?_⟩
  have h0 : 0 ≤ α * ε' := (norm_nonneg _).trans (hd 0)
  have h3 : ‖choice A₁ - choice A₂‖ ≤ α * ε' := by
    rw [choice_sub]
    exact GibbsDepth.norm_choice_le h0 hd
  calc ‖S - choice A₂‖ = ‖(S - choice A₁) + (choice A₁ - choice A₂)‖ := by rw [sub_add_sub_cancel]
    _ ≤ α * ε + α * ε' := (norm_add_le _ _).trans (add_le_add h2 h3)
    _ = _ := (mul_add _ _ _).symm

/-- Families of products. The relative errors add. -/
theorem mul (h₁ : HasFamily d₁ w₁ α₁ ε₁ A₁) (h₂ : HasFamily d₂ w₂ α₂ ε₂ A₂) :
    HasFamily (d₁ + d₂) (w₁ + w₂) (α₁ * α₂) (ε₁ + ε₂) fun b => A₁ b * A₂ b := by
  obtain ⟨S₁, hS₁, e₁⟩ := h₁.exists_block
  obtain ⟨S₂, hS₂, e₂⟩ := h₂.exists_block
  refine ⟨fun b => (norm_mul_le _ _).trans (mul_le_mul (h₁.norm_le b) (h₂.norm_le b) (norm_nonneg _)
    h₁.pos.le), S₁ * S₂, hS₁.mul hS₂, ?_⟩
  rw [← choice_mul]
  have e : S₁ * S₂ - choice A₁ * choice A₂ = S₁ * (S₂ - choice A₂) + (S₁ - choice A₁) * choice A₂ := by
    rw [mul_sub, sub_mul, sub_add_sub_cancel]
  rw [e]
  calc _ ≤ ‖S₁‖ * ‖S₂ - choice A₂‖ + ‖S₁ - choice A₁‖ * ‖choice A₂‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ α₁ * (α₂ * ε₂) + α₁ * ε₁ * α₂ := by
        gcongr
        · exact h₁.pos.le
        · exact hS₁.norm_le
        · exact (norm_nonneg _).trans e₁
        · exact h₂.norm_choice_le
    _ = _ := by ring

theorem conjTranspose (h : HasFamily d w α ε A) : HasFamily d w α ε fun b => (A b)ᴴ := by
  obtain ⟨S, hS, e⟩ := h.exists_block
  refine ⟨fun b => (l2_opNorm_conjTranspose _).trans_le (h.norm_le b), Sᴴ, hS.conjTranspose, ?_⟩
  rwa [← choice_conjTranspose, ← conjTranspose_sub, l2_opNorm_conjTranspose]

theorem smul (h : HasFamily d w α ε A) {c : ℂ} (hc : c ≠ 0) :
    HasFamily (d + 1) w (‖c‖ * α) ε fun b => c • A b := by
  obtain ⟨S, hS, e⟩ := h.exists_block
  refine ⟨fun b => ?_, c • S, hS.smul hc, ?_⟩
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h.norm_le b) (norm_nonneg _)
  · rw [← choice_smul, ← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left e (norm_nonneg _)

theorem smul_pos (h : HasFamily d w α ε A) {c : ℝ} (hc : 0 < c) :
    HasFamily d w (c * α) ε fun b => (c : ℂ) • A b := by
  obtain ⟨S, hS, e⟩ := h.exists_block
  have hn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
  refine ⟨fun b => ?_, (c : ℂ) • S, hS.smul_pos hc, ?_⟩
  · rw [norm_smul, hn]
    exact mul_le_mul_of_nonneg_left (h.norm_le b) hc.le
  · rw [← choice_smul, ← smul_sub, norm_smul, hn, mul_assoc]
    exact mul_le_mul_of_nonneg_left e hc.le

/-- A family that depends on a part of the registers. -/
theorem reindex {A : Word B' q → Op V q} (h : HasFamily d w α ε A) (e : B' ↪ B) :
    HasFamily d w α ε fun b : Word B q => A fun x => b (e x) := by
  obtain ⟨S, hS, h2⟩ := h.exists_block
  refine ⟨fun b => h.norm_le _, _, hS.extend ((Function.Embedding.refl V).sumMap e), ?_⟩
  rwa [choice_comp, ← map_sub, norm_extendOp]

/-- A family of operators on a part of the spins. -/
theorem extend (h : HasFamily d w α ε A) (e : V ↪ W) : HasFamily d w α ε fun b => extendOp e (A b) := by
  obtain ⟨S, hS, h2⟩ := h.exists_block
  refine ⟨fun b => (norm_extendOp e _).trans_le (h.norm_le _), _,
    hS.extend (e.sumMap (Function.Embedding.refl B)), ?_⟩
  rwa [choice_extendOp, ← map_sub, norm_extendOp]

/-- An operator as a family that does not depend on the registers. -/
theorem of_op {A S : Op V q} (h : HasBlock d w α S) (hA : ‖A‖ ≤ α) (hS : ‖S - A‖ ≤ α * ε) :
    HasFamily d w α ε fun _ : Word B q => A := by
  refine ⟨fun _ => hA, _, h.extend Function.Embedding.inl, ?_⟩
  rwa [choice_const, ← map_sub, norm_extendOp]

theorem const {A : Op V q} (h : HasBlock d w α A) : HasFamily d w α 0 fun _ : Word B q => A :=
  of_op h h.norm_le (by rw [sub_self, norm_zero, mul_zero])

theorem one : HasFamily 0 0 1 0 fun _ : Word B q => (1 : Op V q) := const HasBlock.one

/-- **Regrouping of the registers.** -/
theorem uncurry {A : Word (B ⊕ B') q → Op V q}
    (h : HasFamily d w α ε fun b' : Word B' q => choice fun b : Word B q => A (Sum.elim b b')) :
    HasFamily d w α ε A := by
  obtain ⟨S, hS, h2⟩ := h.exists_block
  refine ⟨fun b => ?_, _, hS.extend (Equiv.sumAssoc V B B').toEmbedding, ?_⟩
  · have h3 := (norm_le_norm_choice (fun b' : Word B q => A (Sum.elim b' fun x => b (Sum.inr x)))
      fun x => b (Sum.inl x)).trans (h.norm_le fun x => b (Sum.inr x))
    rwa [show (Sum.elim (fun x => b (Sum.inl x)) fun x => b (Sum.inr x) : Word (B ⊕ B') q) = b by
      funext x; rcases x with x | x <;> rfl] at h3
  · rwa [← choice_choice, ← map_sub, norm_extendOp]

theorem curry {A : Word (B ⊕ B') q → Op V q} (h : HasFamily d w α ε A) :
    HasFamily d w α ε fun b' : Word B' q => choice fun b : Word B q => A (Sum.elim b b') := by
  obtain ⟨S, hS, h2⟩ := h.exists_block
  refine ⟨fun b' => GibbsDepth.norm_choice_le h.pos.le fun b => h.norm_le _, _,
    hS.extend (Equiv.sumAssoc V B B').symm.toEmbedding, ?_⟩
  have e (X : Op ((V ⊕ B) ⊕ B') q) : extendOp (Equiv.sumAssoc V B B').symm.toEmbedding
      (extendOp (Equiv.sumAssoc V B B').toEmbedding X) = X := by
    rw [← extendOp_trans]
    conv_rhs => rw [← extendOp_refl X]
    congr 1
    congr 1
    ext x
    exact (Equiv.sumAssoc V B B').symm_apply_apply x
  rw [← e (choice _), choice_choice, ← map_sub, norm_extendOp]
  exact h2

/-- A member of a family. -/
theorem member (h : HasFamily d w α ε A) (b : Word B q) :
    ∃ S : Op V q, HasBlock (d + 2) (Fintype.card B + w) α S ∧ ‖S - A b‖ ≤ α * ε := by
  obtain ⟨S, hS, h2⟩ := h.exists_block
  refine ⟨_, hS.matrixElement b b, le_trans ?_ h2⟩
  have e : (of fun i j => S (Sum.elim i b) (Sum.elim j b)) - A b =
      (S - choice A).submatrix (fun i => Sum.elim i b) fun i => Sum.elim i b := by
    ext i j
    rw [Matrix.sub_apply, of_apply, submatrix_apply, Matrix.sub_apply, choice_elim, if_pos rfl]
  have hi : Function.Injective fun i : Word V q => (Sum.elim i b : Word (V ⊕ B) q) := fun i j h =>
    funext fun x => congrFun h (Sum.inl x)
  rw [e]
  exact norm_submatrix_le _ hi hi

/-- A family without registers is an operator. -/
theorem of_isEmpty [IsEmpty B] (h : HasFamily d w α ε A) (b : Word B q) :
    ∃ S : Op V q, HasBlock d w α S ∧ ‖S - A b‖ ≤ α * ε := by
  obtain ⟨S, hS, h2⟩ := h.exists_block
  have e : choice A = extendOp Function.Embedding.inl (A b) := by
    rw [← choice_const (B := B)]
    congr 1
    funext b'
    rw [Subsingleton.elim b' b]
  refine ⟨_, hS.extend (Equiv.sumEmpty V B).toEmbedding, ?_⟩
  have e2 : extendOp (Equiv.sumEmpty V B).toEmbedding (extendOp Function.Embedding.inl (A b)) = A b := by
    rw [← extendOp_trans]
    conv_rhs => rw [← extendOp_refl (A b)]
    congr 1
  rw [← e2, ← map_sub, norm_extendOp, ← e]
  exact h2

/-- All data of an approximate family can be changed at once. -/
theorem of_eq {d' w' : ℕ} {α' ε' : ℝ} {A A' : Word B q → Op V q} (h : HasFamily d w α ε A) (hd : d ≤ d')
    (hw : w ≤ w') (hα : α = α') (hε : ε ≤ ε') (hA : ∀ b, A b = A' b) : HasFamily d' w' α' ε' A' := by
  subst hα
  exact (h.mono hd hw hε).congr hA

/-- Multiples with coefficients that depend on the registers. -/
theorem smul_family {u : Word B q → ℂ} {A : Word B q → Op V q}
    (h₁ : HasFamily d₁ w₁ α₁ ε₁ fun b => u b • (1 : Op V q)) (h₂ : HasFamily d₂ w₂ α₂ ε₂ A) :
    HasFamily (d₁ + d₂) (w₁ + w₂) (α₁ * α₂) (ε₁ + ε₂) fun b => u b • A b :=
  (h₁.mul h₂).congr fun b => by rw [Matrix.smul_mul, Matrix.one_mul]

/-- Products of lists of families. The scales multiply and the relative errors add. -/
theorem list_prod {ι : Type*} {l : List ι} {D W : ι → ℕ} {β η : ι → ℝ} {A : ι → Word B q → Op V q}
    (h : ∀ i ∈ l, HasFamily (D i) (W i) (β i) (η i) (A i)) :
    HasFamily (l.map D).sum (l.map W).sum (l.map β).prod (l.map η).sum
      fun b => (l.map fun i => A i b).prod := by
  induction l with
  | nil => exact HasFamily.one
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact (h i List.mem_cons_self).mul (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- The sum of two families. -/
theorem add (hq : 2 ≤ q) {A₁ A₂ : Word B q → Op V q} (h₁ : HasFamily d₁ w₁ α₁ ε A₁)
    (h₂ : HasFamily d₂ w₂ α₂ ε A₂) :
    HasFamily (sumDepth q 2 (Fintype.card V + Fintype.card B + max w₁ w₂) (d₁ + d₂)) (max w₁ w₂ + 2)
      (α₁ + α₂) ε fun b => A₁ b + A₂ b := by
  obtain ⟨S₁, hS₁, e₁⟩ := h₁.exists_block
  obtain ⟨S₂, hS₂, e₂⟩ := h₂.exists_block
  have h := hS₁.add hq hS₂
  rw [Fintype.card_sum] at h
  refine ⟨fun b => (norm_add_le _ _).trans (add_le_add (h₁.norm_le b) (h₂.norm_le b)), _, h, ?_⟩
  rw [← choice_add, add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add e₁ e₂)

/-- The difference of two families. -/
theorem sub (hq : 2 ≤ q) {A₁ A₂ : Word B q → Op V q} (h₁ : HasFamily d₁ w₁ α₁ ε A₁)
    (h₂ : HasFamily d₂ w₂ α₂ ε A₂) :
    HasFamily (sumDepth q 2 (Fintype.card V + Fintype.card B + max w₁ w₂) (d₁ + d₂)) (max w₁ w₂ + 2)
      (α₁ + α₂) ε fun b => A₁ b - A₂ b := by
  obtain ⟨S₁, hS₁, e₁⟩ := h₁.exists_block
  obtain ⟨S₂, hS₂, e₂⟩ := h₂.exists_block
  have h := hS₁.sub hq hS₂
  rw [Fintype.card_sum] at h
  refine ⟨fun b => (norm_sub_le _ _).trans (add_le_add (h₁.norm_le b) (h₂.norm_le b)), _, h, ?_⟩
  rw [← choice_sub, sub_sub_sub_comm, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add e₁ e₂)

end HasFamily

end HasFamily

/-! ### Averages and sums over registers -/

section Average
variable {V B B' G : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Fintype B'] [DecidableEq B'] [Fintype G] [DecidableEq G] {q : ℕ} [NeZero q] {d d₁ d₂ w : ℕ} {α ε : ℝ}

open Blocks

/-- **Averages over registers.** Circuits that prepare vectors on the registers `G`, which may depend on the
registers `B`, turn a family over `B` and `G` into the family of its averages over `G`. -/
theorem HasFamily.average {A : Word (B ⊕ G) q → Op V q} (h : HasFamily d w α ε A) {P P' : Op (B ⊕ G) q}
    (hP : FreeDepth d₁ P) (hP' : FreeDepth d₂ P') {p p' : Word B q → Word G q → ℂ} (h1 : PreparesFamily P p)
    (h2 : PreparesFamily P' p') :
    HasFamily (d₂ + d + d₁) (Fintype.card G + w) α ε
      fun b => ∑ y, (star (p' b y) * p b y) • A (Sum.elim b y) := by
  obtain ⟨S, hS, h3⟩ := h.exists_block
  have hn := norm_average_le (V := V) hP.unitary hP'.unitary
  have hav := average_eq A h1 h2
  have h4 : ‖choice fun b => ∑ y, (star (p' b y) * p b y) • A (Sum.elim b y)‖ ≤ α := by
    rw [← hav]
    exact (hn _).trans h.norm_choice_le
  have e0 : (addWord ((Function.Embedding.refl V).sumMap Function.Embedding.inl) 0 :
      Matrix (Word (V ⊕ (B ⊕ G)) q) (Word (V ⊕ B) q) ℂ) = withWord V B 0 := by
    rw [withWord]
    congr 1
    funext x; rcases x with x | x | x <;> rfl
  have h5 := ((hS.circuit_mul (hP'.conjTranspose.along Function.Embedding.inr)).mul_circuit
    (hP.along Function.Embedding.inr)).compress (b := Fintype.card G)
      ((Function.Embedding.refl V).sumMap Function.Embedding.inl : V ⊕ B ↪ V ⊕ (B ⊕ G))
      (by simp only [Fintype.card_sum]; omega)
  rw [e0, extendOp_star] at h5
  have h6 := (hn (S - choice A)).trans h3
  rw [conj_sub, hav] at h6
  exact ⟨(norm_choice_le_iff h.pos.le).mp h4, _, h5, h6⟩

/-- **Averages with product weights.** The spins of the registers `G` are independent, and the letter `a` has
the probability `p g a` on the spin `g`. The average costs two layers and the spins of `G` as work. -/
theorem HasFamily.average_product {A : Word (B ⊕ G) q → Op V q} (h : HasFamily d w α ε A)
    {p : G → Fin q → ℝ} (h0 : ∀ g a, 0 ≤ p g a) (h1 : ∀ g, ∑ a, p g a = 1) :
    HasFamily (d + 2) (Fintype.card G + w) α ε
      fun b => ∑ y, ((∏ g, p g (y g) : ℝ) : ℂ) • A (Sum.elim b y) := by
  have hv (g : G) : ∑ a, ‖((√(p g a) : ℝ) : ℂ)‖ ^ 2 = 1 := by
    rw [← h1 g]
    refine sum_congr rfl fun a _ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (h0 g a)]
  choose M hM hMv using fun g => exists_unitary_col (0 : Fin q) (hv g)
  have hP : FreeDepth 1 (extendOp (Function.Embedding.inr : G ↪ B ⊕ G) (productOp M)) :=
    (FreeDepthOn.layer (freeLayerOn_productOp hM)).along _
  have h2 := h.average hP hP (preparesFamily_productOp M) (preparesFamily_productOp M)
  refine (h2.mono (by omega) le_rfl le_rfl).congr fun b => sum_congr rfl fun y _ => ?_
  congr 1
  rw [star_prod, ← prod_mul_distrib, Complex.ofReal_prod]
  refine prod_congr rfl fun g _ => ?_
  rw [hMv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (h0 _ _)]

/-- **Sums over a register.** The coefficients `c b y` of the sum over the words `y` on the register `G` may
depend on a few of the registers `B`. The family is called once. -/
theorem HasFamily.sum_register (hq : 2 ≤ q) {A : Word (B ⊕ G) q → Op V q} (h : HasFamily d w α ε A)
    (e : B' ↪ B) {c : Word B' q → Word G q → ℂ} {s : ℝ} (hs : 0 < s) (hc : ∀ b, ∑ y, ‖c b y‖ ≤ s) :
    HasFamily (d + 2 * synthDepth q (Fintype.card B' + (Fintype.card G + 2))) (Fintype.card G + 2 + w)
      (s * α) ε fun b => ∑ y, c (fun x => b (e x)) y • A (Sum.elim b y) := by
  classical
  -- the words on `G` and two spare spins label the amplitudes
  let x : Option (Option (Word G q)) → Word (G ⊕ Fin 2) q
    | none => Sum.elim 0 (Pi.single 0 1)
    | some none => Sum.elim 0 (Pi.single 1 1)
    | some (some y) => Sum.elim y 0
  have h10 := one_ne_zero_letter hq
  have hx : Function.Injective x := by
    have n1 : (Pi.single 0 1 : Word (Fin 2) q) ≠ Pi.single 1 1 := fun h => h10 (by simpa using congrFun h 0)
    have n2 : (Pi.single 0 1 : Word (Fin 2) q) ≠ 0 := fun h => h10 (by simpa using congrFun h 0)
    have n3 : (Pi.single 1 1 : Word (Fin 2) q) ≠ 0 := fun h => h10 (by simpa using congrFun h 1)
    rintro (_ | _ | y) (_ | _ | y') h
    · rfl
    · exact absurd (BlockRegisters.elim_injective_iff.mp h).2 n1
    · exact absurd (BlockRegisters.elim_injective_iff.mp h).2 n2
    · exact absurd (BlockRegisters.elim_injective_iff.mp h).2.symm n1
    · rfl
    · exact absurd (BlockRegisters.elim_injective_iff.mp h).2 n3
    · exact absurd (BlockRegisters.elim_injective_iff.mp h).2.symm n2
    · exact absurd (BlockRegisters.elim_injective_iff.mp h).2.symm n3
    · rw [(BlockRegisters.elim_injective_iff.mp h).1]
  have hγ (b : Word B' q) : ∑ y, ‖c b y / s‖ ≤ 1 := by
    have : ∀ y, ‖c b y / s‖ = ‖c b y‖ / s := fun y => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
    simp only [this, ← sum_div]
    exact (div_le_one hs).mpr (hc b)
  choose u v hu hv hu1 hu2 hu3 using fun b => exists_amplitudes (hγ b)
  have hext (f : Option (Option (Word G q)) → ℂ) (hf : ∑ o, ‖f o‖ ^ 2 = 1) :
      ∑ a, ‖Function.extend x f 0 a‖ ^ 2 = 1 := by
    rw [← hf]
    refine (Fintype.sum_of_injective x hx _ _ (fun a ha => ?_) fun o => ?_).symm
    · rw [Function.extend_apply' _ _ _ ha]; simp
    · rw [hx.extend_apply]
  obtain ⟨P, hP, hP1⟩ := exists_preparesFamily (B := B) (G := G ⊕ Fin 2) e fun b => hext (v b) (hv b)
  obtain ⟨P', hP', hP1'⟩ := exists_preparesFamily (B := B) (G := G ⊕ Fin 2) e fun b => hext (u b) (hu b)
  have h2 := ((h.reindex ((Function.Embedding.refl B).sumMap
    (Function.Embedding.inl : G ↪ G ⊕ Fin 2))).average hP hP' hP1 hP1').smul_pos hs
  simp only [Fintype.card_sum, Fintype.card_fin] at h2
  refine (h2.mono (by omega) (by omega) le_rfl).congr fun b => ?_
  have e2 (z : Word (G ⊕ Fin 2) q) : (fun x => (Sum.elim b z : Word (B ⊕ (G ⊕ Fin 2)) q)
      (((Function.Embedding.refl B).sumMap (Function.Embedding.inl : G ↪ G ⊕ Fin 2)) x)) =
        Sum.elim b fun g => z (Sum.inl g) := by
    funext x; rcases x with x | x <;> rfl
  simp only [e2]
  rw [← Fintype.sum_of_injective x hx
    (fun o => (star (u (fun y => b (e y)) o) * v (fun y => b (e y)) o) •
      A (Sum.elim b fun g => x o (Sum.inl g))) _ (fun a ha => ?_) fun o => ?_]
  · rw [Fintype.sum_option, Fintype.sum_option, hu1, hu2, zero_smul, zero_smul, zero_add, zero_add, smul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [hu3, smul_smul, mul_div_cancel₀ _ (by exact_mod_cast hs.ne')]
    rfl
  · rw [Function.extend_apply' _ _ _ ha, Pi.zero_apply, star_zero, zero_mul, zero_smul]
  · rw [hx.extend_apply, hx.extend_apply]

/-- **Averages of blocks.** If the family `A` has a block, then its average with product weights has a block
at the same scale. -/
theorem HasBlock.average_product {A : Word G q → Op V q} (h : HasBlock d w α (GibbsDepth.choice A))
    {p : G → Fin q → ℝ} (h0 : ∀ g a, 0 ≤ p g a) (h1 : ∀ g, ∑ a, p g a = 1) :
    HasBlock (d + 2) (Fintype.card G + w) α (∑ y, ((∏ g, p g (y g) : ℝ) : ℂ) • A y) := by
  have h2 := (h.hasFamily.reindex (B := Fin 0 ⊕ G) Function.Embedding.inr).average_product h0 h1
  obtain ⟨S, hS, h3⟩ := h2.of_isEmpty fun x => x.elim0
  rw [mul_zero] at h3
  rw [sub_eq_zero.mp (norm_le_zero_iff.mp h3)] at hS
  exact hS

end Average

/-! ### Case distinctions and commutators -/

/-- The depth of a circuit of depth `d` on `n` spins that is controlled by one spin. -/
def switchDepth (q n d : ℕ) : ℕ := q * d * ((n + 1) * synthDepth q 3)

namespace HasFamily
section Cases
variable {V B G : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Fintype G] [DecidableEq G] {q : ℕ} [NeZero q] {d d₁ d₂ w w₁ w₂ : ℕ} {α α₁ α₂ ε ε₁ ε₂ : ℝ}

/-- **Case distinctions.** A family over `B` for every word on the registers `G`. -/
theorem of_forall {A : Word G q → Word B q → Op V q} {D : Word G q → ℕ}
    (h : ∀ c, HasFamily (D c) w α ε (A c)) :
    HasFamily ((∑ c, D c) * ((Fintype.card V + Fintype.card B + w + 1) * synthDepth q (Fintype.card G + 2)))
      w α ε fun x : Word (B ⊕ G) q => A (fun g => x (Sum.inr g)) fun b => x (Sum.inl b) := by
  choose S hS h2 using fun c => (h c).exists_block
  have hS' := HasBlock.choice (h 0).pos hS
  rw [Fintype.card_sum] at hS'
  refine uncurry (B := B) (B' := G) ⟨fun c => (h c).norm_choice_le, _, hS', ?_⟩
  rw [choice_sub]
  exact GibbsDepth.norm_choice_le (mul_nonneg (h 0).pos.le (h 0).error_nonneg) h2

/-- One spin that switches between two families. -/
theorem switch {A₁ A₂ : Word B q → Op V q} (h₁ : HasFamily d w α ε A₁) (h₂ : HasFamily d w α ε A₂) :
    HasFamily (switchDepth q (Fintype.card V + Fintype.card B + w) d) w α ε
      fun x : Word (B ⊕ Fin 1) q => if x (Sum.inr 0) = 0 then A₁ fun b => x (Sum.inl b)
        else A₂ fun b => x (Sum.inl b) := by
  have h := of_forall (G := Fin 1) (A := fun c => if c 0 = 0 then A₁ else A₂) (D := fun _ => d) (w := w)
    (α := α) (ε := ε) (V := V) fun c => by
      by_cases hc : c 0 = 0
      · simpa only [if_pos hc] using h₁
      · simpa only [if_neg hc] using h₂
  refine (h.mono (le_of_eq ?_) le_rfl le_rfl).congr fun x => ?_
  · rw [switchDepth, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one,
      smul_eq_mul]
  · dsimp only
    split_ifs <;> rfl

/-- **Commutators with one call.** The family `D` is called once, and `Y` is called twice with a control. The
sign and the position of `D` are controlled by one register spin. -/
theorem comm (hq : 2 ≤ q) {D Y : Word B q → Op V q} (h₁ : HasFamily d₁ w₁ α₁ ε₁ D)
    (h₂ : HasFamily d₂ w₂ α₂ ε₂ Y) :
    HasFamily (d₁ + 2 * switchDepth q (Fintype.card V + Fintype.card B + w₂) d₂ + 2 * synthDepth q 3)
      (w₁ + 2 * w₂ + 3) (2 * (α₁ * α₂)) (ε₁ + 2 * ε₂) fun b => D b * Y b - Y b * D b := by
  have hα := h₂.pos
  have h1 : HasFamily d₂ w₂ α₂ ε₂ fun _ : Word B q => ((α₂ : ℂ) • (1 : Op V q)) := by
    have := (one (V := V) (B := B) (q := q)).smul_pos hα
    rw [mul_one] at this
    exact this.mono (Nat.zero_le _) (Nat.zero_le _) h₂.error_nonneg
  have hD := h₁.reindex (B := B ⊕ Fin 1) Function.Embedding.inl
  have h3 := ((h1.switch h₂).mul hD).mul (h₂.switch h1)
  have hc (b : Word (Fin 0) q) : ∑ y : Word (Fin 1) q,
      ‖(if y 0 = 0 then 1 else if y 0 = 1 then -1 else 0 : ℂ)‖ ≤ 2 := by
    rw [← (Equiv.funUnique (Fin 1) (Fin q)).symm.sum_comp]
    have e (a : Fin q) : ‖(if a = 0 then 1 else if a = 1 then -1 else 0 : ℂ)‖ =
        (if a = 0 then 1 else 0) + if a = 1 then 1 else 0 := by
      by_cases h0 : a = 0
      · subst h0
        rw [if_pos rfl, if_pos rfl, if_neg (one_ne_zero_letter hq).symm, norm_one, add_zero]
      · rw [if_neg h0, if_neg h0]
        split_ifs
        · rw [norm_neg, norm_one, zero_add]
        · rw [norm_zero, zero_add]
    refine le_of_eq ((sum_congr rfl fun a _ => e a).trans ?_)
    rw [sum_add_distrib, sum_ite_eq' univ, sum_ite_eq' univ, if_pos (mem_univ _), if_pos (mem_univ _)]
    norm_num
  have h4 := (h3.sum_register hq (B' := Fin 0) Function.Embedding.ofIsEmpty
    (c := fun _ y => if y 0 = 0 then 1 else if y 0 = 1 then -1 else 0) (s := 2) (by norm_num)
    hc).smul_pos (inv_pos.mpr hα)
  refine h4.of_eq ?_ ?_ ?_ (le_of_eq (by ring)) fun b => ?_
  · simp only [Fintype.card_fin, zero_add, Nat.reduceAdd]; omega
  · simp only [Fintype.card_fin]; omega
  · field_simp
  · rw [← (Equiv.funUnique (Fin 1) (Fin q)).symm.sum_comp]
    have hα' : (α₂ : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    have e (a : Fin q) : (if a = 0 then 1 else if a = 1 then -1 else 0 : ℂ) •
        ((if a = 0 then (α₂ : ℂ) • (1 : Op V q) else Y b) * D b * if a = 0 then Y b else (α₂ : ℂ) • 1) =
        (if a = 0 then (α₂ : ℂ) • (D b * Y b) else 0) + if a = 1 then -((α₂ : ℂ) • (Y b * D b)) else 0 := by
      by_cases h0 : a = 0
      · subst h0
        simp only [if_true, if_neg (one_ne_zero_letter hq).symm, one_smul, add_zero, Matrix.smul_mul,
          Matrix.one_mul]
      · simp only [if_neg h0, zero_add]
        split_ifs
        · rw [neg_smul, one_smul, Matrix.mul_smul, Matrix.mul_one]
        · rw [zero_smul]
    have h5 := sum_congr rfl fun a (_ : a ∈ (univ : Finset (Fin q))) => e a
    rw [sum_add_distrib, sum_ite_eq' univ, sum_ite_eq' univ, if_pos (mem_univ _), if_pos (mem_univ _)] at h5
    refine (congrArg (fun X => ((α₂⁻¹ : ℝ) : ℂ) • X) h5).trans ?_
    rw [← sub_eq_add_neg, ← smul_sub, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hα', one_smul]

end Cases

/-! ### Linear combinations and evolutions -/

section Sum
variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  {q : ℕ} [NeZero q] {d d₁ d₂ w w₁ w₂ : ℕ} {α α₁ α₂ ε ε₁ ε₂ : ℝ}

/-- A linear combination of families, from the linear combination of the operators with blocks. -/
theorem sum_of_blocks {ι : Type*} [Fintype ι] {A : ι → Word B q → Op V q} {D W : ι → ℕ} {β : ι → ℝ}
    {d' w' : ℕ} (h : ∀ i, HasFamily (D i) (W i) (β i) ε (A i)) (hε : 0 ≤ ε) {c : ι → ℂ}
    (hc : ∑ i, ‖c i‖ * β i ≤ α) (H : ∀ S : ι → Op (V ⊕ B) q, (∀ i, HasBlock (D i) (W i) (β i) (S i)) →
      HasBlock d' w' α (∑ i, c i • S i)) :
    HasFamily d' w' α ε fun b => ∑ i, c i • A i b := by
  choose S hS h2 using fun i => (h i).exists_block
  refine ⟨fun b => ?_, _, H S hS, ?_⟩
  · refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => ?_).trans hc)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((h i).norm_le b) (norm_nonneg _)
  · have e : choice (fun b => ∑ i, c i • A i b) = ∑ i, c i • choice (A i) := by
      simp only [choice_smul]
      exact (choice_sum univ fun i b => c i • A i b).symm
    rw [e, ← sum_sub_distrib]
    simp only [← smul_sub]
    calc _ ≤ ∑ i, ‖c i‖ * (β i * ε) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (h2 i) (norm_nonneg _)
      _ = (∑ i, ‖c i‖ * β i) * ε := by rw [sum_mul]; exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
      _ ≤ α * ε := mul_le_mul_of_nonneg_right hc hε

/-- **Linear combinations of families** with exact costs. -/
theorem sum (hq : 2 ≤ q) {ι : Type*} [Fintype ι] {A : ι → Word B q → Op V q} {D : ι → ℕ} {β : ι → ℝ}
    (h : ∀ i, HasFamily (D i) w (β i) ε (A i)) (hε : 0 ≤ ε) {c : ι → ℂ} (hα : 0 < α)
    (hc : ∑ i, ‖c i‖ * β i ≤ α) {m : ℕ} (hm : Fintype.card ι + 2 ≤ 2 ^ m) :
    HasFamily (sumDepth q m (Fintype.card V + Fintype.card B + w) (∑ i, D i)) (w + m) α ε
      fun b => ∑ i, c i • A i b :=
  sum_of_blocks h hε hc fun S hS => by
    have := HasBlock.sum hq hS hα hc hm
    rwa [Fintype.card_sum] at this

end Sum

/-- **Linear combinations of families** with polynomial cost. The constants depend only on `q`. -/
theorem sum_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) (B : Type v) [Fintype V]
    [DecidableEq V] [Fintype B] [DecidableEq B] (ι : Type x) [Fintype ι] (T : ι → ℕ) (β : ι → ℝ)
    (A : ι → Word B q → Op V q) (c : ι → ℂ) (α ε : ℝ), (∀ i, HasFamily (T i) (T i) (β i) ε (A i)) →
    0 ≤ ε → 0 < α → ∑ i, ‖c i‖ * β i ≤ α →
    HasFamily (C * (Fintype.card V + Fintype.card B + Fintype.card ι + ∑ i, T i + 1) ^ K)
      (C * (Fintype.card V + Fintype.card B + Fintype.card ι + ∑ i, T i + 1) ^ K) α ε
      fun b => ∑ i, c i • A i b := by
  obtain ⟨C, K, h⟩ := HasBlock.sum_poly.{max u v, x} q hq
  refine ⟨C, K, fun V B _ _ _ _ ι _ T β A c α ε hA hε hα hc => sum_of_blocks hA hε hc fun S hS => ?_⟩
  have := h (V ⊕ B) ι T β S c α hS hα hc
  rwa [Fintype.card_sum] at this

/-- **Evolutions of a family.** If all members are Hermitian, then the family of the evolutions
`e^{i t A_b}` has a block at scale one, with polynomial cost. The constants depend only on `q`. -/
theorem evolution_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) (B : Type v) [Fintype V]
    [DecidableEq V] [Fintype B] [DecidableEq B] (T : ℕ) (α ε : ℝ) (A : Word B q → Op V q),
    (∀ b, (A b).IsHermitian) → HasFamily T T α ε A → ∀ t δ : ℝ, 0 < δ → δ ≤ 1 →
    HasFamily
      ⌈C * ((1 + α * |t|) * (T + Fintype.card V + Fintype.card B + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊
      ⌈C * ((1 + α * |t|) * (T + Fintype.card V + Fintype.card B + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊
      1 (δ + α * |t| * ε) fun b => NormedSpace.exp ((Complex.I * t) • A b) := by
  obtain ⟨C₁, K₁, h1⟩ := HasBlock.sum_poly.{max u v, 0} q hq
  obtain ⟨C₂, K₂, h2⟩ := HasBlock.evolution_poly.{max u v} q hq
  refine ⟨C₂ * (2 * (C₁ + 1) * 4 ^ K₁) ^ K₂, (K₁ + 2) * K₂, fun V B _ _ _ _ T α ε A hA h t δ hδ hδ1 => ?_⟩
  obtain ⟨S, hS, h3⟩ := h.exists_block
  have hα := h.pos
  -- the Hermitian part
  set S' : Op (V ⊕ B) q := ∑ i : Bool, ((1 / 2 : ℝ) : ℂ) • cond i S Sᴴ with hS'
  have e1 : S' = ((1 / 2 : ℝ) : ℂ) • S + ((1 / 2 : ℝ) : ℂ) • Sᴴ := by
    rw [hS', Fintype.sum_bool]; rfl
  have hH : S'.IsHermitian := by
    rw [IsHermitian, e1, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal, add_comm]
  have hAH : (choice A).IsHermitian := choice_isHermitian_iff.mpr hA
  have h4 : ‖S' - choice A‖ ≤ α * ε := by
    have e2 : S' - choice A = ((1 / 2 : ℝ) : ℂ) • (S - choice A) + ((1 / 2 : ℝ) : ℂ) • (S - choice A)ᴴ := by
      rw [e1, conjTranspose_sub, hAH.eq]
      have : choice A = ((1 / 2 : ℝ) : ℂ) • choice A + ((1 / 2 : ℝ) : ℂ) • choice A := by
        rw [← add_smul, ← Complex.ofReal_add]; norm_num
      conv_lhs => rw [this]
      rw [smul_sub, smul_sub]; abel
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, l2_opNorm_conjTranspose, Complex.norm_real]
    norm_num
    linarith
  have h5 := h1 (V ⊕ B) Bool (fun _ => T) (fun _ => α) (fun i => cond i S Sᴴ) (fun _ => ((1 / 2 : ℝ) : ℂ)) α
    (fun i => by cases i; exacts [hS.conjTranspose, hS]) hα (by
      rw [Fintype.sum_bool, Complex.norm_real]; norm_num; linarith)
  rw [← hS', Fintype.sum_bool, Fintype.card_sum, Fintype.card_bool] at h5
  set T' := C₁ * (Fintype.card V + Fintype.card B + 2 + (T + T) + 1) ^ K₁ with hT'
  obtain ⟨X, hX, h6⟩ := (h2 (V ⊕ B) T' α S' hH h5 t δ hδ hδ1).exists_block
  have hM : (1 : ℝ) ≤ T + Fintype.card V + Fintype.card B + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) T, Nat.cast_nonneg (α := ℝ) (Fintype.card V),
      Nat.cast_nonneg (α := ℝ) (Fintype.card B)]
  have hb : ⌈C₂ * ((1 + α * |t|) * (T' + Fintype.card (V ⊕ B) + 1) * (1 + Real.log (1 / δ))) ^ K₂⌉₊ ≤
      ⌈((C₂ * (2 * (C₁ + 1) * 4 ^ K₁) ^ K₂ : ℕ) : ℝ) * ((1 + α * |t|) *
        (T + Fintype.card V + Fintype.card B + 1) * (1 + Real.log (1 / δ))) ^ ((K₁ + 2) * K₂)⌉₊ := by
    refine Nat.ceil_le_ceil ?_
    have := poly_comp (a := 1 + α * |t|) (l := 1 + Real.log (1 / δ))
      (M := T + Fintype.card V + Fintype.card B + 1) (C₁ := 2 * (C₁ + 1) * 4 ^ K₁)
      (C₂ := C₂) (by linarith [mul_nonneg hα.le (abs_nonneg t)])
      (by linarith [Real.log_nonneg (one_le_one_div hδ hδ1)]) hM (by positivity) (by positivity) (K₁ + 1) K₂
      (M' := T' + Fintype.card (V ⊕ B) + 1) (by positivity) ?_
    · refine this.trans (le_of_eq ?_)
      push_cast; ring
    · set M : ℝ := T + Fintype.card V + Fintype.card B + 1 with hMdef
      have e3 : (T' : ℝ) ≤ C₁ * 4 ^ K₁ * M ^ K₁ := by
        rw [hT']; push_cast
        rw [mul_assoc, ← mul_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
        rw [hMdef]
        linarith [Nat.cast_nonneg (α := ℝ) T, Nat.cast_nonneg (α := ℝ) (Fintype.card V),
          Nat.cast_nonneg (α := ℝ) (Fintype.card B)]
      have e4 : (Fintype.card (V ⊕ B) : ℝ) + 1 ≤ M := by
        rw [hMdef, Fintype.card_sum]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) T]
      have e5 : (1 : ℝ) ≤ 4 ^ K₁ := one_le_pow₀ (by norm_num)
      have e6 : M ^ K₁ ≤ M ^ (K₁ + 1) := pow_le_pow_right₀ hM (by omega)
      have e7 : M ≤ M ^ (K₁ + 1) := le_self_pow₀ hM (by omega)
      calc (T' : ℝ) + Fintype.card (V ⊕ B) + 1 ≤ C₁ * 4 ^ K₁ * M ^ K₁ + M := by linarith
        _ ≤ C₁ * 4 ^ K₁ * M ^ (K₁ + 1) + 1 * 4 ^ K₁ * M ^ (K₁ + 1) := by
            gcongr
            calc M ≤ 1 * 1 * M ^ (K₁ + 1) := by linarith
              _ ≤ 1 * 4 ^ K₁ * M ^ (K₁ + 1) := by gcongr
        _ ≤ 2 * (C₁ + 1) * 4 ^ K₁ * M ^ (K₁ + 1) := by
            have : 0 ≤ (C₁ + 1) * 4 ^ K₁ * M ^ (K₁ + 1) := by positivity
            nlinarith
  refine ⟨fun b => Words.norm_le_one_of_unitary (exp_I_smul_mem_unitary (hA b) t), X, hX.mono hb hb, ?_⟩
  rw [← exp_smul_choice, one_mul]
  calc ‖X - NormedSpace.exp ((Complex.I * t) • choice A)‖ ≤ ‖X - NormedSpace.exp ((Complex.I * t) • S')‖ +
        ‖NormedSpace.exp ((Complex.I * t) • S') - NormedSpace.exp ((Complex.I * t) • choice A)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ + |t| * (α * ε) := add_le_add h6 ((norm_exp_sub_exp_le hH hAH t).trans
        (mul_le_mul_of_nonneg_left h4 (abs_nonneg t)))
    _ = _ := by ring

variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  {q : ℕ} [NeZero q] {d d₁ w w₁ : ℕ} {β ε ε₁ : ℝ}

/-- **Heisenberg evolutions of a family**, from the family of the unitaries. -/
theorem heisenberg {K P : Word B q → Op V q} {t : ℝ} (hK : ∀ b, (K b).IsHermitian)
    (hU : HasFamily d₁ w₁ 1 ε₁ fun b => NormedSpace.exp ((Complex.I * t) • K b)) (hP : HasFamily d w β ε P) :
    HasFamily (d₁ + d + d₁) (w₁ + w + w₁) β (ε₁ + ε + ε₁) fun b => GibbsDepth.evo (K b) t (P b) :=
  ((hU.mul hP).mul hU.conjTranspose).of_eq le_rfl le_rfl (by ring) le_rfl fun b => by
    rw [EvoAux.conjTranspose_exp_I (hK b)]
    rfl

end HasFamily

/-! ### Scalar families -/

section Scalars
variable {V G : Type*} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] {q : ℕ} [NeZero q]

/-- A family of multiples of the identity that depends on the letter of one spin. -/
theorem HasBlock.letter (hq : 2 ≤ q) (g : G) {u : Fin q → ℂ} (hu : ∀ a, ‖u a‖ ≤ 1) :
    HasBlock (synthDepth q 2) 1 1 (GibbsDepth.choice fun x : Word G q => u (x g) • (1 : Op V q)) := by
  let f : Fin 1 ↪ V ⊕ G := ⟨fun _ => Sum.inr g, fun i j _ => Subsingleton.elim i j⟩
  have e : GibbsDepth.choice (fun x : Word G q => u (x g) • (1 : Op V q)) =
      extendOp f (diagonal fun a : Word (Fin 1) q => u (a 0)) := by
    refine (choice_ext fun v v' b b' => ?_).symm
    rw [extendOp_apply, diagonal_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ← ite_and, ← ite_and]
    refine WordPhase.ite_congr' ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · have h1 : (Sum.elim v b : Word (V ⊕ G) q) = Sum.elim v' b' := by
        funext x
        by_cases hx : x ∈ univ.map f
        · obtain ⟨i, -, rfl⟩ := mem_map.mp hx
          exact congrFun h.2 i
        · exact h.1 x hx
      have h2 := BlockRegisters.elim_injective_iff.mp h1
      exact ⟨h2.2, h2.1⟩
    · rw [h.1, h.2]
      exact ⟨fun _ _ => rfl, rfl⟩
  have hs : SupportedOn (univ.map f) (GibbsDepth.choice fun x : Word G q => u (x g) • (1 : Op V q)) := by
    rw [e]; exact supportedOn_extendOp f (SupportedOn.univ _)
  have h := HasBlock.of_norm_le hq hs one_pos (norm_choice_le zero_le_one fun x => by
    rw [norm_smul]; exact mul_le_one₀ (hu _) (norm_nonneg _) norm_one_matrix_le)
  rwa [card_map, card_univ, Fintype.card_fin] at h

/-- **Products of functions of the letters.** The family of the multiples `∏ u g (x g)` of the identity has a
block at scale one if all factors are bounded by one. -/
theorem HasBlock.letter_prod (hq : 2 ≤ q) {u : G → Fin q → ℂ} (hu : ∀ g a, ‖u g a‖ ≤ 1) :
    HasBlock (Fintype.card G * synthDepth q 2) (Fintype.card G) 1
      (GibbsDepth.choice fun x : Word G q => (∏ g, u g (x g)) • (1 : Op V q)) := by
  have h := HasBlock.list_prod (l := (univ : Finset G).toList) fun g _ =>
    HasBlock.letter (V := V) (G := G) hq g (hu g)
  have e : ((univ : Finset G).toList.map fun g =>
      GibbsDepth.choice fun x : Word G q => u g (x g) • (1 : Op V q)).prod =
        GibbsDepth.choice fun x : Word G q => (∏ g, u g (x g)) • (1 : Op V q) := by
    have h1 (l : List G) :
        (l.map fun g => GibbsDepth.choice fun x : Word G q => u g (x g) • (1 : Op V q)).prod =
        GibbsDepth.choice fun x : Word G q => ((l.map fun g => u g (x g)).prod) • (1 : Op V q) := by
      induction l with
      | nil => simp only [List.map_nil, List.prod_nil, one_smul, choice_one]
      | cons g l ih =>
        rw [List.map_cons, List.prod_cons, ih, choice_mul]
        congr 1
        funext x
        rw [List.map_cons, List.prod_cons, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    rw [h1]
    congr 1
    funext x
    rw [prod_map_toList]
  rw [e] at h
  simpa only [List.map_const', length_toList, card_univ, List.sum_replicate, smul_eq_mul, mul_one,
    List.prod_replicate, one_pow] using h

variable {r : G → ℝ}

/-- **Exponentials of the stored number.** `x ↦ e^{-c r(x)}` at scale one. -/
theorem HasBlock.exp_digitSum (hq : 2 ≤ q) (hr : ∀ g, 0 ≤ r g) {c : ℝ} (hc : 0 ≤ c) :
    HasBlock (Fintype.card G * synthDepth q 2) (Fintype.card G) 1
      (GibbsDepth.choice fun x : Word G q => ((Real.exp (-(c * digitSum r x)) : ℝ) : ℂ) • (1 : Op V q)) := by
  have h := HasBlock.letter_prod (V := V) (G := G) hq
    (u := fun g a => ((Real.exp (-(c * if a = 1 then r g else 0)) : ℝ) : ℂ)) fun g a => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      split_ifs
      · exact neg_nonpos.mpr (mul_nonneg hc (hr g))
      · simp
  convert h using 4 with x
  rw [← Complex.ofReal_prod, ← Real.exp_sum, digitSum, mul_sum, sum_neg_distrib]

/-- **The stored number** `x ↦ r(x)` at the scale `s`, a bound for the sum of all place values. -/
theorem HasBlock.digitSum (hq : 2 ≤ q) (hr : ∀ g, 0 ≤ r g) {s : ℝ} (hs : 0 < s) (h : ∑ g, r g ≤ s) {m : ℕ}
    (hm : Fintype.card G + 2 ≤ 2 ^ m) :
    HasBlock (sumDepth q m (Fintype.card V + Fintype.card G + 1) (Fintype.card G * synthDepth q 2)) (1 + m) s
      (GibbsDepth.choice fun x : Word G q => ((GibbsDepth.digitSum r x : ℝ) : ℂ) • (1 : Op V q)) := by
  have h1 := HasBlock.sum hq (V := V ⊕ G) (ι := G) (D := fun _ => synthDepth q 2) (β := fun _ => 1)
    (fun g => HasBlock.letter (V := V) (G := G) hq g (u := fun a => if a = 1 then 1 else 0) fun a => by
      dsimp only
      split_ifs
      · exact norm_one.le
      · exact norm_zero.trans_le zero_le_one) (c := fun g => ((r g : ℝ) : ℂ)) hs (by
      refine le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) h
      rw [mul_one, Complex.norm_real, Real.norm_of_nonneg (hr g)]) hm
  rw [sum_const, card_univ, smul_eq_mul, Fintype.card_sum] at h1
  convert h1 using 1
  simp only [choice_smul]
  rw [choice_sum]
  congr 1
  funext x
  simp only [smul_smul]
  rw [← sum_smul]
  congr 1
  rw [GibbsDepth.digitSum]
  push_cast
  refine sum_congr rfl fun g _ => ?_
  split_ifs <;> simp

/-- **One minus the exponential of the stored number** at scale two. -/
theorem HasBlock.one_sub_exp_digitSum (hq : 2 ≤ q) (hr : ∀ g, 0 ≤ r g) {c : ℝ} (hc : 0 ≤ c) :
    HasBlock
      (sumDepth q 2 (Fintype.card V + Fintype.card G + Fintype.card G) (Fintype.card G * synthDepth q 2))
      (Fintype.card G + 2) 2 (GibbsDepth.choice fun x : Word G q =>
        ((1 - Real.exp (-(c * GibbsDepth.digitSum r x)) : ℝ) : ℂ) • (1 : Op V q)) := by
  have h := (HasBlock.one (V := V ⊕ G) (q := q)).sub hq (HasBlock.exp_digitSum (V := V) hq hr hc)
  rw [Fintype.card_sum, zero_add, max_eq_right (Nat.zero_le _), one_add_one_eq_two] at h
  convert h using 1
  rw [← choice_one, choice_sub]
  congr 1
  funext x
  rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]

/-- **The number on a register** at the scale `κ 2^K`. -/
theorem HasBlock.regVal (hq : 2 ≤ q) {κ : ℝ} (hκ : 0 < κ) {K m : ℕ} (hm : K + 2 ≤ 2 ^ m) :
    HasBlock (sumDepth q m (Fintype.card V + K + 1) (K * synthDepth q 2)) (1 + m) (κ * 2 ^ K)
      (GibbsDepth.choice fun x : Word (Fin K) q => ((GibbsDepth.regVal κ x : ℝ) : ℂ) • (1 : Op V q)) := by
  have h := HasBlock.digitSum (V := V) (G := Fin K) hq (r := fun i => κ * 2 ^ (i : ℕ))
    (fun i => by positivity) (s := κ * 2 ^ K) (by positivity) (by
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i) K, geom_sum_eq (by norm_num)]
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      norm_num) (m := m) (by rwa [Fintype.card_fin])
  rwa [Fintype.card_fin] at h

/-- **The time `e^{-s}` as a scalar family**, where the clock `s` is the sum of the gaps on `j` registers of
`K` spins. It has an exact block at scale one. -/
theorem HasFamily.exp_clock (hq : 2 ≤ q) {κ : ℝ} (hκ : 0 ≤ κ) (j K : ℕ) :
    HasFamily (j * K * synthDepth q 2) (j * K) 1 0 fun x : Word (Fin j × Fin K) q =>
      ((Real.exp (-clock κ x) : ℝ) : ℂ) • (1 : Op V q) := by
  have h := (HasBlock.exp_digitSum (V := V) (G := Fin j × Fin K) hq (r := fun p => κ * 2 ^ (p.2 : ℕ))
    (fun p => by positivity) zero_le_one).hasFamily
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact h.congr fun x => by rw [one_mul]; rfl

end Scalars

/-! ### Averages over real registers -/

section ExpAverage
variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q]
  {d w K : ℕ} {α ε : ℝ}

/-- **Exponential averages of families.** The variable `g ≥ 0` of the family `H` is stored on a register of
`K` spins with step `κ`. The family is called once, and the average costs two layers. -/
theorem HasFamily.exp_average (hq : 2 ≤ q) {H : Word B q → ℝ → Op V q} {lam κ l : ℝ} (hlam : 0 < lam)
    (hκ : 0 < κ) (h : HasFamily d w α ε fun x : Word (B ⊕ Fin K) q =>
      H (fun b => x (Sum.inl b)) (regVal κ fun i => x (Sum.inr i)))
    (hM : ∀ b g, 0 ≤ g → ‖H b g‖ ≤ α)
    (hl : ∀ b g g', 0 ≤ g → 0 ≤ g' → ‖H b g - H b g'‖ ≤ α * l * |g - g'|) :
    HasFamily (d + 2) (K + w) α (ε + (l * κ + 2 * Real.exp (-(lam * (κ * 2 ^ K)))))
      fun b => ∫ g in Set.Ioi (0 : ℝ), ((lam * Real.exp (-(lam * g)) : ℝ) : ℂ) • H b g := by
  have h1 := h.average_product (p := fun i : Fin K => gapLetter (lam * (κ * 2 ^ (i : ℕ))))
    (fun i a => gapLetter_nonneg _ _) fun i => sum_gapLetter hq _
  rw [Fintype.card_fin] at h1
  refine h1.perturb (fun b => ?_) fun b => ?_
  · refine (norm_integral_le_of_norm_le ((BlockRegisters.integrableOn_exp_weight hlam 0).mul_const α)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun g hg => ?_))).trans
        (le_of_eq ?_)
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hM b g (le_of_lt hg)) (by positivity)
    · rw [integral_mul_const, BlockRegisters.integral_exp_weight_Ioi hlam, mul_zero, neg_zero, Real.exp_zero,
        one_mul]
  · rw [norm_sub_rev]
    refine (norm_integral_sub_register_le hq (F := H b) hlam hκ K (hM b) (hl b)).trans (le_of_eq ?_) |>.trans'
      (le_of_eq ?_)
    · ring
    · congr 2

/-- **Time integrals.** The integral of a family over the times between `0` and `t > 0` is
`t ∫_0^∞ e^{-g} f (t e^{-g}) dg`, an average over a register that stores `g`. The family is called once. -/
theorem HasFamily.time_integral (hq : 2 ≤ q) {f : Word B q → ℝ → Op V q} {t κ l : ℝ} (ht : 0 < t) (hκ : 0 < κ)
    (h : HasFamily d w α ε fun x : Word (B ⊕ Fin K) q =>
      f (fun b => x (Sum.inl b)) (t * Real.exp (-regVal κ fun i => x (Sum.inr i))))
    (hf : ∀ b, Continuous (f b)) (hM : ∀ b, ∀ s ∈ Set.Icc 0 t, ‖f b s‖ ≤ α)
    (hl : ∀ b, ∀ s ∈ Set.Icc 0 t, ∀ s' ∈ Set.Icc 0 t, ‖f b s - f b s'‖ ≤ α * l * |s - s'|) :
    HasFamily (d + 2) (K + w) (t * α) (ε + (t * l * κ + 2 * Real.exp (-(κ * 2 ^ K))))
      fun b => ∫ s in (0 : ℝ)..t, f b s := by
  have hmem (g : ℝ) (hg : 0 ≤ g) : t * Real.exp (-g) ∈ Set.Icc 0 t :=
    ⟨by positivity, mul_le_of_le_one_right ht.le (Real.exp_le_one_iff.mpr (by linarith))⟩
  have hl0 (b : Word B q) : 0 ≤ α * l := by
    have h1 := (norm_nonneg _).trans (hl b t ⟨ht.le, le_rfl⟩ 0 ⟨le_rfl, ht.le⟩)
    rw [sub_zero, abs_of_pos ht] at h1
    exact nonneg_of_mul_nonneg_left h1 ht
  have h1 := h.exp_average (H := fun b g => f b (t * Real.exp (-g))) (lam := 1) (l := t * l) hq one_pos hκ
    (fun b g hg => hM b _ (hmem g hg)) fun b g g' hg hg' => by
      refine (hl b _ (hmem g hg) _ (hmem g' hg')).trans ?_
      rw [← mul_sub, abs_mul, abs_of_pos ht]
      calc α * l * (t * |Real.exp (-g) - Real.exp (-g')|) ≤ α * l * (t * |g - g'|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_exp_neg_sub_le hg hg') ht.le) (hl0 b)
        _ = _ := by ring
  refine (h1.smul_pos ht).of_eq le_rfl le_rfl rfl (by rw [one_mul]) fun b => ?_
  rw [integral_eq_exp_average (hf b), ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun g _ => ?_
  dsimp only
  rw [smul_smul, ← Complex.ofReal_mul, one_mul, one_mul, ← Complex.coe_smul]

end ExpAverage

/-! ### One step -/

section Step
variable {V B R R' : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype R]
  [DecidableEq R] [Fintype R'] [DecidableEq R'] {q : ℕ} [NeZero q] {d w K : ℕ} {α ε : ℝ}

/-- The depth that is added by one step with a gap and a sum over a register. -/
def stepDepth (q r r' : ℕ) : ℕ := 2 * synthDepth q (r + (r' + 2)) + 2

/-- **One step.** An integral over a gap `g ≥ 0` with the weight `e^{-lam g}` and a sum over the words `y` on
the register `R'`, with coefficients that depend on a few outer registers. The family `H` is called once. -/
theorem HasFamily.step (hq : 2 ≤ q) (e : R ↪ B) {H : Word B q → ℝ → Word R' q → Op V q}
    {c : Word R q → Word R' q → ℂ} {γ lam κ l : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hκ : 0 < κ)
    (h : HasFamily d w α ε fun x : Word (B ⊕ (Fin K ⊕ R')) q => H (fun b => x (Sum.inl b))
      (regVal κ fun i => x (Sum.inr (Sum.inl i))) fun i => x (Sum.inr (Sum.inr i)))
    (hc : ∀ b, ∑ y, ‖c b y‖ ≤ γ) (hl : 0 ≤ l) (hH : ∀ b y, LipBound α l fun g => H b g y) :
    HasFamily (d + stepDepth q (Fintype.card R) (Fintype.card R')) (w + (K + Fintype.card R' + 2))
      (γ * α / lam) (ε + (l * κ + 2 * Real.exp (-(lam * (κ * 2 ^ K)))))
      fun b => ∫ g in Set.Ioi (0 : ℝ), ((Real.exp (-(lam * g)) : ℝ) : ℂ) •
        ∑ y, c (fun i => b (e i)) y • H b g y := by
  -- the sum over the register `R'`
  let f : B ⊕ (Fin K ⊕ R') ↪ (B ⊕ Fin K) ⊕ R' := (Equiv.sumAssoc B (Fin K) R').symm.toEmbedding
  have h1 := (h.reindex f).sum_register hq (e.trans Function.Embedding.inl) hγ hc
  -- the integral over the gap
  have h2 := h1.exp_average (B := B) hq (H := fun b g => ∑ y, c (fun i => b (e i)) y • H b g y) (l := l)
    hlam hκ (fun b g hg => ((LipBound.sum_smul (hc _) h.pos.le hl fun y => hH b y).bound g hg))
    fun b g g' hg hg' => (LipBound.sum_smul (hc _) h.pos.le hl fun y => hH b y).lip g g' hg hg'
  refine (h2.smul_pos (inv_pos.mpr hlam)).of_eq (by rw [stepDepth]; omega) (by omega) (by field_simp) le_rfl
    fun b => ?_
  rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun g _ => ?_
  simp only [smul_smul, ← Complex.ofReal_mul]
  congr 2
  field_simp

end Step

/-! ### Nested averages -/

section Words
variable {V R R' : Type*} [Fintype V] [DecidableEq V] [Fintype R]
  [DecidableEq R] [Fintype R'] [DecidableEq R'] {q : ℕ} [NeZero q] {d₀ d₁ d₂ w₀ w₁ w₂ K : ℕ}

/-- **Nested averages.** `X (k+1)` at the clock `s ≥ 0` and the label `b` is the average over a gap `g`, with
the weight `e^{-(k+1) g}`, and the sum over the words `y` on the register `R'` of
`F X_k F'`, where `X_k` is taken at the clock `s + g` and at the label that is a part of `y`. Every level is
called once by the next one, so the costs add. The scales are those of an exponential series. -/
theorem HasFamily.nested (hq : 2 ≤ q) {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (r : R ↪ R')
    {X : ℕ → ℝ → Word R q → Op V q} {F F' : ℕ → ℝ → ℝ → Word R q → Word R' q → Op V q}
    {c : ℕ → Word R q → Word R' q → ℂ} {α₀ β₁ β₂ γ ε₀ ε₁ ε₂ l₀ l₁ l₂ : ℝ} (hγ : 0 < γ)
    (hX : ∀ k < n, ∀ s, 0 ≤ s → ∀ b, X (k + 1) s b = ∫ g in Set.Ioi (0 : ℝ),
      ((Real.exp (-((k + 1) * g)) : ℝ) : ℂ) • ∑ y, c k b y •
        (F k s (s + g) b y * X k (s + g) (fun i => y (r i)) * F' k s (s + g) b y))
    (hc : ∀ k < n, ∀ b, ∑ y, ‖c k b y‖ ≤ γ)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hl₀ : 0 ≤ l₀) (hX₀ : ∀ b, LipBound α₀ l₀ fun s => X 0 s b)
    (hF : ∀ k < n, ∀ b y, LipBound₂ β₁ l₁ fun s u => F k s u b y)
    (hF' : ∀ k < n, ∀ b y, LipBound₂ β₂ l₂ fun s u => F' k s u b y)
    (h₀ : ∀ j ≤ n, HasFamily d₀ w₀ α₀ ε₀ fun x : Word ((Fin j × Fin K) ⊕ R) q =>
      X 0 (clock κ fun p => x (Sum.inl p)) fun i => x (Sum.inr i))
    (h₁ : ∀ k j, k + j < n → HasFamily d₁ w₁ β₁ ε₁
      fun x : Word (((Fin j × Fin K) ⊕ R) ⊕ (Fin K ⊕ R')) q =>
        F k (clock κ fun p => x (Sum.inl (Sum.inl p)))
          (clock κ (fun p => x (Sum.inl (Sum.inl p))) + regVal κ fun i => x (Sum.inr (Sum.inl i)))
          (fun i => x (Sum.inl (Sum.inr i))) fun i => x (Sum.inr (Sum.inr i)))
    (h₂ : ∀ k j, k + j < n → HasFamily d₂ w₂ β₂ ε₂
      fun x : Word (((Fin j × Fin K) ⊕ R) ⊕ (Fin K ⊕ R')) q =>
        F' k (clock κ fun p => x (Sum.inl (Sum.inl p)))
          (clock κ (fun p => x (Sum.inl (Sum.inl p))) + regVal κ fun i => x (Sum.inr (Sum.inl i)))
          (fun i => x (Sum.inl (Sum.inr i))) fun i => x (Sum.inr (Sum.inr i))) :
    ∀ k j, k + j ≤ n →
      HasFamily (d₀ + k * (d₁ + d₂ + stepDepth q (Fintype.card R) (Fintype.card R')))
        (w₀ + k * (w₁ + w₂ + (K + Fintype.card R' + 2))) (α₀ * (γ * (β₁ * β₂)) ^ k / k.factorial)
        (ε₀ + k * (ε₁ + ε₂ + ((l₀ + 2 * n * (l₁ + l₂)) * κ + 2 * Real.exp (-(κ * 2 ^ K)))))
        fun x : Word ((Fin j × Fin K) ⊕ R) q =>
          X k (clock κ fun p => x (Sum.inl p)) fun i => x (Sum.inr i) := by
  -- the bounds of all levels
  have hb : ∀ k ≤ n, ∀ b, LipBound (α₀ * (γ * (β₁ * β₂)) ^ k / k.factorial) (l₀ + 2 * k * (l₁ + l₂))
      fun s => X k s b := by
    intro k
    induction k with
    | zero =>
      intro _ b
      simpa using hX₀ b
    | succ k ih =>
      intro hk b
      have hk' : k < n := hk
      have h3 (y : Word R' q) := ih hk'.le fun i => y (r i)
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      have hL : 0 ≤ l₀ + 2 * k * (l₁ + l₂) := by positivity
      have h4 := LipBound.integral (H := fun s g => ∑ y, c k b y •
        (F k s (s + g) b y * X k (s + g) (fun i => y (r i)) * F' k s (s + g) b y)) hk1
        (fun g hg => LipBound.sum_smul (hc k hk' b) (mul_nonneg (mul_nonneg
          (((hF k hk' b 0).shift hg).nonneg) (h3 0).nonneg) ((hF' k hk' b 0).shift hg).nonneg)
          (by positivity) fun y => (((hF k hk' b y).shift hg).mul
            (((h3 y).comp_add hg).congr fun s _ => by rw [add_comm g s])).mul ((hF' k hk' b y).shift hg))
        (fun s hs => LipBound.sum_smul (hc k hk' b) (mul_nonneg (mul_nonneg
          (((hF k hk' b 0).gap hs).nonneg) (h3 0).nonneg) ((hF' k hk' b 0).gap hs).nonneg)
          (by positivity) fun y => (((hF k hk' b y).gap hs).mul ((h3 y).comp_add hs)).mul
            ((hF' k hk' b y).gap hs))
      have h5 := h4.congr (f' := fun s => X (k + 1) s b) fun s hs => (hX k hk' s hs b).symm
      have e1 : γ * (β₁ * (α₀ * (γ * (β₁ * β₂)) ^ k / k.factorial) * β₂) / (k + 1) =
          α₀ * (γ * (β₁ * β₂)) ^ (k + 1) / (k + 1).factorial := by
        have : (k.factorial : ℝ) ≠ 0 := by positivity
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        field_simp
      rw [e1] at h5
      refine h5.mono (le_of_eq ?_)
      push_cast; ring
  -- the families
  intro k
  induction k with
  | zero =>
    intro j hj
    refine (h₀ j (by omega)).of_eq (by omega) (by omega) (by simp) (by simp) fun _ => rfl
  | succ k ih =>
    intro j hj
    have hk : k < n := by omega
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    -- the family of the level `k` on its registers
    let f : (Fin (j + 1) × Fin K) ⊕ R ↪ ((Fin j × Fin K) ⊕ R) ⊕ (Fin K ⊕ R') :=
      ⟨Sum.elim (fun p => Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun i => Sum.inr (Sum.inl i))
        (lastGap j K p)) fun i => Sum.inr (Sum.inr (r i)), by
        have h5 : Function.Injective (Sum.elim (fun a : Fin j × Fin K => (Sum.inl (Sum.inl a) :
            ((Fin j × Fin K) ⊕ R) ⊕ (Fin K ⊕ R'))) fun i => Sum.inr (Sum.inl i)) := by
          rintro (a | a) (b | b) h <;> simp_all
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl ((lastGap j K).injective (h5 h))
        · dsimp only [Sum.elim_inl, Sum.elim_inr] at h
          rcases h6 : lastGap j K a with z | z <;> rw [h6] at h <;> simp at h
        · dsimp only [Sum.elim_inl, Sum.elim_inr] at h
          rcases h6 : lastGap j K b with z | z <;> rw [h6] at h <;> simp at h
        · simpa using h⟩
    have h3 := (ih (j + 1) (by omega)).reindex f
    have h4 := ((h₁ k j (by omega)).mul h3).mul (h₂ k j (by omega))
    have hcl (x : Word (((Fin j × Fin K) ⊕ R) ⊕ (Fin K ⊕ R')) q) :
        (clock κ fun p => x (f (Sum.inl p))) = clock κ (fun p => x (Sum.inl (Sum.inl p))) +
          regVal κ fun i => x (Sum.inr (Sum.inl i)) :=
      clock_lastGap κ fun z => x (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun i => Sum.inr (Sum.inl i)) z)
    set L := l₀ + 2 * n * (l₁ + l₂) with hL
    have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hLk : l₁ + (l₀ + 2 * k * (l₁ + l₂)) + l₂ ≤ L := by
      rw [hL]
      nlinarith [mul_le_mul_of_nonneg_right hkn (add_nonneg hl₁ hl₂), add_nonneg hl₁ hl₂]
    have hL0 : 0 ≤ L := by rw [hL]; positivity
    let H : Word ((Fin j × Fin K) ⊕ R) q → ℝ → Word R' q → Op V q := fun b g y =>
      F k (clock κ fun p => b (Sum.inl p)) (clock κ (fun p => b (Sum.inl p)) + g) (fun i => b (Sum.inr i)) y *
        X k (clock κ (fun p => b (Sum.inl p)) + g) (fun i => y (r i)) *
        F' k (clock κ fun p => b (Sum.inl p)) (clock κ (fun p => b (Sum.inl p)) + g)
          (fun i => b (Sum.inr i)) y
    have h5 := (h4.congr (A₂ := fun x => H (fun b => x (Sum.inl b))
      (regVal κ fun i => x (Sum.inr (Sum.inl i))) fun i => x (Sum.inr (Sum.inr i)))
      fun x => by rw [hcl]; rfl).step hq (Function.Embedding.inr)
        (c := c k) hγ hk1 hκ (hc k hk) hL0 fun b y => (((hF k hk _ y).gap (clock_nonneg hκ.le _)).mul
          ((hb k hk.le _).comp_add (clock_nonneg hκ.le _))).mul
            ((hF' k hk _ y).gap (clock_nonneg hκ.le _)) |>.mono hLk
    refine h5.of_eq (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega) ?_ ?_ fun x => ?_
    · have : (k.factorial : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    · have h6 : Real.exp (-((k + 1) * (κ * 2 ^ K))) ≤ Real.exp (-(κ * 2 ^ K)) := by
        refine Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left (by positivity) ?_))
        linarith [Nat.cast_nonneg (α := ℝ) k]
      push_cast
      linarith
    · exact (hX k hk _ (clock_nonneg hκ.le _) _).symm

end Words

section NestedComm
variable {V R R' : Type*} [Fintype V] [DecidableEq V] [Fintype R]
  [DecidableEq R] [Fintype R'] [DecidableEq R'] {q : ℕ} [NeZero q] {d₀ d₁ d₂ d₃ w₀ w₁ w₂ w₃ K : ℕ}

omit [NeZero q] in
theorem BlockRegisters.sum_word_one {M : Type*} [AddCommMonoid M] (f : Word (R' ⊕ Fin 1) q → M) :
    ∑ z, f z = ∑ y : Word R' q, ∑ a : Fin q, f (Sum.elim y fun _ => a) := by
  rw [← (Equiv.sumArrowEquivProdArrow R' (Fin 1) (Fin q)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [← (Equiv.funUnique (Fin 1) (Fin q)).symm.sum_comp]
  rfl

/-- **Nested averages of commutators.** The version of `HasFamily.nested` for steps of the form
`W (X_k Y - Y X_k) W'`, as in the expansions of Lieb and Robinson. Every level is called once by the next
one. The number `N` bounds the number of all spins. -/
theorem HasFamily.nested_comm (hq : 2 ≤ q) {n N : ℕ} {κ : ℝ} (hκ : 0 < κ) (r : R ↪ R')
    {X : ℕ → ℝ → Word R q → Op V q} {W W' Y : ℕ → ℝ → ℝ → Word R q → Word R' q → Op V q}
    {c : ℕ → Word R q → Word R' q → ℂ} {α₀ β₁ β₂ η γ ε₀ ε₁ ε₂ ε₃ l₀ l₁ l₂ l₃ : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hX : ∀ k < n, ∀ s, 0 ≤ s → ∀ b, X (k + 1) s b = ∫ g in Set.Ioi (0 : ℝ),
      ((Real.exp (-((k + 1) * g)) : ℝ) : ℂ) • ∑ y, c k b y • (W k s (s + g) b y *
        (X k (s + g) (fun i => y (r i)) * Y k s (s + g) b y -
          Y k s (s + g) b y * X k (s + g) fun i => y (r i)) * W' k s (s + g) b y))
    (hc : ∀ k < n, ∀ b, ∑ y, ‖c k b y‖ ≤ γ) (hl₀ : 0 ≤ l₀) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hl₃ : 0 ≤ l₃)
    (hX₀ : ∀ b, LipBound α₀ l₀ fun s => X 0 s b)
    (hW : ∀ k < n, ∀ b y, LipBound₂ β₁ l₁ fun s u => W k s u b y)
    (hW' : ∀ k < n, ∀ b y, LipBound₂ β₂ l₂ fun s u => W' k s u b y)
    (hY : ∀ k < n, ∀ b y, LipBound₂ η l₃ fun s u => Y k s u b y)
    (h₀ : ∀ j ≤ n, HasFamily d₀ w₀ α₀ ε₀ fun x : Word ((Fin j × Fin K) ⊕ R) q =>
      X 0 (clock κ fun p => x (Sum.inl p)) fun i => x (Sum.inr i))
    (h₁ : ∀ k j, k + j < n → HasFamily d₁ w₁ β₁ ε₁
      fun x : Word (((Fin j × Fin K) ⊕ R) ⊕ (Fin K ⊕ R')) q =>
        W k (clock κ fun p => x (Sum.inl (Sum.inl p)))
          (clock κ (fun p => x (Sum.inl (Sum.inl p))) + regVal κ fun i => x (Sum.inr (Sum.inl i)))
          (fun i => x (Sum.inl (Sum.inr i))) fun i => x (Sum.inr (Sum.inr i)))
    (h₂ : ∀ k j, k + j < n → HasFamily d₂ w₂ β₂ ε₂
      fun x : Word (((Fin j × Fin K) ⊕ R) ⊕ (Fin K ⊕ R')) q =>
        W' k (clock κ fun p => x (Sum.inl (Sum.inl p)))
          (clock κ (fun p => x (Sum.inl (Sum.inl p))) + regVal κ fun i => x (Sum.inr (Sum.inl i)))
          (fun i => x (Sum.inl (Sum.inr i))) fun i => x (Sum.inr (Sum.inr i)))
    (h₃ : ∀ k j, k + j < n → HasFamily d₃ w₃ η ε₃
      fun x : Word (((Fin j × Fin K) ⊕ R) ⊕ (Fin K ⊕ R')) q =>
        Y k (clock κ fun p => x (Sum.inl (Sum.inl p)))
          (clock κ (fun p => x (Sum.inl (Sum.inl p))) + regVal κ fun i => x (Sum.inr (Sum.inl i)))
          (fun i => x (Sum.inl (Sum.inr i))) fun i => x (Sum.inr (Sum.inr i)))
    (hN : Fintype.card V + (n * K + Fintype.card R + Fintype.card R') + w₃ ≤ N) :
    ∀ k j, k + j ≤ n →
      HasFamily
        (d₀ + k * (d₁ + d₂ + 2 * switchDepth q N d₃ + stepDepth q (Fintype.card R) (Fintype.card R' + 1)))
        (w₀ + k * (w₁ + w₂ + 2 * w₃ + (K + Fintype.card R' + 3)))
        (α₀ * (2 * γ * (β₁ * β₂ * η)) ^ k / k.factorial)
        (ε₀ + k * (ε₁ + ε₂ + 2 * ε₃ + ((l₀ + 2 * n * (l₁ + l₂ + 2 * l₃)) * κ + 2 * Real.exp (-(κ * 2 ^ K)))))
        fun x : Word ((Fin j × Fin K) ⊕ R) q =>
          X k (clock κ fun p => x (Sum.inl p)) fun i => x (Sum.inr i) := by
  classical
  have h10 := one_ne_zero_letter hq
  have hη' : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hηn : ‖(η : ℂ) • (1 : Op V q)‖ ≤ η := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le]
    exact mul_le_of_le_one_right hη.le norm_one_matrix_le
  -- the sign and the position of `Y` are controlled by one more register spin
  let sg : Fin q → ℂ := fun a => if a = 0 then 1 else if a = 1 then -1 else 0
  have hsg : ∑ a, ‖sg a‖ = 2 := by
    have e (a : Fin q) : ‖sg a‖ = (if a = 0 then 1 else 0) + if a = 1 then 1 else 0 := by
      by_cases h0 : a = 0
      · subst h0
        simp only [sg, if_true, if_neg h10.symm, norm_one, add_zero]
      · simp only [sg, if_neg h0, zero_add]
        split_ifs
        · rw [norm_neg, norm_one]
        · rw [norm_zero]
    rw [sum_congr rfl fun a _ => e a, sum_add_distrib, sum_ite_eq' univ, sum_ite_eq' univ,
      if_pos (mem_univ _), if_pos (mem_univ _)]
    norm_num
  let F : ℕ → ℝ → ℝ → Word R q → Word (R' ⊕ Fin 1) q → Op V q := fun k s u b z =>
    W k s u b (fun i => z (Sum.inl i)) *
      if z (Sum.inr 0) = 0 then (η : ℂ) • 1 else Y k s u b fun i => z (Sum.inl i)
  let F' : ℕ → ℝ → ℝ → Word R q → Word (R' ⊕ Fin 1) q → Op V q := fun k s u b z =>
    (if z (Sum.inr 0) = 0 then Y k s u b fun i => z (Sum.inl i) else (η : ℂ) • 1) *
      W' k s u b fun i => z (Sum.inl i)
  let c' : ℕ → Word R q → Word (R' ⊕ Fin 1) q → ℂ := fun k b z =>
    c k b (fun i => z (Sum.inl i)) * (sg (z (Sum.inr 0)) * (η : ℂ)⁻¹)
  have hconst (B : Type _) [Fintype B] [DecidableEq B] (hε₃ : 0 ≤ ε₃) :
      HasFamily d₃ w₃ η ε₃ fun _ : Word B q => (η : ℂ) • (1 : Op V q) :=
    (HasFamily.one.smul_pos hη).of_eq (Nat.zero_le _) (Nat.zero_le _) (mul_one η) hε₃ fun _ => rfl
  -- the registers
  let f (j : ℕ) : (((Fin j × Fin K) ⊕ R) ⊕ (Fin K ⊕ R')) ⊕ Fin 1 ↪
      ((Fin j × Fin K) ⊕ R) ⊕ (Fin K ⊕ (R' ⊕ Fin 1)) :=
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr (Equiv.sumAssoc _ _ _))).toEmbedding
  have hsw {j : ℕ} (hj : j < n) : switchDepth q (Fintype.card V +
      Fintype.card (((Fin j × Fin K) ⊕ R) ⊕ (Fin K ⊕ R')) + w₃) d₃ ≤ switchDepth q N d₃ := by
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (le_trans ?_ hN)))
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this
    omega
  have key := HasFamily.nested (V := V) (R := R) (R' := R' ⊕ Fin 1) (K := K) (n := n) hq hκ
    (r.trans Function.Embedding.inl) (X := X) (F := F) (F' := F') (c := c') (γ := 2 * γ / η) (α₀ := α₀)
    (β₁ := β₁ * η) (β₂ := η * β₂) (ε₀ := ε₀) (ε₁ := ε₁ + ε₃) (ε₂ := ε₃ + ε₂) (l₀ := l₀) (l₁ := l₁ + l₃)
    (l₂ := l₃ + l₂) (d₀ := d₀) (w₀ := w₀) (d₁ := d₁ + switchDepth q N d₃) (w₁ := w₁ + w₃)
    (d₂ := switchDepth q N d₃ + d₂) (w₂ := w₃ + w₂) (by positivity)
    (fun k hk s hs b => by
      rw [hX k hk s hs b]
      refine setIntegral_congr_fun measurableSet_Ioi fun g _ => ?_
      dsimp only
      congr 1
      rw [sum_word_one]
      refine sum_congr rfl fun y _ => ?_
      have e (a : Fin q) : c' k b (Sum.elim y fun _ => a) • (F k s (s + g) b (Sum.elim y fun _ => a) *
          (X k (s + g) fun i => (Sum.elim y fun _ => a : Word (R' ⊕ Fin 1) q)
            ((r.trans Function.Embedding.inl) i)) * F' k s (s + g) b (Sum.elim y fun _ => a)) =
          (if a = 0 then c k b y • (W k s (s + g) b y * (X k (s + g) (fun i => y (r i)) * Y k s (s + g) b y) *
            W' k s (s + g) b y) else 0) + if a = 1 then -(c k b y • (W k s (s + g) b y *
              (Y k s (s + g) b y * X k (s + g) fun i => y (r i)) * W' k s (s + g) b y)) else 0 := by
        have e0 : (fun i => (Sum.elim y fun _ => a : Word (R' ⊕ Fin 1) q) (Sum.inl i)) = y := rfl
        have e1 : (Sum.elim y fun _ => a : Word (R' ⊕ Fin 1) q) (Sum.inr 0) = a := rfl
        have e2 : (fun i => (Sum.elim y fun _ => a : Word (R' ⊕ Fin 1) q)
          ((r.trans Function.Embedding.inl) i)) = fun i => y (r i) := rfl
        simp only [c', F, F', e0, e1, e2]
        by_cases h0 : a = 0
        · subst h0
          simp only [sg, if_true, if_neg h10.symm, add_zero, one_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, smul_smul]
          rw [mul_assoc, inv_mul_cancel₀ hη', mul_one]
          simp only [Matrix.mul_assoc]
        · by_cases h1 : a = 1
          · simp only [sg, if_neg h0, if_pos h1, zero_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
              smul_smul]
            rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hη', mul_one, mul_neg_one, neg_smul]
            simp only [Matrix.mul_assoc]
          · simp only [sg, if_neg h0, if_neg h1, zero_mul, mul_zero, zero_smul, add_zero]
      rw [sum_congr rfl fun a _ => e a, sum_add_distrib, sum_ite_eq' univ, sum_ite_eq' univ,
        if_pos (mem_univ _), if_pos (mem_univ _), ← sub_eq_add_neg, ← smul_sub, Matrix.mul_sub,
        Matrix.sub_mul])
    (fun k hk b => by
      rw [sum_word_one]
      have e (y : Word R' q) : ∑ a : Fin q, ‖c' k b (Sum.elim y fun _ => a)‖ = ‖c k b y‖ * (2 * η⁻¹) := by
        have e1 (a : Fin q) : ‖c' k b (Sum.elim y fun _ => a)‖ = ‖sg a‖ * (‖c k b y‖ * η⁻¹) := by
          change ‖c k b y * (sg a * (η : ℂ)⁻¹)‖ = _
          rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hη.le]
          ring
        rw [sum_congr rfl fun a _ => e1 a, ← sum_mul, hsg]
        ring
      rw [sum_congr rfl fun y _ => e y, ← sum_mul]
      calc _ ≤ γ * (2 * η⁻¹) := mul_le_mul_of_nonneg_right (hc k hk b) (by positivity)
        _ = _ := by ring)
    (by positivity) (by positivity) hl₀ hX₀
    (fun k hk b z => by
      refine (hW k hk b _).mul (F₂ := fun s u => if z (Sum.inr 0) = 0 then (η : ℂ) • 1 else
        Y k s u b fun i => z (Sum.inl i)) ?_
      by_cases h0 : z (Sum.inr 0) = 0
      · simp only [if_pos h0]
        exact (LipBound₂.const hηn).mono hl₃
      · simp only [if_neg h0]
        exact hY k hk b _)
    (fun k hk b z => by
      refine LipBound₂.mul (F₁ := fun s u => if z (Sum.inr 0) = 0 then Y k s u b fun i => z (Sum.inl i) else
        (η : ℂ) • 1) ?_ (hW' k hk b _)
      by_cases h0 : z (Sum.inr 0) = 0
      · simp only [if_pos h0]
        exact hY k hk b _
      · simp only [if_neg h0]
        exact (LipBound₂.const hηn).mono hl₃)
    h₀
    (fun k j hkj => by
      have h4 := h₃ k j hkj
      have h5 := (((h₁ k j hkj).reindex (Function.Embedding.inl.trans (f j))).mul
        (((hconst _ h4.error_nonneg).switch h4).reindex (f j)))
      refine h5.of_eq (Nat.add_le_add_left (hsw (by omega)) _) le_rfl rfl le_rfl fun x => rfl)
    (fun k j hkj => by
      have h4 := h₃ k j hkj
      have h5 := (((h4.switch (hconst _ h4.error_nonneg)).reindex (f j)).mul
        ((h₂ k j hkj).reindex (Function.Embedding.inl.trans (f j))))
      refine h5.of_eq (Nat.add_le_add_right (hsw (by omega)) _) le_rfl rfl le_rfl fun x => rfl)
  intro k j hkj
  refine (key k j hkj).of_eq ?_ ?_ ?_ ?_ fun _ => rfl
  · refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  · refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  · congr 3
    field_simp
  · refine le_of_eq ?_
    ring

end NestedComm

/-! ### Time-ordered exponentials -/

section Ordered
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {d w K : ℕ} {α ε κ l : ℝ}

/-- **The terms of the Dyson series.** If the generator at the times `e^{-s}` has blocks as a family over the
registers that store the gaps, then the term of degree `k` has a block at scale `α^k / k!`, up to a relative
error. The generator is called `k` times. -/
theorem exists_dyson_block (hq : 2 ≤ q) {A : ℝ → Op V q} (hA : Continuous A) {n : ℕ} (hκ : 0 < κ) (hl : 0 ≤ l)
    (hH : LipBound α l fun s => A (Real.exp (-s)))
    (h : ∀ j ≤ n, HasFamily d w α ε fun x : Word (Fin j × Fin K) q => A (Real.exp (-clock κ x)))
    {k : ℕ} (hk : k ≤ n) :
    ∃ S : Op V q, HasBlock (k * (d + stepDepth q 0 0)) (k * (w + (K + 2))) (α ^ k / k.factorial) S ∧
      ‖S - dyson A k 1‖ ≤
        α ^ k / k.factorial * (k * (ε + (2 * n * l * κ + 2 * Real.exp (-(κ * 2 ^ K))))) := by
  have h1 := HasFamily.nested (V := V) (R := Fin 0) (R' := Fin 0) (K := K) (n := n) hq hκ
    (Function.Embedding.refl _) (X := fun k s _ => gapTerm A k s) (F := fun _ _ _ _ _ => 1)
    (F' := fun _ _ u _ _ => A (Real.exp (-u))) (c := fun _ _ _ => 1) (α₀ := 1) (β₁ := 1) (β₂ := α) (γ := 1)
    (ε₀ := 0) (ε₁ := 0) (ε₂ := ε) (l₀ := 0) (l₁ := 0) (l₂ := l) (d₀ := 0) (w₀ := 0) (d₁ := 0) (w₁ := 0)
    (d₂ := d) (w₂ := w) one_pos
    (fun k _ s _ _ => by
      dsimp only
      rw [gapTerm_succ hA]
      simp only [Fintype.sum_unique, one_smul, Matrix.one_mul])
    (fun k _ _ => by simp) le_rfl hl le_rfl
    (fun _ => (LipBound.const norm_one_matrix_le).congr fun s _ => (gapTerm_zero A s).symm)
    (fun _ _ _ _ => LipBound₂.const norm_one_matrix_le) (fun _ _ _ _ => LipBound₂.snd hH)
    (fun j _ => HasFamily.one.congr fun _ => (gapTerm_zero A _).symm) (fun _ _ _ => HasFamily.one)
    (fun k j hkj => ((h (j + 1) (by omega)).reindex (laterGaps j K (Fin 0) (Fin 0))).congr fun x => by
      rw [clock_laterGaps]) k 0 (by omega)
  obtain ⟨S, hS, h2⟩ := h1.of_isEmpty (fun x => (isEmptyElim x : Fin q))
  have e : gapTerm A k (clock κ (fun p : Fin 0 × Fin K => (isEmptyElim p : Fin q))) = dyson A k 1 := by
    rw [clock, digitSum, univ_eq_empty, sum_empty, gapTerm_at_zero]
  have e1 : (1 : ℝ) * (1 * (1 * α)) ^ k / k.factorial = α ^ k / k.factorial := by simp only [one_mul]
  have e2 : (0 : ℝ) + k * (0 + ε + ((0 + 2 * n * (0 + l)) * κ + 2 * Real.exp (-(κ * 2 ^ K)))) =
      k * (ε + (2 * n * l * κ + 2 * Real.exp (-(κ * 2 ^ K)))) := by ring
  rw [e1] at hS
  rw [e1, e2] at h2
  refine ⟨S, hS.mono (by simp) (by simp), ?_⟩
  rw [← e]
  exact h2

end Ordered

namespace BlockRegisters

/-- The cost of a level of the ordered exponential. -/
def levelCost (q T D : ℕ) : ℕ := D + stepDepth q 0 0 + (2 * T + 2)

/-- **The terms of the ordered exponential** in the normal form with the step `2^-T`. -/
theorem exists_ordered_terms {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (hq : 2 ≤ q) {T D : ℕ}
    {α L ε δ : ℝ} {A : ℝ → Op V q} (hα : 0 < α) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : ∀ w ∈ Set.Icc (0 : ℝ) 1, ‖A w‖ ≤ α)
    (hL : ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ w' ∈ Set.Icc (0 : ℝ) 1, ‖A w - A w'‖ ≤ L * |w - w'|)
    (hT : 10 * (1 + α + Real.log (1 / δ) + Real.log (2 + L)) ≤ T)
    (h : ∀ j ≤ T, HasFamily D D α ε fun x : Word (Fin j × Fin (2 * T)) q =>
      A (Real.exp (-clock ((1 / 2) ^ T) x))) :
    ∃ S : ℕ → Op V q, S 0 = 1 ∧ (∀ k < T, HasBlock (T * levelCost q T D) (T * levelCost q T D)
      (α ^ k / k.factorial) (S k)) ∧ ‖∑ k ∈ range T, S k - prop A 1‖ ≤ δ + α * Real.exp α * ε := by
  have hL0 : 0 ≤ L := by
    have := (norm_nonneg _).trans (hL 1 (by simp) 0 (by simp))
    simpa using this
  have hε := (h 0 (Nat.zero_le _)).error_nonneg
  have hc := continuous_clampPath hL0 hL
  have hexp (s : ℝ) (hs : 0 ≤ s) : clampPath A (Real.exp (-s)) = A (Real.exp (-s)) :=
    clampPath_eq A (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
  have hκ : (0 : ℝ) < (1 / 2) ^ T := by positivity
  have hH : LipBound α (L / α) fun s => clampPath A (Real.exp (-s)) :=
    ⟨fun s _ => hM _ (clamp_mem _), fun s s' hs hs' => (clampPath_lip hL0 hL _ _).trans (by
      rw [mul_div_cancel₀ _ hα.ne']
      exact mul_le_mul_of_nonneg_left (abs_exp_neg_sub_le hs hs') hL0)⟩
  have h1 (k : ℕ) (hk : k ≤ T) := exists_dyson_block hq hc (n := T) hκ (by positivity) hH
    (fun j hj => (h j hj).congr fun x => (hexp _ (clock_nonneg hκ.le x)).symm) hk
  choose! S hS h2 using h1
  set η := 2 * T * (L / α) * (1 / 2 : ℝ) ^ T + 2 * Real.exp (-((1 / 2) ^ T * 2 ^ (2 * T))) with hη
  have hη0 : 0 ≤ η := by positivity
  -- the term of degree zero is exact
  refine ⟨fun k => if k = 0 then 1 else S k, if_pos rfl, fun k hk => ?_, ?_⟩
  · have hk' : k * (D + stepDepth q 0 0) ≤ T * levelCost q T D :=
      Nat.mul_le_mul hk.le (by rw [levelCost]; omega)
    have hk'' : k * (D + (2 * T + 2)) ≤ T * levelCost q T D :=
      Nat.mul_le_mul hk.le (by rw [levelCost]; omega)
    change HasBlock _ _ _ (if k = 0 then 1 else S k)
    by_cases h0 : k = 0
    · subst h0
      rw [if_pos rfl, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      exact HasBlock.one.mono (Nat.zero_le _) (Nat.zero_le _)
    · rw [if_neg h0]
      exact (hS k hk.le).mono hk' hk''
  · have h3 (k : ℕ) (hk : k ∈ range T) : ‖(if k = 0 then 1 else S k) - dyson (clampPath A) k 1‖ ≤
        (k * (α ^ k / k.factorial)) * (ε + η) := by
      by_cases h0 : k = 0
      · subst h0
        rw [if_pos rfl, show dyson (clampPath A) 0 1 = 1 from rfl, sub_self, norm_zero, Nat.cast_zero,
          zero_mul, zero_mul]
      · rw [if_neg h0]
        exact (h2 k (mem_range.mp hk).le).trans (le_of_eq (by ring))
    rw [prop_congr fun w h0 h1 => (clampPath_eq A h0 h1).symm]
    have h4 := norm_prop_sub_sum_le hc hα.le (fun w => hM _ (clamp_mem w)) T
    have h5 := ordered_error hα hL0 hδ hδ1 hT
    rw [← hη] at h5
    have h6 : ‖∑ k ∈ range T, (if k = 0 then 1 else S k) - ∑ k ∈ range T, dyson (clampPath A) k 1‖ ≤
        α * Real.exp α * (ε + η) := by
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((sum_le_sum h3).trans ?_)
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_mul_exp_term_le hα.le T) (by positivity)
    calc _ ≤ ‖∑ k ∈ range T, (if k = 0 then 1 else S k) - ∑ k ∈ range T, dyson (clampPath A) k 1‖ +
          ‖∑ k ∈ range T, dyson (clampPath A) k 1 - prop (clampPath A) 1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ α * Real.exp α * (ε + η) + Real.exp (2 * α) * (1 / 2) ^ T :=
          add_le_add h6 (by rw [norm_sub_rev]; exact h4)
      _ ≤ _ := by linarith

end BlockRegisters

/-- **Ordered exponentials with polynomial cost.** Let the generators `A b` on `[0, 1]` be bounded by `α`,
with the Lipschitz constant `L`. Assume that the family of the `A b (e^{-s})`, where the clock `s` is the sum
of at most `T` gaps on registers with the step `2^-T`, has blocks at the scale `α` with the relative error
`ε`. If `T` is at least `10 (1 + α + log (1/δ) + log (2 + L))`, then the family of the `prop (A b) 1` has a
block at the scale `e^α`, with the absolute error `δ + α e^α ε`. If `α ≤ 1`, then the family of the changes
`prop (A b) 1 - 1` has a block at the small scale `2 α`, with the absolute error `δ + 4 α ε`. The constants
depend only on `q`. -/
theorem HasFamily.prop_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) (B : Type v)
    [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] (T D : ℕ) (α L ε δ : ℝ)
    (A : Word B q → ℝ → Op V q), 0 < α → 0 < δ → δ ≤ 1 →
    (∀ b, ∀ w ∈ Set.Icc (0 : ℝ) 1, ‖A b w‖ ≤ α) →
    (∀ b, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ w' ∈ Set.Icc (0 : ℝ) 1, ‖A b w - A b w'‖ ≤ L * |w - w'|) →
    10 * (1 + α + Real.log (1 / δ) + Real.log (2 + L)) ≤ T →
    (∀ j ≤ T, HasFamily D D α ε fun x : Word (B ⊕ (Fin j × Fin (2 * T))) q =>
      A (fun b => x (Sum.inl b)) (Real.exp (-clock ((1 / 2) ^ T) fun p => x (Sum.inr p)))) →
    HasFamily (C * (Fintype.card V + Fintype.card B + T + D + 1) ^ K)
      (C * (Fintype.card V + Fintype.card B + T + D + 1) ^ K) (Real.exp α) (Real.exp (-α) * δ + α * ε)
      (fun b => prop (A b) 1) ∧
    (α ≤ 1 → HasFamily (C * (Fintype.card V + Fintype.card B + T + D + 1) ^ K)
      (C * (Fintype.card V + Fintype.card B + T + D + 1) ^ K) (2 * α) (δ / (2 * α) + 2 * ε)
      fun b => prop (A b) 1 - 1) := by
  obtain ⟨C, K, hC⟩ := HasBlock.sum_poly.{max u v, 0} q hq
  refine ⟨C * (3 + stepDepth q 0 0) ^ K, 3 * K, fun V B _ _ _ _ T D α L ε δ A hα hδ hδ1 hM hL hT h => ?_⟩
  have hL0 : 0 ≤ L := by
    have := (norm_nonneg _).trans (hL 0 1 (by simp) 0 (by simp))
    simpa using this
  have hε := (h 0 (Nat.zero_le _)).error_nonneg
  -- the family as one operator
  obtain ⟨S, hS0, hS, h1⟩ := exists_ordered_terms (V := V ⊕ B) (A := fun w => choice fun b => A b w)
    hq hα hδ hδ1 (fun w hw => GibbsDepth.norm_choice_le hα.le fun b => hM b w hw)
    (fun w hw w' hw' => by
      rw [choice_sub]
      exact GibbsDepth.norm_choice_le (by positivity) fun b => hL b w hw w' hw')
    hT fun j hj => (h j hj).curry
  have hc (b : Word B q) := continuous_clampPath hL0 (hL b)
  have e1 : prop (fun w => choice fun b => A b w) 1 = choice fun b => prop (A b) 1 := by
    rw [prop_congr (A' := fun w => choice fun b => clampPath (A b) w) fun w h0 h1 => by
      simp only [clampPath_eq _ h0 h1], prop_choice hc]
    congr 1
    funext b
    exact (prop_congr fun w h0 h1 => (clampPath_eq _ h0 h1).symm).symm
  rw [e1] at h1
  have hcb (s : Finset ℕ) (hs : s ⊆ range T) {β : ℝ} (hβ : 0 < β)
      (hsum : ∑ k ∈ s, α ^ k / k.factorial ≤ β) :
      HasBlock (C * (3 + stepDepth q 0 0) ^ K * (Fintype.card V + Fintype.card B + T + D + 1) ^ (3 * K))
        (C * (3 + stepDepth q 0 0) ^ K * (Fintype.card V + Fintype.card B + T + D + 1) ^ (3 * K)) β
        (∑ k ∈ s, S k) := by
    have h2 := hC (V ⊕ B) s (fun _ => T * levelCost q T D) (fun k => α ^ (k : ℕ) / (k : ℕ).factorial)
      (fun k => S k) (fun _ => 1) β (fun k => hS k (mem_range.mp (hs k.2))) hβ (by
        simp only [norm_one, one_mul]
        rwa [sum_coe_sort s fun k => α ^ k / k.factorial])
    simp only [one_smul, sum_const, card_univ, Fintype.card_coe, smul_eq_mul] at h2
    rw [sum_coe_sort s S] at h2
    have h3 : #s ≤ T := (card_le_card hs).trans (card_range T).le
    have h4 : C * (Fintype.card (V ⊕ B) + #s + #s * (T * levelCost q T D) + 1) ^ K ≤
        C * (3 + stepDepth q 0 0) ^ K * (Fintype.card V + Fintype.card B + T + D + 1) ^ (3 * K) := by
      refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
        (ordered_cost C K (stepDepth q 0 0) (Fintype.card V + Fintype.card B) T D)
      rw [Fintype.card_sum, levelCost]
      have := Nat.mul_le_mul_right (T * (D + stepDepth q 0 0 + (2 * T + 2))) h3
      omega
    exact h2.mono h4 h4
  have hT0 : 0 < T := by
    have h5 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1)
    have h6 : 0 ≤ Real.log (2 + L) := Real.log_nonneg (by linarith)
    have h7 : (0 : ℝ) < T := by linarith
    exact_mod_cast h7
  refine ⟨⟨fun b => ?_, _, hcb (range T) (Subset.refl _) (Real.exp_pos α) (Real.sum_le_exp_of_nonneg hα.le T),
    h1.trans ?_⟩, fun hα1 =>
      ⟨fun b => ?_, _, hcb ((range T).erase 0) (erase_subset _ _) (by linarith) ?_, ?_⟩⟩
  · rw [prop_congr fun w h0 h1 => (clampPath_eq (A b) h0 h1).symm]
    have := norm_prop_le (hc b) (T := 1) hα.le (fun s _ => hM b _ (clamp_mem s)) (t := 1) (by simp)
    rwa [abs_one, mul_one] at this
  · refine le_of_eq ?_
    rw [mul_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    ring
  · rw [prop_congr fun w h0 h1 => (clampPath_eq (A b) h0 h1).symm]
    refine (norm_prop_sub_one_le (hc b) hα.le fun s hs => hM b _ (clamp_mem s)).trans ?_
    have := Real.abs_exp_sub_one_le (x := α) (by rwa [abs_of_pos hα])
    rw [abs_of_pos hα] at this
    exact (le_abs_self _).trans this
  · have h2 := add_sum_erase (range T) (fun k => α ^ k / (k.factorial : ℝ)) (mem_range.mpr hT0)
    dsimp only at h2
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h2
    have h3 := Real.sum_le_exp_of_nonneg hα.le T
    have := Real.abs_exp_sub_one_le (x := α) (by rwa [abs_of_pos hα])
    rw [abs_of_pos hα] at this
    linarith [le_abs_self (Real.exp α - 1)]
  · have e2 : ∑ k ∈ (range T).erase 0, S k - (choice fun b => prop (A b) 1 - 1) =
        ∑ k ∈ range T, S k - choice fun b => prop (A b) 1 := by
      rw [← add_sum_erase (range T) S (mem_range.mpr hT0), hS0, ← choice_sub, choice_one]
      abel
    have h4 : Real.exp α ≤ 4 := by
      have := Real.exp_le_exp.mpr hα1
      linarith [Real.exp_one_lt_d9]
    rw [e2]
    refine h1.trans ?_
    calc δ + α * Real.exp α * ε ≤ δ + α * 4 * ε := by gcongr
      _ = _ := by field_simp; ring

/-- **Inverse ordered exponentials with polynomial cost.** The statement of `HasFamily.prop_poly` for the
inverse propagators `propInv (A b) 1`. -/
theorem HasFamily.propInv_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) (B : Type v)
    [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] (T D : ℕ) (α L ε δ : ℝ)
    (A : Word B q → ℝ → Op V q), 0 < α → 0 < δ → δ ≤ 1 →
    (∀ b, ∀ w ∈ Set.Icc (0 : ℝ) 1, ‖A b w‖ ≤ α) →
    (∀ b, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ w' ∈ Set.Icc (0 : ℝ) 1, ‖A b w - A b w'‖ ≤ L * |w - w'|) →
    10 * (1 + α + Real.log (1 / δ) + Real.log (2 + L)) ≤ T →
    (∀ j ≤ T, HasFamily D D α ε fun x : Word (B ⊕ (Fin j × Fin (2 * T))) q =>
      A (fun b => x (Sum.inl b)) (Real.exp (-clock ((1 / 2) ^ T) fun p => x (Sum.inr p)))) →
    HasFamily (C * (Fintype.card V + Fintype.card B + T + D + 1) ^ K)
      (C * (Fintype.card V + Fintype.card B + T + D + 1) ^ K) (Real.exp α) (Real.exp (-α) * δ + α * ε)
      (fun b => propInv (A b) 1) ∧
    (α ≤ 1 → HasFamily (C * (Fintype.card V + Fintype.card B + T + D + 1) ^ K)
      (C * (Fintype.card V + Fintype.card B + T + D + 1) ^ K) (2 * α) (δ / (2 * α) + 2 * ε)
      fun b => propInv (A b) 1 - 1) := by
  obtain ⟨C, K, hC⟩ := HasFamily.prop_poly.{u, v} q hq
  refine ⟨C * 2 ^ K, K, fun V B _ _ _ _ T D α L ε δ A hα hδ hδ1 hM hL hT h => ?_⟩
  have h1 := hC V B T (D + 1) α L ε δ (fun b w => -(A b w)ᴴ) hα hδ hδ1
    (fun b w hw => by rw [norm_neg, l2_opNorm_conjTranspose]; exact hM b w hw)
    (fun b w hw w' hw' => by
      rw [← neg_sub', ← conjTranspose_sub, norm_neg, l2_opNorm_conjTranspose]; exact hL b w hw w' hw') hT
    fun j hj => ((h j hj).conjTranspose.smul (c := -1) (by norm_num)).of_eq le_rfl (Nat.le_succ D)
      (by rw [norm_neg, norm_one, one_mul]) le_rfl fun x => by rw [neg_smul, one_smul]
  have hb : C * (Fintype.card V + Fintype.card B + T + (D + 1) + 1) ^ K ≤
      C * 2 ^ K * (Fintype.card V + Fintype.card B + T + D + 1) ^ K := by
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have e (b : Word B q) := propInv_eq_of_lip (hL b)
  refine ⟨(h1.1.conjTranspose.mono hb hb le_rfl).congr fun b => (e b).symm, fun hα1 =>
    ((h1.2 hα1).conjTranspose.mono hb hb le_rfl).congr fun b => ?_⟩
  rw [e b, conjTranspose_sub, conjTranspose_one]

/-- **Propagators at the times of a clock.** The statement of `HasFamily.prop_poly` for the propagators
`prop (A b) (e^{-s})` and their inverses, as a family over the registers `B` and the registers of the gaps
that add up to `s`. -/
theorem HasFamily.prop_clock_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) (B : Type v)
    [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] (T D : ℕ) (α L ε δ : ℝ)
    (A : Word B q → ℝ → Op V q), 0 < α → 0 < δ → δ ≤ 1 →
    (∀ b, ∀ w ∈ Set.Icc (0 : ℝ) 1, ‖A b w‖ ≤ α) →
    (∀ b, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ w' ∈ Set.Icc (0 : ℝ) 1, ‖A b w - A b w'‖ ≤ L * |w - w'|) →
    10 * (1 + α + Real.log (1 / δ) + Real.log (2 + L)) ≤ T →
    (∀ j ≤ 2 * T, HasFamily D D α ε fun x : Word (B ⊕ (Fin j × Fin (2 * T))) q =>
      A (fun b => x (Sum.inl b)) (Real.exp (-clock ((1 / 2) ^ T) fun p => x (Sum.inr p)))) →
    ∀ i ≤ T,
    HasFamily (C * (Fintype.card V + Fintype.card B + T + D + 1) ^ K)
      (C * (Fintype.card V + Fintype.card B + T + D + 1) ^ K) (Real.exp α) (Real.exp (-α) * δ + α * ε)
      (fun x : Word (B ⊕ (Fin i × Fin (2 * T))) q => prop (A fun b => x (Sum.inl b))
        (Real.exp (-clock ((1 / 2) ^ T) fun p => x (Sum.inr p)))) ∧
    HasFamily (C * (Fintype.card V + Fintype.card B + T + D + 1) ^ K)
      (C * (Fintype.card V + Fintype.card B + T + D + 1) ^ K) (Real.exp α) (Real.exp (-α) * δ + α * ε)
      (fun x : Word (B ⊕ (Fin i × Fin (2 * T))) q => propInv (A fun b => x (Sum.inl b))
        (Real.exp (-clock ((1 / 2) ^ T) fun p => x (Sum.inr p)))) := by
  obtain ⟨C₁, K₁, h1⟩ := HasFamily.prop_poly.{u, v} q hq
  obtain ⟨C₂, K₂, h2⟩ := HasFamily.propInv_poly.{u, v} q hq
  set c := synthDepth q 2 with hc
  refine ⟨(C₁ + C₂) * (5 + 2 * c) ^ (K₁ + K₂), 2 * (K₁ + K₂),
    fun V B _ _ _ _ T D α L ε δ A hα hδ hδ1 hM hL hT h i hi => ?_⟩
  have hκ : (0 : ℝ) ≤ (1 / 2) ^ T := by positivity
  -- the time of the clock
  let τ : Word (B ⊕ (Fin i × Fin (2 * T))) q → ℝ := fun x =>
    Real.exp (-clock ((1 / 2) ^ T) fun p => x (Sum.inr p))
  have hτ0 (x : Word (B ⊕ (Fin i × Fin (2 * T))) q) : 0 ≤ τ x := (Real.exp_pos _).le
  have hτ1 (x : Word (B ⊕ (Fin i × Fin (2 * T))) q) : τ x ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (clock_nonneg hκ _))
  have hmem (x : Word (B ⊕ (Fin i × Fin (2 * T))) q) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
      τ x * w ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg (hτ0 x) hw.1, mul_le_one₀ (hτ1 x) hw.1 hw.2⟩
  let A' : Word (B ⊕ (Fin i × Fin (2 * T))) q → ℝ → Op V q := fun x w =>
    ((τ x : ℝ) : ℂ) • A (fun b => x (Sum.inl b)) (τ x * w)
  have hn (x : Word (B ⊕ (Fin i × Fin (2 * T))) q) (M : Op V q) {m : ℝ} (hM : ‖M‖ ≤ m) :
      ‖((τ x : ℝ) : ℂ) • M‖ ≤ m := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hτ0 x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hτ1 x)).trans hM
  have hM' : ∀ x, ∀ w ∈ Set.Icc (0 : ℝ) 1, ‖A' x w‖ ≤ α := fun x w hw => hn x _ (hM _ _ (hmem x hw))
  have hL' : ∀ x, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ w' ∈ Set.Icc (0 : ℝ) 1, ‖A' x w - A' x w'‖ ≤ L * |w - w'| :=
    fun x w hw w' hw' => by
      have hL0 : 0 ≤ L := by
        have := (norm_nonneg _).trans (hL 0 1 (by simp) 0 (by simp))
        simpa using this
      rw [← smul_sub]
      refine hn x _ ((hL _ _ (hmem x hw) _ (hmem x hw')).trans (mul_le_mul_of_nonneg_left ?_ hL0))
      rw [← mul_sub, abs_mul, abs_of_nonneg (hτ0 x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hτ1 x)
  have hF : ∀ j ≤ T, HasFamily (D + 2 * T * T * (c + 1)) (D + 2 * T * T * (c + 1)) α ε
      fun x : Word ((B ⊕ (Fin i × Fin (2 * T))) ⊕ (Fin j × Fin (2 * T))) q =>
        A' (fun b => x (Sum.inl b)) (Real.exp (-clock ((1 / 2) ^ T) fun p => x (Sum.inr p))) := fun j hj => by
    let f : B ⊕ (Fin (i + j) × Fin (2 * T)) ↪ (B ⊕ (Fin i × Fin (2 * T))) ⊕ (Fin j × Fin (2 * T)) :=
      ((Function.Embedding.refl B).sumMap (joinGaps i j (2 * T))).trans
        (Equiv.sumAssoc _ _ _).symm.toEmbedding
    have h3 := (h (i + j) (by omega)).reindex f
    have h4 := (HasFamily.exp_clock (V := V) hq hκ i (2 * T)).reindex
      (B := (B ⊕ (Fin i × Fin (2 * T))) ⊕ (Fin j × Fin (2 * T)))
      (Function.Embedding.inr.trans Function.Embedding.inl)
    have h5 : i * (2 * T) ≤ 2 * T * T := by nlinarith
    refine (h4.mul h3).of_eq ?_ ?_ (one_mul α) (zero_add ε).le fun x => ?_
    · have h6 : i * (2 * T) * synthDepth q 2 ≤ 2 * T * T * c := Nat.mul_le_mul_right _ h5
      rw [Nat.mul_add]; omega
    · rw [Nat.mul_add]; omega
    · have e1 : clock ((1 / 2) ^ T) (fun p => x (f (Sum.inr p))) =
          clock ((1 / 2) ^ T) (fun p => x (Sum.inl (Sum.inr p))) +
            clock ((1 / 2) ^ T) fun p => x (Sum.inr p) :=
        clock_joinGaps _ fun p => x ((Equiv.sumAssoc _ _ _).symm (Sum.inr p))
      rw [Matrix.smul_mul, Matrix.one_mul, e1, neg_add, Real.exp_add]
      rfl
  have hcost {C K : ℕ} (hC : C ≤ C₁ + C₂) (hK : K ≤ K₁ + K₂) : C * (Fintype.card V + Fintype.card (B ⊕
      (Fin i × Fin (2 * T))) + T + (D + 2 * T * T * (c + 1)) + 1) ^ K ≤ (C₁ + C₂) * (5 + 2 * c) ^ (K₁ + K₂) *
        (Fintype.card V + Fintype.card B + T + D + 1) ^ (2 * (K₁ + K₂)) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact clock_cost hC hK hi _ _ _ _
  have e (x : Word (B ⊕ (Fin i × Fin (2 * T))) q) :=
    prop_rescale_of_lip (hL fun b => x (Sum.inl b)) (hτ0 x) (hτ1 x)
  refine ⟨((h1 V _ T _ α L ε δ A' hα hδ hδ1 hM' hL' hT hF).1.mono (hcost (by omega) (by omega))
    (hcost (by omega) (by omega)) le_rfl).congr fun x => (e x).1, ((h2 V _ T _ α L ε δ A' hα hδ hδ1 hM' hL' hT
      hF).1.mono (hcost (by omega) (by omega)) (hcost (by omega) (by omega)) le_rfl).congr fun x => (e x).2⟩

/-- **Ordered exponentials of operators.** The statements of `HasFamily.prop_poly` and
`HasFamily.propInv_poly` without further registers, in the form "there is an operator with a block close to
`P`", where `P` is `prop A 1` or `propInv A 1`. -/
theorem HasBlock.prop_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u)
    [Fintype V] [DecidableEq V] (T D : ℕ) (α L ε δ : ℝ) (A : ℝ → Op V q), 0 < α → 0 < δ → δ ≤ 1 →
    (∀ w ∈ Set.Icc (0 : ℝ) 1, ‖A w‖ ≤ α) →
    (∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ w' ∈ Set.Icc (0 : ℝ) 1, ‖A w - A w'‖ ≤ L * |w - w'|) →
    10 * (1 + α + Real.log (1 / δ) + Real.log (2 + L)) ≤ T →
    (∀ j ≤ T, HasFamily D D α ε fun x : Word (Fin j × Fin (2 * T)) q =>
      A (Real.exp (-clock ((1 / 2) ^ T) x))) →
    ∀ P : Op V q, P = prop A 1 ∨ P = propInv A 1 →
    (∃ S : Op V q, HasBlock (C * (Fintype.card V + T + D + 1) ^ K) (C * (Fintype.card V + T + D + 1) ^ K)
      (Real.exp α) S ∧ ‖S - P‖ ≤ δ + α * Real.exp α * ε) ∧
    (α ≤ 1 → ∃ S : Op V q, HasBlock (C * (Fintype.card V + T + D + 1) ^ K)
      (C * (Fintype.card V + T + D + 1) ^ K) (2 * α) S ∧ ‖S - (P - 1)‖ ≤ δ + 4 * α * ε) := by
  obtain ⟨C₁, K₁, h1⟩ := HasFamily.prop_poly.{u, 0} q hq
  obtain ⟨C₂, K₂, h2⟩ := HasFamily.propInv_poly.{u, 0} q hq
  refine ⟨C₁ + C₂, K₁ + K₂, fun V _ _ T D α L ε δ A hα hδ hδ1 hM hL hT h P hP => ?_⟩
  have hF : ∀ j ≤ T, HasFamily D D α ε fun x : Word (Fin 0 ⊕ (Fin j × Fin (2 * T))) q =>
      A (Real.exp (-clock ((1 / 2) ^ T) fun p => x (Sum.inr p))) := fun j hj =>
    (h j hj).reindex Function.Embedding.inr
  have hcost {C K : ℕ} (hC : C ≤ C₁ + C₂) (hK : K ≤ K₁ + K₂) :
      C * (Fintype.card V + Fintype.card (Fin 0) + T + D + 1) ^ K ≤
        (C₁ + C₂) * (Fintype.card V + T + D + 1) ^ (K₁ + K₂) := by
    rw [Fintype.card_fin, add_zero]
    exact Nat.mul_le_mul hC (Nat.pow_le_pow_right (Nat.succ_pos _) hK)
  have he : 2 * α * (δ / (2 * α) + 2 * ε) = δ + 4 * α * ε := by field_simp; ring
  have he' : Real.exp α * (Real.exp (-α) * δ + α * ε) = δ + α * Real.exp α * ε := by
    rw [mul_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]; ring
  have b : Word (Fin 0) q := fun x => x.elim0
  rcases hP with rfl | rfl
  · obtain ⟨h3, h4⟩ := h1 V (Fin 0) T D α L ε δ (fun _ => A) hα hδ hδ1 (fun _ => hM) (fun _ => hL) hT hF
    refine ⟨he' ▸ (h3.mono (hcost (by omega) (by omega)) (hcost (by omega) (by omega)) le_rfl).of_isEmpty b,
      fun hα1 => ?_⟩
    have h5 := ((h4 hα1).mono (hcost (by omega) (by omega)) (hcost (by omega) (by omega)) le_rfl).of_isEmpty b
    rwa [he] at h5
  · obtain ⟨h3, h4⟩ := h2 V (Fin 0) T D α L ε δ (fun _ => A) hα hδ hδ1 (fun _ => hM) (fun _ => hL) hT hF
    refine ⟨he' ▸ (h3.mono (hcost (by omega) (by omega)) (hcost (by omega) (by omega)) le_rfl).of_isEmpty b,
      fun hα1 => ?_⟩
    have h5 := ((h4 hα1).mono (hcost (by omega) (by omega)) (hcost (by omega) (by omega)) le_rfl).of_isEmpty b
    rwa [he] at h5

end GibbsDepth
