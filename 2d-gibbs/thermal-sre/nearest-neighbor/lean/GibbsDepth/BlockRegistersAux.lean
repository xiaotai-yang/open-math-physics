import GibbsDepth.Blocks
import GibbsDepth.FlowProducts
import GibbsDepth.EvolutionWords
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Families of operators over registers: tools for `BlockRegisters.lean`

Real parameters and labels are stored on extra spins, the registers. A family of operators, indexed by the
words on the registers, is one block-diagonal operator `choice A`. This file contains the parts that do not
use circuits.

* `choiceHom`: families act by a homomorphism of star algebras. So products, sums, adjoints, exponentials and
  evolutions can be taken for each member (`choice_mul`, `exp_choice`, `evo_choice`), and the norm is the
  largest norm of a member (`norm_choice_le_iff`). `choice_comp`, `choice_extendOp`, `choice_choice`: changes
  of the registers.
* `BlockRegisters.average_eq`: the average of a family over a part of the registers is a partial matrix
  element between prepared vectors.
* `digitSum`, `regVal`, `clock`: real numbers in binary. `norm_integral_sub_register_le`: the average with the
  weight `lam e^{-lam g}` over the reals `g > 0` is the average over a register with product weights, up to
  `M' κ + 2 M e^{-lam κ 2^K}`.
* `LipBound`, `LipBound₂`: bounded Lipschitz functions of one gap and of two clocks.
* `gapTerm_succ`: the Dyson series in terms of independent gaps with the weights `e^{-k g}`.
* `prop_choice`, `prop_rescale`, `propInv_eq`: ordered exponentials of families, at other times, and of the
  adjoint generator.
-/

noncomputable section
open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open WordPhase (synthDepth one_ne_zero_letter)

/-! ### Families as block-diagonal operators -/

section Families
variable {V B B' : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype B']
  [DecidableEq B'] {q : ℕ}

omit [Fintype V] [DecidableEq V] [DecidableEq B] in
theorem choice_elim (A : Word B q → Op V q) (v v' : Word V q) (b b' : Word B q) :
    choice A (Sum.elim v b) (Sum.elim v' b') = if b = b' then A b v v' else 0 := rfl

omit [Fintype V] [DecidableEq V] [DecidableEq B] in
theorem choice_ext {M : Op (V ⊕ B) q} {A : Word B q → Op V q}
    (h : ∀ v v' b b', M (Sum.elim v b) (Sum.elim v' b') = if b = b' then A b v v' else 0) : M = choice A := by
  ext i j
  have e (i : Word (V ⊕ B) q) : i = Sum.elim (fun v => i (Sum.inl v)) fun b => i (Sum.inr b) := by
    funext x; rcases x with x | x <;> rfl
  rw [e i, e j, h, choice_elim]

/-- Families of operators act on the spins of `V` and the registers `B` by a homomorphism. -/
def choiceHom : (Word B q → Op V q) →⋆ₐ[ℂ] Op (V ⊕ B) q where
  toFun := choice
  map_one' := by
    refine (choice_ext fun v v' b b' => ?_).symm
    rw [Pi.one_apply, one_apply, one_apply]
    by_cases hb : b = b'
    · subst hb
      rw [if_pos rfl]
      exact if_congr ⟨fun h => funext fun x => congrFun h (Sum.inl x), fun h => by rw [h]⟩ rfl rfl
    · rw [if_neg hb, if_neg fun h => hb (funext fun x => congrFun h (Sum.inr x))]
  map_mul' A A' := by
    refine (choice_ext fun v v' b b' => ?_).symm
    rw [mul_apply, ← (Equiv.sumArrowEquivProdArrow V B (Fin q)).symm.sum_comp, Fintype.sum_prod_type,
      sum_comm]
    have e (x : Word V q) (y : Word B q) :
        (Equiv.sumArrowEquivProdArrow V B (Fin q)).symm (x, y) = Sum.elim x y := rfl
    simp only [e, choice_elim]
    by_cases hb : b = b'
    · subst hb
      rw [if_pos rfl, sum_eq_single b, Pi.mul_apply, mul_apply]
      · simp only [if_true]
      · intro c _ hc
        simp only [if_neg hc.symm, zero_mul, sum_const_zero]
      · exact fun h => absurd (mem_univ _) h
    · rw [if_neg hb]
      refine sum_eq_zero fun c _ => sum_eq_zero fun x _ => ?_
      by_cases h : b = c
      · rw [if_neg fun h' => hb (h.trans h'), mul_zero]
      · rw [if_neg h, zero_mul]
  map_zero' := by
    refine (choice_ext fun v v' b b' => ?_).symm
    rw [Pi.zero_apply, Matrix.zero_apply, Matrix.zero_apply, ite_self]
  map_add' A A' := by
    refine (choice_ext fun v v' b b' => ?_).symm
    rw [Matrix.add_apply, choice_elim, choice_elim, Pi.add_apply, Matrix.add_apply]
    split_ifs
    · rfl
    · exact add_zero 0
  commutes' c := by
    refine (choice_ext fun v v' b b' => ?_).symm
    rw [Pi.algebraMap_apply, algebraMap_matrix_apply, algebraMap_matrix_apply]
    by_cases hb : b = b'
    · subst hb
      rw [if_pos rfl]
      exact if_congr ⟨fun h => funext fun x => congrFun h (Sum.inl x), fun h => by rw [h]⟩ rfl rfl
    · rw [if_neg hb, if_neg fun h => hb (funext fun x => congrFun h (Sum.inr x))]
  map_star' A := by
    refine (choice_ext fun v v' b b' => ?_).symm
    rw [star_eq_conjTranspose, conjTranspose_apply, choice_elim, Pi.star_apply, star_eq_conjTranspose,
      conjTranspose_apply]
    by_cases hb : b = b'
    · subst hb; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hb, if_neg fun h => hb h.symm, star_zero]

theorem choiceHom_apply (A : Word B q → Op V q) : choiceHom A = choice A := rfl

theorem choice_one : choice (fun _ : Word B q => (1 : Op V q)) = 1 := map_one choiceHom

theorem choice_mul (A A' : Word B q → Op V q) : choice A * choice A' = choice fun b => A b * A' b :=
  (map_mul choiceHom A A').symm

theorem choice_add (A A' : Word B q → Op V q) : choice A + choice A' = choice fun b => A b + A' b :=
  (map_add choiceHom A A').symm

theorem choice_sub (A A' : Word B q → Op V q) : choice A - choice A' = choice fun b => A b - A' b :=
  (map_sub choiceHom A A').symm

theorem choice_neg (A : Word B q → Op V q) : -choice A = choice fun b => -A b := (map_neg choiceHom A).symm

theorem choice_smul (c : ℂ) (A : Word B q → Op V q) : c • choice A = choice fun b => c • A b :=
  (map_smul choiceHom c A).symm

theorem choice_conjTranspose (A : Word B q → Op V q) : (choice A)ᴴ = choice fun b => (A b)ᴴ :=
  (map_star choiceHom A).symm

theorem choice_sum {ι : Type*} (s : Finset ι) (A : ι → Word B q → Op V q) :
    ∑ i ∈ s, choice (A i) = choice fun b => ∑ i ∈ s, A i b := by
  have h := (map_sum choiceHom A s).symm
  rw [show (∑ i ∈ s, A i) = fun b => ∑ i ∈ s, A i b from funext fun b => sum_apply b s A] at h
  exact h

omit [Fintype V] [DecidableEq V] [DecidableEq B] in
theorem choice_injective : Function.Injective (choice : (Word B q → Op V q) → Op (V ⊕ B) q) := by
  intro A A' h
  funext b
  ext v v'
  have := congrFun (congrFun h (Sum.elim v b)) (Sum.elim v' b)
  rwa [choice_elim, choice_elim, if_pos rfl, if_pos rfl] at this

theorem norm_choice_le {A : Word B q → Op V q} {M : ℝ} (hM : 0 ≤ M) (h : ∀ b, ‖A b‖ ≤ M) :
    ‖choice A‖ ≤ M := by
  letI : CStarAlgebra (Op V q) := {}
  letI : CStarAlgebra (Op (V ⊕ B) q) := {}
  exact (NonUnitalStarAlgHom.norm_apply_le (choiceHom (V := V) (B := B) (q := q)) A).trans
    ((pi_norm_le_iff_of_nonneg hM).mpr h)

theorem norm_le_norm_choice (A : Word B q → Op V q) (b : Word B q) : ‖A b‖ ≤ ‖choice A‖ := by
  letI : CStarAlgebra (Op V q) := {}
  letI : CStarAlgebra (Op (V ⊕ B) q) := {}
  rw [← choiceHom_apply,
    NonUnitalStarAlgHom.norm_map (choiceHom (V := V) (B := B) (q := q)) choice_injective A]
  exact norm_le_pi_norm A b

theorem norm_choice_le_iff {A : Word B q → Op V q} {M : ℝ} (hM : 0 ≤ M) :
    ‖choice A‖ ≤ M ↔ ∀ b, ‖A b‖ ≤ M :=
  ⟨fun h b => (norm_le_norm_choice A b).trans h, norm_choice_le hM⟩

theorem choice_isHermitian_iff {A : Word B q → Op V q} :
    (choice A).IsHermitian ↔ ∀ b, (A b).IsHermitian := by
  rw [IsHermitian, choice_conjTranspose, choice_injective.eq_iff, funext_iff]
  rfl

theorem exp_choice (A : Word B q → Op V q) :
    NormedSpace.exp (choice A) = choice fun b => NormedSpace.exp (A b) := by
  letI : CStarAlgebra (Op V q) := {}
  letI : CStarAlgebra (Op (V ⊕ B) q) := {}
  letI : NormedAlgebra ℚ (Op V q) := .restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Op (V ⊕ B) q) := .restrictScalars ℚ ℂ _
  have h1 : NormedSpace.exp A = fun b => NormedSpace.exp (A b) := funext fun b => Pi.coe_exp A b
  have h2 := NormedSpace.map_exp (choiceHom (V := V) (B := B) (q := q))
    (LinearMap.continuous_of_finiteDimensional (choiceHom (V := V) (B := B) (q := q)).toLinearMap) A
  rw [h1] at h2
  exact h2.symm

end Families

section Registers
variable {V W B B' : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype B]
  [DecidableEq B] [Fintype B'] [DecidableEq B'] {q : ℕ}

theorem exp_smul_choice (z : ℂ) (A : Word B q → Op V q) :
    NormedSpace.exp (z • choice A) = choice fun b => NormedSpace.exp (z • A b) := by
  rw [choice_smul, exp_choice]

theorem evo_choice (K P : Word B q → Op V q) (t : ℝ) :
    evo (choice K) t (choice P) = choice fun b => evo (K b) t (P b) := by
  simp only [evo, exp_smul_choice, choice_mul]

/-- A family that does not depend on the registers. -/
theorem choice_const (A : Op V q) :
    choice (fun _ : Word B q => A) = extendOp Function.Embedding.inl A := by
  refine (choice_ext fun v v' b b' => ?_).symm
  rw [extendOp_apply]
  refine WordPhase.ite_congr' ⟨fun h => funext fun x => h (Sum.inr x) (by simp), fun h => ?_⟩ rfl rfl
  subst h
  intro x hx
  rcases x with x | x
  · exact absurd (by simp) hx
  · rfl

/-- A family that depends on a part of the registers. -/
theorem choice_comp (e : B' ↪ B) (A : Word B' q → Op V q) :
    choice (fun b : Word B q => A fun x => b (e x)) =
      extendOp ((Function.Embedding.refl V).sumMap e) (choice A) := by
  refine (choice_ext fun v v' b b' => ?_).symm
  rw [extendOp_apply]
  have e1 (v : Word V q) (b : Word B q) :
      (fun x => (Sum.elim v b : Word (V ⊕ B) q) (((Function.Embedding.refl V).sumMap e) x)) =
        Sum.elim v fun x => b (e x) := by
    funext x; rcases x with x | x <;> rfl
  rw [e1, e1, choice_elim, ← ite_and]
  refine WordPhase.ite_congr' ⟨fun h => funext fun x => ?_, fun h => ?_⟩ rfl rfl
  · by_cases hx : ∃ y, e y = x
    · obtain ⟨y, rfl⟩ := hx
      exact congrFun h.2 y
    · refine h.1 (Sum.inr x) fun hx' => hx ?_
      obtain ⟨y, -, hy⟩ := mem_map.mp hx'
      rcases y with y | y
      · exact absurd hy (by simp)
      · exact ⟨y, by simpa using hy⟩
  · subst h
    refine ⟨fun x hx => ?_, rfl⟩
    rcases x with x | x
    · exact absurd (mem_map.mpr ⟨Sum.inl x, mem_univ _, rfl⟩) hx
    · rfl

/-- A family of operators on a part of the spins. -/
theorem choice_extendOp (e : V ↪ W) (A : Word B q → Op V q) :
    choice (fun b => extendOp e (A b)) = extendOp (e.sumMap (Function.Embedding.refl B)) (choice A) := by
  refine (choice_ext fun v v' b b' => ?_).symm
  rw [extendOp_apply, extendOp_apply]
  have e1 (v : Word W q) (b : Word B q) :
      (fun x => (Sum.elim v b : Word (W ⊕ B) q) ((e.sumMap (Function.Embedding.refl B)) x)) =
        Sum.elim (fun x => v (e x)) b := by
    funext x; rcases x with x | x <;> rfl
  rw [e1, e1, choice_elim, ← ite_and, ← ite_and]
  refine WordPhase.ite_congr' ⟨fun h => ⟨h.2, fun x hx => ?_⟩, fun h => ⟨fun x hx => ?_, h.1⟩⟩ rfl rfl
  · refine h.1 (Sum.inl x) fun hx' => hx ?_
    obtain ⟨y, -, hy⟩ := mem_map.mp hx'
    rcases y with y | y
    · exact mem_map.mpr ⟨y, mem_univ _, by simpa using hy⟩
    · exact absurd hy (by simp)
  · rcases x with x | x
    · refine h.2 x fun hx' => hx ?_
      obtain ⟨y, -, hy⟩ := mem_map.mp hx'
      exact mem_map.mpr ⟨Sum.inl y, mem_univ _, by simpa using hy⟩
    · exact congrFun h.1 x

/-- **Regrouping.** A family over two groups of registers is a family of families. -/
theorem choice_choice (A : Word (B ⊕ B') q → Op V q) :
    extendOp (Equiv.sumAssoc V B B').toEmbedding
      (choice fun b' : Word B' q => choice fun b : Word B q => A (Sum.elim b b')) = choice A := by
  refine choice_ext fun v v' b b' => ?_
  have e0 : AgreeOff (univ.map (Equiv.sumAssoc V B B').toEmbedding) (Sum.elim v b : Word _ q)
      (Sum.elim v' b') := fun x hx => absurd (mem_map.mpr ⟨(Equiv.sumAssoc V B B').symm x, mem_univ _,
      Equiv.apply_symm_apply _ _⟩) hx
  rw [extendOp_apply, if_pos e0]
  have e1 (v : Word V q) (b : Word (B ⊕ B') q) :
      (fun x => (Sum.elim v b : Word (V ⊕ (B ⊕ B')) q) ((Equiv.sumAssoc V B B').toEmbedding x)) =
        Sum.elim (Sum.elim v fun x => b (Sum.inl x)) fun x => b (Sum.inr x) := by
    funext x; rcases x with (x | x) | x <;> rfl
  rw [e1, e1, choice_elim, choice_elim, ← ite_and]
  have e2 : (Sum.elim (fun x => b (Sum.inl x)) fun x => b (Sum.inr x) : Word (B ⊕ B') q) = b := by
    funext x; rcases x with x | x <;> rfl
  rw [e2]
  refine if_congr ⟨fun h => funext fun x => ?_, fun h => by subst h; exact ⟨rfl, rfl⟩⟩ rfl rfl
  rcases x with x | x
  · exact congrFun h.2 x
  · exact congrFun h.1 x

end Registers

/-! ### Averages over registers -/

section Average
variable {V B B' G : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Fintype B'] [DecidableEq B'] [Fintype G] [DecidableEq G] {q : ℕ} [NeZero q]

/-- The operator `P` on the registers `B` and `G` prepares the vector `p b` on `G` when the word on `B`
is `b` and `G` is blank. -/
def PreparesFamily (P : Op (B ⊕ G) q) (p : Word B q → Word G q → ℂ) : Prop :=
  ∀ b b' y, P (Sum.elim b y) (Sum.elim b' 0) = if b = b' then p b y else 0

namespace BlockRegisters

/-- The isometry that adds the registers `G` with the word `y`. -/
def withWord (V B : Type*) {G : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype G]
    [DecidableEq G] {q : ℕ} [NeZero q] (y : Word G q) :
    Matrix (Word (V ⊕ (B ⊕ G)) q) (Word (V ⊕ B) q) ℂ :=
  addWord ((Function.Embedding.refl V).sumMap Function.Embedding.inl) (Sum.elim 0 (Sum.elim 0 y))

omit [Fintype G] in
theorem fillWord_withWord (y : Word G q) (v : Word V q) (b : Word B q) :
    fillWord ((Function.Embedding.refl V).sumMap (Function.Embedding.inl : B ↪ B ⊕ G))
      (Sum.elim 0 (Sum.elim 0 y)) (Sum.elim v b) = Sum.elim v (Sum.elim b y) := by
  symm
  rw [fillWord_eq_iff]
  constructor
  · intro x hx
    rcases x with x | x | x
    · exact absurd (mem_map.mpr ⟨Sum.inl x, mem_univ _, rfl⟩) hx
    · exact absurd (mem_map.mpr ⟨Sum.inr x, mem_univ _, rfl⟩) hx
    · rfl
  · funext x
    rcases x with x | x <;> rfl

theorem withWord_mul_apply {m : Type*} (y y' : Word G q) (M : Matrix (Word (V ⊕ B) q) m ℂ) (v : Word V q)
    (b : Word B q) (k : m) : (withWord V B y * M) (Sum.elim v (Sum.elim b y')) k =
      if y' = y then M (Sum.elim v b) k else 0 := by
  rw [mul_apply, sum_eq_single (Sum.elim v b : Word (V ⊕ B) q)]
  · rw [withWord, addWord, submatrix_apply, id, fillWord_withWord, one_apply]
    by_cases h : y' = y
    · rw [if_pos (by rw [h]), if_pos h, one_mul]
    · rw [if_neg fun h' => h (funext fun x => congrFun h' (Sum.inr (Sum.inr x))), if_neg h, zero_mul]
  · intro i _ hi
    have e : i = Sum.elim (fun v => i (Sum.inl v)) fun b => i (Sum.inr b) := by
      funext x; rcases x with x | x <;> rfl
    rw [withWord, addWord, submatrix_apply, id, e, fillWord_withWord, one_apply_ne, zero_mul]
    intro h
    refine hi (e.trans (funext fun x => ?_))
    rcases x with x | x
    · exact (congrFun h (Sum.inl x)).symm
    · exact (congrFun h (Sum.inr (Sum.inl x))).symm
  · exact fun h => absurd (mem_univ _) h

theorem withWord_star_mul (y y' : Word G q) :
    (withWord V B y)ᴴ * withWord V B y' = if y = y' then (1 : Op (V ⊕ B) q) else 0 := by
  by_cases h : y = y'
  · rw [if_pos h, h]
    exact addWord_star_mul_self _ _
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    refine addWord_star_mul_of_ne _ _ _ (y := Sum.inr (Sum.inr x)) (fun v hv => ?_) hx
    rcases v with v | v
    · exact absurd hv (by simp)
    · exact absurd hv (by simp)

theorem mul_withWord_apply {m : Type*} (M : Matrix m (Word (V ⊕ (B ⊕ G)) q) ℂ) (y : Word G q) (i : m)
    (v : Word V q) (b : Word B q) :
    (M * withWord V B y) i (Sum.elim v b) = M i (Sum.elim v (Sum.elim b y)) := by
  rw [withWord, mul_addWord, submatrix_apply, fillWord_withWord]
  rfl

omit [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype G] [DecidableEq G] [NeZero q] in
theorem elim_exists (i : Word (V ⊕ (B ⊕ G)) q) : ∃ v b y, i = Sum.elim v (Sum.elim b y) :=
  ⟨fun v => i (Sum.inl v), fun b => i (Sum.inr (Sum.inl b)), fun y => i (Sum.inr (Sum.inr y)), by
    funext x; rcases x with x | x | x <;> rfl⟩

/-- A choice by two groups of registers, when the word on the second group is given. -/
theorem choice_mul_withWord (A : Word (B ⊕ G) q → Op V q) (y : Word G q) :
    choice A * withWord V B y = withWord V B y * choice fun b => A (Sum.elim b y) := by
  ext i k
  obtain ⟨v, b, y', rfl⟩ := elim_exists i
  obtain ⟨v', b', rfl⟩ : ∃ v' b', k = Sum.elim v' b' :=
    ⟨fun v => k (Sum.inl v), fun b => k (Sum.inr b), by funext x; rcases x with x | x <;> rfl⟩
  rw [mul_withWord_apply, withWord_mul_apply, choice_elim, choice_elim, ← ite_and]
  by_cases h : y' = y
  · subst h
    refine if_congr ⟨fun h => ⟨rfl, funext fun x => congrFun h (Sum.inl x)⟩, fun h => by rw [h.2]⟩ rfl rfl
  · rw [if_neg fun h' => h (funext fun x => congrFun h' (Sum.inr x)), if_neg fun h' => h h'.1]

/-- The preparation, applied to blank registers. -/
theorem prepare_mul {P : Op (B ⊕ G) q} {p : Word B q → Word G q → ℂ} (h : PreparesFamily P p) :
    extendOp Function.Embedding.inr P * withWord V B 0 =
      ∑ y, withWord V B y * choice fun b => p b y • (1 : Op V q) := by
  ext i k
  obtain ⟨v, b, y', rfl⟩ := elim_exists i
  obtain ⟨v', b', rfl⟩ : ∃ v' b', k = Sum.elim v' b' :=
    ⟨fun v => k (Sum.inl v), fun b => k (Sum.inr b), by funext x; rcases x with x | x <;> rfl⟩
  rw [mul_withWord_apply, Matrix.sum_apply]
  simp only [withWord_mul_apply, sum_ite_eq, mem_univ, if_true, choice_elim]
  rw [extendOp_apply]
  have e1 (v : Word V q) (x : Word (B ⊕ G) q) : (fun g => (Sum.elim v x : Word (V ⊕ (B ⊕ G)) q)
      ((Function.Embedding.inr : B ⊕ G ↪ V ⊕ (B ⊕ G)) g)) = x := rfl
  rw [e1, e1, h, ← ite_and, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ← ite_and]
  refine WordPhase.ite_congr' ⟨fun h => ⟨h.2, funext fun x => h.1 (Sum.inl x) (by simp)⟩,
    fun h => ⟨fun x hx => ?_, h.1⟩⟩ rfl rfl
  rcases x with x | x
  · exact congrFun h.2 x
  · exact absurd (mem_map.mpr ⟨x, mem_univ _, rfl⟩) hx

theorem norm_withWord_le (y : Word G q) :
    ‖(withWord V B y : Matrix (Word (V ⊕ (B ⊕ G)) q) (Word (V ⊕ B) q) ℂ)‖ ≤ 1 := norm_addWord_le _ _

/-- The average of a family over the registers `G`. -/
theorem average_eq (A : Word (B ⊕ G) q → Op V q) {P P' : Op (B ⊕ G) q} {p p' : Word B q → Word G q → ℂ}
    (h : PreparesFamily P p) (h' : PreparesFamily P' p') :
    (withWord V B 0)ᴴ * ((extendOp Function.Embedding.inr P')ᴴ * choice A *
      extendOp Function.Embedding.inr P) * withWord V B 0 =
        choice fun b => ∑ y, (star (p' b y) * p b y) • A (Sum.elim b y) := by
  have e (X : Matrix (Word (V ⊕ (B ⊕ G)) q) (Word (V ⊕ B) q) ℂ) (Q Q' S : Op (V ⊕ (B ⊕ G)) q) :
      Xᴴ * (Q'ᴴ * S * Q) * X = (Q' * X)ᴴ * (S * (Q * X)) := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [e, prepare_mul h, prepare_mul h', ← choice_sum, conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_sum, sum_eq_single y]
  · rw [conjTranspose_mul, ← Matrix.mul_assoc (choice A), choice_mul_withWord, Matrix.mul_assoc,
      Matrix.mul_assoc (withWord V B y), ← Matrix.mul_assoc (withWord V B y)ᴴ, withWord_star_mul,
      if_pos rfl, Matrix.one_mul, choice_conjTranspose, choice_mul, choice_mul]
    congr 1
    funext b
    rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
  · intro y' _ hy
    rw [conjTranspose_mul, ← Matrix.mul_assoc (choice A), choice_mul_withWord, Matrix.mul_assoc,
      Matrix.mul_assoc (withWord V B y'), ← Matrix.mul_assoc (withWord V B y)ᴴ, withWord_star_mul,
      if_neg hy.symm, Matrix.zero_mul, Matrix.mul_zero]
  · exact fun h => absurd (mem_univ _) h

/-- The average is a contraction. -/
theorem norm_average_le {P P' : Op (B ⊕ G) q} (hP : P ∈ unitary (Op (B ⊕ G) q))
    (hP' : P' ∈ unitary (Op (B ⊕ G) q)) (X : Op (V ⊕ (B ⊕ G)) q) :
    ‖(withWord V B 0)ᴴ * ((extendOp Function.Embedding.inr P')ᴴ * X *
      extendOp Function.Embedding.inr P) * withWord V B 0‖ ≤ ‖X‖ := by
  have h1 : ‖extendOp (Function.Embedding.inr : B ⊕ G ↪ V ⊕ (B ⊕ G)) P‖ ≤ 1 :=
    (norm_extendOp _ _).trans_le (Words.norm_le_one_of_unitary hP)
  have h2 : ‖(extendOp (Function.Embedding.inr : B ⊕ G ↪ V ⊕ (B ⊕ G)) P')ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose, norm_extendOp]
    exact Words.norm_le_one_of_unitary hP'
  have e1 := norm_withWord_le (V := V) (B := B) (0 : Word G q)
  have e2 : ‖(withWord V B (0 : Word G q))ᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  generalize withWord V B (0 : Word G q) = E at e1 e2 ⊢
  calc _ ≤ ‖Eᴴ‖ * (‖(extendOp Function.Embedding.inr P')ᴴ‖ * ‖X‖ *
        ‖extendOp (Function.Embedding.inr : B ⊕ G ↪ V ⊕ (B ⊕ G)) P‖) * ‖E‖ := by
        refine (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * (1 * ‖X‖ * 1) * 1 := by gcongr
    _ = ‖X‖ := by ring

theorem conj_sub {m n : Type*} [Fintype m] [Fintype n] (E : Matrix n m ℂ) (P Q S A : Matrix n n ℂ) :
    Eᴴ * (Q * (S - A) * P) * E = Eᴴ * (Q * S * P) * E - Eᴴ * (Q * A * P) * E := by
  simp only [Matrix.mul_sub, Matrix.sub_mul]

end BlockRegisters

end Average

section Preparations
variable {B B' G : Type*} [Fintype B] [DecidableEq B]
  [Fintype B'] [DecidableEq B'] [Fintype G] [DecidableEq G] {q : ℕ} [NeZero q]

omit [Fintype B] [DecidableEq B] [Fintype G] [DecidableEq G] [NeZero q] in
theorem BlockRegisters.elim_injective_iff {b b' : Word B q} {y y' : Word G q} :
    (Sum.elim b y : Word (B ⊕ G) q) = Sum.elim b' y' ↔ b = b' ∧ y = y' :=
  ⟨fun h => ⟨funext fun x => congrFun h (Sum.inl x), funext fun x => congrFun h (Sum.inr x)⟩,
    fun h => by rw [h.1, h.2]⟩

/-- A layer of one-spin operators prepares a product vector. -/
theorem preparesFamily_productOp (M : G → Matrix (Fin q) (Fin q) ℂ) :
    PreparesFamily (extendOp (Function.Embedding.inr : G ↪ B ⊕ G) (productOp M))
      fun _ y => ∏ g, M g (y g) 0 := by
  intro b b' y
  rw [extendOp_apply]
  refine WordPhase.ite_congr' ⟨fun h => funext fun x => h (Sum.inl x) (by simp), fun h => ?_⟩ rfl rfl
  subst h
  intro x hx
  rcases x with x | x
  · rfl
  · exact absurd (mem_map.mpr ⟨x, mem_univ _, rfl⟩) hx

/-- A preparation that depends on a few of the registers `B`. -/
theorem exists_preparesFamily (e : B' ↪ B) {p : Word B' q → Word G q → ℂ} (hp : ∀ b, ∑ y, ‖p b y‖ ^ 2 = 1) :
    ∃ P : Op (B ⊕ G) q, FreeDepth (synthDepth q (Fintype.card B' + Fintype.card G)) P ∧
      PreparesFamily P fun b => p fun x => b (e x) := by
  choose M hM hMv using fun b => Blocks.exists_unitary_col (0 : Word G q) (hp b)
  have hu : choice M ∈ unitary (Op (G ⊕ B') q) := by
    rw [Unitary.mem_iff, star_eq_conjTranspose, choice_conjTranspose, choice_mul, choice_mul,
      show (fun b => (M b)ᴴ * M b) = fun _ => 1 from funext fun b => (Unitary.mem_iff.mp (hM b)).1,
      show (fun b => M b * (M b)ᴴ) = fun _ => 1 from funext fun b => (Unitary.mem_iff.mp (hM b)).2]
    exact ⟨choice_one, choice_one⟩
  let f : G ⊕ B' ↪ B ⊕ G := (Equiv.sumComm G B').toEmbedding.trans (e.sumMap (Function.Embedding.refl G))
  have hd := (freeDepthOn_of_unitary hu (SupportedOn.univ _)).along f
  rw [card_univ, Fintype.card_sum, add_comm] at hd
  refine ⟨_, hd, fun b b' y => ?_⟩
  have e1 (b : Word B q) (y : Word G q) : (fun x => (Sum.elim b y : Word (B ⊕ G) q) (f x)) =
      Sum.elim y fun x => b (e x) := by
    funext x; rcases x with x | x <;> rfl
  rw [extendOp_apply, e1, e1, choice_elim, hMv, ← ite_and]
  refine WordPhase.ite_congr' ⟨fun h => funext fun x => ?_, fun h => ?_⟩ rfl rfl
  · by_cases hx : ∃ y, e y = x
    · obtain ⟨y, rfl⟩ := hx
      exact congrFun h.2 y
    · refine h.1 (Sum.inl x) fun hx' => hx ?_
      obtain ⟨y, -, hy⟩ := mem_map.mp hx'
      rcases y with y | y
      · exact absurd hy (by simp [f])
      · exact ⟨y, by simpa [f] using hy⟩
  · subst h
    refine ⟨fun x hx => ?_, rfl⟩
    rcases x with x | x
    · rfl
    · exact absurd (mem_map.mpr ⟨Sum.inl x, mem_univ _, rfl⟩) hx

end Preparations

/-! ### Evolutions and costs -/

namespace BlockRegisters

/-- The exponentials of two Hermitian matrices. -/
theorem norm_exp_sub_exp_le {n : Type*} [Fintype n] [DecidableEq n] {H H' : Matrix n n ℂ} (hH : H.IsHermitian)
    (hH' : H'.IsHermitian) (t : ℝ) :
    ‖NormedSpace.exp ((Complex.I * t) • H) - NormedSpace.exp ((Complex.I * t) • H')‖ ≤ |t| * ‖H - H'‖ := by
  have hV := hH.sub hH'
  have h1 : ‖pathU H (H - H') t - pathU H (H - H') 0‖ ≤ ‖H - H'‖ * ‖t - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.univ)
      (fun s _ => (hasDerivAt_pathU H (H - H') s).hasDerivWithinAt) (fun s _ => ?_) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
    rw [norm_smul, Complex.norm_I, one_mul, CStarRing.norm_mul_mem_unitary _ (pathU_mem_unitary hH hV s),
      norm_evo hH]
  have h2 : pathU H (H - H') 0 = 1 := by
    simp only [pathU, Complex.ofReal_zero, mul_zero, neg_zero, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mul]
  have h3 : NormedSpace.exp ((Complex.I * t) • H) - NormedSpace.exp ((Complex.I * t) • H') =
      (pathU H (H - H') t - 1) * NormedSpace.exp ((Complex.I * t) • H') := by
    rw [Matrix.sub_mul, Matrix.one_mul, pathU, sub_sub_cancel, Matrix.mul_assoc, EvoAux.exp_neg_mul_exp,
      Matrix.mul_one]
  rw [h3, CStarRing.norm_mul_mem_unitary _ (exp_I_smul_mem_unitary hH' t), ← h2]
  simpa only [sub_zero, Real.norm_eq_abs, mul_comm] using h1

/-- Polynomial bounds can be inserted into each other. -/
theorem poly_comp {a l M : ℝ} (ha : 1 ≤ a) (hl : 1 ≤ l) (hM : 1 ≤ M) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (K₁ K₂ : ℕ) {M' : ℝ} (h0 : 0 ≤ M') (hM' : M' ≤ C₁ * M ^ K₁) :
    C₂ * (a * M' * l) ^ K₂ ≤ C₂ * C₁ ^ K₂ * (a * M * l) ^ ((K₁ + 1) * K₂) := by
  have h1 : a * M' * l ≤ C₁ * (a * M * l) ^ (K₁ + 1) := by
    have e1 : M ^ K₁ ≤ (a * M * l) ^ K₁ := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      calc M = 1 * M * 1 := by ring
        _ ≤ a * M * l := by gcongr
    have e2 : a * l ≤ a * M * l := by
      calc a * l = a * 1 * l := by ring
        _ ≤ a * M * l := by gcongr
    calc a * M' * l = M' * (a * l) := by ring
      _ ≤ C₁ * M ^ K₁ * (a * l) := by gcongr
      _ ≤ C₁ * (a * M * l) ^ K₁ * (a * M * l) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  calc C₂ * (a * M' * l) ^ K₂ ≤ C₂ * (C₁ * (a * M * l) ^ (K₁ + 1)) ^ K₂ := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

end BlockRegisters

/-! ### Real registers -/

section Real
variable {G : Type*} [Fintype G] {q : ℕ} [NeZero q]

/-- The real number that a word stores in binary: the spin `g` contributes `r g` if its letter is `1`, and
all other letters count as the digit zero. -/
def digitSum (r : G → ℝ) (x : Word G q) : ℝ := ∑ g, if x g = 1 then r g else 0

/-- The real number with step `κ` that is stored on a register of `K` spins. -/
def regVal (κ : ℝ) {K : ℕ} (x : Word (Fin K) q) : ℝ := digitSum (fun i : Fin K => κ * 2 ^ (i : ℕ)) x

/-- The exponential weight of a letter that stores the digit of the number `r`. -/
def gapLetter (r : ℝ) (a : Fin q) : ℝ :=
  if a = 0 then (1 + Real.exp (-r))⁻¹ else if a = 1 then Real.exp (-r) * (1 + Real.exp (-r))⁻¹ else 0

/-- The exponential weight with rate `lam` on a register: a product of one-spin weights. -/
def gapWeight (lam κ : ℝ) {K : ℕ} (x : Word (Fin K) q) : ℝ :=
  ∏ i : Fin K, gapLetter (lam * (κ * 2 ^ (i : ℕ))) (x i)

theorem digitSum_nonneg {r : G → ℝ} (hr : ∀ g, 0 ≤ r g) (x : Word G q) : 0 ≤ digitSum r x :=
  sum_nonneg fun g _ => by split_ifs; exacts [hr g, le_rfl]

theorem digitSum_le {r : G → ℝ} (hr : ∀ g, 0 ≤ r g) (x : Word G q) : digitSum r x ≤ ∑ g, r g :=
  sum_le_sum fun g _ => by split_ifs; exacts [le_rfl, hr g]

theorem regVal_nonneg {κ : ℝ} (hκ : 0 ≤ κ) {K : ℕ} (x : Word (Fin K) q) : 0 ≤ regVal κ x :=
  digitSum_nonneg (fun _ => by positivity) x

theorem gapLetter_nonneg (r : ℝ) (a : Fin q) : 0 ≤ gapLetter r a := by
  rw [gapLetter]; split_ifs <;> positivity

theorem gapWeight_nonneg (lam κ : ℝ) {K : ℕ} (x : Word (Fin K) q) : 0 ≤ gapWeight lam κ x :=
  prod_nonneg fun _ _ => gapLetter_nonneg _ _

/-- Only the letters `0` and `1` contribute to an average. -/
theorem sum_gapLetter_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (hq : 2 ≤ q) (r : ℝ) (f : Fin q → E) :
    ∑ a : Fin q, gapLetter r a • f a =
      (1 + Real.exp (-r))⁻¹ • f 0 + (Real.exp (-r) * (1 + Real.exp (-r))⁻¹) • f 1 := by
  have h10 := one_ne_zero_letter hq
  have e (a : Fin q) : gapLetter r a • f a = (if a = 0 then (1 + Real.exp (-r))⁻¹ • f 0 else 0) +
      if a = 1 then (Real.exp (-r) * (1 + Real.exp (-r))⁻¹) • f 1 else 0 := by
    rw [gapLetter]
    by_cases h0 : a = 0
    · subst h0
      rw [if_pos rfl, if_pos rfl, if_neg h10.symm, add_zero]
    · rw [if_neg h0, if_neg h0, zero_add]
      by_cases h1 : a = 1
      · rw [if_pos h1, if_pos h1, h1]
      · rw [if_neg h1, if_neg h1, zero_smul]
  rw [sum_congr rfl fun a _ => e a, sum_add_distrib, sum_ite_eq' univ, sum_ite_eq' univ, if_pos (mem_univ _),
    if_pos (mem_univ _)]

theorem sum_gapLetter (hq : 2 ≤ q) (r : ℝ) : ∑ a : Fin q, gapLetter r a = 1 := by
  have h := sum_gapLetter_smul (E := ℝ) hq r fun _ => 1
  simp only [smul_eq_mul, mul_one] at h
  rw [h, ← one_add_mul, mul_inv_cancel₀]
  positivity

/-- The average of a function of the stored number is a sum over the grid. -/
theorem sum_gapWeight_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (hq : 2 ≤ q) {lam κ : ℝ}
    (hlam : 0 < lam) (hκ : 0 < κ) (K : ℕ) : ∀ F : ℝ → E,
    ∑ x : Word (Fin K) q, gapWeight lam κ x • F (regVal κ x) = ∑ m ∈ range (2 ^ K),
      ((1 - Real.exp (-(lam * κ))) * (1 - Real.exp (-(lam * (κ * 2 ^ K))))⁻¹ *
        Real.exp (-(lam * (κ * m)))) • F (κ * m) := by
  have hpos (K : ℕ) : 1 - Real.exp (-(lam * (κ * 2 ^ K))) ≠ 0 := by
    have : 0 < lam * (κ * 2 ^ K) := by positivity
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr this)]
  induction K with
  | zero =>
    intro F
    have h := hpos 0
    rw [Fintype.sum_unique, pow_zero, range_one, sum_singleton, gapWeight, regVal, digitSum, univ_eq_empty,
      prod_empty, sum_empty, Nat.cast_zero, mul_zero, mul_zero, neg_zero, Real.exp_zero, mul_one,
      pow_zero, mul_one, mul_inv_cancel₀ (by simpa using h)]
  | succ K ih =>
    intro F
    set ρ := Real.exp (-(lam * (κ * 2 ^ K))) with hρ
    have hρ0 : 0 < ρ := Real.exp_pos _
    have e2 : Real.exp (-(lam * (κ * 2 ^ (K + 1)))) = ρ * ρ := by
      rw [hρ, ← Real.exp_add]; congr 1; rw [pow_succ]; ring
    rw [← (Fin.snocEquiv fun _ : Fin (K + 1) => Fin q).sum_comp, Fintype.sum_prod_type]
    have e3 (a : Fin q) (x : Word (Fin K) q) :
        gapWeight lam κ ((Fin.snocEquiv fun _ : Fin (K + 1) => Fin q) (a, x)) •
          F (regVal κ ((Fin.snocEquiv fun _ : Fin (K + 1) => Fin q) (a, x))) =
        gapLetter (lam * (κ * 2 ^ K)) a • gapWeight lam κ x •
          F (regVal κ x + if a = 1 then κ * 2 ^ K else 0) := by
      have h1 : gapWeight lam κ ((Fin.snocEquiv fun _ : Fin (K + 1) => Fin q) (a, x)) =
          gapWeight lam κ x * gapLetter (lam * (κ * 2 ^ K)) a := by
        simp [gapWeight, Fin.prod_univ_castSucc, Fin.snocEquiv]
      have h2 : regVal κ ((Fin.snocEquiv fun _ : Fin (K + 1) => Fin q) (a, x)) =
          regVal κ x + if a = 1 then κ * 2 ^ K else 0 := by
        simp [regVal, digitSum, Fin.sum_univ_castSucc, Fin.snocEquiv]
      rw [h1, h2, mul_comm, SemigroupAction.mul_smul]
    simp only [e3, ← smul_sum]
    rw [sum_gapLetter_smul hq (lam * (κ * 2 ^ K)) fun a => ∑ x : Word (Fin K) q,
      gapWeight lam κ x • F (regVal κ x + if a = 1 then κ * 2 ^ K else 0),
      if_neg (one_ne_zero_letter hq).symm, if_pos rfl]
    simp only [add_zero]
    rw [ih F, ih fun g => F (g + κ * 2 ^ K), ← hρ, pow_succ, mul_two, sum_range_add, smul_sum, smul_sum]
    have e4 : (1 - ρ * ρ)⁻¹ = (1 + ρ)⁻¹ * (1 - ρ)⁻¹ := by rw [← mul_inv]; congr 1; ring
    rw [e2, e4]
    congr 1
    · refine sum_congr rfl fun m _ => ?_
      rw [smul_smul]
      congr 1
      ring
    · refine sum_congr rfl fun m _ => ?_
      rw [smul_smul]
      push_cast
      congr 1
      · have e5 : Real.exp (-(lam * (κ * (2 ^ K + m)))) = ρ * Real.exp (-(lam * (κ * m))) := by
          rw [hρ, ← Real.exp_add]; congr 1; ring
        rw [e5]
        ring
      · congr 1; ring

theorem sum_gapWeight (hq : 2 ≤ q) (lam κ : ℝ) (K : ℕ) : ∑ x : Word (Fin K) q, gapWeight lam κ x = 1 := by
  simp only [gapWeight]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  exact prod_eq_one fun i _ => sum_gapLetter hq _

/-! ### Integrals with an exponential weight -/

section Integral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem BlockRegisters.integral_exp_weight (lam a b : ℝ) :
    ∫ g in a..b, lam * Real.exp (-(lam * g)) = Real.exp (-(lam * a)) - Real.exp (-(lam * b)) := by
  have h (g : ℝ) : HasDerivAt (fun g => -Real.exp (-(lam * g))) (lam * Real.exp (-(lam * g))) g := by
    have h1 := (((hasDerivAt_id' g).const_mul lam).neg.exp).neg
    exact h1.congr_deriv (by simp only [Pi.neg_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun g _ => h g)
    ((by fun_prop : Continuous fun g => lam * Real.exp (-(lam * g))).intervalIntegrable _ _)]
  ring

theorem BlockRegisters.integrableOn_exp_weight {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    IntegrableOn (fun g => lam * Real.exp (-(lam * g))) (Set.Ioi a) := by
  have := (exp_neg_integrableOn_Ioi a hlam).const_mul lam
  simpa only [neg_mul] using this

theorem BlockRegisters.integral_exp_weight_Ioi {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    ∫ g in Set.Ioi a, lam * Real.exp (-(lam * g)) = Real.exp (-(lam * a)) := by
  rw [integral_const_mul]
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) a
  simp only [neg_mul] at h
  rw [h]
  field_simp

/-- **The exponential average as a register average.** For a function of the reals `g ≥ 0` that is bounded by
`M` and has the Lipschitz constant `M'`, the average with the weight `lam e^{-lam g}` is the average over a
register of `K` spins with step `κ`, up to `M' κ + 2 M e^{-lam κ 2^K}`. -/
theorem norm_integral_sub_register_le [CompleteSpace E] (hq : 2 ≤ q) {F : ℝ → E} {lam κ M M' : ℝ}
    (hlam : 0 < lam) (hκ : 0 < κ) (K : ℕ) (hM : ∀ g, 0 ≤ g → ‖F g‖ ≤ M)
    (hM' : ∀ g g', 0 ≤ g → 0 ≤ g' → ‖F g - F g'‖ ≤ M' * |g - g'|) :
    ‖(∫ g in Set.Ioi (0 : ℝ), (lam * Real.exp (-(lam * g))) • F g) -
      ∑ x : Word (Fin K) q, gapWeight lam κ x • F (regVal κ x)‖ ≤
        M' * κ + 2 * M * Real.exp (-(lam * (κ * 2 ^ K))) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  have hM'0 : 0 ≤ M' := by
    have := (norm_nonneg _).trans (hM' 1 0 zero_le_one le_rfl)
    simpa using this
  -- the function is extended to the negative numbers
  set F' : ℝ → E := fun g => F (max g 0) with hF'
  have hFe (g : ℝ) (hg : 0 ≤ g) : F' g = F g := by simp only [hF', max_eq_left hg]
  have hL (g g' : ℝ) : ‖F' g - F' g'‖ ≤ M' * |g - g'| :=
    (hM' _ _ (le_max_right _ _) (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs g g' 0) hM'0)
  have hFc : Continuous F' :=
    (LipschitzWith.of_dist_le_mul (K := ⟨M', hM'0⟩) fun g g' => by
      rw [dist_eq_norm, Real.dist_eq]; exact hL g g').continuous
  have hFM (g : ℝ) : ‖F' g‖ ≤ M := hM _ (le_max_right _ _)
  set f : ℝ → E := fun g => (lam * Real.exp (-(lam * g))) • F' g with hf
  have hfc : Continuous f := by fun_prop
  have hfn (g : ℝ) : ‖f g‖ ≤ lam * Real.exp (-(lam * g)) * M := by
    rw [hf, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hFM g) (by positivity)
  have hint (a : ℝ) : IntegrableOn f (Set.Ioi a) :=
    ((BlockRegisters.integrableOn_exp_weight hlam a).mul_const M).mono' hfc.aestronglyMeasurable
      (Filter.Eventually.of_forall hfn)
  have e1 : ∫ g in Set.Ioi (0 : ℝ), (lam * Real.exp (-(lam * g))) • F g = ∫ g in Set.Ioi (0 : ℝ), f g :=
    setIntegral_congr_fun measurableSet_Ioi fun g hg => by simp only [hf]; rw [hFe g (le_of_lt hg)]
  set N := 2 ^ K with hN
  set τ := Real.exp (-(lam * (κ * 2 ^ K))) with hτ
  have hτ0 : 0 < τ := Real.exp_pos _
  have hτ1 : τ < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < lam * (κ * 2 ^ K) := by positivity
    linarith)
  set μ : ℕ → ℝ := fun m => (1 - Real.exp (-(lam * κ))) * Real.exp (-(lam * (κ * m))) with hμ
  have hμ0 (m : ℕ) : 0 ≤ μ m := mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
    have : 0 < lam * κ := by positivity
    linarith))) (Real.exp_pos _).le
  have hμi (m : ℕ) : ∫ g in (κ * m)..(κ * (m + 1 : ℕ)), lam * Real.exp (-(lam * g)) = μ m := by
    rw [BlockRegisters.integral_exp_weight, hμ]
    have : Real.exp (-(lam * (κ * (m + 1 : ℕ)))) = Real.exp (-(lam * κ)) * Real.exp (-(lam * (κ * m))) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  have hμs : ∑ m ∈ range N, μ m = 1 - τ := by
    rw [sum_congr rfl fun m _ => (hμi m).symm,
      intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ => κ * m) fun m _ =>
        (by fun_prop : Continuous fun g => lam * Real.exp (-(lam * g))).intervalIntegrable _ _,
      BlockRegisters.integral_exp_weight, hN, hτ]
    push_cast
    rw [mul_zero, mul_zero, neg_zero, Real.exp_zero]
  -- the integral over the range of the register
  have e2 : ∫ g in Set.Ioi (0 : ℝ), f g = (∑ m ∈ range N, ∫ g in (κ * m)..(κ * (m + 1 : ℕ)), f g) +
      ∫ g in Set.Ioi (κ * N), f g := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ => κ * m) fun m _ =>
      hfc.intervalIntegrable _ _, Nat.cast_zero, mul_zero]
    exact (intervalIntegral.integral_interval_add_Ioi (hint 0) (hint _)).symm
  have h1 : ‖∫ g in Set.Ioi (κ * N), f g‖ ≤ τ * M := by
    refine (norm_integral_le_of_norm_le ((BlockRegisters.integrableOn_exp_weight hlam _).mul_const M)
      (Filter.Eventually.of_forall hfn)).trans (le_of_eq ?_)
    rw [integral_mul_const, BlockRegisters.integral_exp_weight_Ioi hlam, hτ, hN]
    push_cast; rfl
  have h2 (m : ℕ) : ‖(∫ g in (κ * m)..(κ * (m + 1 : ℕ)), f g) - μ m • F (κ * m)‖ ≤ μ m * (M' * κ) := by
    have hle : κ * m ≤ κ * (m + 1 : ℕ) := by push_cast; nlinarith
    have hci : IntervalIntegrable (fun g => lam * Real.exp (-(lam * g))) volume (κ * m) (κ * (m + 1 : ℕ)) :=
      (by fun_prop : Continuous fun g => lam * Real.exp (-(lam * g))).intervalIntegrable _ _
    rw [← hμi m, ← hFe (κ * m) (by positivity), ← intervalIntegral.integral_smul_const,
      ← intervalIntegral.integral_sub (hfc.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun g =>
          (lam * Real.exp (-(lam * g))) • F' (κ * m)).intervalIntegrable _ _),
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.norm_integral_le_of_norm_le hle ?_ (hci.mul_const _)
    refine Filter.Eventually.of_forall fun g hg => ?_
    simp only [hf]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hM'0)) (by positivity)
    rw [abs_of_nonneg (by linarith [hg.1])]
    have := hg.2
    push_cast at this
    linarith
  rw [e1, e2, sum_gapWeight_smul hq hlam hκ K F, ← hN, ← hτ]
  have h3 (m : ℕ) : ‖μ m • F (κ * m) - ((1 - Real.exp (-(lam * κ))) * (1 - τ)⁻¹ *
      Real.exp (-(lam * (κ * m)))) • F (κ * m)‖ ≤ μ m * (((1 - τ)⁻¹ - 1) * M) := by
    have e3 : μ m • F (κ * m) - ((1 - Real.exp (-(lam * κ))) * (1 - τ)⁻¹ *
        Real.exp (-(lam * (κ * m)))) • F (κ * m) = -((μ m * ((1 - τ)⁻¹ - 1)) • F (κ * m)) := by
      rw [← sub_smul, ← neg_smul]; congr 1; simp only [hμ]; ring
    have h4 : 0 ≤ (1 - τ)⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ (by linarith)).mpr (by linarith))
    rw [e3, norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg (hμ0 m) h4), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM _ (by positivity)) h4) (hμ0 m)
  have e4 (X Y Z W : E) : X + Y - W = (X - Z) + (Z - W) + Y := by abel
  rw [e4 _ _ (∑ m ∈ range N, μ m • F (κ * m)), ← sum_sub_distrib, ← sum_sub_distrib]
  refine (norm_add₃_le).trans ?_
  have h5 := (norm_sum_le (range N) fun m => (∫ g in (κ * m)..(κ * (m + 1 : ℕ)), f g) - μ m • F (κ * m)).trans
    (sum_le_sum fun m _ => h2 m)
  have h6 := (norm_sum_le (range N) fun m => μ m • F (κ * m) - ((1 - Real.exp (-(lam * κ))) * (1 - τ)⁻¹ *
    Real.exp (-(lam * (κ * m)))) • F (κ * m)).trans (sum_le_sum fun m _ => h3 m)
  rw [← sum_mul, hμs] at h5 h6
  have h7 : (1 - τ) * (((1 - τ)⁻¹ - 1) * M) = τ * M := by
    have : 1 - τ ≠ 0 := by linarith
    field_simp
    ring
  have h8 : (1 - τ) * (M' * κ) ≤ M' * κ := mul_le_of_le_one_left (by positivity) (by linarith)
  rw [h7] at h6
  linarith

end Integral
end Real

/-! ### Clocks -/

section Clock
variable {q : ℕ} [NeZero q]

/-- The sum of the gaps that are stored on `j` registers of `K` spins with step `κ`. -/
def clock (κ : ℝ) {j K : ℕ} (x : Word (Fin j × Fin K) q) : ℝ :=
  digitSum (fun p : Fin j × Fin K => κ * 2 ^ (p.2 : ℕ)) x

theorem clock_nonneg {κ : ℝ} (hκ : 0 ≤ κ) {j K : ℕ} (x : Word (Fin j × Fin K) q) : 0 ≤ clock κ x :=
  digitSum_nonneg (fun _ => by positivity) x

/-- The place of the last register among `j + 1` registers. -/
def lastGap (j K : ℕ) : Fin (j + 1) × Fin K ↪ (Fin j × Fin K) ⊕ Fin K where
  toFun p := if h : (p.1 : ℕ) < j then Sum.inl (⟨p.1, h⟩, p.2) else Sum.inr p.2
  inj' := by
    rintro ⟨a, i⟩ ⟨b, k⟩ h
    dsimp only at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨h3, h4⟩ := Prod.ext_iff.mp (Sum.inl_injective h)
      exact Prod.ext (Fin.ext (Fin.mk.inj_iff.mp h3)) h4
    · exact Prod.ext (Fin.ext (by have := a.isLt; have := b.isLt; dsimp only; omega)) (Sum.inr_injective h)

theorem clock_lastGap (κ : ℝ) {j K : ℕ} (x : Word ((Fin j × Fin K) ⊕ Fin K) q) :
    clock κ (fun p => x (lastGap j K p)) =
      clock κ (fun p => x (Sum.inl p)) + regVal κ fun i => x (Sum.inr i) := by
  rw [clock, clock, regVal, digitSum, digitSum, digitSum, Fintype.sum_prod_type, Fin.sum_univ_castSucc,
    Fintype.sum_prod_type]
  congr 1
  · refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
    have : lastGap j K (Fin.castSucc a, i) = Sum.inl (a, i) := by simp [lastGap]
    rw [this]
  · refine sum_congr rfl fun i _ => ?_
    have : lastGap j K (Fin.last j, i) = Sum.inr i := by simp [lastGap]
    rw [this]

/-- The registers of the later clock in `HasFamily.nested`: the `j` old gaps and the new gap. -/
def laterGaps (j K : ℕ) (R R' : Type*) : Fin (j + 1) × Fin K ↪ ((Fin j × Fin K) ⊕ R) ⊕ (Fin K ⊕ R') :=
  (lastGap j K).trans (Function.Embedding.inl.sumMap Function.Embedding.inl)

theorem clock_laterGaps (κ : ℝ) {j K : ℕ} {R R' : Type*}
    (x : Word (((Fin j × Fin K) ⊕ R) ⊕ (Fin K ⊕ R')) q) :
    clock κ (fun p => x (laterGaps j K R R' p)) = clock κ (fun p => x (Sum.inl (Sum.inl p))) +
      regVal κ fun i => x (Sum.inr (Sum.inl i)) :=
  clock_lastGap κ fun z => x ((Function.Embedding.inl.sumMap Function.Embedding.inl) z)

/-- Two groups of gaps. -/
def joinGaps (i j K : ℕ) : Fin (i + j) × Fin K ↪ (Fin i × Fin K) ⊕ (Fin j × Fin K) :=
  ((finSumFinEquiv.symm.prodCongr (Equiv.refl (Fin K))).trans (Equiv.sumProdDistrib _ _ _)).toEmbedding

theorem clock_joinGaps (κ : ℝ) {i j K : ℕ} (x : Word ((Fin i × Fin K) ⊕ (Fin j × Fin K)) q) :
    clock κ (fun p => x (joinGaps i j K p)) = clock κ (fun p => x (Sum.inl p)) +
      clock κ fun p => x (Sum.inr p) := by
  rw [clock, clock, clock, digitSum, digitSum, digitSum,
    ← ((finSumFinEquiv.symm.prodCongr (Equiv.refl (Fin K))).trans (Equiv.sumProdDistrib _ _ _)).symm.sum_comp,
    Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun p _ => ?_
    simp [joinGaps]
  · refine sum_congr rfl fun p _ => ?_
    simp [joinGaps]

end Clock

/-! ### Bounded Lipschitz functions of a gap -/

section LipBound
variable {E : Type*} [NormedAddCommGroup E]

/-- On the numbers `g ≥ 0` the function `f` is bounded by `M` and has the Lipschitz constant `M l`. -/
structure LipBound (M l : ℝ) (f : ℝ → E) : Prop where
  bound : ∀ g, 0 ≤ g → ‖f g‖ ≤ M
  lip : ∀ g g', 0 ≤ g → 0 ≤ g' → ‖f g - f g'‖ ≤ M * l * |g - g'|

namespace LipBound
variable {M M' l l' : ℝ} {f f' : ℝ → E}

theorem nonneg (h : LipBound M l f) : 0 ≤ M := (norm_nonneg _).trans (h.bound 0 le_rfl)

theorem lip_nonneg (h : LipBound M l f) : 0 ≤ M * l := by
  have := (norm_nonneg _).trans (h.lip 1 0 zero_le_one le_rfl)
  simpa using this

theorem mono (h : LipBound M l f) (hl : l ≤ l') : LipBound M l' f :=
  ⟨h.bound, fun g g' hg hg' => (h.lip g g' hg hg').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl h.nonneg) (abs_nonneg _))⟩

theorem congr (h : LipBound M l f) (hf : ∀ g, 0 ≤ g → f g = f' g) : LipBound M l f' :=
  ⟨fun g hg => by rw [← hf g hg]; exact h.bound g hg, fun g g' hg hg' => by
    rw [← hf g hg, ← hf g' hg']; exact h.lip g g' hg hg'⟩

theorem const {a : E} (ha : ‖a‖ ≤ M) : LipBound M 0 fun _ => a :=
  ⟨fun _ _ => ha, fun g g' _ _ => by rw [sub_self, norm_zero, mul_zero, zero_mul]⟩

theorem continuousOn (h : LipBound M l f) : ContinuousOn f (Set.Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨M * l, h.lip_nonneg⟩) fun g hg g' hg' => ?_).continuousOn
  rw [dist_eq_norm, Real.dist_eq]
  exact h.lip g g' hg hg'

theorem integrableOn [NormedSpace ℂ E] (h : LipBound M l f) {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun g => ((Real.exp (-(lam * g)) : ℝ) : ℂ) • f g) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun g : ℝ => Real.exp (-lam * g) * M) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hlam).mul_const M
  refine h1.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun g hg => ?_))
  · exact ((by fun_prop : Continuous fun g : ℝ => ((Real.exp (-(lam * g)) : ℝ) : ℂ)).continuousOn.smul
      (h.continuousOn.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
    exact mul_le_mul_of_nonneg_left (h.bound g (le_of_lt hg)) (Real.exp_pos _).le

/-- The exponential average has the scale `M / lam`. -/
theorem norm_integral_le [NormedSpace ℂ E] {lam : ℝ} (hlam : 0 < lam) (h : ∀ g, 0 ≤ g → ‖f g‖ ≤ M) :
    ‖∫ g in Set.Ioi (0 : ℝ), ((Real.exp (-(lam * g)) : ℝ) : ℂ) • f g‖ ≤ M / lam := by
  have h1 : IntegrableOn (fun g : ℝ => Real.exp (-lam * g) * M) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hlam).mul_const M
  refine (norm_integral_le_of_norm_le h1 ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Filter.Eventually.of_forall fun g hg => ?_))).trans (le_of_eq ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
    exact mul_le_mul_of_nonneg_left (h g (le_of_lt hg)) (Real.exp_pos _).le
  · rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0, mul_zero, Real.exp_zero]
    field_simp

/-- An exponential average of functions with a common bound. -/
theorem integral [NormedSpace ℂ E] {H : ℝ → ℝ → E} {lam : ℝ} (hlam : 0 < lam)
    (h : ∀ g, 0 ≤ g → LipBound M l fun s => H s g) (h' : ∀ s, 0 ≤ s → LipBound M l' (H s)) :
    LipBound (M / lam) l fun s => ∫ g in Set.Ioi (0 : ℝ), ((Real.exp (-(lam * g)) : ℝ) : ℂ) • H s g := by
  refine ⟨fun s hs => norm_integral_le hlam (h' s hs).bound, fun s s' hs hs' => ?_⟩
  rw [← integral_sub ((h' s hs).integrableOn hlam) ((h' s' hs').integrableOn hlam)]
  simp only [← smul_sub]
  refine (norm_integral_le hlam fun g hg => (h g hg).lip s s' hs hs').trans (le_of_eq ?_)
  ring

theorem sum_smul [NormedSpace ℂ E] {ι : Type*} [Fintype ι] {c : ι → ℂ} {γ : ℝ} (hc : ∑ i, ‖c i‖ ≤ γ)
    {H : ι → ℝ → E} (hM : 0 ≤ M) (hl : 0 ≤ l) (h : ∀ i, LipBound M l (H i)) :
    LipBound (γ * M) l fun s => ∑ i, c i • H i s := by
  have key {m : ℝ} (hm : 0 ≤ m) (v : ι → E) (hv : ∀ i, ‖v i‖ ≤ m) : ‖∑ i, c i • v i‖ ≤ γ * m := by
    calc _ ≤ ∑ i, ‖c i‖ * m := (norm_sum_le _ _).trans (sum_le_sum fun i _ => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _))
      _ = (∑ i, ‖c i‖) * m := (sum_mul _ _ _).symm
      _ ≤ γ * m := mul_le_mul_of_nonneg_right hc hm
  refine ⟨fun s hs => key hM _ fun i => (h i).bound s hs, fun s s' hs hs' => ?_⟩
  rw [← sum_sub_distrib]
  simp only [← smul_sub]
  refine (key (by positivity) _ fun i => (h i).lip s s' hs hs').trans (le_of_eq ?_)
  ring

theorem mul {n : Type*} [Fintype n] [DecidableEq n] {M₁ M₂ l₁ l₂ : ℝ} {f₁ f₂ : ℝ → Matrix n n ℂ}
    (h₁ : LipBound M₁ l₁ f₁) (h₂ : LipBound M₂ l₂ f₂) :
    LipBound (M₁ * M₂) (l₁ + l₂) fun g => f₁ g * f₂ g := by
  refine ⟨fun g hg => (norm_mul_le _ _).trans (mul_le_mul (h₁.bound g hg) (h₂.bound g hg) (norm_nonneg _)
    h₁.nonneg), fun g g' hg hg' => ?_⟩
  have e : f₁ g * f₂ g - f₁ g' * f₂ g' = f₁ g * (f₂ g - f₂ g') + (f₁ g - f₁ g') * f₂ g' := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e]
  calc _ ≤ ‖f₁ g‖ * ‖f₂ g - f₂ g'‖ + ‖f₁ g - f₁ g'‖ * ‖f₂ g'‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ M₁ * (M₂ * l₂ * |g - g'|) + M₁ * l₁ * |g - g'| * M₂ := by
        refine add_le_add (mul_le_mul (h₁.bound g hg) (h₂.lip g g' hg hg') (norm_nonneg _) h₁.nonneg)
          (mul_le_mul (h₁.lip g g' hg hg') (h₂.bound g' hg') (norm_nonneg _)
            ((norm_nonneg _).trans (h₁.lip g g' hg hg')))
    _ = _ := by ring

end LipBound
end LipBound

/-- A function `F s u` of two clocks `0 ≤ s ≤ u` is bounded by `M` and has the Lipschitz constant `M l`. -/
structure LipBound₂ {E : Type*} [NormedAddCommGroup E] (M l : ℝ) (F : ℝ → ℝ → E) : Prop where
  bound : ∀ s u, 0 ≤ s → s ≤ u → ‖F s u‖ ≤ M
  lip : ∀ s u s' u', 0 ≤ s → s ≤ u → 0 ≤ s' → s' ≤ u' → ‖F s u - F s' u'‖ ≤ M * l * (|s - s'| + |u - u'|)

namespace LipBound₂
variable {E : Type*} [NormedAddCommGroup E] {M l l' : ℝ} {F : ℝ → ℝ → E}

theorem gap (h : LipBound₂ M l F) {s : ℝ} (hs : 0 ≤ s) : LipBound M l fun g => F s (s + g) :=
  ⟨fun g hg => h.bound _ _ hs (by linarith), fun g g' hg hg' => by
    refine (h.lip _ _ _ _ hs (by linarith) hs (by linarith)).trans (le_of_eq ?_)
    rw [sub_self, abs_zero, zero_add, add_sub_add_left_eq_sub]⟩

theorem shift (h : LipBound₂ M l F) {g : ℝ} (hg : 0 ≤ g) : LipBound M (2 * l) fun s => F s (s + g) :=
  ⟨fun s hs => h.bound _ _ hs (by linarith), fun s s' hs hs' => by
    refine (h.lip _ _ _ _ hs (by linarith) hs' (by linarith)).trans (le_of_eq ?_)
    rw [add_sub_add_right_eq_sub]; ring⟩

theorem const {a : E} (ha : ‖a‖ ≤ M) : LipBound₂ M 0 fun _ _ => a :=
  ⟨fun _ _ _ _ => ha, fun _ _ _ _ _ _ _ _ => by rw [sub_self, norm_zero, mul_zero, zero_mul]⟩

/-- A function of the later clock. -/
theorem snd {f : ℝ → E} (h : LipBound M l f) : LipBound₂ M l fun _ u => f u :=
  ⟨fun _ u hs hu => h.bound u (hs.trans hu), fun s u s' u' hs hu hs' hu' =>
    (h.lip u u' (hs.trans hu) (hs'.trans hu')).trans
      (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (s - s')]) h.lip_nonneg)⟩

theorem nonneg (h : LipBound₂ M l F) : 0 ≤ M := (norm_nonneg _).trans (h.bound 0 0 le_rfl le_rfl)

theorem lip_nonneg (h : LipBound₂ M l F) : 0 ≤ M * l := by
  have := (norm_nonneg _).trans (h.lip 0 1 0 0 le_rfl zero_le_one le_rfl le_rfl)
  simpa using this

theorem mono (h : LipBound₂ M l F) (hl : l ≤ l') : LipBound₂ M l' F :=
  ⟨h.bound, fun s u s' u' h1 h2 h3 h4 => (h.lip s u s' u' h1 h2 h3 h4).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl h.nonneg) (by positivity))⟩

theorem mul {n : Type*} [Fintype n] [DecidableEq n] {M₁ M₂ l₁ l₂ : ℝ} {F₁ F₂ : ℝ → ℝ → Matrix n n ℂ}
    (h₁ : LipBound₂ M₁ l₁ F₁) (h₂ : LipBound₂ M₂ l₂ F₂) :
    LipBound₂ (M₁ * M₂) (l₁ + l₂) fun s u => F₁ s u * F₂ s u := by
  refine ⟨fun s u h h' => (norm_mul_le _ _).trans (mul_le_mul (h₁.bound s u h h') (h₂.bound s u h h')
    (norm_nonneg _) h₁.nonneg), fun s u s' u' h3 h4 h5 h6 => ?_⟩
  have e : F₁ s u * F₂ s u - F₁ s' u' * F₂ s' u' =
      F₁ s u * (F₂ s u - F₂ s' u') + (F₁ s u - F₁ s' u') * F₂ s' u' := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e]
  calc _ ≤ ‖F₁ s u‖ * ‖F₂ s u - F₂ s' u'‖ + ‖F₁ s u - F₁ s' u'‖ * ‖F₂ s' u'‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ M₁ * (M₂ * l₂ * (|s - s'| + |u - u'|)) + M₁ * l₁ * (|s - s'| + |u - u'|) * M₂ :=
        add_le_add (mul_le_mul (h₁.bound s u h3 h4) (h₂.lip s u s' u' h3 h4 h5 h6) (norm_nonneg _) h₁.nonneg)
          (mul_le_mul (h₁.lip s u s' u' h3 h4 h5 h6) (h₂.bound s' u' h5 h6) (norm_nonneg _)
            ((norm_nonneg _).trans (h₁.lip s u s' u' h3 h4 h5 h6)))
    _ = _ := by ring

/-- A function of the earlier clock. -/
theorem fst {f : ℝ → E} (h : LipBound M l f) : LipBound₂ M l fun s _ => f s :=
  ⟨fun s _ hs _ => h.bound s hs, fun s u s' u' hs _ hs' _ => (h.lip s s' hs hs').trans
    (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (u - u')]) h.lip_nonneg)⟩

end LipBound₂

theorem LipBound.comp_add {E : Type*} [NormedAddCommGroup E] {M l : ℝ} {f : ℝ → E} (h : LipBound M l f)
    {s : ℝ} (hs : 0 ≤ s) : LipBound M l fun g => f (s + g) :=
  ⟨fun g hg => h.bound _ (by linarith), fun g g' hg hg' => by
    refine (h.lip _ _ (by linarith) (by linarith)).trans (le_of_eq ?_)
    rw [add_sub_add_left_eq_sub]⟩

/-! ### The Dyson series with gaps -/

section Dyson
variable {n : Type*} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℂ}

/-- The term of degree `k` of the Dyson series at the time `e^{-s}`, without the factor `e^{-k s}`. -/
def gapTerm (A : ℝ → Matrix n n ℂ) (k : ℕ) (s : ℝ) : Matrix n n ℂ :=
  ((Real.exp (k * s) : ℝ) : ℂ) • dyson A k (Real.exp (-s))

theorem gapTerm_zero (A : ℝ → Matrix n n ℂ) (s : ℝ) : gapTerm A 0 s = 1 := by
  rw [gapTerm, Nat.cast_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_smul]; rfl

theorem gapTerm_at_zero (A : ℝ → Matrix n n ℂ) (k : ℕ) : gapTerm A k 0 = dyson A k 1 := by
  rw [gapTerm, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul]

/-- **The Dyson series with gaps.** The next term is an average over one gap with the weight
`e^{-(k+1) g}`. -/
theorem gapTerm_succ (hA : Continuous A) (k : ℕ) (s : ℝ) :
    gapTerm A (k + 1) s = ∫ g in Set.Ioi (0 : ℝ), ((Real.exp (-((k + 1) * g)) : ℝ) : ℂ) •
      (gapTerm A k (s + g) * A (Real.exp (-(s + g)))) := by
  have h1 : dyson A (k + 1) (Real.exp (-s)) = ∫ t in (0 : ℝ)..Real.exp (-s), dyson A k t * A t := rfl
  rw [gapTerm, h1, integral_eq_exp_average (f := fun t => dyson A k t * A t) ((continuous_dyson hA k).mul hA),
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun g _ => ?_
  have e : Real.exp (-s) * Real.exp (-g) = Real.exp (-(s + g)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, gapTerm, Matrix.smul_mul, smul_smul, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 2
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  ring

theorem propInv_eq (hA : Continuous A) (t : ℝ) : propInv A t = (prop (fun s => -(A s)ᴴ) t)ᴴ := by
  have hc : Continuous fun s => -(A s)ᴴ := hA.matrix_conjTranspose.neg
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap ((Matrix.conjTransposeAddEquiv n n ℂ).toAddMonoidHom.toRealLinearMap
      (continuous_id.matrix_conjTranspose)).toLinearMap
  have hL : ∀ M : Matrix n n ℂ, L M = Mᴴ := fun M => rfl
  have h : ∀ s, HasDerivAt (fun s => (prop (fun s => -(A s)ᴴ) s)ᴴ)
      (-(A s * (prop (fun s => -(A s)ᴴ) s)ᴴ)) s := fun s => by
      have h2 := L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prop hc s)
      rw [hL, conjTranspose_mul, conjTranspose_neg, conjTranspose_conjTranspose, Matrix.neg_mul] at h2
      exact h2
  have h3 := propInv_unique hA h t
  rw [prop_zero, conjTranspose_one, Matrix.mul_one] at h3
  exact h3.symm

/-- The terms of high degree. -/
theorem norm_prop_sub_sum_le (hA : Continuous A) {α : ℝ} (hα : 0 ≤ α) (h : ∀ w, ‖A w‖ ≤ α) (N : ℕ) :
    ‖prop A 1 - ∑ k ∈ range N, dyson A k 1‖ ≤ Real.exp (2 * α) * (1 / 2) ^ N := by
  have hs := summable_dyson hA 1
  have h1 (k : ℕ) : ‖dyson A k 1‖ ≤ (2 * α) ^ k / k.factorial * (1 / 2) ^ k := by
    refine (norm_dyson_le hA (T := 1) hα (fun s _ => h s) k 1 (by simp)).trans (le_of_eq ?_)
    rw [abs_one, mul_one, mul_pow, div_pow, one_pow]
    field_simp
  have hsum := Real.summable_pow_div_factorial (2 * α)
  have h2 (k : ℕ) : ‖dyson A (k + N) 1‖ ≤ (2 * α) ^ (k + N) / (k + N).factorial * (1 / 2) ^ N := by
    refine (h1 _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 := ((summable_nat_add_iff N).mpr hsum).mul_right ((1 / 2 : ℝ) ^ N)
  rw [prop, ← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  refine (tsum_of_norm_bounded h3.hasSum h2).trans ?_
  rw [tsum_mul_right]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  dsimp only
  rw [← hsum.sum_add_tsum_nat_add N]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity)

/-- The Dyson series at the times in `[0, 1]` depends only on the generator at these times. -/
theorem dyson_congr {A A' : ℝ → Matrix n n ℂ} (h : ∀ w, 0 ≤ w → w ≤ 1 → A w = A' w) (k : ℕ) :
    ∀ t, 0 ≤ t → t ≤ 1 → dyson A k t = dyson A' k t := by
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro t h0 h1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le h0] at hs
    dsimp only
    rw [ih s hs.1 (hs.2.trans h1), h s hs.1 (hs.2.trans h1)]

theorem prop_congr {A A' : ℝ → Matrix n n ℂ} (h : ∀ w, 0 ≤ w → w ≤ 1 → A w = A' w) :
    prop A 1 = prop A' 1 := tsum_congr fun k => dyson_congr h k 1 zero_le_one le_rfl

theorem propInv_congr {A A' : ℝ → Matrix n n ℂ} (h : ∀ w, 0 ≤ w → w ≤ 1 → A w = A' w) :
    propInv A 1 = propInv A' 1 := by
  rw [propInv, propInv, prop_congr fun w h0 h1 => by rw [h w h0 h1]]

end Dyson

section PropFamilies
variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] {q : ℕ}

/-- The choice of an operator as a continuous linear map. -/
def choiceCLM (V B : Type*) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] (q : ℕ) :
    (Word B q → Op V q) →L[ℝ] Op (V ⊕ B) q :=
  LinearMap.toContinuousLinearMap
    { toFun := choice
      map_add' := fun A A' => (choice_add A A').symm
      map_smul' := fun r A => by
        ext i j
        simp only [choice, of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]
        split_ifs
        · rfl
        · exact (smul_zero r).symm }

theorem choiceCLM_apply (A : Word B q → Op V q) : choiceCLM V B q A = choice A := rfl

theorem continuous_choice {A : Word B q → ℝ → Op V q} (hA : ∀ b, Continuous (A b)) :
    Continuous fun w => choice fun b => A b w :=
  (choiceCLM V B q).continuous.comp (continuous_pi hA)

/-- **Ordered exponentials of families.** -/
theorem prop_choice {A : Word B q → ℝ → Op V q} (hA : ∀ b, Continuous (A b)) (t : ℝ) :
    prop (fun w => choice fun b => A b w) t = choice fun b => prop (A b) t := by
  have h (t : ℝ) : HasDerivAt (fun t => choice fun b => prop (A b) t)
      ((choice fun b => prop (A b) t) * choice fun b => A b t) t := by
    rw [choice_mul]
    exact (choiceCLM V B q).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mpr fun b => hasDerivAt_prop (hA b) t)
  have h1 := prop_unique (continuous_choice hA) h t
  rw [h1, show (fun b => prop (A b) 0) = fun _ => 1 from funext fun b => prop_zero _, choice_one,
    Matrix.one_mul]

theorem propInv_choice {A : Word B q → ℝ → Op V q} (hA : ∀ b, Continuous (A b)) (t : ℝ) :
    propInv (fun w => choice fun b => A b w) t = choice fun b => propInv (A b) t := by
  rw [propInv_eq (continuous_choice hA)]
  have e : (fun s => -(choice fun b => A b s)ᴴ) = fun s => choice fun b => -(A b s)ᴴ := by
    funext s; rw [choice_conjTranspose, choice_neg]
  rw [e, prop_choice fun b => (hA b).matrix_conjTranspose.neg, choice_conjTranspose]
  congr 1
  funext b
  exact (propInv_eq (hA b) t).symm

end PropFamilies

section Rescale
variable {n : Type*} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℂ}

/-- The propagator at the time `t` as a propagator at the time one. -/
theorem prop_rescale (hA : Continuous A) (t : ℝ) : prop (fun s => (t : ℂ) • A (t * s)) 1 = prop A t := by
  have hc : Continuous fun s => (t : ℂ) • A (t * s) :=
    (hA.comp (continuous_const.mul continuous_id)).const_smul _
  have h (s : ℝ) : HasDerivAt (fun s => prop A (t * s)) (prop A (t * s) * ((t : ℂ) • A (t * s))) s := by
    have h1 := (hasDerivAt_prop hA (t * s)).scomp s ((hasDerivAt_id' s).const_mul t)
    refine h1.congr_deriv ?_
    rw [Matrix.mul_smul, mul_one]
    rfl
  have h1 := prop_unique hc h 1
  rw [mul_one, mul_zero, prop_zero, Matrix.one_mul] at h1
  exact h1.symm

theorem propInv_rescale (hA : Continuous A) (t : ℝ) :
    propInv (fun s => (t : ℂ) • A (t * s)) 1 = propInv A t := by
  have hc : Continuous fun s => (t : ℂ) • A (t * s) :=
    (hA.comp (continuous_const.mul continuous_id)).const_smul _
  rw [propInv_eq hc, propInv_eq hA, ← prop_rescale hA.matrix_conjTranspose.neg t]
  congr 2
  funext s
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_neg]

end Rescale

namespace BlockRegisters

/-- The path that is constant outside of `[0, 1]`. -/
def clampPath {n : Type*} (A : ℝ → Matrix n n ℂ) (w : ℝ) : Matrix n n ℂ := A (max 0 (min w 1))

theorem clampPath_eq {n : Type*} (A : ℝ → Matrix n n ℂ) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    clampPath A w = A w := by rw [clampPath, min_eq_left h1, max_eq_right h0]

theorem clamp_mem (w : ℝ) : max 0 (min w 1) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clampPath_lip {n : Type*} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℂ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ w' ∈ Set.Icc (0 : ℝ) 1, ‖A w - A w'‖ ≤ L * |w - w'|) (w w' : ℝ) :
    ‖clampPath A w - clampPath A w'‖ ≤ L * |w - w'| := by
  refine (h _ (clamp_mem w) _ (clamp_mem w')).trans (mul_le_mul_of_nonneg_left ?_ hL)
  refine (abs_max_sub_max_le_max 0 (min w 1) 0 (min w' 1)).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max w 1 w' 1).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]

theorem continuous_clampPath {n : Type*} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℂ} {L : ℝ}
    (hL : 0 ≤ L) (h : ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ w' ∈ Set.Icc (0 : ℝ) 1, ‖A w - A w'‖ ≤ L * |w - w'|) :
    Continuous (clampPath A) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun w w' => by
    rw [dist_eq_norm, Real.dist_eq]; exact clampPath_lip hL h w w').continuous

theorem abs_exp_neg_sub_le {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    |Real.exp (-s) - Real.exp (-s')| ≤ |s - s'| := by
  wlog h : s ≤ s' generalizing s s'
  · rw [abs_sub_comm, abs_sub_comm s]; exact this hs' hs (le_of_not_ge h)
  have h1 : Real.exp (-s') ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-s') = Real.exp (-s) * Real.exp (-(s' - s)) := by rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.add_one_le_exp (-(s' - s))
  have h4 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h5 := Real.exp_pos (-s)
  rw [h2]
  nlinarith

end BlockRegisters

open BlockRegisters

theorem prop_congr_le {n : Type*} [Fintype n] [DecidableEq n] {A A' : ℝ → Matrix n n ℂ}
    (h : ∀ w, 0 ≤ w → w ≤ 1 → A w = A' w) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : prop A t = prop A' t :=
  tsum_congr fun k => dyson_congr h k t h0 h1

theorem propInv_congr_le {n : Type*} [Fintype n] [DecidableEq n] {A A' : ℝ → Matrix n n ℂ}
    (h : ∀ w, 0 ≤ w → w ≤ 1 → A w = A' w) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : propInv A t = propInv A' t := by
  rw [propInv, propInv, prop_congr_le (fun w h0 h1 => by rw [h w h0 h1]) h0 h1]

/-- The inverse propagator as an adjoint, when the generator is controlled on `[0, 1]` only. -/
theorem propInv_eq_of_lip {n : Type*} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℂ} {L : ℝ}
    (hL : ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ w' ∈ Set.Icc (0 : ℝ) 1, ‖A w - A w'‖ ≤ L * |w - w'|) :
    propInv A 1 = (prop (fun s => -(A s)ᴴ) 1)ᴴ := by
  have hL0 : 0 ≤ L := by
    have := (norm_nonneg _).trans (hL 1 (by simp) 0 (by simp))
    simpa using this
  rw [propInv_congr fun w h0 h1 => (clampPath_eq A h0 h1).symm, propInv_eq (continuous_clampPath hL0 hL)]
  congr 1
  exact prop_congr fun w h0 h1 => by rw [clampPath_eq A h0 h1]

theorem prop_rescale_of_lip {n : Type*} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℂ} {L : ℝ}
    (hL : ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ w' ∈ Set.Icc (0 : ℝ) 1, ‖A w - A w'‖ ≤ L * |w - w'|) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    prop (fun s => (t : ℂ) • A (t * s)) 1 = prop A t ∧
      propInv (fun s => (t : ℂ) • A (t * s)) 1 = propInv A t := by
  have hL0 : 0 ≤ L := by
    have := (norm_nonneg _).trans (hL 1 (by simp) 0 (by simp))
    simpa using this
  have hc := continuous_clampPath hL0 hL
  have e (w : ℝ) (h2 : 0 ≤ w) (h3 : w ≤ 1) : (t : ℂ) • A (t * w) = (t : ℂ) • clampPath A (t * w) := by
    rw [clampPath_eq A (mul_nonneg h0 h2) (mul_le_one₀ h1 h2 h3)]
  rw [prop_congr e, propInv_congr e, prop_rescale hc, propInv_rescale hc]
  exact ⟨prop_congr_le (fun w h2 h3 => clampPath_eq A h2 h3) h0 h1,
    propInv_congr_le (fun w h2 h3 => clampPath_eq A h2 h3) h0 h1⟩

/-! ### Numerical errors and costs -/

namespace BlockRegisters

theorem sum_mul_exp_term_le {α : ℝ} (hα : 0 ≤ α) (N : ℕ) :
    ∑ k ∈ range N, (k : ℝ) * (α ^ k / k.factorial) ≤ α * Real.exp α := by
  cases N with
  | zero => simpa using mul_nonneg hα (Real.exp_pos α).le
  | succ N =>
    rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero]
    have e (k : ℕ) : ((k + 1 : ℕ) : ℝ) * (α ^ (k + 1) / (k + 1).factorial) = α * (α ^ k / k.factorial) := by
      have : (k.factorial : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    rw [sum_congr rfl fun k _ => e k, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hα N) hα

/-- The weight beyond the range of a register of `2 T` spins with the step `2^-T`. -/
theorem exp_range_le (T : ℕ) : Real.exp (-((1 / 2) ^ T * 2 ^ (2 * T))) ≤ (1 / 2 : ℝ) ^ T := by
  set p : ℝ := (1 / 2) ^ T with hp
  have hp0 : 0 < p := by positivity
  have e1 : p * 2 ^ (2 * T) = p⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [hp, pow_mul, mul_right_comm, ← mul_pow, ← mul_pow]
    norm_num
  rw [e1, Real.exp_neg]
  refine inv_le_of_inv_le₀ hp0 ?_
  linarith [Real.add_one_le_exp p⁻¹]

/-- The error of a gap with the step `2^-T` on a register of `2 T` spins, in the form of `HasFamily.step` and
`HasFamily.nested`. -/
theorem gap_error_le (l : ℝ) (T : ℕ) :
    l * (1 / 2) ^ T + 2 * Real.exp (-((1 / 2) ^ T * 2 ^ (2 * T))) ≤ (l + 2) * (1 / 2 : ℝ) ^ T := by
  linarith [exp_range_le T]

/-- The numerical errors of an ordered exponential with `T` terms, gaps with the step `2^-T` and registers of
`2 T` spins. -/
theorem ordered_error {α L δ : ℝ} {T : ℕ} (hα : 0 < α) (hL : 0 ≤ L) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : 10 * (1 + α + Real.log (1 / δ) + Real.log (2 + L)) ≤ T) :
    α * Real.exp α * (2 * T * (L / α) * (1 / 2) ^ T + 2 * Real.exp (-((1 / 2) ^ T * 2 ^ (2 * T)))) +
      Real.exp (2 * α) * (1 / 2) ^ T ≤ δ := by
  have h1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1)
  have h2 : 0 ≤ Real.log (2 + L) := Real.log_nonneg (by linarith)
  set x := Real.exp (T / 10) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hx1 : (2.7 : ℝ) ≤ x := he.trans (Real.exp_le_exp.mpr (by linarith))
  -- the exponential of the hypothesis
  have h3 : Real.exp 1 * Real.exp α * (1 / δ) * (2 + L) ≤ x := by
    have h4 : Real.exp (1 + α + Real.log (1 / δ) + Real.log (2 + L)) ≤ x := Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
      at h4
  have h4 : 2.7 * (Real.exp α * (2 + L)) ≤ δ * x := by
    calc 2.7 * (Real.exp α * (2 + L)) ≤ Real.exp 1 * (Real.exp α * (2 + L)) := by gcongr
      _ = δ * (Real.exp 1 * Real.exp α * (1 / δ) * (2 + L)) := by field_simp
      _ ≤ δ * x := by gcongr
  have hea := Real.exp_pos α
  have h5 : Real.exp α * L ≤ δ * x / 2.7 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have h6 : Real.exp α ≤ δ * x / 2.7 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_nonneg hea.le hL]
  -- the step
  set p : ℝ := (1 / 2) ^ T with hp
  have hp0 : 0 < p := by positivity
  have h7 : p * x ^ 6 ≤ 1 := by
    have h8 : x ^ 6 ≤ 2 ^ T := by
      rw [hx, ← Real.exp_nat_mul, ← Real.exp_log (show (0 : ℝ) < 2 ^ T by positivity), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have := Real.log_two_gt_d9
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) T]
    calc p * x ^ 6 ≤ p * 2 ^ T := by gcongr
      _ = 1 := by rw [hp, ← mul_pow]; norm_num
  have h8 : (T : ℝ) ≤ 10 * x := by
    have := Real.add_one_le_exp ((T : ℝ) / 10)
    rw [← hx] at this
    linarith
  have hz : 50 * (x ^ 2 * p) ≤ 1 := by
    have h9 : (50 : ℝ) ≤ x ^ 4 := by
      calc (50 : ℝ) ≤ 2.7 ^ 4 := by norm_num
        _ ≤ x ^ 4 := by gcongr
    calc 50 * (x ^ 2 * p) ≤ x ^ 4 * (x ^ 2 * p) := by gcongr
      _ = p * x ^ 6 := by ring
      _ ≤ 1 := h7
  have h9 : Real.exp (-(p * 2 ^ (2 * T))) ≤ p := exp_range_le T
  have h10 : α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  have h11 : Real.exp α * Real.exp α ≤ δ * (x ^ 2) := by
    calc Real.exp α * Real.exp α ≤ (δ * x / 2.7) * (δ * x / 2.7) := by gcongr
      _ = δ * (δ * x ^ 2) / 7.29 := by ring
      _ ≤ δ * (1 * x ^ 2) / 7.29 := by gcongr
      _ ≤ δ * x ^ 2 := by rw [one_mul]; exact div_le_self (by positivity) (by norm_num)
  have e2 : Real.exp (2 * α) = Real.exp α * Real.exp α := by rw [← Real.exp_add]; congr 1; ring
  have t1 : α * Real.exp α * (2 * T * (L / α) * p) ≤ 8 * (δ * (x ^ 2 * p)) := by
    calc α * Real.exp α * (2 * T * (L / α) * p) = 2 * T * (Real.exp α * L) * p := by field_simp
      _ ≤ 2 * (10 * x) * (δ * x / 2.7) * p := by gcongr
      _ = 20 / 2.7 * (δ * (x ^ 2 * p)) := by ring
      _ ≤ 8 * (δ * (x ^ 2 * p)) := by gcongr; norm_num
  have t2 : α * Real.exp α * (2 * Real.exp (-(p * 2 ^ (2 * T)))) ≤ 2 * (δ * (x ^ 2 * p)) := by
    calc α * Real.exp α * (2 * Real.exp (-(p * 2 ^ (2 * T)))) ≤ Real.exp α * Real.exp α * (2 * p) := by gcongr
      _ ≤ δ * x ^ 2 * (2 * p) := by gcongr
      _ = _ := by ring
  have t3 : Real.exp (2 * α) * p ≤ δ * (x ^ 2 * p) := by
    rw [e2]
    calc _ ≤ δ * x ^ 2 * p := by gcongr
      _ = _ := by ring
  have t4 : δ * (50 * (x ^ 2 * p)) ≤ δ * 1 := by gcongr
  rw [mul_add]
  nlinarith

/-- The sum of the costs of all terms is polynomial. -/
theorem ordered_cost (C K c v T D : ℕ) :
    C * (v + T + T * (T * (D + c + (2 * T + 2))) + 1) ^ K ≤ C * (3 + c) ^ K * (v + T + D + 1) ^ (3 * K) := by
  rw [mul_assoc, pow_mul, ← mul_pow]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  set M := v + T + D + 1 with hM
  have h1 : T ≤ M := by omega
  have h2 : 1 ≤ M := by omega
  have h3 : D + c + (2 * T + 2) ≤ (2 + c) * M := by nlinarith
  have h4 : M ≤ M ^ 3 := Nat.le_self_pow (by norm_num) _
  calc v + T + T * (T * (D + c + (2 * T + 2))) + 1 ≤ M + M * (M * ((2 + c) * M)) := by
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h3)
        omega
    _ ≤ M ^ 3 + M * (M * ((2 + c) * M)) := by omega
    _ = (3 + c) * M ^ 3 := by ring

theorem clock_cost {C C' K K' i T : ℕ} (hC : C ≤ C') (hK : K ≤ K') (hi : i ≤ T) (v b D c : ℕ) :
    C * (v + (b + i * (2 * T)) + T + (D + 2 * T * T * (c + 1)) + 1) ^ K ≤
      C' * (5 + 2 * c) ^ K' * (v + b + T + D + 1) ^ (2 * K') := by
  rw [mul_assoc C', pow_mul, ← mul_pow]
  set M := v + b + T + D + 1 with hM
  have h1 : i * (2 * T) ≤ 2 * T * T := by nlinarith
  have h2 : 2 * T * T ≤ 2 * M ^ 2 := by
    rw [mul_assoc, sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have h3 : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) _
  have h4 := Nat.mul_le_mul_right (c + 1) h2
  have h5 : v + (b + i * (2 * T)) + T + (D + 2 * T * T * (c + 1)) + 1 ≤ (5 + 2 * c) * M ^ 2 := by
    calc _ ≤ M ^ 2 + 2 * M ^ 2 + 2 * M ^ 2 * (c + 1) := by omega
      _ = (5 + 2 * c) * M ^ 2 := by ring
  exact Nat.mul_le_mul hC ((Nat.pow_le_pow_left h5 _).trans (Nat.pow_le_pow_right (by positivity) hK))

end BlockRegisters

end GibbsDepth
