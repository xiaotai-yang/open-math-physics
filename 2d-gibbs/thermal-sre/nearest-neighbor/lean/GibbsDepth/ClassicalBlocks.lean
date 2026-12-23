import GibbsDepth.BlockRegisters
import GibbsDepth.ClassicalDigits

/-!
# Classical circuits inside blocks

* `HasBlock.computed`: a register of a family of blocks may be the result of a classical computation.
* `HasBlock.choice_ite`, `HasBlock.diagonal_ite`: case distinctions whose condition is given by a classical
  circuit.
* `Runs.hasBlock_indicator`: the projector onto the words with a property that is decided by a circuit.
* `Runs.exists_total`, `HasBlock.pullback`: the same for functions of any type with a code. The circuit
  first copies its input, so words that are not codewords are kept.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase (synthDepth synthDepth_mono one_ne_zero_letter)

section Computed
variable {q : ℕ} [NeZero q] {V : Type*} [Fintype V] [DecidableEq V] {B G : Type} [Fintype B] [DecidableEq B]
  [Fintype G] [DecidableEq G] {d d' w w' : ℕ} {α : ℝ}

omit [NeZero q] in
theorem submatrix_one_star_mul_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (φ : n → m) (M : Matrix m m ℂ) :
    ((1 : Matrix m m ℂ).submatrix id φ)ᴴ * M * (1 : Matrix m m ℂ).submatrix id φ = M.submatrix φ φ := by
  ext i j
  simp [mul_apply, one_apply, submatrix_apply]

/-- **Computed registers.** A part of the register of a family of blocks is the result of a classical
computation from the other part. -/
theorem HasBlock.computed {A : Word (B ⊕ G) q → Op V q} (h : HasBlock d w α (GibbsDepth.choice A))
    {F : Word B q → Word G q} (hF : Computes d' w' (Code.word q B) (Code.word q G) F) :
    HasBlock (2 * d' + d) (Fintype.card G + w' + w) α (GibbsDepth.choice fun b => A (Sum.elim b (F b))) := by
  obtain ⟨σ, hσ, hF⟩ := hF
  let c : B ⊕ (G ⊕ Fin w') ↪ ((V ⊕ (B ⊕ G)) ⊕ Fin w') :=
    ⟨Sum.elim (fun b => .inl (.inr (.inl b))) (Sum.elim (fun g => .inl (.inr (.inr g))) .inr), by
      rintro (b | g | k) (b' | g' | k') h <;> cases h <;> rfl⟩
  let e : V ⊕ B ↪ ((V ⊕ (B ⊕ G)) ⊕ Fin w') :=
      ⟨Sum.elim (fun v => .inl (.inl v)) fun b => .inl (.inr (.inl b)), by
    rintro (v | b) (v' | b') h <;> cases h <;> rfl⟩
  let UC : Op ((V ⊕ (B ⊕ G)) ⊕ Fin w') q := wordOp (extendPerm c σ)
  have hUC : FreeDepth d' UC := hσ.extend c
  let φ (i : Word (V ⊕ B) q) : Word ((V ⊕ (B ⊕ G)) ⊕ Fin w') q :=
    Sum.elim (Sum.elim (fun v => i (.inl v)) (Sum.elim (fun b => i (.inr b)) (F fun b => i (.inr b)))) 0
  let J : Matrix (Word ((V ⊕ (B ⊕ G)) ⊕ Fin w') q) (Word (V ⊕ B) q) ℂ := addWord e 0
  have hK : UC * J = (1 : Op ((V ⊕ (B ⊕ G)) ⊕ Fin w') q).submatrix id φ := by
    change UC * addWord e 0 = _
    rw [addWord, FreeCircuits.wordOp_mul_submatrix]
    congr 1
    funext i
    have h1 : (fun s => fillWord e 0 i (c s)) = Sum.elim (fun b => i (.inr b)) (Sum.elim 0 0) := by
      funext s
      rcases s with b | g | k
      · exact fillWord_apply e 0 i (.inr b)
      · exact fillWord_off e 0 i fun v h => by rcases v with v | v <;> cases h
      · exact fillWord_off e 0 i fun v h => by rcases v with v | v <;> cases h
    have h2 := hF (fun b => i (.inr b)) 0
    funext s
    rcases s with (v | b | g) | k
    · rw [extendPerm_off c σ _ fun t h => by rcases t with t | t | t <;> cases h]
      exact fillWord_apply e 0 i (.inl v)
    · refine (extendPerm_apply c σ _ (.inl b)).trans ?_
      rw [h1]; exact congrFun h2 (.inl b)
    · refine (extendPerm_apply c σ _ (.inr (.inl g))).trans ?_
      rw [h1]; exact (congrFun h2 (.inr (.inl g))).trans (zero_add _)
    · refine (extendPerm_apply c σ _ (.inr (.inr k))).trans ?_
      rw [h1]; exact congrFun h2 (.inr (.inr k))
  have h1 := (((h.extend (Function.Embedding.inl : V ⊕ (B ⊕ G) ↪ ((V ⊕ (B ⊕ G)) ⊕ Fin w'))).mul_circuit
      hUC).circuit_mul
    hUC.conjTranspose).compress (b := Fintype.card G + w') e (by simp; omega)
  have h2 : Jᴴ * (UCᴴ * (extendOp (Function.Embedding.inl : V ⊕ (B ⊕ G) ↪ ((V ⊕ (B ⊕ G)) ⊕ Fin w'))
      (GibbsDepth.choice A) * UC)) * J = GibbsDepth.choice fun b => A (Sum.elim b (F b)) := by
    have h3 (M : Op ((V ⊕ (B ⊕ G)) ⊕ Fin w') q) : Jᴴ * (UCᴴ * (M * UC)) * J = (UC * J)ᴴ * M * (UC * J) := by
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h3, hK, submatrix_one_star_mul_mul]
    refine choice_ext fun v v' b b' => ?_
    rw [submatrix_apply, extendOp_apply, if_pos]
    · refine (choice_elim A v v' _ _).trans (if_congr
        ⟨fun h => funext fun x => congrFun h (.inl x), fun h => ?_⟩ rfl rfl)
      subst h; rfl
    · intro s hs
      rcases s with s | k
      · exact absurd (mem_map_of_mem _ (mem_univ s)) hs
      · rfl
  exact (h2 ▸ h1).mono (by omega) le_rfl

/-- **Case distinctions.** The condition is decided by a classical circuit that reads the register. The
scale does not grow. -/
theorem HasBlock.choice_ite [Fact (2 ≤ q)] {A₁ A₂ : Word B q → Op V q}
    (h₁ : HasBlock d w α (GibbsDepth.choice A₁))
    (h₂ : HasBlock d w α (GibbsDepth.choice A₂)) {p : Word B q → Prop} [DecidablePred p]
    (hp : Runs d' w' (Code.word q B) Code.bool fun b => decide (p b)) :
    HasBlock (2 * (2 * d' + 1) + switchDepth q (Fintype.card V + Fintype.card B + w) d) (1 + w' + w) α
      (GibbsDepth.choice fun b => if p b then A₁ b else A₂ b) := by
  have h01 := one_ne_zero_letter (Fact.out : 2 ≤ q)
  have h3 := hasFamily_zero_iff.mp ((h₂.hasFamily).switch h₁.hasFamily)
  have h4 : Computes (2 * d' + 1) w' (Code.word q B) (Code.word q (Fin 1))
      fun b _ => if p b then 1 else 0 := by
    refine Runs.computes (hp.wire_out ⟨fun _ => (), fun i j _ => Subsingleton.elim i j⟩ fun x j => ?_)
    by_cases h : p x <;> simp [h]
  have h5 := h3.computed h4
  rw [Fintype.card_fin] at h5
  convert h5 using 3 with b
  by_cases h : p b <;> simp [h, h01]

/-- A diagonal operator as a family of numbers, and back. -/
theorem HasBlock.choice_of_diagonal {f : Word B q → ℂ} (h : HasBlock d w α (diagonal f)) :
    HasBlock d w α (GibbsDepth.choice fun b => f b • (1 : Op V q)) := by
  have h1 := h.extend (Function.Embedding.inr : B ↪ V ⊕ B)
  convert h1 using 1
  refine (choice_ext fun v v' b b' => ?_).symm
  rw [extendOp_apply, diagonal_apply]
  change (if _ then (if b = b' then f b else 0) else 0) = if b = b' then f b * (1 : Op V q) v v' else 0
  by_cases hb : b = b'
  · rw [if_pos hb, if_pos hb, one_apply, mul_ite, mul_one, mul_zero]
    refine if_congr ⟨fun h => funext fun x => h (.inl x) (by simp), fun h s hs => ?_⟩ rfl rfl
    rcases s with s | s
    · exact congrFun h s
    · exact absurd (mem_map_of_mem _ (mem_univ s)) hs
  · rw [if_neg hb, if_neg hb, ite_self]

/-- **Case distinctions for diagonal operators.** -/
theorem HasBlock.diagonal_ite [Fact (2 ≤ q)] {f g : Word B q → ℂ} (h₁ : HasBlock d w α (diagonal f))
    (h₂ : HasBlock d w α (diagonal g)) {p : Word B q → Prop} [DecidablePred p]
    (hp : Runs d' w' (Code.word q B) Code.bool fun b => decide (p b)) :
    HasBlock (2 * (2 * d' + 1) + switchDepth q (Fintype.card B + w) d) (1 + w' + w) α
      (diagonal fun b => if p b then f b else g b) := by
  have h3 := (h₁.choice_of_diagonal (V := Fin 0)).choice_ite (h₂.choice_of_diagonal (V := Fin 0)) hp
  have h4 := h3.compress (b := 0) (Function.Embedding.inr : B ↪ Fin 0 ⊕ B) (by simp)
  rw [Fintype.card_fin, zero_add, zero_add] at h4
  convert h4 using 1
  rw [addWord_star_mul_mul]
  ext i j
  have e1 (i : Word B q) : (fun b => fillWord (Function.Embedding.inr : B ↪ Fin 0 ⊕ B) 0 i (.inr b)) = i :=
    funext fun b => fillWord_apply Function.Embedding.inr 0 i b
  rw [submatrix_apply, GibbsDepth.choice, of_apply, e1, e1, diagonal_apply]
  refine if_congr Iff.rfl ?_ rfl
  split_ifs
  · rw [Matrix.smul_apply, one_apply, if_pos (Subsingleton.elim _ _), smul_eq_mul, mul_one]
  · rw [Matrix.smul_apply, one_apply, if_pos (Subsingleton.elim _ _), smul_eq_mul, mul_one]

/-- **The projector onto the words with a given property**, if the property is decided by a classical
circuit. -/
theorem Runs.hasBlock_indicator [Fact (2 ≤ q)] {p : Word B q → Prop} [DecidablePred p]
    (hp : Runs d w (Code.word q B) Code.bool fun b => decide (p b)) :
    HasBlock (2 * (d + synthDepth q 2) + 1) (w + 2) 1 (diagonal fun b => if p b then (1 : ℂ) else 0) := by
  have h01 := one_ne_zero_letter (Fact.out : 2 ≤ q)
  obtain ⟨σ, hσ, h⟩ := ((Runs.synth (a := (Code.bool (q := q))) (b := Code.bool) Bool.not).comp hp).computes
  refine HasBlock.of_embedding (X := B ⊕ (Unit ⊕ Fin (w + 1))) Function.Embedding.inl (by simp; omega)
      one_pos hσ ?_
  rw [addWord_star_mul_mul, Complex.ofReal_one, inv_one, one_smul]
  ext i j
  have e1 (i : Word B q) : fillWord (Function.Embedding.inl : B ↪ B ⊕ (Unit ⊕ Fin (w + 1))) 0 i =
      Sum.elim i (Sum.elim 0 0) := by
    rw [fillWord_inl]; funext s; rcases s with s | s | s <;> rfl
  have h' : σ (Sum.elim j (Sum.elim 0 0) : Word (B ⊕ (Unit ⊕ Fin (w + 1))) q) =
      Sum.elim j (Sum.elim (0 + Code.bool.enc (!decide (p j))) 0) := h j 0
  rw [submatrix_apply, wordOp_apply, e1, e1, diagonal_apply, h', ← ite_and]
  refine WordPhase.ite_congr' ⟨fun h1 => ?_, fun ⟨h1, h2⟩ => ?_⟩ rfl rfl
  · refine ⟨funext fun s => congrFun h1 (.inl s), ?_⟩
    have h2 := congrFun h1 (.inr (.inl ()))
    by_contra h3
    have h4 : ¬ p j := fun h => h3 (by rwa [show i = j from funext fun s => congrFun h1 (.inl s)])
    simp [h4, h01.symm] at h2
  · subst h1
    funext s
    rcases s with s | s | s
    · rfl
    · simp [h2]
    · rfl

end Computed

section Total
variable {q : ℕ} [NeZero q] {α β : Type*} {a : Code q α} {b : Code q β} {f : α → β} {d w d' w' : ℕ}

/-- **Total functions.** A circuit that evaluates `f` on codewords gives a function of all words: it first
copies its input. -/
theorem Runs.exists_total (h : Runs d w a b f) : ∃ F : Word a.Idx q → Word b.Idx q,
    (∀ v, F (a.enc v) = b.enc (f v)) ∧
      Runs (d + 1) (a.size + w) (Code.word q a.Idx) (Code.word q b.Idx) F := by
  obtain ⟨σ, e, hσ, h⟩ := h
  refine ⟨fun u j => σ (Sum.elim u 0) (.inr (e j)), fun v => funext (h v).2, ?_⟩
  let E : a.Idx ⊕ Fin w ↪ a.Idx ⊕ (a.Idx ⊕ Fin w) := Function.Embedding.inr
  let T : Finset (a.Idx ⊕ (a.Idx ⊕ Fin w)) := univ.map (Function.Embedding.inl.trans Function.Embedding.inr)
  let P : a.Idx ⊕ (a.Idx ⊕ Fin w) → a.Idx ⊕ (a.Idx ⊕ Fin w) :=
      Sum.elim .inl (Sum.elim .inl fun k => .inr (.inr k))
  have hT (j : a.Idx) : (.inr (.inl j) : a.Idx ⊕ (a.Idx ⊕ Fin w)) ∈ T := by simp [T]
  have hT1 (i : a.Idx) : (.inl i : a.Idx ⊕ (a.Idx ⊕ Fin w)) ∉ T := by simp [T]
  have hT2 (k : Fin w) : (.inr (.inr k) : a.Idx ⊕ (a.Idx ⊕ Fin w)) ∉ T := by simp [T]
  have hC : PermDepth 1 (WordPhase.shear T fun v s => v (P s) : Equiv.Perm (Word _ q)) := by
    refine PermDepth.copyLayer ?_ ?_
    · rintro (i | j | k) hi (i' | j' | k') hi' h
      · exact absurd hi (hT1 i)
      · exact absurd hi (hT1 i)
      · exact absurd hi (hT1 i)
      · exact absurd hi' (hT1 i')
      · rw [Sum.inl_injective h]
      · exact absurd hi' (hT2 k')
      · exact absurd hi (hT2 k)
      · exact absurd hi (hT2 k)
      · exact absurd hi (hT2 k)
    · rintro (i | j | k) hi
      · exact absurd hi (hT1 i)
      · exact hT1 j
      · exact absurd hi (hT2 k)
  refine Runs.of_places (V := a.Idx ⊕ (a.Idx ⊕ Fin w)) Function.Embedding.inl
    ((e.trans Function.Embedding.inr).trans Function.Embedding.inr) (fun i j h => by cases h) (by simp)
    ((hσ.extend E).mul hC) fun u => ?_
  rw [Equiv.Perm.mul_apply, fillWord_inl]
  set v₁ := WordPhase.shear T (fun v s => v (P s)) (Sum.elim u fun b =>
      (0 : Word (a.Idx ⊕ (a.Idx ⊕ Fin w)) q) (.inr b))
    with hv₁
  have e1 : (fun s => v₁ (E s)) = Sum.elim u 0 := by
    funext s
    rcases s with j | k
    · refine (WordPhase.shear_of_mem (hT j)).trans ?_
      rw [show P (.inr (.inl j)) = .inl j from rfl, WordPhase.zeroOn_of_notMem (hT1 j)]
      exact zero_add _
    · exact WordPhase.shear_of_notMem (hT2 k)
  refine ⟨fun i => ?_, fun j => ?_⟩
  · refine (extendPerm_off E σ v₁ fun s h => by cases h).trans ?_
    exact WordPhase.shear_of_notMem (hT1 i)
  · refine (extendPerm_apply E σ v₁ (.inr (e j))).trans ?_
    rw [e1]; rfl

/-- **Pull-back along a computation.** The register of a family of blocks is replaced by the result `F x` of a
computation. On codewords `F` is the given function, on all other words it is some function. -/
theorem HasBlock.pullback {V : Type*} [Fintype V] [DecidableEq V] {α' : ℝ} {G : Word b.Idx q → Op V q}
    (h : HasBlock d' w' α' (GibbsDepth.choice G)) (hf : Runs d w a b f) :
    ∃ F : Word a.Idx q → Word b.Idx q, (∀ v, F (a.enc v) = b.enc (f v)) ∧
      HasBlock (2 * (2 * (d + 1) + 1) + d') (b.size + (a.size + w) + w') α'
        (GibbsDepth.choice fun x => G (F x)) := by
  obtain ⟨F, hF, h1⟩ := hf.exists_total
  have h2 := hasFamily_zero_iff.mp (h.hasFamily.reindex (B := a.Idx ⊕ b.Idx) Function.Embedding.inr)
  exact ⟨F, hF, h2.computed h1.computes⟩

end Total

end GibbsDepth
