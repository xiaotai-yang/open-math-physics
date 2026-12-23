import GibbsDepth.RegionExecutorReuse
import GibbsDepth.ClassicalCircuits

/-!
# Families loaded from a register, and classical work as data (for the region executor)

* `HasBlock.of_loaded`: a circuit `M` on the data `V`, a LOAD register `Bc` and `w` work spins whose matrix
element
  with the load `o` (and blank work) is `G o / α` gives a block of `choice G`: the out register is added to
the blank
  load register (one layer), `M` runs, and the out register is subtracted again. The circuit only reads the
out
  register.
* `HasBlock.pullback_data`: a block of `choice G` and a classical circuit `σ` that adds `F κ` to the out
register
  give a block of `σ† (choice G) σ` on the data, the key, the out register and the classical work. This
operator
  keeps the out register and the classical work blank and acts there as `choice (G ∘ F)`
(`pullback_data_mul_addWord`).
  So the out register and the classical work are DATA of the blocks: products of such blocks share them
without
  tests, and only at the end they are compressed (`HasBlock.compress`).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase Blocks

namespace HasBlock
variable {V Bc : Type*} [Fintype V] [DecidableEq V] [Fintype Bc] [DecidableEq Bc] {q : ℕ} [NeZero q]
  {d w : ℕ} {α : ℝ}

/-- **A family loaded from a register.** -/
theorem of_loaded {M : Op ((V ⊕ Bc) ⊕ Fin w) q} (hM : FreeDepth d M) {G : Word Bc q → Op V q} (hα : 0 < α)
    (h : ∀ (o : Word Bc q) (i j : Word V q),
      M (Sum.elim (Sum.elim i o) 0) (Sum.elim (Sum.elim j o) 0) = (α : ℂ)⁻¹ * G o i j) :
    HasBlock (d + 2) (Fintype.card Bc + w) α (GibbsDepth.choice G) := by
  classical
  -- the spins: data and out register, load register, work
  let Y := ((V ⊕ Bc) ⊕ Bc) ⊕ Fin w
  let e : V ⊕ Bc ↪ Y := Function.Embedding.inl.trans Function.Embedding.inl
  let f : (V ⊕ Bc) ⊕ Fin w ↪ Y :=
    (Function.Embedding.inl.sumMap (Function.Embedding.refl Bc)).sumMap (Function.Embedding.refl (Fin w))
  -- adding the out register to the load register
  let T : Finset Y := univ.map (Function.Embedding.inr.trans Function.Embedding.inl)
  let p : Y → Y := Sum.elim (Sum.elim (fun x => Sum.inl (Sum.inl x)) fun b => Sum.inl (Sum.inl (Sum.inr b)))
    Sum.inr
  have hT : ∀ s ∈ T, p s ∉ T := by
    intro s hs hps
    obtain ⟨b, -, rfl⟩ := mem_map.mp hs
    obtain ⟨b', -, h⟩ := mem_map.mp hps
    cases h
  have hp : Set.InjOn p T := by
    intro s hs s' hs' hss'
    obtain ⟨b, -, rfl⟩ := mem_map.mp hs
    obtain ⟨b', -, rfl⟩ := mem_map.mp hs'
    have e1 : p ((Function.Embedding.inr.trans Function.Embedding.inl) b) =
      Sum.inl (Sum.inl (Sum.inr b)) := rfl
    have e2 : p ((Function.Embedding.inr.trans Function.Embedding.inl) b') =
      Sum.inl (Sum.inl (Sum.inr b')) := rfl
    rw [e1, e2] at hss'
    have : b = b' := Sum.inr_injective (Sum.inl_injective (Sum.inl_injective hss'))
    rw [this]
  let σ : Equiv.Perm (Word Y q) := shear T fun y s => y (p s)
  have hσ : FreeDepth 1 (wordOp σ : Op Y q) := (FreeDepthOn.layer (freeLayerOn_shear (q := q) hp hT)).free
  have hS : FreeDepth (d + 2) ((wordOp σ : Op Y q)ᴴ * extendOp f M * wordOp σ) :=
    ((hσ.conjTranspose.mul (hM.along f)).mul hσ).mono_depth (by omega)
  refine HasBlock.of_embedding e (by simp [Y]; omega) hα hS ?_
  -- the entries
  have hσx (x : Word (V ⊕ Bc) q) : σ (fillWord e 0 x) =
      Sum.elim (Sum.elim x fun b => x (.inr b)) 0 := by
    funext y
    rcases y with (y | y) | y
    · rw [shear_of_notMem (fun h => by obtain ⟨b, -, hb⟩ := mem_map.mp h; cases hb)]
      exact fillWord_apply e 0 x y
    · have hy : (Sum.inl (Sum.inr y) : Y) ∈ T := mem_map_of_mem _ (mem_univ y)
      rw [shear_of_mem hy, zeroOn_of_notMem (hT _ hy)]
      have h0 : fillWord e (0 : Word Y q) x (Sum.inl (Sum.inr y)) = 0 :=
        fillWord_off e 0 x fun v hv => by cases v <;> cases hv
      rw [h0, zero_add]
      exact fillWord_apply e 0 x (Sum.inr y)
    · rw [shear_of_notMem (fun h => by obtain ⟨b, -, hb⟩ := mem_map.mp h; cases hb)]
      exact fillWord_off e 0 x fun v hv => by cases v <;> cases hv
  ext x x'
  rw [addWord_star_mul_mul, submatrix_apply]
  have hconj : ((wordOp σ : Op Y q)ᴴ * extendOp f M * wordOp σ) (fillWord e 0 x) (fillWord e 0 x') =
      extendOp f M (σ (fillWord e 0 x)) (σ (fillWord e 0 x')) := by
    have := wordOp_conj_apply σ⁻¹ (extendOp f M) (fillWord e 0 x) (fillWord e 0 x')
    rw [wordOp_conjTranspose, inv_inv] at this
    rw [← this, wordOp_conjTranspose]
  rw [hconj, hσx, hσx, extendOp_apply]
  -- `x = (i, o)`, `x' = (j, o')`
  obtain ⟨i, o, rfl⟩ : ∃ i o, x = Sum.elim i o :=
    ⟨fun v => x (.inl v), fun b => x (.inr b), funext fun y => by rcases y with y | y <;> rfl⟩
  obtain ⟨j, o', rfl⟩ : ∃ j o', x' = Sum.elim j o' :=
    ⟨fun v => x' (.inl v), fun b => x' (.inr b), funext fun y => by rcases y with y | y <;> rfl⟩
  rw [Matrix.smul_apply, choice_elim, smul_eq_mul]
  by_cases ho : o = o'
  · subst ho
    rw [if_pos, if_pos rfl]
    · convert h o i j using 2 <;> funext v <;> rcases v with (v | v) | v <;> rfl
    · intro y hy
      rcases y with (y | y) | y
      · rcases y with y | y
        · exact absurd (mem_map_of_mem f (mem_univ (Sum.inl (Sum.inl y)))) hy
        · rfl
      · exact absurd (mem_map_of_mem f (mem_univ (Sum.inl (Sum.inr y)))) hy
      · exact absurd (mem_map_of_mem f (mem_univ (Sum.inr y))) hy
  · rw [if_neg, if_neg ho, mul_zero]
    intro hA
    refine ho (funext fun b => ?_)
    have := hA (Sum.inl (Sum.inl (Sum.inr b))) (fun h => by
      obtain ⟨z, -, hz⟩ := mem_map.mp h
      rcases z with (z | z) | z <;> cases hz)
    exact this

end HasBlock

/-! ### Classical work as data -/

section Data
variable {V K O : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype O] [DecidableEq O]
  {q : ℕ} [NeZero q] {d w c dσ : ℕ} {α : ℝ} {G' : Word O q → Op V q}

/-- The data and the key inside the data, the key, the out register and the classical work. -/
abbrev dataEmb (V K O : Type*) (c : ℕ) : V ⊕ K ↪ V ⊕ (K ⊕ (O ⊕ Fin c)) :=
  (Function.Embedding.refl V).sumMap Function.Embedding.inl

/-- The out register inside the data, the key, the out register and the classical work. -/
abbrev outEmb (V K O : Type*) (c : ℕ) : V ⊕ O ↪ V ⊕ (K ⊕ (O ⊕ Fin c)) :=
  (Function.Embedding.refl V).sumMap (Function.Embedding.inl.trans Function.Embedding.inr)

/-- The operator of a classical computation, applied around a family on the out register. -/
def pullbackOp (σ : Equiv.Perm (Word (K ⊕ (O ⊕ Fin c)) q)) (A : Op (V ⊕ O) q) :
    Op (V ⊕ (K ⊕ (O ⊕ Fin c))) q :=
  (extendOp Function.Embedding.inr (wordOp σ))ᴴ * extendOp (outEmb V K O c) A *
    extendOp Function.Embedding.inr (wordOp σ)

/-- **A classical computation around a block.** -/
theorem HasBlock.pullback_data (hG : HasBlock d w α (GibbsDepth.choice (V := V) (B := O) G'))
    {σ : Equiv.Perm (Word (K ⊕ (O ⊕ Fin c)) q)} (hσ : FreeDepth dσ (wordOp σ : Op (K ⊕ (O ⊕ Fin c)) q)) :
    HasBlock (dσ + d + dσ) w α (pullbackOp σ (GibbsDepth.choice G')) := by
  have h1 := hσ.conjTranspose.along (Function.Embedding.inr : K ⊕ (O ⊕ Fin c) ↪ V ⊕ (K ⊕ (O ⊕ Fin c)))
  rw [extendOp_star] at h1
  exact ((hG.extend (outEmb V K O c)).circuit_mul h1).mul_circuit
    (hσ.along Function.Embedding.inr)

/-- **The classical work stays blank.** If `σ` adds `F κ` to the out register, the operator keeps the out
register
and the classical work blank and acts as `choice (G ∘ F)` there. -/
theorem pullbackOp_mul_addWord {G : Word O q → Op V q} {σ : Equiv.Perm (Word (K ⊕ (O ⊕ Fin c)) q)}
    {F : Word K q → Word O q}
    (hF : ∀ κ y, σ (Sum.elim κ (Sum.elim y 0)) = Sum.elim κ (Sum.elim (y + F κ) 0)) :
    pullbackOp σ (GibbsDepth.choice G) * addWord (dataEmb V K O c) 0 =
      addWord (dataEmb V K O c) 0 * GibbsDepth.choice fun κ => G (F κ) := by
  classical
  set τ := extendPerm (Function.Embedding.inr : K ⊕ (O ⊕ Fin c) ↪ V ⊕ (K ⊕ (O ⊕ Fin c))) σ with hτdef
  have hτ : extendOp (Function.Embedding.inr : K ⊕ (O ⊕ Fin c) ↪ V ⊕ (K ⊕ (O ⊕ Fin c))) (wordOp σ) =
      wordOp τ := (wordOp_extendPerm _ _).symm
  have hτapply (v : Word V q) (r : Word (K ⊕ (O ⊕ Fin c)) q) : τ (Sum.elim v r) = Sum.elim v (σ r) := by
    funext y
    rcases y with y | y
    · exact extendPerm_off _ _ _ fun z h => by cases h
    · exact extendPerm_apply Function.Embedding.inr σ (Sum.elim v r) y
  -- the entries of a word of the form `(v, κ', o', cl')`
  have hsplit (Y : Word (V ⊕ (K ⊕ (O ⊕ Fin c))) q) :
      ∃ v κ' o' cl', Y = Sum.elim v (Sum.elim κ' (Sum.elim o' cl')) :=
    ⟨fun x => Y (.inl x), fun x => Y (.inr (.inl x)), fun x => Y (.inr (.inr (.inl x))),
      fun x => Y (.inr (.inr (.inr x))), funext fun y => by rcases y with y | y | y | y <;> rfl⟩
  have hfill (v₀ : Word V q) (κ : Word K q) :
      fillWord (dataEmb V K O c) (0 : Word (V ⊕ (K ⊕ (O ⊕ Fin c))) q) (Sum.elim v₀ κ) =
        Sum.elim v₀ (Sum.elim κ (Sum.elim 0 0)) := by
    funext y
    rcases y with y | y | y | y
    · exact fillWord_apply (dataEmb V K O c) 0 (Sum.elim v₀ κ) (Sum.inl y)
    · exact fillWord_apply (dataEmb V K O c) 0 (Sum.elim v₀ κ) (Sum.inr y)
    · exact fillWord_off _ _ _ fun z h => by rcases z with z | z <;> cases h
    · exact fillWord_off _ _ _ fun z h => by rcases z with z | z <;> cases h
  ext Y x
  obtain ⟨v, κ', o', cl', rfl⟩ := hsplit Y
  obtain ⟨v₀, κ, rfl⟩ : ∃ v₀ κ, x = Sum.elim v₀ κ :=
    ⟨fun y => x (.inl y), fun y => x (.inr y), funext fun y => by rcases y with y | y <;> rfl⟩
  -- the left side
  have hL : (pullbackOp σ (GibbsDepth.choice G) *
      addWord (dataEmb V K O c) (0 : Word (V ⊕ (K ⊕ (O ⊕ Fin c))) q))
      (Sum.elim v (Sum.elim κ' (Sum.elim o' cl'))) (Sum.elim v₀ κ) =
      extendOp (outEmb V K O c) (GibbsDepth.choice G) (Sum.elim v (σ (Sum.elim κ' (Sum.elim o' cl'))))
        (Sum.elim v₀ (Sum.elim κ (Sum.elim (F κ) 0))) := by
    rw [mul_addWord, submatrix_apply, id, hfill, pullbackOp, hτ]
    have := wordOp_conj_apply τ⁻¹ (extendOp (outEmb V K O c) (GibbsDepth.choice G))
      (Sum.elim v (Sum.elim κ' (Sum.elim o' cl'))) (Sum.elim v₀ (Sum.elim κ (Sum.elim 0 0)))
    rw [wordOp_conjTranspose, inv_inv] at this
    rw [wordOp_conjTranspose, this, hτapply, hτapply, hF, zero_add]
  rw [hL, extendOp_apply]
  -- the right side
  have hR : (addWord (dataEmb V K O c) (0 : Word (V ⊕ (K ⊕ (O ⊕ Fin c))) q) *
      GibbsDepth.choice fun κ => G (F κ))
      (Sum.elim v (Sum.elim κ' (Sum.elim o' cl'))) (Sum.elim v₀ κ) =
      if o' = 0 ∧ cl' = 0 then (if κ' = κ then G (F κ') v v₀ else 0) else 0 := by
    rw [mul_apply, sum_eq_single (Sum.elim v κ')]
    · rw [addWord, submatrix_apply, id, hfill, one_apply, choice_elim]
      by_cases h0 : o' = 0 ∧ cl' = 0
      · obtain ⟨rfl, rfl⟩ := h0
        simp
      · rw [if_neg, zero_mul, if_neg h0]
        intro h
        exact h0 ⟨funext fun y => congrFun h (.inr (.inr (.inl y))),
          funext fun y => congrFun h (.inr (.inr (.inr y)))⟩
    · intro x' _ hx'
      rw [addWord, submatrix_apply, id, one_apply, if_neg, zero_mul]
      intro h
      refine hx' (funext fun y => ?_)
      rcases y with y | y
      · have := congrFun h (.inl y)
        exact (this.trans (fillWord_apply (dataEmb V K O c) 0 x' (Sum.inl y))).symm
      · have := congrFun h (.inr (.inl y))
        exact (this.trans (fillWord_apply (dataEmb V K O c) 0 x' (Sum.inr y))).symm
    · exact fun h => absurd (mem_univ _) h
  rw [hR]
  -- comparison: `σ (κ', o', cl') = (κ, F κ, 0)` iff `(κ', o', cl') = (κ, 0, 0)`
  have hinj : σ (Sum.elim κ' (Sum.elim o' cl')) = Sum.elim κ (Sum.elim (F κ) 0) ↔
      κ' = κ ∧ o' = 0 ∧ cl' = 0 := by
    have e0 : Sum.elim κ (Sum.elim (F κ) (0 : Word (Fin c) q)) = σ (Sum.elim κ (Sum.elim 0 0)) := by
      rw [hF, zero_add]
    rw [e0, σ.injective.eq_iff]
    constructor
    · intro h
      have h1 := BlockRegisters.elim_injective_iff.mp h
      have h2 := BlockRegisters.elim_injective_iff.mp h1.2
      exact ⟨h1.1, h2.1, h2.2⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  -- unfold the operator along the out register
  obtain ⟨κ₁, o₁, cl₁, hσr⟩ : ∃ κ₁ o₁ cl₁, σ (Sum.elim κ' (Sum.elim o' cl')) =
      Sum.elim κ₁ (Sum.elim o₁ cl₁) :=
    ⟨fun y => σ (Sum.elim κ' (Sum.elim o' cl')) (.inl y),
      fun y => σ (Sum.elim κ' (Sum.elim o' cl')) (.inr (.inl y)),
      fun y => σ (Sum.elim κ' (Sum.elim o' cl')) (.inr (.inr y)),
      funext fun y => by rcases y with y | y | y <;> rfl⟩
  rw [hσr] at hinj ⊢
  have hoff : AgreeOff (univ.map (outEmb V K O c)) (Sum.elim v (Sum.elim κ₁ (Sum.elim o₁ cl₁)) :
      Word (V ⊕ (K ⊕ (O ⊕ Fin c))) q) (Sum.elim v₀ (Sum.elim κ (Sum.elim (F κ) 0))) ↔ κ₁ = κ ∧ cl₁ = 0 := by
    constructor
    · intro h
      refine ⟨funext fun y => h (.inr (.inl y)) ?_, funext fun y => h (.inr (.inr (.inr y))) ?_⟩
      · simp only [mem_map, mem_univ, true_and, not_exists]
        intro z hz; rcases z with z | z <;> cases hz
      · simp only [mem_map, mem_univ, true_and, not_exists]
        intro z hz; rcases z with z | z <;> cases hz
    · rintro ⟨rfl, rfl⟩ y hy
      rcases y with y | y | y | y
      · exact absurd (mem_map_of_mem _ (mem_univ (Sum.inl y))) hy
      · rfl
      · exact absurd (mem_map_of_mem _ (mem_univ (Sum.inr y))) hy
      · rfl
  have hval : (GibbsDepth.choice G) (fun z => (Sum.elim v (Sum.elim κ₁ (Sum.elim o₁ cl₁)) :
      Word (V ⊕ (K ⊕ (O ⊕ Fin c))) q) (outEmb V K O c z))
      (fun z => (Sum.elim v₀ (Sum.elim κ (Sum.elim (F κ) 0)) : Word (V ⊕ (K ⊕ (O ⊕ Fin c))) q)
        (outEmb V K O c z)) = if o₁ = F κ then G o₁ v v₀ else 0 := by
    have e1 : (fun z => (Sum.elim v (Sum.elim κ₁ (Sum.elim o₁ cl₁)) : Word (V ⊕ (K ⊕ (O ⊕ Fin c))) q)
        (outEmb V K O c z)) = Sum.elim v o₁ := funext fun z => by rcases z with z | z <;> rfl
    have e2 : (fun z => (Sum.elim v₀ (Sum.elim κ (Sum.elim (F κ) 0)) : Word (V ⊕ (K ⊕ (O ⊕ Fin c))) q)
        (outEmb V K O c z)) = Sum.elim v₀ (F κ) := funext fun z => by rcases z with z | z <;> rfl
    rw [e1, e2, choice_elim]
  rw [hval]
  by_cases h1 : κ₁ = κ ∧ cl₁ = 0
  · rw [if_pos (hoff.mpr h1)]
    by_cases h2 : o₁ = F κ
    · have h3 := hinj.mp (by rw [h1.1, h1.2, h2])
      rw [if_pos h2, if_pos ⟨h3.2.1, h3.2.2⟩, if_pos h3.1, h3.1, h2]
    · rw [if_neg h2]
      split_ifs with h4 h5
      · exfalso
        obtain ⟨rfl, rfl⟩ := h4
        have h6 := hinj.mpr ⟨h5, rfl, rfl⟩
        exact h2 (BlockRegisters.elim_injective_iff.mp (BlockRegisters.elim_injective_iff.mp h6).2).1
      · rfl
      · rfl
  · rw [if_neg (fun h => h1 (hoff.mp h))]
    split_ifs with h4 h5
    · exfalso
      obtain ⟨rfl, rfl⟩ := h4
      have h6 := hinj.mpr ⟨h5, rfl, rfl⟩
      have h7 := BlockRegisters.elim_injective_iff.mp h6
      exact h1 ⟨h7.1, (BlockRegisters.elim_injective_iff.mp h7.2).2⟩
    · rfl
    · rfl

end Data

end GibbsDepth
