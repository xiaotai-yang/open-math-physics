import GibbsDepth.Blocks

/-!
# Classical computation in free circuits

Classical functions are evaluated by circuits that permute the words, with blank work spins. Every pair of
spins may interact. This file contains the general rules with explicit costs. `ClassicalFast.lean` has the
same rules for polylogarithmic costs. Numbers, sorting and tables are in `ClassicalDigits.lean`,
`SortingNetwork.lean`, `ClassicalScans.lean`, `ClassicalTables.lean`, `ClassicalGroups.lean` and
`ClassicalJoin.lean`, and the use of classical circuits inside blocks is in `ClassicalBlocks.lean`.

**Codes.** `Code q α` stores the elements of a type `α` as words on a finite set of places. There are codes
for words, pairs, arrays, flags, optional values, numbers in base `q`, and small finite types.

**Evaluation.** Let `f : α → β` be a function between types with codes.
* `Computes d w a b f`: a classical circuit of depth `d` with `w` blanks maps `|x⟩|y⟩|0⟩` to
  `|x⟩|y + f x⟩|0⟩`, for every element `x` and every word `y`.
* `Runs d w a b f`: the same, but the result is written on blanks, and other blanks may hold intermediate
  results. The costs add under composition: `Runs.bind`, `Runs.comp`, `Runs.pair`, `Runs.loop`. `Runs.par`
  evaluates many functions of separate inputs at the same time, `Runs.read` copies letters, also with
  repetitions, in logarithmic depth, and `Runs.synth` is any function on few letters. `Runs.computes` turns
  the evaluation into a clean one.
* `Runs.exists_in_place`: the input is replaced by the result, and the blanks hold a history.
* `Computes.comp`, `Computes.pair`, `Computes.par`: the rules for clean evaluations.
* `Computes.place`, `Computes.exists_circuit`, `Computes.hasBlock`, `Computes.approxOn`: the circuit at
  given places of a larger set of spins, and as an operator.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase (synthDepth synthDepth_mono one_ne_zero_letter)

/-! ### Classical circuits -/

section Perm
variable {V W I : Type*} {q : ℕ} {d d' : ℕ}

/-- A permutation of the words on `V` acts on the letters at the places `e v`. -/
def extendPerm (e : V ↪ W) (σ : Equiv.Perm (Word V q)) : Equiv.Perm (Word W q) :=
  have key (σ : Equiv.Perm (Word V q)) (w : Word W q) :
      fillWord e (fillWord e w (σ fun v => w (e v)))
        (σ.symm fun v => fillWord e w (σ fun v => w (e v)) (e v)) = w := by
    simp only [fillWord_apply, Equiv.symm_apply_apply]
    funext y
    by_cases hy : ∃ v, e v = y
    · obtain ⟨v, rfl⟩ := hy
      rw [fillWord_apply]
    · push Not at hy
      rw [fillWord_off e _ _ hy, fillWord_off e _ _ hy]
  { toFun := fun w => fillWord e w (σ fun v => w (e v))
    invFun := fun w => fillWord e w (σ.symm fun v => w (e v))
    left_inv := key σ
    right_inv := key σ.symm }

@[simp] theorem extendPerm_apply (e : V ↪ W) (σ : Equiv.Perm (Word V q)) (w : Word W q) (v : V) :
    extendPerm e σ w (e v) = σ (fun v => w (e v)) v := fillWord_apply _ _ _ _

theorem extendPerm_off (e : V ↪ W) (σ : Equiv.Perm (Word V q)) (w : Word W q) {y : W}
    (hy : ∀ v, e v ≠ y) : extendPerm e σ w y = w y := fillWord_off _ _ _ hy

/-- The permutations `σ i` act at the same time on the words `w (i, ·)`. -/
def parPerm (σ : I → Equiv.Perm (Word V q)) : Equiv.Perm (Word (I × V) q) where
  toFun w p := σ p.1 (fun v => w (p.1, v)) p.2
  invFun w p := (σ p.1).symm (fun v => w (p.1, v)) p.2
  left_inv w := by funext ⟨i, v⟩; simp
  right_inv w := by funext ⟨i, v⟩; simp

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

/-- The permutation `σ` of the words is a free circuit of depth at most `d`. -/
def PermDepth (d : ℕ) (σ : Equiv.Perm (Word V q)) : Prop := FreeDepth d (wordOp σ : Op V q)

theorem wordOp_extendPerm (e : V ↪ W) (σ : Equiv.Perm (Word V q)) :
    (wordOp (extendPerm e σ) : Op W q) = extendOp e (wordOp σ) := by
  ext i j
  rw [wordOp_apply, extendOp_apply, wordOp_apply, ← ite_and]
  exact WordPhase.ite_congr' (fillWord_eq_iff e j _ i) rfl rfl

namespace PermDepth

theorem one : PermDepth d (1 : Equiv.Perm (Word V q)) := by
  rw [PermDepth, wordOp_one]; exact .one _ _

theorem mono {σ : Equiv.Perm (Word V q)} (h : PermDepth d σ) (hd : d ≤ d') : PermDepth d' σ :=
  FreeDepthOn.mono_depth h hd

/-- First `τ`, then `σ`. -/
theorem mul {σ τ : Equiv.Perm (Word V q)} (h : PermDepth d σ) (h' : PermDepth d' τ) :
    PermDepth (d + d') (σ * τ) := by
  rw [PermDepth, wordOp_mul]; exact FreeDepthOn.mul h h'

theorem inv {σ : Equiv.Perm (Word V q)} (h : PermDepth d σ) : PermDepth d σ⁻¹ := by
  rw [PermDepth, ← wordOp_conjTranspose]; exact FreeDepthOn.conjTranspose h

theorem extend {σ : Equiv.Perm (Word V q)} (h : PermDepth d σ) (e : V ↪ W) :
    PermDepth d (extendPerm e σ) := by
  rw [PermDepth, wordOp_extendPerm]; exact FreeDepthOn.along h e

/-- Circuits on disjoint sets of places run at the same time. -/
theorem par {σ : I → Equiv.Perm (Word V q)} (h : ∀ i, PermDepth d (σ i)) :
    PermDepth d (parPerm σ) := by
  have key : ∀ s : Finset I, FreeDepthOn (univ.filter fun p : I × V => p.1 ∈ s) d
      (wordOp (parPerm fun i => if i ∈ s then σ i else 1) : Op (I × V) q) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : parPerm (fun i : I => if i ∈ (∅ : Finset I) then σ i else 1) = 1 := by
        ext1 w; funext p; simp [parPerm]
      rw [this, wordOp_one]
      exact .one _ _
    | insert i s hi ih =>
      let e : V ↪ I × V := ⟨fun v => (i, v), fun v v' h => (Prod.mk.inj h).2⟩
      have h1 : FreeDepthOn (univ.map e) d (wordOp (extendPerm e (σ i)) : Op (I × V) q) := by
        rw [wordOp_extendPerm]; exact FreeDepthOn.extend (h i) e
      have h2 : Disjoint (univ.map e) (univ.filter fun p : I × V => p.1 ∈ s) := by
        rw [disjoint_left]
        rintro ⟨j, v⟩ hp hp'
        obtain ⟨v', -, hv⟩ := mem_map.mp hp
        have h3 : i = j := (Prod.mk.inj hv).1
        exact hi (h3 ▸ (mem_filter.mp hp').2)
      have h3 := h1.par h2 ih
      rw [← wordOp_mul] at h3
      have e1 : univ.map e ∪ (univ.filter fun p : I × V => p.1 ∈ s) =
          univ.filter fun p : I × V => p.1 ∈ insert i s := by
        ext ⟨j, v⟩
        simp only [mem_union, mem_map, mem_univ, true_and, mem_filter, mem_insert]
        refine or_congr_left ⟨fun ⟨v', hv⟩ => (Prod.mk.inj hv).1.symm, fun h => ⟨v, by rw [h]; rfl⟩⟩
      have e2 : extendPerm e (σ i) * (parPerm fun i => if i ∈ s then σ i else 1) =
          parPerm fun j => if j ∈ insert i s then σ j else 1 := by
        ext1 w
        funext ⟨j, v⟩
        rw [Equiv.Perm.mul_apply]
        by_cases hj : j = i
        · subst hj
          have := extendPerm_apply e (σ j) ((parPerm fun i => if i ∈ s then σ i else 1) w) v
          refine this.trans ?_
          simp [parPerm, hi, e]
        · rw [extendPerm_off e _ _ fun v' h => hj (Prod.mk.inj h).1.symm]
          simp [parPerm, hj]
      rwa [e1, e2] at h3
  have := key univ
  simpa [PermDepth] using this

theorem synth [NeZero q] (σ : Equiv.Perm (Word V q)) : PermDepth (synthDepth q (Fintype.card V)) σ :=
  (freeDepthOn_wordOp (Z := univ) (σ := σ) (fun w x h => absurd (mem_univ x) h) fun w w' h x _ => by
    rw [show w = w' from funext fun x => h x (mem_univ x)]).free

/-- One layer of additions: every place `s` of `T` receives the letter at `p s`. -/
theorem copyLayer [NeZero q] {T : Finset V} {p : V → V} (hp : Set.InjOn p T) (hT : ∀ s ∈ T, p s ∉ T) :
    PermDepth 1 (WordPhase.shear T fun w s => w (p s) : Equiv.Perm (Word V q)) :=
  (FreeDepthOn.layer (freeLayerOn_shear hp hT)).free

end PermDepth

end Perm


/-! ### Codes -/

/-- **Codes.** A code stores the elements of a type `α` as words on a finite set of places. -/
structure Code (q : ℕ) (α : Type*) where
  /-- The places. -/
  Idx : Type
  [fintype : Fintype Idx]
  [decEq : DecidableEq Idx]
  /-- The word of an element. -/
  enc : α → Word Idx q
  inj : Function.Injective enc

attribute [instance] Code.fintype Code.decEq

namespace Code
variable {q : ℕ} {α β : Type*}

/-- The number of places. -/
def size (a : Code q α) : ℕ := Fintype.card a.Idx

@[simp] theorem card_idx (a : Code q α) : Fintype.card a.Idx = a.size := rfl

/-- Words are stored as they are. -/
abbrev word (q : ℕ) (A : Type) [Fintype A] [DecidableEq A] : Code q (Word A q) where
  Idx := A
  enc := id
  inj := Function.injective_id

/-- Pairs. -/
abbrev prod (a : Code q α) (b : Code q β) : Code q (α × β) where
  Idx := a.Idx ⊕ b.Idx
  enc x := Sum.elim (a.enc x.1) (b.enc x.2)
  inj _ _ h := Prod.ext (a.inj (by simpa using congrArg (fun f => f ∘ Sum.inl) h))
    (b.inj (by simpa using congrArg (fun f => f ∘ Sum.inr) h))

/-- Arrays. -/
abbrev pi (I : Type) [Fintype I] [DecidableEq I] (a : Code q α) : Code q (I → α) where
  Idx := I × a.Idx
  enc x := fun p => a.enc (x p.1) p.2
  inj _ _ h := funext fun i => a.inj (funext fun j => congrFun h (i, j))

/-- A code for a type is a code for every type that embeds into it. -/
abbrev ofInj (b : Code q β) (g : α → β) (hg : Function.Injective g) : Code q α where
  Idx := b.Idx
  enc x := b.enc (g x)
  inj := b.inj.comp hg

section Letters
variable [NeZero q] [hq : Fact (2 ≤ q)]

/-- One place with the letter one for `true` and zero for `false`. -/
abbrev bool : Code q Bool where
  Idx := Unit
  enc x := fun _ => bif x then 1 else 0
  inj x y h := by
    have h1 := one_ne_zero_letter hq.out
    have h2 := congrFun h ()
    cases x <;> cases y <;> simp_all [eq_comm]

/-- A flag and the element. The code of `none` is blank. -/
abbrev option (a : Code q α) : Code q (Option α) where
  Idx := Unit ⊕ a.Idx
  enc x := x.elim 0 fun y => Sum.elim (fun _ => 1) (a.enc y)
  inj x y h := by
    have h1 := one_ne_zero_letter hq.out
    rcases x with _ | x <;> rcases y with _ | y
    · rfl
    · exact absurd (congrFun h (.inl ())) h1.symm
    · exact absurd (congrFun h (.inl ())) h1
    · exact congrArg some (a.inj (funext fun j => congrFun h (.inr j)))

omit hq in
/-- Numbers below `q ^ k` in base `q`. The first letter is the least significant one. -/
abbrev num (q : ℕ) [NeZero q] (k : ℕ) : Code q (Fin (q ^ k)) where
  Idx := Fin k
  enc := finFunctionFinEquiv.symm
  inj := finFunctionFinEquiv.symm.injective

/-- Numbers below `n` in base `q`, with as many letters as needed. -/
abbrev fin (n : ℕ) : Code q (Fin n) :=
  (num q (Nat.clog q n)).ofInj (Fin.castLE (Nat.le_pow_clog hq.out n)) (Fin.castLE_injective _)

/-- The elements of a finite type are numbered. -/
abbrev finite (S : Type*) [Fintype S] : Code q S :=
  (fin (Fintype.card S)).ofInj (Fintype.equivFin S) (Fintype.equivFin S).injective

end Letters

section Size
variable (a : Code q α) (b : Code q β) (I : Type) [Fintype I] [DecidableEq I]

@[simp] theorem size_word : (word q I).size = Fintype.card I := rfl
@[simp] theorem size_prod : (a.prod b).size = a.size + b.size := Fintype.card_sum
@[simp] theorem size_pi : (a.pi I).size = Fintype.card I * a.size := Fintype.card_prod _ _
@[simp] theorem size_ofInj (g : α → β) (hg : Function.Injective g) : (b.ofInj g hg).size = b.size := rfl
@[simp] theorem size_num [NeZero q] (k : ℕ) : (num q k).size = k := Fintype.card_fin k

variable [NeZero q] [hq : Fact (2 ≤ q)]

@[simp] theorem size_bool : (bool : Code q Bool).size = 1 := rfl
@[simp] theorem size_option : a.option.size = a.size + 1 := by
  rw [add_comm]; exact Fintype.card_sum
@[simp] theorem size_fin (n : ℕ) : (fin n : Code q (Fin n)).size = Nat.clog q n := Fintype.card_fin _

end Size

end Code

/-! ### Evaluation of functions -/

section Runs
variable {q : ℕ} [NeZero q] {α β γ δ : Type*} {a : Code q α} {b : Code q β} {c : Code q γ}
  {d d' d₁ d₂ w w' w₁ w₂ : ℕ} {f : α → β}

/-- **Evaluation with a history.** The function `f` is evaluated by a classical circuit of depth at most `d`
with `w` blanks. The input is kept, the result is written on some of the blanks, and the other blanks may
hold intermediate results. The costs of such circuits add under composition. -/
def Runs (d w : ℕ) (a : Code q α) (b : Code q β) (f : α → β) : Prop :=
  ∃ (σ : Equiv.Perm (Word (a.Idx ⊕ Fin w) q)) (e : b.Idx ↪ Fin w), PermDepth d σ ∧
    ∀ x, (∀ i, σ (Sum.elim (a.enc x) 0) (.inl i) = a.enc x i) ∧
      ∀ j, σ (Sum.elim (a.enc x) 0) (.inr (e j)) = b.enc (f x) j

/-- **Clean evaluation.** A classical circuit of depth at most `d` with `w` blanks maps `|x⟩|y⟩|0⟩` to
`|x⟩|y + f x⟩|0⟩` for every `x` and every word `y`. The addition is letterwise. -/
def Computes (d w : ℕ) (a : Code q α) (b : Code q β) (f : α → β) : Prop :=
  ∃ σ : Equiv.Perm (Word (a.Idx ⊕ (b.Idx ⊕ Fin w)) q), PermDepth d σ ∧
    ∀ x y, σ (Sum.elim (a.enc x) (Sum.elim y 0)) = Sum.elim (a.enc x) (Sum.elim (y + b.enc (f x)) 0)

namespace Runs

/-- The input, the output and the blanks can be any places. -/
theorem of_places {V : Type*} [Fintype V] [DecidableEq V] (eA : a.Idx ↪ V) (eB : b.Idx ↪ V)
    (hd : ∀ i j, eA i ≠ eB j) (hV : Fintype.card V ≤ a.size + w) {σ : Equiv.Perm (Word V q)}
    (hσ : PermDepth d σ) (h : ∀ x, (∀ i, σ (fillWord eA 0 (a.enc x)) (eA i) = a.enc x i) ∧
      ∀ j, σ (fillWord eA 0 (a.enc x)) (eB j) = b.enc (f x) j) : Runs d w a b f := by
  obtain ⟨n, hn⟩ := Blocks.exists_numbering eA hV
  have hnA (i : a.Idx) : n (eA i) = .inl i := DFunLike.congr_fun hn i
  have hnB (j : b.Idx) : ∃ k, n (eB j) = .inr k := by
    rcases hk : n (eB j) with i | k
    · exact absurd (n.injective ((hnA i).trans hk.symm)) (hd i j)
    · exact ⟨k, rfl⟩
  choose e he using hnB
  have hx (x : α) : (fun v => (Sum.elim (a.enc x) 0 : Word (a.Idx ⊕ Fin w) q) (n v)) =
      fillWord eA 0 (a.enc x) := by
    funext v
    by_cases hv : ∃ i, eA i = v
    · obtain ⟨i, rfl⟩ := hv
      rw [hnA, fillWord_apply]; rfl
    · push Not at hv
      rw [fillWord_off _ _ _ hv]
      rcases hk : n v with i | k
      · exact absurd (n.injective ((hnA i).trans hk.symm)) (hv i)
      · rfl
  refine ⟨extendPerm n σ, ⟨e, fun j j' h => eB.injective (n.injective ?_)⟩, hσ.extend n, fun x =>
    ⟨fun i => ?_, fun j => ?_⟩⟩
  · rw [he, he, h]
  · rw [← hnA, extendPerm_apply, hx]; exact (h x).1 i
  · change extendPerm n σ _ (Sum.inr (e j)) = _
    rw [← he, extendPerm_apply, hx]; exact (h x).2 j

theorem mono (h : Runs d w a b f) (hd : d ≤ d') (hw : w ≤ w') : Runs d' w' a b f := by
  obtain ⟨σ, e, hσ, h⟩ := h
  refine of_places Function.Embedding.inl (e.trans Function.Embedding.inr) (fun i j h => by cases h)
    (by simpa using hw) (hσ.mono hd) fun x => ?_
  rw [fillWord_inl]
  exact h x

theorem congr {g : α → β} (h : Runs d w a b f) (hg : ∀ x, g x = f x) : Runs d w a b g := by
  rwa [show g = f from funext hg]

/-- The main rule: a second function may use the input and the first result. -/
theorem bind {g : α × β → γ} (h₁ : Runs d₁ w₁ a b f) (h₂ : Runs d₂ w₂ (a.prod b) c g) :
    Runs (d₁ + d₂) (w₁ + w₂) a (b.prod c) fun x => (f x, g (x, f x)) := by
  obtain ⟨σ₁, e₁, hσ₁, h₁⟩ := h₁
  obtain ⟨σ₂, e₂, hσ₂, h₂⟩ := h₂
  let E₁ : a.Idx ⊕ Fin w₁ ↪ a.Idx ⊕ (Fin w₁ ⊕ Fin w₂) :=
    (Function.Embedding.refl _).sumMap Function.Embedding.inl
  let E₂ : (a.Idx ⊕ b.Idx) ⊕ Fin w₂ ↪ a.Idx ⊕ (Fin w₁ ⊕ Fin w₂) :=
    (Equiv.sumAssoc _ _ _).toEmbedding.trans
      ((Function.Embedding.refl _).sumMap (e₁.sumMap (Function.Embedding.refl _)))
  refine of_places Function.Embedding.inl ((e₁.sumMap e₂).trans Function.Embedding.inr)
    (fun i j h => by cases h) (by simp) (((hσ₂.extend E₂).mul (hσ₁.extend E₁)).mono (by omega)) fun x => ?_
  obtain ⟨h1, h2⟩ := h₁ x
  obtain ⟨h3, h4⟩ := h₂ (x, f x)
  rw [fillWord_inl]
  set v₀ : Word (a.Idx ⊕ (Fin w₁ ⊕ Fin w₂)) q := Sum.elim (a.enc x)
    fun b => (0 : Word (a.Idx ⊕ (Fin w₁ ⊕ Fin w₂)) q) (.inr b) with hv₀
  have e1 : (fun v => v₀ (E₁ v)) = Sum.elim (a.enc x) 0 := by
    funext v; rcases v with i | k <;> rfl
  set v₁ := extendPerm E₁ σ₁ v₀ with hv₁
  have a1 (i : a.Idx) : v₁ (.inl i) = a.enc x i := by
    rw [← h1, ← e1]; exact extendPerm_apply E₁ σ₁ v₀ (.inl i)
  have a2 (k : Fin w₁) : v₁ (.inr (.inl k)) = σ₁ (Sum.elim (a.enc x) 0) (.inr k) := by
    rw [← e1]; exact extendPerm_apply E₁ σ₁ v₀ (.inr k)
  have a3 (k : Fin w₂) : v₁ (.inr (.inr k)) = 0 := by
    refine (extendPerm_off E₁ σ₁ v₀ fun v h => ?_).trans rfl
    rcases v with i | k
    · cases h
    · cases Sum.inr_injective h
  have e2 : (fun v => v₁ (E₂ v)) = Sum.elim ((a.prod b).enc (x, f x)) 0 := by
    funext v
    rcases v with (i | j) | k
    · exact a1 i
    · exact (a2 (e₁ j)).trans (h2 j)
    · exact a3 k
  refine ⟨fun i => ?_, fun j => ?_⟩
  · refine (extendPerm_apply E₂ σ₂ v₁ (.inl (.inl i))).trans ?_
    rw [e2]; exact h3 (.inl i)
  · rcases j with j | j
    · refine (extendPerm_apply E₂ σ₂ v₁ (.inl (.inr j))).trans ?_
      rw [e2]; exact h3 (.inr j)
    · refine (extendPerm_apply E₂ σ₂ v₁ (.inr (e₂ j))).trans ?_
      rw [e2]; exact h4 j

/-- Read the result in another form, or only a part of it: every letter of the new result is a letter of the
old result. -/
theorem wire_out (h : Runs d w a b f) {g : α → γ} (p : c.Idx ↪ b.Idx)
    (hp : ∀ x j, c.enc (g x) j = b.enc (f x) (p j)) : Runs d w a c g := by
  obtain ⟨σ, e, hσ, h⟩ := h
  exact ⟨σ, p.trans e, hσ, fun x => ⟨(h x).1, fun j => ((h x).2 (p j)).trans (hp x j).symm⟩⟩

/-- Read the input in another form: every letter of the old input is a letter of the new input. -/
theorem wire_in (h : Runs d w a b f) {g : γ → α} (p : a.Idx ↪ c.Idx)
    (hp : ∀ z i, a.enc (g z) i = c.enc z (p i)) : Runs d w c b fun z => f (g z) := by
  obtain ⟨σ, e, hσ, h⟩ := h
  let E : a.Idx ⊕ Fin w ↪ c.Idx ⊕ Fin w := p.sumMap (Function.Embedding.refl _)
  refine ⟨extendPerm E σ, e, hσ.extend E, fun z => ?_⟩
  obtain ⟨h1, h2⟩ := h (g z)
  have e1 : (fun v => (Sum.elim (c.enc z) 0 : Word (c.Idx ⊕ Fin w) q) (E v)) = Sum.elim (a.enc (g z)) 0 := by
    funext v
    rcases v with i | k
    · exact (hp z i).symm
    · rfl
  refine ⟨fun i => ?_, fun j => ?_⟩
  · by_cases hi : ∃ i', p i' = i
    · obtain ⟨i', rfl⟩ := hi
      refine (extendPerm_apply E σ _ (.inl i')).trans ?_
      rw [e1, h1, hp]
    · push Not at hi
      refine extendPerm_off E σ _ fun v hv => ?_
      rcases v with i' | k
      · exact hi i' (Sum.inl_injective hv)
      · cases hv
  · refine (extendPerm_apply E σ _ (.inr (e j))).trans ?_
    rw [e1, h2]

theorem fst {g : α → γ} (h : Runs d w a (b.prod c) fun x => (f x, g x)) : Runs d w a b f :=
  h.wire_out Function.Embedding.inl fun _ _ => rfl

theorem snd {g : α → γ} (h : Runs d w a (b.prod c) fun x => (f x, g x)) : Runs d w a c g :=
  h.wire_out Function.Embedding.inr fun _ _ => rfl

theorem comp {g : β → γ} (h₂ : Runs d₂ w₂ b c g) (h₁ : Runs d₁ w₁ a b f) :
    Runs (d₁ + d₂) (w₁ + w₂) a c fun x => g (f x) :=
  (h₁.bind (h₂.wire_in (g := Prod.snd) (c := a.prod b) Function.Embedding.inr fun _ _ => rfl)).snd

theorem pair {g : α → γ} (h₁ : Runs d₁ w₁ a b f) (h₂ : Runs d₂ w₂ a c g) :
    Runs (d₁ + d₂) (w₁ + w₂) a (b.prod c) fun x => (f x, g x) :=
  h₁.bind (h₂.wire_in (g := Prod.fst) (c := a.prod b) Function.Embedding.inl fun _ _ => rfl)

/-- Many functions of separate inputs are evaluated at the same time. -/
theorem par {I : Type} [Fintype I] [DecidableEq I] {f : I → α → β} (h : ∀ i, Runs d w a b (f i)) :
    Runs d (Fintype.card I * w) (a.pi I) (b.pi I) fun x i => f i (x i) := by
  choose σ e hσ h using h
  let eA : I × a.Idx ↪ I × (a.Idx ⊕ Fin w) := (Function.Embedding.refl I).prodMap Function.Embedding.inl
  let eB : I × b.Idx ↪ I × (a.Idx ⊕ Fin w) :=
    ⟨fun p => (p.1, .inr (e p.1 p.2)), fun p p' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h3 := Sum.inr_injective h2
      obtain ⟨i, j⟩ := p
      obtain ⟨i', j'⟩ := p'
      obtain rfl : i = i' := h1
      exact Prod.ext rfl ((e i).injective h3)⟩
  refine of_places eA eB (fun p p' h => by cases (Prod.mk.inj h).2)
    (by simp [Code.card_idx, mul_add]) (PermDepth.par hσ) fun x => ?_
  have e1 (i : I) : (fun v => fillWord eA 0 ((a.pi I).enc x) (i, v)) = Sum.elim (a.enc (x i)) 0 := by
    funext v
    rcases v with j | k
    · exact fillWord_apply eA 0 _ (i, j)
    · refine fillWord_off eA 0 _ fun p h => ?_
      cases (Prod.mk.inj h).2
  refine ⟨fun p => ?_, fun p => ?_⟩
  · change σ p.1 (fun v => fillWord eA 0 ((a.pi I).enc x) (p.1, v)) (.inl p.2) = _
    rw [e1]; exact (h p.1 (x p.1)).1 p.2
  · change σ p.1 (fun v => fillWord eA 0 ((a.pi I).enc x) (p.1, v)) (.inr (e p.1 p.2)) = _
    rw [e1]; exact (h p.1 (x p.1)).2 p.2

/-- Any function on few places, by synthesis. -/
theorem synth (f : α → β) : Runs (synthDepth q (a.size + b.size)) b.size a b f := by
  classical
  let F (u : Word a.Idx q) : Word b.Idx q := if h : ∃ x, a.enc x = u then b.enc (f h.choose) else 0
  have hF (x : α) : F (a.enc x) = b.enc (f x) := by
    have h : ∃ y, a.enc y = a.enc x := ⟨x, rfl⟩
    rw [show F (a.enc x) = b.enc (f h.choose) from dif_pos h, a.inj h.choose_spec]
  let T : Finset (a.Idx ⊕ b.Idx) := univ.map Function.Embedding.inr
  have hT (i : a.Idx) : (Sum.inl i : a.Idx ⊕ b.Idx) ∉ T := by simp [T]
  refine of_places (V := a.Idx ⊕ b.Idx) Function.Embedding.inl Function.Embedding.inr
    (fun i j h => by cases h) (by simp)
    ((PermDepth.synth (WordPhase.shear T fun w => Sum.elim 0 (F fun i => w (.inl i)))).mono (by simp))
    fun x => ?_
  rw [fillWord_inl]
  refine ⟨fun i => WordPhase.shear_of_notMem (hT i), fun j => ?_⟩
  refine (WordPhase.shear_of_mem (mem_map_of_mem Function.Embedding.inr (mem_univ j))).trans ?_
  have (y : Word b.Idx q) : (fun i => WordPhase.zeroOn T (Sum.elim (a.enc x) y) (.inl i)) = a.enc x :=
    funext fun i => WordPhase.zeroOn_of_notMem (hT i)
  rw [this]
  change (0 : Fin q) + F (a.enc x) j = _
  rw [zero_add, hF]

/-- **Reading with repetitions.** Every letter of the result is a letter of the input. The copies of a letter
are made in a tree. -/
theorem read {k : ℕ} (hk : b.size ≤ 2 ^ k) (p : b.Idx → a.Idx) (hp : ∀ x j, b.enc (f x) j = a.enc x (p j)) :
    Runs (k + 1) b.size a b f := by
  classical
  -- the number of a place among the places that read the same letter
  let F (i : a.Idx) := {j // p j = i}
  let E (i : a.Idx) : F i ≃ Fin (Fintype.card (F i)) := Fintype.equivFin (F i)
  let r (j : b.Idx) : ℕ := E (p j) ⟨j, rfl⟩
  have hr (i : a.Idx) (j : b.Idx) (h : p j = i) : r j = E i ⟨j, h⟩ := by subst h; rfl
  have hr_lt (j : b.Idx) : r j < 2 ^ k :=
    (Fin.is_lt _).trans_le ((Fintype.card_subtype_le _).trans hk)
  have hr_inj {j j' : b.Idx} (h : p j = p j') (h' : r j = r j') : j = j' := by
    rw [hr _ j h, hr _ j' rfl] at h'
    exact congrArg Subtype.val ((E (p j')).injective (Fin.ext h'))
  have hprev (j : b.Idx) (s : ℕ) (hs : s ≤ r j) : ∃ j', p j' = p j ∧ r j' = s := by
    have hs' : s < Fintype.card (F (p j)) := hs.trans_lt (Fin.is_lt _)
    refine ⟨((E (p j)).symm ⟨s, hs'⟩).1, ((E (p j)).symm ⟨s, hs'⟩).2, ?_⟩
    rw [hr (p j) _ ((E (p j)).symm ⟨s, hs'⟩).2]
    simp
  choose! g hg1 hg2 using hprev
  let v (x : α) (n : ℕ) : Word (a.Idx ⊕ b.Idx) q :=
    Sum.elim (a.enc x) fun j => if r j < n then a.enc x (p j) else 0
  -- after `n` layers all places with small numbers are filled
  have key : ∀ n : ℕ, ∃ σ : Equiv.Perm (Word (a.Idx ⊕ b.Idx) q), PermDepth (n + 1) σ ∧
      ∀ x, σ (v x 0) = v x (2 ^ n) := by
    intro n
    induction n with
    | zero =>
      let T : Finset (a.Idx ⊕ b.Idx) := (univ.filter fun j => r j < 1).map Function.Embedding.inr
      let P : a.Idx ⊕ b.Idx → a.Idx ⊕ b.Idx := Sum.elim .inl fun j => .inl (p j)
      have hT (j : b.Idx) : (Sum.inr j : a.Idx ⊕ b.Idx) ∈ T ↔ r j < 1 := by simp [T]
      have hT' (i : a.Idx) : (Sum.inl i : a.Idx ⊕ b.Idx) ∉ T := by simp [T]
      refine ⟨_, PermDepth.copyLayer (T := T) (p := P) ?_ ?_, fun x => ?_⟩
      · rintro (i | j) hi (i' | j') hi' h
        · exact absurd hi (hT' i)
        · exact absurd hi (hT' i)
        · exact absurd hi' (hT' i')
        · have h1 := (hT j).mp hi
          have h2 := (hT j').mp hi'
          rw [hr_inj (Sum.inl_injective h) (by omega)]
      · rintro (i | j) hi
        · exact absurd hi (hT' i)
        · exact hT' (p j)
      · funext s
        rcases s with i | j
        · exact WordPhase.shear_of_notMem (hT' i)
        · by_cases hj : r j < 1
          · refine (WordPhase.shear_of_mem ((hT j).mpr hj)).trans ?_
            rw [show P (.inr j) = .inl (p j) from rfl, WordPhase.zeroOn_of_notMem (hT' (p j))]
            simp only [v, Sum.elim_inr, Sum.elim_inl, Nat.not_lt_zero, if_false, zero_add, pow_zero, hj,
              if_true]
          · refine (WordPhase.shear_of_notMem fun h => hj ((hT j).mp h)).trans ?_
            simp [v, hj]
    | succ n ih =>
      obtain ⟨σ, hσ, h⟩ := ih
      let T : Finset (a.Idx ⊕ b.Idx) :=
        (univ.filter fun j => 2 ^ n ≤ r j ∧ r j < 2 ^ (n + 1)).map Function.Embedding.inr
      let P : a.Idx ⊕ b.Idx → a.Idx ⊕ b.Idx := Sum.elim .inl fun j => .inr (g j (r j - 2 ^ n))
      have hT (j : b.Idx) : (Sum.inr j : a.Idx ⊕ b.Idx) ∈ T ↔ 2 ^ n ≤ r j ∧ r j < 2 ^ (n + 1) := by simp [T]
      have hT' (i : a.Idx) : (Sum.inl i : a.Idx ⊕ b.Idx) ∉ T := by simp [T]
      have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
      have hP (j : b.Idx) (hj : (Sum.inr j : a.Idx ⊕ b.Idx) ∈ T) :
          (Sum.inr (g j (r j - 2 ^ n)) : a.Idx ⊕ b.Idx) ∉ T := by
        have h1 := (hT j).mp hj
        rw [hT, hg2 _ _ (Nat.sub_le _ _)]
        omega
      refine ⟨_, ((PermDepth.copyLayer (T := T) (p := P) ?_ ?_).mul hσ).mono (by omega), fun x => ?_⟩
      · rintro (i | j) hi (i' | j') hi' h
        · exact absurd hi (hT' i)
        · exact absurd hi (hT' i)
        · exact absurd hi' (hT' i')
        · have h1 := (hT j).mp hi
          have h3 := (hT j').mp hi'
          have h4 : g j (r j - 2 ^ n) = g j' (r j' - 2 ^ n) := Sum.inr_injective h
          have h5 := hg1 j _ (Nat.sub_le (r j) (2 ^ n))
          have h6 := hg1 j' _ (Nat.sub_le (r j') (2 ^ n))
          have h7 := hg2 j _ (Nat.sub_le (r j) (2 ^ n))
          have h8 := hg2 j' _ (Nat.sub_le (r j') (2 ^ n))
          rw [h4] at h5 h7
          rw [hr_inj (h5.symm.trans h6) (by omega)]
      · rintro (i | j) hi
        · exact absurd hi (hT' i)
        · exact hP j hi
      · rw [Equiv.Perm.mul_apply, h]
        funext s
        rcases s with i | j
        · exact WordPhase.shear_of_notMem (hT' i)
        · by_cases hj : (Sum.inr j : a.Idx ⊕ b.Idx) ∈ T
          · have h1 := (hT j).mp hj
            refine (WordPhase.shear_of_mem hj).trans ?_
            rw [show P (.inr j) = .inr (g j (r j - 2 ^ n)) from rfl, WordPhase.zeroOn_of_notMem (hP j hj)]
            have h3 : r (g j (r j - 2 ^ n)) < 2 ^ n := by rw [hg2 _ _ (Nat.sub_le _ _)]; omega
            have h4 : ¬ r j < 2 ^ n := by omega
            simp only [v, Sum.elim_inr, h3, h4, h1.2, if_true, if_false, zero_add, hg1 _ _ (Nat.sub_le _ _)]
          · refine (WordPhase.shear_of_notMem hj).trans ?_
            rw [hT] at hj
            simp only [v, Sum.elim_inr]
            by_cases h3 : r j < 2 ^ n
            · rw [if_pos h3, if_pos (by omega)]
            · rw [if_neg h3, if_neg (by omega)]
  obtain ⟨σ, hσ, h⟩ := key k
  refine of_places (V := a.Idx ⊕ b.Idx) Function.Embedding.inl Function.Embedding.inr
    (fun i j h => by cases h) (by simp) hσ fun x => ?_
  have e1 : fillWord Function.Embedding.inl 0 (a.enc x) = v x 0 := by
    rw [fillWord_inl]; funext s; rcases s with i | j <;> simp [v]
  rw [e1, h]
  refine ⟨fun i => rfl, fun j => ?_⟩
  change (if r j < 2 ^ k then a.enc x (p j) else 0) = _
  rw [if_pos (hr_lt j), hp]

/-- Every letter of the result depends on at most `c` letters of the input. -/
theorem digitwise {c k : ℕ} (P : b.Idx → Fin c → a.Idx) (G : b.Idx → (Fin c → Fin q) → Fin q)
    (hk : b.size * c ≤ 2 ^ k) (h : ∀ x j, b.enc (f x) j = G j fun i => a.enc x (P j i)) :
    Runs (k + 1 + synthDepth q (c + 1)) (b.size * (c + 1)) a b f := by
  have h1 : Runs (k + 1) (b.size * c) a ((Code.word q (Fin c)).pi b.Idx) fun x j i => a.enc x (P j i) :=
    (read (b := (Code.word q (Fin c)).pi b.Idx) (by simpa [Code.card_idx] using hk)
      (fun p : b.Idx × Fin c => P p.1 p.2) fun x j => rfl).mono le_rfl (by simp [Code.card_idx])
  have h2 (j : b.Idx) : Runs (synthDepth q (c + 1)) 1 (Code.word q (Fin c)) (Code.word q Unit)
      fun u _ => G j u := (synth _).mono (by simp) (by simp)
  refine ((par h2).comp h1).wire_out ⟨fun j => (j, ()), fun j j' h => (Prod.mk.inj h).1⟩ (fun x j => h x j)
    |>.mono le_rfl (by simp [mul_add, Code.card_idx])

theorem const (y : β) : Runs (1 + synthDepth q 1) b.size a b fun _ => y :=
  (digitwise (c := 0) (k := 0) (fun _ => Fin.elim0) (fun j _ => b.enc y j) (by simp)
    fun _ _ => rfl).mono (by simp) (by simp)

/-- **Case distinction.** -/
theorem ite [hq : Fact (2 ≤ q)] {g : α → β} {p : α → Bool} {d₀ w₀ k : ℕ} (hk : b.size * 3 ≤ 2 ^ k)
    (h₀ : Runs d₀ w₀ a Code.bool p) (h₁ : Runs d₁ w₁ a b f) (h₂ : Runs d₂ w₂ a b g) :
    Runs (d₀ + (d₁ + d₂) + (k + 1 + synthDepth q 4)) (w₀ + (w₁ + w₂) + b.size * 4) a b
      fun x => if p x then f x else g x := by
  have h := one_ne_zero_letter hq.out
  have h3 : Runs (k + 1 + synthDepth q 4) (b.size * 4) (Code.bool.prod (b.prod b)) b
      fun x => if x.1 then x.2.1 else x.2.2 := by
    refine digitwise (c := 3) (fun j => ![.inl (), .inr (.inl j), .inr (.inr j)])
      (fun _ u => if u 0 = 1 then u 1 else u 2) hk ?_
    rintro ⟨x, y, z⟩ j
    cases x <;> simp [h.symm]
  exact h3.comp (h₀.pair (h₁.pair h₂))

/-- **Clean evaluation.** Evaluate, add the result, and undo the evaluation. -/
theorem computes (h : Runs d w a b f) : Computes (2 * d + 1) w a b f := by
  obtain ⟨σ, e, hσ, h⟩ := h
  let E : a.Idx ⊕ Fin w ↪ a.Idx ⊕ (b.Idx ⊕ Fin w) :=
    (Function.Embedding.refl _).sumMap Function.Embedding.inr
  let T : Finset (a.Idx ⊕ (b.Idx ⊕ Fin w)) :=
    univ.map (Function.Embedding.inl.trans Function.Embedding.inr)
  let P : a.Idx ⊕ (b.Idx ⊕ Fin w) → a.Idx ⊕ (b.Idx ⊕ Fin w) :=
    Sum.elim .inl (Sum.elim (fun j => .inr (.inr (e j))) fun k => .inr (.inr k))
  have hT (j : b.Idx) : (.inr (.inl j) : a.Idx ⊕ (b.Idx ⊕ Fin w)) ∈ T := by simp [T]
  have hT1 (i : a.Idx) : (.inl i : a.Idx ⊕ (b.Idx ⊕ Fin w)) ∉ T := by simp [T]
  have hT2 (k : Fin w) : (.inr (.inr k) : a.Idx ⊕ (b.Idx ⊕ Fin w)) ∉ T := by simp [T]
  have hC : PermDepth 1 (WordPhase.shear T fun v s => v (P s) : Equiv.Perm (Word _ q)) := by
    refine PermDepth.copyLayer ?_ ?_
    · rintro (i | j | k) hi (i' | j' | k') hi' h
      · exact absurd hi (hT1 i)
      · exact absurd hi (hT1 i)
      · exact absurd hi (hT1 i)
      · exact absurd hi' (hT1 i')
      · rw [e.injective (Sum.inr_injective (Sum.inr_injective h))]
      · exact absurd hi' (hT2 k')
      · exact absurd hi (hT2 k)
      · exact absurd hi (hT2 k)
      · exact absurd hi (hT2 k)
    · rintro (i | j | k) hi
      · exact absurd hi (hT1 i)
      · exact hT2 (e j)
      · exact absurd hi (hT2 k)
  refine ⟨(extendPerm E σ)⁻¹ * (WordPhase.shear T fun v s => v (P s)) * extendPerm E σ,
    (((hσ.extend E).inv.mul hC).mul (hσ.extend E)).mono (by omega), fun x y => ?_⟩
  obtain ⟨h1, h2⟩ := h x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
  have e1 (y : Word b.Idx q) : (fun v => (Sum.elim (a.enc x) (Sum.elim y 0) :
      Word (a.Idx ⊕ (b.Idx ⊕ Fin w)) q) (E v)) = Sum.elim (a.enc x) 0 := by
    funext v; rcases v with i | k <;> rfl
  have a1 (y : Word b.Idx q) (i : a.Idx) :
      extendPerm E σ (Sum.elim (a.enc x) (Sum.elim y 0)) (.inl i) = a.enc x i := by
    refine (extendPerm_apply E σ _ (.inl i)).trans ?_
    rw [e1, h1]
  have a2 (y : Word b.Idx q) (k : Fin w) : extendPerm E σ (Sum.elim (a.enc x) (Sum.elim y 0))
      (.inr (.inr k)) =
      σ (Sum.elim (a.enc x) 0) (.inr k) := by
    refine (extendPerm_apply E σ _ (.inr k)).trans ?_
    rw [e1]
  have a3 (y : Word b.Idx q) (j : b.Idx) :
      extendPerm E σ (Sum.elim (a.enc x) (Sum.elim y 0)) (.inr (.inl j)) = y j := by
    refine extendPerm_off E σ _ fun v h => ?_
    rcases v with i | k
    · cases h
    · cases Sum.inr_injective h
  funext s
  rcases s with i | j | k
  · rw [WordPhase.shear_of_notMem (hT1 i), a1, a1]
  · rw [WordPhase.shear_of_mem (hT j), a3, a3]
    change y j + WordPhase.zeroOn T _ (.inr (.inr (e j))) = _
    rw [WordPhase.zeroOn_of_notMem (hT2 _), a2, h2]
    rfl
  · rw [WordPhase.shear_of_notMem (hT2 k), a2, a2]

/-- **Loops.** The state `g n x` after `n` steps, if a step may use the input. -/
theorem loop {g : ℕ → α → β} {step : ℕ → α × β → β} (n : ℕ) (h₀ : Runs d₁ w₁ a b (g 0))
    (h : ∀ k < n, Runs d w (a.prod b) b (step k)) (hg : ∀ k < n, ∀ x, g (k + 1) x = step k (x, g k x)) :
    Runs (d₁ + n * d) (w₁ + n * w) a b (g n) := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    have h1 := (ih (fun k hk => h k (by omega)) fun k hk => hg k (by omega)).bind (h n (by omega))
    refine (h1.snd.congr fun x => hg n (by omega) x).mono (le_of_eq ?_) (le_of_eq ?_) <;> ring

/-- All states of a loop. -/
theorem trajectory {g : ℕ → α → β} {step : ℕ → α × β → β} (n : ℕ) (h₀ : Runs d₁ w₁ a b (g 0))
    (h : ∀ k < n, Runs d w (a.prod b) b (step k)) (hg : ∀ k < n, ∀ x, g (k + 1) x = step k (x, g k x)) :
    Runs (d₁ + n * d) (w₁ + n * w) a (b.pi (Fin (n + 1))) fun x k => g k x := by
  induction n with
  | zero =>
    simp only [zero_mul, add_zero]
    have h1 (p : Fin (0 + 1)) : p = 0 := Fin.ext (by omega)
    refine h₀.wire_out ⟨Prod.snd, fun p p' h => Prod.ext ((h1 _).trans (h1 _).symm) h⟩ fun x p => ?_
    obtain ⟨p, j⟩ := p
    rw [h1 p]; rfl
  | succ n ih =>
    have h1 := ih (fun k hk => h k (by omega)) fun k hk => hg k (by omega)
    have h2 := h1.bind ((h n (by omega)).wire_in (g := fun p : α × (Fin (n + 1) → β) =>
        (p.1, p.2 (Fin.last n)))
      (c := a.prod (b.pi (Fin (n + 1)))) ((Function.Embedding.refl _).sumMap
        ⟨fun j => (Fin.last n, j), fun j j' h => (Prod.mk.inj h).2⟩) fun z i => by
            rcases i with i | i <;> rfl)
    have h3 := h2.wire_out (c := b.pi (Fin (n + 2))) (g := fun x k => g k x)
      ⟨fun p => if hp : (p.1 : ℕ) < n + 1 then .inl (⟨p.1, hp⟩, p.2) else .inr p.2, fun p p' h => by
        have h1 := p.1.2
        have h2 := p'.1.2
        dsimp only at h
        split_ifs at h with h3 h4 h4
        · have h5 := Sum.inl_injective h
          obtain ⟨h6, h7⟩ := Prod.mk.inj h5
          exact Prod.ext (Fin.ext (Fin.mk.inj h6)) h7
        · exact Prod.ext (Fin.ext (by omega)) (Sum.inr_injective h)⟩ fun x p => by
        obtain ⟨p, j⟩ := p
        have h1 := p.2
        change b.enc (g p x) j = Sum.elim _ _ (if hp : (p : ℕ) < n + 1 then _ else _)
        split_ifs with h3
        · rfl
        · have h4 : (p : ℕ) = n + 1 := by omega
          rw [h4, hg n (by omega)]; rfl
    exact h3.mono (le_of_eq (by ring)) (le_of_eq (by ring))

/-- **Evaluation in place.** The input is replaced by the result, and the blanks hold a history. -/
theorem exists_in_place {f : α → α} (h : Runs d w a a f) :
    ∃ (σ : Equiv.Perm (Word (a.Idx ⊕ Fin w) q)) (g : α → Word (Fin w) q), PermDepth (d + 1) σ ∧
      ∀ x, σ (Sum.elim (a.enc x) 0) = Sum.elim (a.enc (f x)) (g x) := by
  classical
  obtain ⟨σ, e, hσ, h⟩ := h
  -- the places of the input and of the result are exchanged
  let s : a.Idx ⊕ Fin w → a.Idx ⊕ Fin w :=
    Sum.elim (fun i => .inr (e i)) fun k => if h : ∃ i, e i = k then .inl h.choose else .inr k
  have hs1 (i : a.Idx) : s (.inr (e i)) = .inl i := by
    have h' : ∃ i', e i' = e i := ⟨i, rfl⟩
    refine (dif_pos h').trans ?_
    rw [e.injective h'.choose_spec]
  have hs (v : a.Idx ⊕ Fin w) : s (s v) = v := by
    rcases v with i | k
    · exact hs1 i
    · by_cases h' : ∃ i, e i = k
      · obtain ⟨i, rfl⟩ := h'
        rw [hs1]; rfl
      · have : s (.inr k) = .inr k := dif_neg h'
        rw [this, this]
  let π : Equiv.Perm (a.Idx ⊕ Fin w) := Function.Involutive.toPerm s hs
  let τ : Equiv.Perm (Word (a.Idx ⊕ Fin w) q) :=
    ⟨fun v j => v (s j), fun v j => v (s j), fun v => funext fun j => by simp only [hs],
      fun v => funext fun j => by simp only [hs]⟩
  have hτ : PermDepth 1 τ := by
    have h1 : (wordOp τ : Op (a.Idx ⊕ Fin w) q) = permOp π := by
      ext v v'
      rw [wordOp_apply, permOp_apply]
      refine WordPhase.ite_congr' ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [h]; funext j; exact congrArg v' (hs j)
      · rw [← h]; funext j; exact congrArg v (hs j).symm
    rw [PermDepth, h1]
    exact (FreeDepthOn.layer (freeLayerOn_permOp (π := π) hs (Λ := univ) fun _ _ => mem_univ _)).free
  refine ⟨τ * σ, fun x k => (τ * σ) (Sum.elim (a.enc x) 0) (.inr k), (hτ.mul hσ).mono (by omega), fun x => ?_⟩
  funext v
  rcases v with i | k
  · exact (h x).2 i
  · rfl

end Runs

theorem Computes.mono (h : Computes d w a b f) (hd : d ≤ d') (hw : w ≤ w') : Computes d' w' a b f := by
  obtain ⟨σ, hσ, h⟩ := h
  let E : a.Idx ⊕ (b.Idx ⊕ Fin w) ↪ a.Idx ⊕ (b.Idx ⊕ Fin w') :=
    (Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap (Fin.castLEEmb hw))
  refine ⟨extendPerm E σ, (hσ.mono hd).extend E, fun x y => ?_⟩
  have e1 : (fun v => (Sum.elim (a.enc x) (Sum.elim y 0) : Word (a.Idx ⊕ (b.Idx ⊕ Fin w')) q) (E v)) =
      Sum.elim (a.enc x) (Sum.elim y 0) := by
    funext v; rcases v with i | j | k <;> rfl
  funext s
  by_cases hs : ∃ v, E v = s
  · obtain ⟨v, rfl⟩ := hs
    rw [extendPerm_apply, e1, h]
    rcases v with i | j | k <;> rfl
  · push Not at hs
    rw [extendPerm_off E σ _ hs]
    rcases s with i | j | k
    · rfl
    · exact absurd rfl (hs (.inr (.inl j)))
    · rfl

theorem Computes.runs (h : Computes d w a b f) : Runs d (b.size + w) a b f := by
  obtain ⟨σ, hσ, h⟩ := h
  refine Runs.of_places (V := a.Idx ⊕ (b.Idx ⊕ Fin w)) Function.Embedding.inl
    (Function.Embedding.inl.trans Function.Embedding.inr) (fun i j h => by cases h) (by simp) hσ fun x => ?_
  have e1 : fillWord Function.Embedding.inl 0 (a.enc x) =
      (Sum.elim (a.enc x) (Sum.elim 0 0) : Word (a.Idx ⊕ (b.Idx ⊕ Fin w)) q) := by
    rw [fillWord_inl]; funext s; rcases s with i | j | k <;> rfl
  rw [e1, h]
  exact ⟨fun i => rfl, fun j => zero_add _⟩

/-- Composition: compute, use, and undo. -/
theorem Computes.comp {g : β → γ} (h₂ : Computes d₂ w₂ b c g) (h₁ : Computes d₁ w₁ a b f) :
    Computes (2 * (d₁ + d₂) + 1) (b.size + w₁ + (c.size + w₂)) a c fun x => g (f x) :=
  (h₂.runs.comp h₁.runs).computes

theorem Computes.pair {g : α → γ} (h₁ : Computes d₁ w₁ a b f) (h₂ : Computes d₂ w₂ a c g) :
    Computes (2 * (d₁ + d₂) + 1) (b.size + w₁ + (c.size + w₂)) a (b.prod c) fun x => (f x, g x) :=
  (h₁.runs.pair h₂.runs).computes

/-- Functions of separate records are evaluated at the same time, in the same depth. -/
theorem Computes.par {I : Type} [Fintype I] [DecidableEq I] {f : I → α → β}
    (h : ∀ i, Computes d w a b (f i)) :
    Computes d (Fintype.card I * w) (a.pi I) (b.pi I) fun x i => f i (x i) := by
  choose σ hσ h using h
  let n : I × Fin w ≃ Fin (Fintype.card I * w) :=
    (Equiv.prodCongr (Fintype.equivFin I) (Equiv.refl _)).trans finProdFinEquiv
  let E : I × (a.Idx ⊕ (b.Idx ⊕ Fin w)) ≃ (I × a.Idx) ⊕ ((I × b.Idx) ⊕ Fin (Fintype.card I * w)) :=
    (Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr (Equiv.refl _) n)))
  refine ⟨extendPerm E.toEmbedding (parPerm σ), (PermDepth.par hσ).extend E.toEmbedding, fun x y => ?_⟩
  have e1 (i : I) : (fun v => (Sum.elim ((a.pi I).enc x) (Sum.elim y 0) :
      Word ((I × a.Idx) ⊕ ((I × b.Idx) ⊕ Fin (Fintype.card I * w))) q) (E (i, v))) =
      Sum.elim (a.enc (x i)) (Sum.elim (fun j => y (i, j)) 0) := by
    funext v; rcases v with j | j | j <;> rfl
  funext s
  obtain ⟨⟨i, v⟩, rfl⟩ := E.surjective s
  refine (extendPerm_apply E.toEmbedding (parPerm σ) _ (i, v)).trans ?_
  change σ i (fun v => (Sum.elim ((a.pi I).enc x) (Sum.elim y 0) :
      Word ((I × a.Idx) ⊕ ((I × b.Idx) ⊕ Fin (Fintype.card I * w))) q) (E (i, v))) v = _
  rw [e1, h]
  rcases v with j | j | j <;> rfl

end Runs

/-! ### Circuits for the user -/

section Place
variable {q : ℕ} [NeZero q] {α β : Type*} {a : Code q α} {b : Code q β} {d w : ℕ} {f : α → β}

/-- **Clean evaluation at given places.** The input is read at the places `e (inl i)`, the result is added
to the letters at the places `e (inr (inl j))`, and the letters at the places `e (inr (inr k))` are blank. -/
theorem Computes.place (h : Computes d w a b f) {V : Type*} [Fintype V] [DecidableEq V]
    (e : a.Idx ⊕ (b.Idx ⊕ Fin w) ↪ V) :
    ∃ σ : Equiv.Perm (Word V q), FreeDepthOn (univ.map e) d (wordOp σ : Op V q) ∧
      ∀ (v : Word V q) (x : α), (∀ i, v (e (.inl i)) = a.enc x i) → (∀ k, v (e (.inr (.inr k))) = 0) →
        (∀ j, σ v (e (.inr (.inl j))) = v (e (.inr (.inl j))) + b.enc (f x) j) ∧
          ∀ s, (∀ j, e (.inr (.inl j)) ≠ s) → σ v s = v s := by
  obtain ⟨σ, hσ, h⟩ := h
  refine ⟨extendPerm e σ, by rw [wordOp_extendPerm]; exact FreeDepthOn.extend hσ e, fun v x h1 h2 => ?_⟩
  have e1 : (fun s => v (e s)) = Sum.elim (a.enc x) (Sum.elim (fun j => v (e (.inr (.inl j)))) 0) := by
    funext s; rcases s with i | j | k
    · exact h1 i
    · rfl
    · exact h2 k
  refine ⟨fun j => ?_, fun s hs => ?_⟩
  · rw [extendPerm_apply, e1, h]; rfl
  · by_cases hs' : ∃ t, e t = s
    · obtain ⟨t, rfl⟩ := hs'
      rw [extendPerm_apply, e1, h]
      rcases t with i | j | k
      · exact (h1 i).symm
      · exact absurd rfl (hs j)
      · exact (h2 k).symm
    · push Not at hs'
      exact extendPerm_off e σ v hs'

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The permutation `(x, y) ↦ (x, y + g x)` of the words. -/
def addPerm (g : Word A q → Word B q) : Equiv.Perm (Word (A ⊕ B) q) :=
  WordPhase.shear (univ.map Function.Embedding.inr) fun w => Sum.elim 0 (g fun i => w (.inl i))

omit [Fintype A] in
theorem addPerm_apply (g : Word A q → Word B q) (x : Word A q) (y : Word B q) :
    addPerm g (Sum.elim x y) = Sum.elim x (y + g x) := by
  have hT (i : A) : (Sum.inl i : A ⊕ B) ∉ univ.map (Function.Embedding.inr : B ↪ A ⊕ B) := by simp
  funext s
  rcases s with i | j
  · exact WordPhase.shear_of_notMem (hT i)
  · refine (WordPhase.shear_of_mem (mem_map_of_mem Function.Embedding.inr (mem_univ j))).trans ?_
    rw [show (fun i => WordPhase.zeroOn _ (Sum.elim x y) (.inl i)) = x from
      funext fun i => WordPhase.zeroOn_of_notMem (hT i)]
    rfl

/-- **Clean evaluation as an operator.** The blanks are returned, without error. -/
theorem Computes.exists_circuit {g : Word A q → Word B q}
    (h : Computes d w (Code.word q A) (Code.word q B) g) :
    ∃ U : Op ((A ⊕ B) ⊕ Fin w) q, FreeDepth d U ∧ U * blankIn w = blankIn w * wordOp (addPerm g) := by
  obtain ⟨σ, hσ, h⟩ := h
  let E : A ⊕ (B ⊕ Fin w) ≃ (A ⊕ B) ⊕ Fin w := (Equiv.sumAssoc A B (Fin w)).symm
  refine ⟨wordOp (extendPerm E.toEmbedding σ), hσ.extend E.toEmbedding, ?_⟩
  rw [FreeCircuits.blankIn_eq_submatrix, FreeCircuits.wordOp_mul_submatrix]
  have h1 (v : Word (A ⊕ B) q) : extendPerm E.toEmbedding σ (Sum.elim v 0) = Sum.elim (addPerm g v) 0 := by
    obtain ⟨x, y, rfl⟩ : ∃ x y, v = Sum.elim x y := ⟨v ∘ .inl, v ∘ .inr, (Sum.elim_comp_inl_inr v).symm⟩
    rw [addPerm_apply]
    have e1 : (fun s => (Sum.elim (Sum.elim x y) 0 : Word ((A ⊕ B) ⊕ Fin w) q) (E.toEmbedding s)) =
        Sum.elim x (Sum.elim y 0) := by
      funext s; rcases s with i | j | k <;> rfl
    funext s
    obtain ⟨s, rfl⟩ := E.surjective s
    refine (extendPerm_apply E.toEmbedding σ _ s).trans ?_
    rw [e1]
    refine (congrFun (h x y) s).trans ?_
    rcases s with i | j | k <;> rfl
  ext i v
  rw [submatrix_apply, h1, mul_apply, sum_eq_single (addPerm g v)]
  · simp [wordOp_apply]
  · intro u _ hu
    rw [wordOp_apply, if_neg hu, mul_zero]
  · exact fun hu => absurd (mem_univ _) hu

theorem Computes.hasBlock {g : Word A q → Word B q} (h : Computes d w (Code.word q A) (Code.word q B) g) :
    HasBlock d w 1 (wordOp (addPerm g) : Op (A ⊕ B) q) := by
  obtain ⟨U, hU, h⟩ := h.exists_circuit
  refine ⟨one_pos, U, hU, ?_⟩
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, blankIn, addWord_star_mul_self, Matrix.one_mul]
  simp

theorem Computes.approxOn {g : Word A q → Word B q} (h : Computes d w (Code.word q A) (Code.word q B) g) :
    ApproxOn d w 0 (wordOp (addPerm g) : Op (A ⊕ B) q) := by
  obtain ⟨U, hU, h⟩ := h.exists_circuit
  exact ⟨U, hU, by rw [h, sub_self, norm_zero]⟩

end Place

end GibbsDepth
