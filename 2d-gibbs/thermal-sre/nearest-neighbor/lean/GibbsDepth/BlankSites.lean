import GibbsDepth.GateCalculus
import GibbsDepth.GramMatch
import GibbsDepth.Synthesis
import GibbsDepth.TorusGeometry

/-!
# Section 22.1: producing blank sites

* `blank_sites`: **Lemma 40**. On a box of side `N` a circuit of depth `C N` inside the box makes `κ N²`
  fixed letters zero on every word with at most `α N²` nonzero letters.
* `short_preparation_workspace`: **Lemma 41**. The same for all outputs of a short list of invertible gates
  with fixed input letters in the box, also after operators on at most `c N²` sites of the box.

The versions `blank_sites_prescribed` and `short_preparation_workspace_prescribed` clear any prescribed set
of at most `κ N²` sites. The constants `α`, `κ`, `c` do not depend on `q`. The depth in Lemma 41 is written
as `C^{(1+D)²} + C N`, and `short_preparation_workspace_exp` has the form `exp(C (1 + D)²) + C N`.

## The proof of Lemma 40

It differs from the paper, which uses majority formulas, interval reversals and histograms. Here
`exists_code` is a short recursion. On `32 · 2^j` letters it clears `12 · 2^j` fixed letters of all words of
weight below `2^j`, with `140 · 4^j` permutations of at most nine letters each. For `j = 0` there is nothing
to do. For the step from `j` to `j + 1`:

1. Split the letters into halves `X` and `τ(X)`. One of them has weight below `2^j`. Run the code for `j` on
   both. Then the letters that it clears are zero in at least one half.
2. `exists_select`: add the letters of `τ(X)` in question to those of `X`, move the answer to the question
   which half was not clear to one letter, and use this letter to exchange the remaining letters. Now all
   but one of these letters of `τ(X)` are zero, and `X` carries the code word of one of the halves.
3. Undo the code on `X`. This gives back one half of the original word, of weight below `2^{j+1}`.
4. `exists_sort`: divide `X` into blocks of four letters. Record in the clean letters which blocks are
   nonzero, and use the record to move the nonzero blocks to the front. At most a quarter of the blocks are
   nonzero, so the last three quarters are clear.

On a box of side `s` this gives depth `C s^5` with exact synthesis and routing. `hasCode_square` halves the
exponent of the depth with two levels, as in Eqs. (541)–(542), and three applications give linear depth.

## The proof of Lemma 41

This is the argument of the paper. `Slices R S ψ` says that all slices of `ψ` along the region `R` lie in the
space `S`. A gate inside `R` maps `S` to a space of the same dimension, and a gate that acts on `k` sites of
`R` and on sites off `R` multiplies the dimension by at most `q^{2k}` (`exists_slices_gprod`). This gives
the count (543) in cells of side `64 (1 + D)`, and `exists_cell_unitary` moves the space into the sector with
half of the letters blank.
-/

noncomputable section
open Matrix Finset Module
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
namespace BlankSites

theorem app_inv {α : Type*} (e : Equiv.Perm α) (x : α) : e (e⁻¹ x) = x := e.apply_symm_apply x

theorem inv_app {α : Type*} (e : Equiv.Perm α) (x : α) : e⁻¹ (e x) = x := e.symm_apply_apply x

/-! ### Local permutations of the words -/

section WordPerm
variable {V : Type*} {q : ℕ} {S S' X X' : Finset V} {e e' : Equiv.Perm (Word V q)}

/-- `e` changes only the letters in `S`, and their new values depend only on the letters in `S`. -/
structure LocalOn (S : Finset V) (e : Equiv.Perm (Word V q)) : Prop where
  off : ∀ w x, x ∉ S → e w x = w x
  dep : ∀ w w', AgreeOn S w w' → AgreeOn S (e w) (e w')

namespace LocalOn

theorem one (S : Finset V) : LocalOn S (1 : Equiv.Perm (Word V q)) := ⟨fun _ _ _ => rfl, fun _ _ h => h⟩

theorem mul (h : LocalOn S e) (h' : LocalOn S e') : LocalOn S (e * e') where
  off w x hx := (h.off _ x hx).trans (h'.off w x hx)
  dep w w' hw := h.dep _ _ (h'.dep w w' hw)

theorem mono (h : LocalOn S e) (hS : S ⊆ S') : LocalOn S' e where
  off w x hx := h.off w x fun hx' => hx (hS hx')
  dep w w' hw x hx := by
    by_cases hxS : x ∈ S
    · exact h.dep w w' (fun y hy => hw y (hS hy)) x hxS
    · rw [h.off w x hxS, h.off w' x hxS, hw x hx]

theorem inv (h : LocalOn S e) : LocalOn S e⁻¹ where
  off w x hx := by
    have := h.off (e⁻¹ w) x hx
    rw [app_inv] at this
    exact this.symm
  dep w w' hw := by
    classical
    -- the letters of `e⁻¹ w'` on `S` and those of `e⁻¹ w` elsewhere
    let u : Word V q := fun x => if x ∈ S then e⁻¹ w' x else e⁻¹ w x
    have hu : e u = w := by
      funext x
      by_cases hx : x ∈ S
      · rw [h.dep u (e⁻¹ w') (fun y hy => if_pos hy) x hx, app_inv, hw x hx]
      · have := h.off (e⁻¹ w) x hx
        rw [app_inv] at this
        rw [h.off u x hx, this]
        exact if_neg hx
    have hu' : e⁻¹ w = u := by rw [← hu, inv_app]
    intro x hx
    rw [hu']
    exact if_pos hx

end LocalOn

/-- `e` is a product of at most `n` permutations, each local on at most `c` sites of `X`. -/
def Circ (X : Finset V) (c n : ℕ) (e : Equiv.Perm (Word V q)) : Prop :=
  ∃ l : List (Equiv.Perm (Word V q)), l.length ≤ n ∧
    (∀ g ∈ l, ∃ S ⊆ X, #S ≤ c ∧ LocalOn S g) ∧ e = l.prod

namespace Circ
variable {c c' n n' : ℕ}

theorem one (X : Finset V) (c n : ℕ) : Circ X c n (1 : Equiv.Perm (Word V q)) :=
  ⟨[], Nat.zero_le _, by simp, by simp⟩

theorem gate (hS : S ⊆ X) (hc : #S ≤ c) (h : LocalOn S e) : Circ X c 1 e :=
  ⟨[e], by simp, by simpa using ⟨S, hS, hc, h⟩, by simp⟩

theorem mul (h : Circ X c n e) (h' : Circ X c n' e') : Circ X c (n + n') (e * e') := by
  obtain ⟨l, h₁, h₂, rfl⟩ := h
  obtain ⟨l', h₁', h₂', rfl⟩ := h'
  refine ⟨l ++ l', by rw [List.length_append]; omega, fun g hg => ?_, by simp⟩
  exact (List.mem_append.mp hg).elim (h₂ g) (h₂' g)

theorem mono (h : Circ X c n e) (hX : X ⊆ X') (hn : n ≤ n') : Circ X' c n' e := by
  obtain ⟨l, h₁, h₂, h₃⟩ := h
  refine ⟨l, h₁.trans hn, fun g hg => ?_, h₃⟩
  obtain ⟨S, hS, h⟩ := h₂ g hg
  exact ⟨S, hS.trans hX, h⟩

theorem mono_size (h : Circ X c n e) (hc : c ≤ c') : Circ X c' n e := by
  obtain ⟨l, h₁, h₂, h₃⟩ := h
  refine ⟨l, h₁, fun g hg => ?_, h₃⟩
  obtain ⟨S, hS, h, h'⟩ := h₂ g hg
  exact ⟨S, hS, h.trans hc, h'⟩

theorem inv (h : Circ X c n e) : Circ X c n e⁻¹ := by
  obtain ⟨l, h₁, h₂, rfl⟩ := h
  refine ⟨(l.map (·⁻¹)).reverse, by simpa using h₁, fun g hg => ?_, by rw [List.prod_inv_reverse]⟩
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
  obtain ⟨S, hS, hc, h⟩ := h₂ g' hg'
  exact ⟨S, hS, hc, h.inv⟩

theorem localOn (h : Circ X c n e) : LocalOn X e := by
  obtain ⟨l, -, h₂, rfl⟩ := h
  induction l with
  | nil => exact .one X
  | cons g l ih =>
    rw [List.prod_cons]
    obtain ⟨S, hS, -, h⟩ := h₂ g (by simp)
    exact (h.mono hS).mul (ih fun g' hg' => h₂ g' (by simp [hg']))

end Circ

/-! ### Loops -/

/-- Apply `g 0`, then `g 1`, and so on, up to `g (k - 1)`. -/
def loop (g : ℕ → Equiv.Perm (Word V q)) : ℕ → Equiv.Perm (Word V q)
  | 0 => 1
  | i + 1 => g i * loop g i

variable {g : ℕ → Equiv.Perm (Word V q)} {k c n : ℕ}

theorem loop_succ (i : ℕ) (w : Word V q) : loop g (i + 1) w = g i (loop g i w) := rfl

theorem circ_loop (h : ∀ i < k, Circ X c n (g i)) : Circ X c (k * n) (loop g k) := by
  induction k with
  | zero => exact .one X c _
  | succ k ih =>
    rw [add_mul, one_mul, add_comm]
    exact (h k k.lt_succ_self).mul (ih fun i hi => h i (hi.trans k.lt_succ_self))

theorem loop_eq_self {w : Word V q} (h : ∀ i < k, g i w = w) : loop g k w = w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [loop_succ, ih fun i hi => h i (hi.trans k.lt_succ_self), h k k.lt_succ_self]

/-! ### Two kinds of gates -/

section Gates
variable [DecidableEq V] [NeZero q]

/-- Add `f w` to the letter at `x`. If `f` does not read the letter at `x`, the inverse subtracts it.
Reading `0` at `x` makes the definition meaningful for every `f`. -/
def addAt (x : V) (f : Word V q → Fin q) : Equiv.Perm (Word V q) where
  toFun w := Function.update w x (w x + f (Function.update w x 0))
  invFun w := Function.update w x (w x - f (Function.update w x 0))
  left_inv w := by simp
  right_inv w := by simp

variable {x : V} {f : Word V q → Fin q}

theorem addAt_self (hf : ∀ w a, f (Function.update w x a) = f w) (w : Word V q) :
    addAt x f w x = w x + f w := by
  rw [← hf w 0]
  exact Function.update_self _ _ _

theorem addAt_ne (w : Word V q) {y : V} (hy : y ≠ x) : addAt x f w y = w y :=
  Function.update_of_ne hy _ _

theorem addAt_local (hx : x ∈ S) (hd : ∀ w w', AgreeOn S w w' → f w = f w') :
    LocalOn S (addAt x f) where
  off w y hy := addAt_ne w fun h => hy (h ▸ hx)
  dep w w' hw y hy := by
    by_cases h : y = x
    · subst h
      change Function.update w y _ y = Function.update w' y _ y
      rw [Function.update_self, Function.update_self, hw y hy, hd _ (Function.update w' y 0) fun z hz => ?_]
      by_cases hzy : z = y
      · rw [hzy, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hzy, Function.update_of_ne hzy, hw z hz]
    · rw [addAt_ne w h, addAt_ne w' h, hw y hy]

end Gates

section Swap
open Classical in
/-- Exchange letters by the involution `π` of the sites if the word has the property `p`. -/
def swapIf (π : Equiv.Perm V) (p : Word V q → Prop) : Equiv.Perm (Word V q) :=
  if hπ : ∀ x, π (π x) = x then
    Function.Involutive.toPerm (fun w => if p w ∧ p (w ∘ π) then w ∘ π else w) <| by
      intro w
      have h2 : (w ∘ π) ∘ π = w := funext fun x => congrArg w (hπ x)
      by_cases h : p w ∧ p (w ∘ π)
      · simp only [h, and_self, if_true, h2]
      · simp only [h, if_false]
  else 1

variable {π : Equiv.Perm V} {p : Word V q → Prop} {w : Word V q}

theorem swapIf_pos (hπ : ∀ x, π (π x) = x) (h : p w) (h' : p (w ∘ π)) :
    swapIf π p w = w ∘ π := by
  rw [swapIf, dif_pos hπ]
  exact if_pos ⟨h, h'⟩

theorem swapIf_neg (h : ¬ p w) : swapIf π p w = w := by
  rw [swapIf]
  split_ifs with hπ
  · exact if_neg fun h' => h h'.1
  · rfl

theorem swapIf_local (hS : ∀ x, x ∉ S → π x = x) (hd : ∀ w w', AgreeOn S w w' → (p w ↔ p w')) :
    LocalOn S (swapIf π p) := by
  classical
  by_cases hπ : ∀ x, π (π x) = x
  swap
  · rw [swapIf, dif_neg hπ]
    exact .one S
  have hS' (x : V) (hx : x ∈ S) : π x ∈ S := by
    by_contra h
    have := hS _ h
    rw [hπ] at this
    exact h (this ▸ hx)
  have hd' (w w' : Word V q) (h : AgreeOn S w w') : p w ∧ p (w ∘ π) ↔ p w' ∧ p (w' ∘ π) :=
    and_congr (hd w w' h) (hd _ _ fun x hx => h _ (hS' x hx))
  constructor
  · intro w x hx
    rw [swapIf, dif_pos hπ]
    change (if p w ∧ p (w ∘ π) then w ∘ π else w) x = w x
    split_ifs
    · rw [Function.comp_apply, hS x hx]
    · rfl
  · intro w w' hw x hx
    rw [swapIf, dif_pos hπ]
    change (if p w ∧ p (w ∘ π) then w ∘ π else w) x = (if p w' ∧ p (w' ∘ π) then w' ∘ π else w') x
    rw [if_congr (hd' w w' hw) rfl rfl]
    split_ifs
    · exact hw _ (hS' x hx)
    · exact hw x hx

end Swap

/-! ### Relabeling the sites -/

/-- The word permutation that moves the letter at `x` to `π x`. -/
def siteMap (π : Equiv.Perm V) : Equiv.Perm (Word V q) := π.arrowCongr (Equiv.refl _)

theorem siteMap_apply (π : Equiv.Perm V) (w : Word V q) (x : V) : siteMap π w x = w (π⁻¹ x) := rfl

theorem siteMap_inv_apply (π : Equiv.Perm V) (w : Word V q) (x : V) :
    (siteMap π)⁻¹ w x = w (π x) := rfl

theorem LocalOn.conj (h : LocalOn S e) (π : Equiv.Perm V) :
    LocalOn (S.map π.toEmbedding) (siteMap π * e * (siteMap π)⁻¹) where
  off w x hx := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, siteMap_apply, h.off, siteMap_inv_apply,
      app_inv]
    intro h'
    exact hx (mem_map_equiv.mpr h')
  dep w w' hw x hx := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      siteMap_apply, siteMap_apply]
    refine h.dep _ _ (fun y hy => ?_) _ (mem_map_equiv.mp hx)
    rw [siteMap_inv_apply, siteMap_inv_apply]
    exact hw _ (mem_map_of_mem _ hy)

theorem Circ.conj (h : Circ X c n e) (π : Equiv.Perm V) :
    Circ (X.map π.toEmbedding) c n (siteMap π * e * (siteMap π)⁻¹) := by
  obtain ⟨l, h₁, h₂, rfl⟩ := h
  refine ⟨l.map fun g => siteMap π * g * (siteMap π)⁻¹, by simpa using h₁, fun g hg => ?_, ?_⟩
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    obtain ⟨S, hS, hc, h⟩ := h₂ g' hg'
    exact ⟨S.map π.toEmbedding, map_subset_map.mpr hS, by rwa [card_map], h.conj π⟩
  · clear h₁ h₂
    induction l with
    | nil => simp
    | cons g l ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
      group

end WordPerm

/-! ### Enumerations and exchanges -/

section Enumerate
variable {V : Type*}

/-- The elements of a finite set as the values of a sequence. -/
theorem exists_enum [Nonempty V] (Z : Finset V) : ∃ z : ℕ → V, (∀ i < #Z, z i ∈ Z) ∧
    (∀ i < #Z, ∀ i' < #Z, z i = z i' → i = i') ∧ ∀ x ∈ Z, ∃ i < #Z, z i = x := by
  refine ⟨fun i => if h : i < #Z then (Z.equivFin.symm ⟨i, h⟩ : V) else Classical.arbitrary V,
    fun i hi => ?_, fun i hi i' hi' h => ?_, fun x hx => ?_⟩
  · dsimp only
    rw [dif_pos hi]
    exact (Z.equivFin.symm ⟨i, hi⟩).2
  · dsimp only at h
    rw [dif_pos hi, dif_pos hi'] at h
    exact Fin.mk.inj_iff.mp (Z.equivFin.symm.injective (Subtype.ext h))
  · refine ⟨Z.equivFin ⟨x, hx⟩, (Z.equivFin ⟨x, hx⟩).2, ?_⟩
    dsimp only
    rw [dif_pos (Z.equivFin ⟨x, hx⟩).2]
    simp

/-- Two disjoint injective families are exchanged by an involution that fixes all other points. -/
theorem exists_exchange {α : Type*} {u v : α → V} (h : Function.Injective (Sum.elim u v)) :
    ∃ π : Equiv.Perm V, (∀ x, π (π x) = x) ∧ (∀ a, π (u a) = v a) ∧ (∀ a, π (v a) = u a) ∧
      ∀ x, (∀ a, x ≠ u a) → (∀ a, x ≠ v a) → π x = x := by
  classical
  let f : α ⊕ α ≃ {x // x ∈ Set.range (Sum.elim u v)} := Equiv.ofInjective _ h
  let π : Equiv.Perm V := Equiv.Perm.extendDomain (Equiv.sumComm α α) f
  have h₁ (a : α) : π (u a) = v a :=
    Equiv.Perm.extendDomain_apply_image (Equiv.sumComm α α) f (Sum.inl a)
  have h₂ (a : α) : π (v a) = u a :=
    Equiv.Perm.extendDomain_apply_image (Equiv.sumComm α α) f (Sum.inr a)
  have h₃ (x : V) (hu : ∀ a, x ≠ u a) (hv : ∀ a, x ≠ v a) : π x = x := by
    refine Equiv.Perm.extendDomain_apply_not_subtype _ _ ?_
    rintro ⟨a | a, ha⟩
    exacts [hu a ha.symm, hv a ha.symm]
  refine ⟨π, fun x => ?_, h₁, h₂, h₃⟩
  by_cases hu : ∃ a, x = u a
  · obtain ⟨a, rfl⟩ := hu
    rw [h₁, h₂]
  by_cases hv : ∃ a, x = v a
  · obtain ⟨a, rfl⟩ := hv
    rw [h₂, h₁]
  push Not at hu hv
  rw [h₃ x hu hv, h₃ x hu hv]

end Enumerate

/-! ### Clean letters from two halves, one of which is clean -/

section Select
variable {V : Type*} [DecidableEq V] {q : ℕ} [NeZero q] {X : Finset V} {τ : Equiv.Perm V}
  {y z : ℕ → V} {m k : ℕ}

/-- Step 1: add the letter at `τ (y i)` to the letter at `y i`. -/
def sumGate (τ : Equiv.Perm V) (y : ℕ → V) (i : ℕ) : Equiv.Perm (Word V q) :=
  addAt (y i) fun w => w (τ (y i))

/-- Step 2: if the letter at `y (i + 1)` is zero, add the letter at `τ (y i)` to the one at
`τ (y (i + 1))`. -/
def fillGate (τ : Equiv.Perm V) (y : ℕ → V) (i : ℕ) : Equiv.Perm (Word V q) :=
  addAt (τ (y (i + 1))) fun w => if w (y (i + 1)) = 0 then w (τ (y i)) else 0

/-- The letter that step 3 subtracts at `τ (y r)`. -/
def eraseVal (τ : Equiv.Perm V) (y : ℕ → V) (m r : ℕ) (w : Word V q) : Fin q :=
  if w (y r) = 0 then (if r = 0 then 0 else w (τ (y (r - 1))))
  else if w (τ (y m)) = 0 then 0 else w (y r)

/-- Step 3: clear the letter at `τ (y r)`. -/
def eraseGate (τ : Equiv.Perm V) (y : ℕ → V) (m r : ℕ) : Equiv.Perm (Word V q) :=
  addAt (τ (y r)) fun w => -eraseVal τ y m r w

/-- Step 4: exchange `z i` and `τ (z i)` if the letter at `x` is not zero. -/
def moveGate (τ : Equiv.Perm V) (z : ℕ → V) (x : V) (i : ℕ) : Equiv.Perm (Word V q) :=
  swapIf (Equiv.swap (z i) (τ (z i))) fun w => w x ≠ 0

/-- The letters at `τ (y i)` after step 2, in terms of the letters `a` at `y i` and `c` at `τ (y i)`
before it. -/
def chain (a c : ℕ → Fin q) : ℕ → Fin q
  | 0 => c 0
  | i + 1 => if a (i + 1) = 0 then c (i + 1) + chain a c i else c (i + 1)

variable (hX : ∀ x ∈ X, τ x ∉ X) (hy : ∀ i ≤ m, y i ∈ X)
  (hinj : ∀ i ≤ m, ∀ i' ≤ m, y i = y i' → i = i')

omit [DecidableEq V] in
include hX hy in
theorem y_ne_τy {i i' : ℕ} (hi : i ≤ m) (hi' : i' ≤ m) : y i ≠ τ (y i') := fun h =>
  hX _ (hy i' hi') (h ▸ hy i hi)

include hX hy hinj in
theorem sum_loop (w : Word V q) (t : ℕ) (ht : t ≤ m + 1) :
    (∀ i < t, loop (sumGate τ y) t w (y i) = w (y i) + w (τ (y i))) ∧
      ∀ x, (∀ i < t, x ≠ y i) → loop (sumGate τ y) t w x = w x := by
  induction t with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun x _ => rfl⟩
  | succ t ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    have hτ : τ (y t) ≠ y t := (y_ne_τy hX hy (i := t) (i' := t) (by omega) (by omega)).symm
    have hread (w : Word V q) (a : Fin q) : Function.update w (y t) a (τ (y t)) = w (τ (y t)) :=
      Function.update_of_ne hτ _ _
    refine ⟨fun i hi => ?_, fun x hx => ?_⟩
    · rw [loop_succ, sumGate]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [addAt_ne _ fun h => absurd (hinj i (by omega) t (by omega) h) hi.ne, h₁ i hi]
      · rw [addAt_self hread, h₂ _ fun i' hi' h => absurd (hinj i (by omega) i' (by omega) h) hi'.ne',
          h₂ _ fun i' hi' => (y_ne_τy hX hy (by omega) (by omega)).symm]
    · rw [loop_succ, sumGate, addAt_ne _ (hx t t.lt_succ_self), h₂ x fun i hi => hx i (by omega)]

include hX hy hinj in
theorem fill_loop (w : Word V q) (t : ℕ) (ht : t ≤ m) :
    (∀ i ≤ t, loop (fillGate τ y) t w (τ (y i)) =
        chain (fun i => w (y i)) (fun i => w (τ (y i))) i) ∧
      ∀ x, (∀ i ≤ t, x ≠ τ (y i)) → loop (fillGate τ y) t w x = w x := by
  induction t with
  | zero =>
    refine ⟨fun i hi => ?_, fun x _ => rfl⟩
    obtain rfl : i = 0 := by omega
    rfl
  | succ t ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    have hτ : y (t + 1) ≠ τ (y (t + 1)) := y_ne_τy hX hy (by omega) (by omega)
    have hτ' : τ (y t) ≠ τ (y (t + 1)) := fun h =>
      absurd (hinj t (by omega) (t + 1) (by omega) (τ.injective h)) (by omega)
    have hread (w : Word V q) (a : Fin q) :
        (if Function.update w (τ (y (t + 1))) a (y (t + 1)) = 0 then
          Function.update w (τ (y (t + 1))) a (τ (y t)) else 0) =
        if w (y (t + 1)) = 0 then w (τ (y t)) else 0 := by
      rw [Function.update_of_ne hτ, Function.update_of_ne hτ']
    refine ⟨fun i hi => ?_, fun x hx => ?_⟩
    · rw [loop_succ, fillGate]
      rcases Nat.le_succ_iff.mp hi with hi | rfl
      · rw [addAt_ne _ fun h => absurd (hinj i (by omega) (t + 1) (by omega) (τ.injective h)) (by omega),
          h₁ i hi]
      · rw [addAt_self hread, h₁ t le_rfl, h₂ (y (t + 1)) fun i' hi' => y_ne_τy hX hy (by omega) (by omega),
          h₂ (τ (y (t + 1))) fun i' hi' h =>
            absurd (hinj (t + 1) (by omega) i' (by omega) (τ.injective h)) (by omega), chain]
        split_ifs
        · rfl
        · rw [add_zero]
    · rw [loop_succ, fillGate, addAt_ne _ (hx (t + 1) le_rfl), h₂ x fun i hi => hx i (by omega)]

omit [DecidableEq V] in
theorem eraseVal_congr {r : ℕ} {w w' : Word V q} (h₁ : w (y r) = w' (y r))
    (h₂ : r ≠ 0 → w (τ (y (r - 1))) = w' (τ (y (r - 1)))) (h₃ : w (τ (y m)) = w' (τ (y m))) :
    eraseVal τ y m r w = eraseVal τ y m r w' := by
  rw [eraseVal, eraseVal, h₁, h₃]
  by_cases hr : r = 0
  · rw [if_pos hr, if_pos hr]
  · rw [if_neg hr, if_neg hr, h₂ hr]

include hX hy hinj in
theorem erase_loop {w : Word V q} (hw : ∀ r < m, w (τ (y r)) = eraseVal τ y m r w) (t : ℕ)
    (ht : t ≤ m) :
    (∀ r, m - t ≤ r → r < m →
        loop (fun t => eraseGate τ y m (m - 1 - t)) t w (τ (y r)) = 0) ∧
      ∀ x, (∀ r, m - t ≤ r → r < m → x ≠ τ (y r)) →
        loop (fun t => eraseGate τ y m (m - 1 - t)) t w x = w x := by
  induction t with
  | zero => exact ⟨fun r h h' => by omega, fun x _ => rfl⟩
  | succ t ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    obtain ⟨r, hr⟩ : ∃ r, r = m - 1 - t := ⟨_, rfl⟩
    have hne (i i' : ℕ) (hi : i ≤ m) (hi' : i' ≤ m) (h : i ≠ i') : τ (y i) ≠ τ (y i') := fun h' =>
      h (hinj i hi i' hi' (τ.injective h'))
    have hread (w : Word V q) (a : Fin q) :
        -eraseVal τ y m r (Function.update w (τ (y r)) a) = -eraseVal τ y m r w := by
      rw [eraseVal_congr (w' := w)]
      · exact Function.update_of_ne (y_ne_τy hX hy (by omega) (by omega)) _ _
      · exact fun h => Function.update_of_ne (hne _ _ (by omega) (by omega) (by omega)) _ _
      · exact Function.update_of_ne (hne _ _ (by omega) (by omega) (by omega)) _ _
    refine ⟨fun r' h h' => ?_, fun x hx => ?_⟩
    · rw [loop_succ, eraseGate, ← hr]
      by_cases hrr : r' = r
      · subst hrr
        have e : eraseVal τ y m r' (loop (fun t => eraseGate τ y m (m - 1 - t)) t w) =
            eraseVal τ y m r' w := by
          refine eraseVal_congr ?_ (fun h0 => ?_) ?_
          · exact h₂ _ fun r _ _ => y_ne_τy hX hy (by omega) (by omega)
          · exact h₂ _ fun r _ _ => hne _ _ (by omega) (by omega) (by omega)
          · exact h₂ _ fun r _ _ => hne _ _ (by omega) (by omega) (by omega)
        rw [addAt_self hread, e, h₂ _ fun r _ _ => hne _ _ (by omega) (by omega) (by omega), hw r' h',
          add_neg_cancel]
      · rw [addAt_ne _ (hne _ _ (by omega) (by omega) hrr), h₁ r' (by omega) h']
    · rw [loop_succ, eraseGate, ← hr, addAt_ne _ (hx r (by omega) (by omega)),
        h₂ x fun r h h' => hx r (by omega) h']

variable {x₀ : V}

include hX in
theorem move_loop (hz : ∀ i < k, z i ∈ X) (hzinj : ∀ i < k, ∀ i' < k, z i = z i' → i = i')
    (hx₀ : ∀ i < k, x₀ ≠ z i ∧ x₀ ≠ τ (z i)) {w : Word V q} (hw : w x₀ ≠ 0) (t : ℕ) (ht : t ≤ k) :
    (∀ i < t, loop (moveGate τ z x₀) t w (z i) = w (τ (z i))) ∧
      ∀ x, (∀ i < t, x ≠ z i ∧ x ≠ τ (z i)) → loop (moveGate τ z x₀) t w x = w x := by
  induction t with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun x _ => rfl⟩
  | succ t ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    have hs : loop (moveGate τ z x₀) t w x₀ ≠ 0 := by
      rw [h₂ x₀ fun i hi => hx₀ i (by omega)]
      exact hw
    have hs' : (loop (moveGate τ z x₀) t w ∘ Equiv.swap (z t) (τ (z t))) x₀ ≠ 0 := by
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (hx₀ t (by omega)).1 (hx₀ t (by omega)).2]
      exact hs
    have hne (i i' : ℕ) (hi : i < k) (hi' : i' < k) : z i ≠ τ (z i') := fun h =>
      hX _ (hz i' hi') (h ▸ hz i hi)
    have e : loop (moveGate τ z x₀) (t + 1) w =
        loop (moveGate τ z x₀) t w ∘ Equiv.swap (z t) (τ (z t)) :=
      swapIf_pos (fun x => by rw [← Equiv.Perm.mul_apply, Equiv.swap_mul_self, Equiv.Perm.one_apply])
        hs hs'
    rw [e]
    refine ⟨fun i hi => ?_, fun x hx => ?_⟩
    · rw [Function.comp_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h => absurd (hzinj i (by omega) t (by omega) h) hi.ne)
          (hne i t (by omega) (by omega)), h₁ i hi]
      · rw [Equiv.swap_apply_left]
        refine h₂ _ fun i' hi' => ⟨(hne i' i (by omega) (by omega)).symm, fun h => ?_⟩
        exact absurd (hzinj i (by omega) i' (by omega) (τ.injective h)) hi'.ne'
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (hx t t.lt_succ_self).1
        (hx t t.lt_succ_self).2, h₂ x fun i hi => hx i (by omega)]

/-- **Selection.** Suppose that `w` vanishes on `Y` or on `τ(Y)`. A circuit moves one of the two halves
of `w` to `X` and clears all letters of `τ(Y)` except one. -/
theorem exists_select [Fintype V] (hX : ∀ x ∈ X, τ x ∉ X) {Y : Finset V}
    (hYX : Y ⊆ X) (hY : #Y = m + 1) :
    ∃ (F : Equiv.Perm (Word V q)) (y : ℕ → V), (∀ i ≤ m, y i ∈ Y) ∧
      (∀ i ≤ m, ∀ i' ≤ m, y i = y i' → i = i') ∧
      Circ (X ∪ X.map τ.toEmbedding) 4 (3 * #Y + #X) F ∧
      ∀ w : Word V q, (∀ x ∈ Y, w x = 0) ∨ (∀ x ∈ Y, w (τ x) = 0) →
        ((∀ x ∈ X, F w x = w x) ∨ ∀ x ∈ X, F w x = w (τ x)) ∧ ∀ i < m, F w (τ (y i)) = 0 := by
  obtain ⟨x₁, -⟩ : Y.Nonempty := card_pos.mp (by omega)
  haveI : Nonempty V := ⟨x₁⟩
  obtain ⟨y, hyY, hinj, hsurj⟩ := exists_enum Y
  obtain ⟨z, hzY, hzinj, hzsurj⟩ := exists_enum (X \ Y)
  rw [hY] at hyY hinj hsurj
  replace hyY (i : ℕ) (hi : i ≤ m) : y i ∈ Y := hyY i (by omega)
  replace hinj : ∀ i ≤ m, ∀ i' ≤ m, y i = y i' → i = i' := fun i hi i' hi' =>
    hinj i (by omega) i' (by omega)
  have hy (i : ℕ) (hi : i ≤ m) : y i ∈ X := hYX (hyY i hi)
  have hz (i : ℕ) (hi : i < #(X \ Y)) : z i ∈ X := (mem_sdiff.mp (hzY i hi)).1
  -- all sites that are used
  let W : Finset V := X ∪ X.map τ.toEmbedding
  have hW {x : V} (hx : x ∈ X) : x ∈ W := mem_union_left _ hx
  have hW' {x : V} (hx : x ∈ X) : τ x ∈ W := mem_union_right _ (mem_map_of_mem _ hx)
  have hyτ {i i' : ℕ} (hi : i ≤ m) (hi' : i' ≤ m) : y i ≠ τ (y i') := y_ne_τy hX hy hi hi'
  have hττ {i i' : ℕ} (hi : i ≤ m) (hi' : i' ≤ m) (h : i ≠ i') : τ (y i) ≠ τ (y i') := fun h' =>
    h (hinj i hi i' hi' (τ.injective h'))
  have hyz {i i' : ℕ} (hi : i ≤ m) (hi' : i' < #(X \ Y)) : y i ≠ z i' := fun h =>
    (mem_sdiff.mp (hzY i' hi')).2 (h ▸ hyY i hi)
  have hyτz {i i' : ℕ} (hi : i ≤ m) (hi' : i' < #(X \ Y)) : y i ≠ τ (z i') := fun h =>
    hX _ (hz i' hi') (h ▸ hy i hi)
  have hτyz {i i' : ℕ} (hi : i ≤ m) (hi' : i' < #(X \ Y)) : τ (y i) ≠ z i' := fun h =>
    hX _ (hy i hi) (h ▸ hz i' hi')
  have hτyτz {i i' : ℕ} (hi : i ≤ m) (hi' : i' < #(X \ Y)) : τ (y i) ≠ τ (z i') := fun h =>
    hyz hi hi' (τ.injective h)
  let F₁ : Equiv.Perm (Word V q) := loop (sumGate τ y) (m + 1)
  let F₂ : Equiv.Perm (Word V q) := loop (fillGate τ y) m
  let F₃ : Equiv.Perm (Word V q) := loop (fun t => eraseGate τ y m (m - 1 - t)) m
  let F₄ : Equiv.Perm (Word V q) := loop (moveGate τ z (τ (y m))) #(X \ Y)
  refine ⟨F₄ * (F₃ * (F₂ * F₁)), y, hyY, hinj, ?_, fun w hw => ?_⟩
  · -- the number of gates
    have c₁ : Circ W 4 ((m + 1) * 1) F₁ := circ_loop fun i hi => by
      refine .gate (S := {y i, τ (y i)}) ?_ (card_le_two.trans (by norm_num))
        (addAt_local (by simp) fun w w' h => h _ (by simp))
      exact insert_subset (hW (hy i (by omega))) (singleton_subset_iff.mpr (hW' (hy i (by omega))))
    have c₂ : Circ W 4 (m * 1) F₂ := circ_loop fun i hi => by
      refine .gate (S := {y (i + 1), τ (y (i + 1)), τ (y i)}) ?_ (card_le_three.trans (by norm_num))
        (addAt_local (by simp) fun w w' h => ?_)
      · exact insert_subset (hW (hy _ (by omega))) (insert_subset (hW' (hy _ (by omega)))
          (singleton_subset_iff.mpr (hW' (hy i (by omega)))))
      · rw [h (y (i + 1)) (by simp), h (τ (y i)) (by simp)]
    have c₃ : Circ W 4 (m * 1) F₃ := circ_loop fun t ht => by
      refine .gate (S := {y (m - 1 - t), τ (y (m - 1 - t)), τ (y (m - 1 - t - 1)), τ (y m)}) ?_
        card_le_four (addAt_local (by simp) fun w w' h => ?_)
      · exact insert_subset (hW (hy _ (by omega))) (insert_subset (hW' (hy _ (by omega)))
          (insert_subset (hW' (hy _ (by omega))) (singleton_subset_iff.mpr (hW' (hy _ le_rfl)))))
      · rw [eraseVal_congr (h _ (by simp)) (fun _ => h _ (by simp)) (h _ (by simp))]
    have c₄ : Circ W 4 (#(X \ Y) * 1) F₄ := circ_loop fun i hi => by
      refine .gate (S := {z i, τ (z i), τ (y m)}) ?_ (card_le_three.trans (by norm_num))
        (swapIf_local (fun x hx => ?_) fun w w' h => ?_)
      · exact insert_subset (hW (hz i hi)) (insert_subset (hW' (hz i hi))
          (singleton_subset_iff.mpr (hW' (hy m le_rfl))))
      · simp only [mem_insert, mem_singleton, not_or] at hx
        exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2.1
      · rw [h (τ (y m)) (by simp)]
    refine (c₄.mul (c₃.mul (c₂.mul c₁))).mono subset_rfl ?_
    have := card_sdiff_add_card_eq_card hYX
    omega
  · -- the action on the word `w`
    change ((∀ x ∈ X, F₄ (F₃ (F₂ (F₁ w))) x = w x) ∨ ∀ x ∈ X, F₄ (F₃ (F₂ (F₁ w))) x = w (τ x)) ∧
      ∀ i < m, F₄ (F₃ (F₂ (F₁ w))) (τ (y i)) = 0
    by_cases hA : ∀ x ∈ Y, w (τ x) = 0
    · -- every gate acts trivially
      have hA' (i : ℕ) (hi : i ≤ m) : w (τ (y i)) = 0 := hA _ (hyY i hi)
      have e₁ : F₁ w = w := loop_eq_self fun i hi => by
        funext x
        by_cases hx : x = y i
        · rw [hx, sumGate, addAt_self, hA' i (by omega), add_zero]
          exact fun w a => Function.update_of_ne (hyτ (by omega) (by omega)).symm _ _
        · exact addAt_ne _ hx
      have e₂ : F₂ w = w := loop_eq_self fun i hi => by
        funext x
        by_cases hx : x = τ (y (i + 1))
        · rw [hx, fillGate, addAt_self, hA' i (by omega), ite_self, add_zero]
          intro w a
          rw [Function.update_of_ne (hyτ (by omega) (by omega)),
            Function.update_of_ne (hττ (by omega) (by omega) (by omega))]
        · exact addAt_ne _ hx
      have e₃ : F₃ w = w := loop_eq_self fun t ht => by
        obtain ⟨r, hr⟩ : ∃ r, r = m - 1 - t := ⟨_, rfl⟩
        rw [← hr]
        funext x
        by_cases hx : x = τ (y r)
        · rw [hx, eraseGate, addAt_self, eraseVal, hA' m le_rfl, hA' (r - 1) (by omega)]
          · simp
          · intro w a
            rw [eraseVal_congr (w' := w)]
            · exact Function.update_of_ne (hyτ (by omega) (by omega)) _ _
            · exact fun h => Function.update_of_ne (hττ (by omega) (by omega) (by omega)) _ _
            · exact Function.update_of_ne (hττ (by omega) (by omega) (by omega)) _ _
        · exact addAt_ne _ hx
      have e₄ : F₄ w = w := loop_eq_self fun i hi => swapIf_neg fun h => h (hA' m le_rfl)
      rw [e₁, e₂, e₃, e₄]
      exact ⟨.inl fun x _ => rfl, fun i hi => hA' i hi.le⟩
    · -- the letters at `τ (y i)` are nonzero for some `i`, and all letters at `y i` are zero
      have hB : ∀ x ∈ Y, w x = 0 := hw.resolve_right hA
      obtain ⟨a₁, b₁⟩ := sum_loop hX hy hinj w (m + 1) le_rfl
      obtain ⟨a₂, b₂⟩ := fill_loop hX hy hinj (F₁ w) m le_rfl
      set c : ℕ → Fin q := fun i => w (τ (y i)) with hc
      have s₁ (i : ℕ) (hi : i ≤ m) : F₁ w (y i) = c i := by
        rw [a₁ i (by omega), hB _ (hyY i hi), zero_add]
      have s₁' (i : ℕ) (hi : i ≤ m) : F₁ w (τ (y i)) = c i :=
        b₁ _ fun i' hi' => (hyτ (by omega) hi).symm
      -- the chain after step 2
      obtain ⟨d, hd₀, hd₁, hd⟩ : ∃ d : ℕ → Fin q, d 0 = c 0 ∧
          (∀ i < m, d (i + 1) = if c (i + 1) = 0 then d i else c (i + 1)) ∧
          ∀ i ≤ m, F₂ (F₁ w) (τ (y i)) = d i := by
        refine ⟨fun i => F₂ (F₁ w) (τ (y i)), ?_, fun i hi => ?_, fun i _ => rfl⟩
        · dsimp only
          rw [a₂ 0 (by omega), chain, s₁' 0 (by omega)]
        · dsimp only
          rw [a₂ (i + 1) (by omega), a₂ i (by omega), chain, s₁ (i + 1) (by omega), s₁' (i + 1) (by omega)]
          split_ifs with h
          · rw [h, zero_add]
          · rfl
      have hlead : d m ≠ 0 := by
        push Not at hA
        obtain ⟨x, hxY, hx⟩ := hA
        obtain ⟨i₀, hi₀, rfl⟩ := hsurj x hxY
        have h (i : ℕ) (hi : i ≤ m) (hi' : i₀ ≤ i) : d i ≠ 0 := by
          induction i with
          | zero =>
            obtain rfl : i₀ = 0 := by omega
            rw [hd₀]
            exact hx
          | succ i ih =>
            rw [hd₁ i (by omega)]
            split_ifs with h
            · rcases Nat.le_succ_iff.mp hi' with h' | h'
              · exact ih (by omega) h'
              · exact absurd h (by rw [← Nat.succ_eq_add_one, ← h']; exact hx)
            · exact h
        exact h m le_rfl (by omega)
      have s₂ (i : ℕ) (hi : i ≤ m) : F₂ (F₁ w) (y i) = c i :=
        (b₂ _ fun i' hi' => hyτ hi hi').trans (s₁ i hi)
      have hrel (r : ℕ) (hr : r < m) :
          F₂ (F₁ w) (τ (y r)) = eraseVal τ y m r (F₂ (F₁ w)) := by
        rw [eraseVal, s₂ r hr.le, hd m le_rfl, if_neg hlead, hd r hr.le]
        rcases Nat.eq_zero_or_pos r with rfl | h0
        · rw [if_pos rfl, hd₀]
          split_ifs with h
          · exact h
          · rfl
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
          rw [if_neg (Nat.succ_ne_zero r), Nat.succ_sub_one, hd r (by omega)]
          exact hd₁ r (by omega)
      obtain ⟨a₃, b₃⟩ := erase_loop hX hy hinj hrel m le_rfl
      have s₃ : F₃ (F₂ (F₁ w)) (τ (y m)) ≠ 0 := by
        rw [show F₃ (F₂ (F₁ w)) (τ (y m)) = F₂ (F₁ w) (τ (y m)) from
          b₃ _ fun r _ hr => hττ le_rfl hr.le hr.ne', hd m le_rfl]
        exact hlead
      obtain ⟨a₄, b₄⟩ := move_loop hX hz hzinj (x₀ := τ (y m))
        (fun i hi => ⟨hτyz le_rfl hi, hτyτz le_rfl hi⟩) s₃ _ le_rfl
      refine ⟨.inr fun x hx => ?_, fun i hi => ?_⟩
      · by_cases hxY : x ∈ Y
        · obtain ⟨i, hi, rfl⟩ := hsurj x hxY
          have hi : i ≤ m := by omega
          exact (b₄ _ fun i' hi' => ⟨hyz hi hi', hyτz hi hi'⟩).trans
            ((b₃ _ fun r _ hr => hyτ hi hr.le).trans (s₂ i hi))
        · obtain ⟨i, hi, rfl⟩ := hzsurj x (mem_sdiff.mpr ⟨hx, hxY⟩)
          exact (a₄ i hi).trans ((b₃ _ fun r _ hr => (hτyτz hr.le hi).symm).trans
            ((b₂ _ fun r hr => (hτyτz hr hi).symm).trans
              (b₁ _ fun r hr => (hyτz (by omega) hi).symm)))
      · exact (b₄ _ fun i' hi' => ⟨hτyz hi.le hi', hτyτz hi.le hi'⟩).trans (a₃ i (by omega) hi)

end Select

/-! ### Sorting blocks with flags -/

section Sorting
variable {V : Type*} [DecidableEq V] {q : ℕ} [NeZero q] {b : ℕ → Fin 4 → V} {f : ℕ → V} {n : ℕ}

/-- The block `i` is zero. -/
def ZeroBlock (b : ℕ → Fin 4 → V) (w : Word V q) (i : ℕ) : Prop := ∀ o, w (b i o) = 0

open Classical in
/-- Put the flag of block `i`: add one if the block is not zero. -/
def flagGate (b : ℕ → Fin 4 → V) (f : ℕ → V) (i : ℕ) : Equiv.Perm (Word V q) :=
  addAt (f i) fun w => if ZeroBlock b w i then 0 else 1

/-- If the flag of `i` is set and exactly one of the blocks `i` and `p` is zero, exchange them. -/
def sortGate (π : ℕ → ℕ → Equiv.Perm V) (b : ℕ → Fin 4 → V) (f : ℕ → V) (i p : ℕ) :
    Equiv.Perm (Word V q) :=
  swapIf (π i p) fun w => w (f i) ≠ 0 ∧ (ZeroBlock b w i ↔ ¬ ZeroBlock b w p)

/-- The exchange of the blocks `i` and `p`. -/
def Exchanges (π : Equiv.Perm V) (b : ℕ → Fin 4 → V) (i p : ℕ) : Prop :=
  (∀ x, π (π x) = x) ∧ (∀ o, π (b i o) = b p o) ∧ (∀ o, π (b p o) = b i o) ∧
    ∀ x, (∀ o, x ≠ b i o) → (∀ o, x ≠ b p o) → π x = x

variable (hb : ∀ i < n, ∀ i' < n, ∀ o o', b i o = b i' o' → i = i' ∧ o = o')
  (hf : ∀ i < n, ∀ i' < n, f i = f i' → i = i') (hbf : ∀ i < n, ∀ i' < n, ∀ o, b i o ≠ f i')

omit [DecidableEq V] in
include hb in
theorem exists_exchanges {i p : ℕ} (hi : i < n) (hp : p < n) (hip : i ≠ p) :
    ∃ π : Equiv.Perm V, Exchanges π b i p := by
  refine exists_exchange (u := b i) (v := b p) ?_
  rintro (o | o) (o' | o') h
  · exact congrArg _ (hb i hi i hi o o' h).2
  · exact absurd (hb i hi p hp o o' h).1 hip
  · exact absurd (hb p hp i hi o o' h).1.symm hip
  · exact congrArg _ (hb p hp p hp o o' h).2

include hf hbf in
theorem flag_loop {w : Word V q} (hw : ∀ i < n, w (f i) = 0) (t : ℕ) (ht : t ≤ n) :
    (∀ i < t, loop (flagGate b f) t w (f i) ≠ 0 ↔ ¬ ZeroBlock b w i) ∧
      ∀ x, (∀ i < t, x ≠ f i) → loop (flagGate b f) t w x = w x := by
  classical
  induction t with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun x _ => rfl⟩
  | succ t ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    have hread (w : Word V q) (a : Fin q) :
        (if ZeroBlock b (Function.update w (f t) a) t then (0 : Fin q) else 1) =
          if ZeroBlock b w t then 0 else 1 := by
      refine if_congr (forall_congr' fun o => ?_) rfl rfl
      rw [Function.update_of_ne (hbf t (by omega) t (by omega) o)]
    refine ⟨fun i hi => ?_, fun x hx => ?_⟩
    · rw [loop_succ, flagGate]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [addAt_ne _ fun h => absurd (hf i (by omega) t (by omega) h) hi.ne]
        exact h₁ i hi
      · have hz : ZeroBlock b (loop (flagGate b f) i w) i ↔ ZeroBlock b w i :=
          forall_congr' fun o => by rw [h₂ _ fun i' hi' => hbf i (by omega) i' (by omega) o]
        rw [addAt_self hread, h₂ _ fun i' hi' h => absurd (hf i (by omega) i' (by omega) h) hi'.ne',
          hw i (by omega), zero_add, if_congr hz rfl rfl]
        by_cases h : ZeroBlock b w i
        · simp [h]
        · rw [if_neg h]
          refine iff_of_true (fun h1 => h fun o => ?_) h
          have : q = 1 := by simpa using h1
          subst this
          exact Subsingleton.elim _ _
    · rw [loop_succ, flagGate, addAt_ne _ (hx t t.lt_succ_self), h₂ x fun i hi => hx i (by omega)]

variable {π : ℕ → ℕ → Equiv.Perm V}

open Classical in
omit [DecidableEq V] in
include hb hbf in
/-- One round of the sort: a nonzero block `i` is exchanged with the first zero block before it. -/
theorem sort_round (hπ : ∀ i < n, ∀ p < i, Exchanges (π i p) b i p) {i c : ℕ} (hi : i < n)
    (hc : c ≤ i) {w : Word V q} (h₁ : ∀ p < c, ¬ ZeroBlock b w p)
    (h₂ : ∀ p, c ≤ p → p < i → ZeroBlock b w p) (hfl : w (f i) ≠ 0 ↔ ¬ ZeroBlock b w i) :
    loop (sortGate π b f i) i w = if ZeroBlock b w i ∨ c = i then w else w ∘ π i c := by
  by_cases h0 : ZeroBlock b w i
  · rw [if_pos (.inl h0)]
    exact loop_eq_self fun p _ => swapIf_neg fun h => hfl.mp h.1 h0
  · have hlow (p : ℕ) (hp : p < c) : sortGate π b f i p w = w :=
      swapIf_neg fun h => h0 (h.2.mpr (h₁ p hp))
    by_cases hci : c = i
    · rw [if_pos (.inr hci)]
      exact loop_eq_self fun p hp => hlow p (by omega)
    · rw [if_neg (not_or.mpr ⟨h0, hci⟩)]
      have hc : c < i := by omega
      obtain ⟨e₁, e₂, e₃, e₄⟩ := hπ i hi c hc
      -- the word after the exchange
      have hflag : (w ∘ π i c) (f i) = w (f i) := by
        rw [Function.comp_apply, e₄ _ (fun o => (hbf i hi i hi o).symm)
          fun o => (hbf c (by omega) i hi o).symm]
      have hzi : ZeroBlock b (w ∘ π i c) i := fun o => by
        rw [Function.comp_apply, e₂]
        exact h₂ c le_rfl hc o
      have hzc : ¬ ZeroBlock b (w ∘ π i c) c := fun h => h0 fun o => by
        rw [← h o, Function.comp_apply, e₃]
      have key (t : ℕ) (ht : t ≤ i) :
          loop (sortGate π b f i) t w = if t ≤ c then w else w ∘ π i c := by
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [loop_succ, ih (by omega)]
          rcases Nat.lt_trichotomy t c with h | rfl | h
          · rw [if_pos h.le, if_pos (by omega), hlow t h]
          · rw [if_pos le_rfl, if_neg (by omega)]
            refine swapIf_pos e₁ ⟨hfl.mpr h0, iff_of_false h0 (not_not.mpr (h₂ t le_rfl hc))⟩ ⟨?_, ?_⟩
            · rw [hflag]
              exact hfl.mpr h0
            · exact iff_of_true hzi hzc
          · rw [if_neg (by omega), if_neg (by omega)]
            refine swapIf_neg fun h' => h'.2.mp hzi fun o => ?_
            rw [Function.comp_apply, e₄ _ (fun o' h'' => ?_) fun o' h'' => ?_]
            · exact h₂ t (by omega) (by omega) o
            · exact absurd (hb t (by omega) i hi _ _ h'').1 (by omega)
            · exact absurd (hb t (by omega) c (by omega) _ _ h'').1 (by omega)
      rw [key i le_rfl, if_neg (by omega)]

open Classical in
/-- **Sorting.** If the letters `f i` are zero, a circuit moves all nonzero blocks to the front. The
letters `f i` keep a record of the original places. -/
theorem exists_sort [Fintype V] (hb : ∀ i < n, ∀ i' < n, ∀ o o', b i o = b i' o' → i = i' ∧ o = o')
    (hf : ∀ i < n, ∀ i' < n, f i = f i' → i = i') (hbf : ∀ i < n, ∀ i' < n, ∀ o, b i o ≠ f i')
    {W : Finset V} (hbW : ∀ i < n, ∀ o, b i o ∈ W) (hfW : ∀ i < n, f i ∈ W) :
    ∃ F : Equiv.Perm (Word V q), Circ W 9 (n + n * n) F ∧
      ∀ w : Word V q, (∀ i < n, w (f i) = 0) →
        ∀ i, Nat.count (fun i => ¬ ZeroBlock b w i) n ≤ i → i < n → ZeroBlock b (F w) i := by
  have hex (i p : ℕ) : ∃ π : Equiv.Perm V, i < n → p < i → Exchanges π b i p := by
    by_cases h : i < n ∧ p < i
    · obtain ⟨π, hπ⟩ := exists_exchanges hb h.1 (h.2.trans h.1) h.2.ne'
      exact ⟨π, fun _ _ => hπ⟩
    · exact ⟨1, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
  choose π hπ using hex
  let F₁ : Equiv.Perm (Word V q) := loop (flagGate b f) n
  let F₂ : Equiv.Perm (Word V q) := loop (fun i => loop (sortGate π b f i) i) n
  have hcard (i : ℕ) : #(univ.image (b i)) ≤ 4 := card_image_le.trans (by simp)
  have hsub (i : ℕ) (hi : i < n) : univ.image (b i) ⊆ W := fun x hx => by
    obtain ⟨o, -, rfl⟩ := mem_image.mp hx
    exact hbW i hi o
  have hread {S : Finset V} {w w' : Word V q} (h : AgreeOn S w w') {i : ℕ}
      (hS : univ.image (b i) ⊆ S) : ZeroBlock b w i ↔ ZeroBlock b w' i :=
    forall_congr' fun o => by rw [h _ (hS (mem_image_of_mem _ (mem_univ o)))]
  refine ⟨F₂ * F₁, ?_, fun w hw i hi hin => ?_⟩
  · -- the number of gates
    have c₁ : Circ W 9 (n * 1) F₁ := circ_loop fun i hi => by
      refine .gate (S := insert (f i) (univ.image (b i))) (insert_subset (hfW i hi) (hsub i hi)) ?_
        (addAt_local (mem_insert_self _ _) fun w w' h => ?_)
      · have := card_insert_le (f i) (univ.image (b i))
        have := hcard i
        omega
      · exact if_congr (hread h (subset_insert _ _)) rfl rfl
    have c₂ : Circ W 9 (n * n) F₂ := circ_loop fun i hi => by
      refine Circ.mono (n := i * 1) (circ_loop fun p hp => ?_) subset_rfl (by omega)
      obtain ⟨e₁, e₂, e₃, e₄⟩ := hπ i p hi hp
      refine .gate (S := insert (f i) (univ.image (b i) ∪ univ.image (b p)))
        (insert_subset (hfW i hi) (union_subset (hsub i hi) (hsub p (by omega)))) ?_
        (swapIf_local (fun x hx => ?_) fun w w' h => ?_)
      · have := card_insert_le (f i) (univ.image (b i) ∪ univ.image (b p))
        have := card_union_le (univ.image (b i)) (univ.image (b p))
        have := hcard i
        have := hcard p
        omega
      · simp only [mem_insert, mem_union, mem_image, mem_univ, true_and, not_or, not_exists] at hx
        exact e₄ x (fun o h => hx.2.1 o h.symm) fun o h => hx.2.2 o h.symm
      · rw [h (f i) (mem_insert_self _ _), hread h (subset_union_left.trans (subset_insert _ _)),
          hread h (subset_union_right.trans (subset_insert _ _))]
    refine (c₂.mul c₁).mono subset_rfl ?_
    omega
  · obtain ⟨a₁, b₁⟩ := flag_loop hf hbf hw n le_rfl
    have hz (i : ℕ) (hi : i < n) : ZeroBlock b (F₁ w) i ↔ ZeroBlock b w i :=
      forall_congr' fun o => by rw [show F₁ w (b i o) = w (b i o) from b₁ _ fun i' hi' => hbf i hi i' hi' o]
    -- the state after `t` rounds
    have key (t : ℕ) (ht : t ≤ n) :
        (∀ i < n, loop (fun i => loop (sortGate π b f i) i) t (F₁ w) (f i) = F₁ w (f i)) ∧
        (∀ p, t ≤ p → p < n → ∀ o,
          loop (fun i => loop (sortGate π b f i) i) t (F₁ w) (b p o) = F₁ w (b p o)) ∧
        (∀ p < Nat.count (fun i => ¬ ZeroBlock b w i) t,
          ¬ ZeroBlock b (loop (fun i => loop (sortGate π b f i) i) t (F₁ w)) p) ∧
        ∀ p, Nat.count (fun i => ¬ ZeroBlock b w i) t ≤ p → p < t →
          ZeroBlock b (loop (fun i => loop (sortGate π b f i) i) t (F₁ w)) p := by
      induction t with
      | zero =>
        refine ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun p hp => ?_, fun p _ hp => ?_⟩
        · rw [Nat.count_zero] at hp
          omega
        · omega
      | succ t ih =>
        obtain ⟨i₁, i₂, i₃, i₄⟩ := ih (by omega)
        set s := loop (fun i => loop (sortGate π b f i) i) t (F₁ w) with hs
        have hct : Nat.count (fun i => ¬ ZeroBlock b w i) t ≤ t := Nat.count_le _
        have hzt : ZeroBlock b s t ↔ ZeroBlock b w t :=
          (forall_congr' fun o => by rw [i₂ t le_rfl (by omega) o]).trans (hz t (by omega))
        have hfl : s (f t) ≠ 0 ↔ ¬ ZeroBlock b s t := by
          rw [i₁ t (by omega), hzt]
          exact a₁ t (by omega)
        have hround := sort_round hb hbf (fun i hi p hp => hπ i p hi hp) (by omega) hct i₃ i₄ hfl
        rw [loop_succ, ← hs, hround, Nat.count_succ]
        by_cases h0 : ZeroBlock b w t
        · rw [if_pos (.inl (hzt.mpr h0)), if_neg (not_not.mpr h0), add_zero]
          refine ⟨i₁, fun p hp hpn => i₂ p (by omega) hpn, i₃, fun p hp hpt => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hpt with h | rfl
          · exact i₄ p hp h
          · exact hzt.mpr h0
        · rw [if_pos h0]
          by_cases hc : Nat.count (fun i => ¬ ZeroBlock b w i) t = t
          · rw [if_pos (.inr hc)]
            refine ⟨i₁, fun p hp hpn => i₂ p (by omega) hpn, fun p hp => ?_, fun p hp hpt => by omega⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h | h
            · exact i₃ p h
            · rw [h, hc, hzt]
              exact h0
          · rw [if_neg (not_or.mpr ⟨fun h => h0 (hzt.mp h), hc⟩)]
            obtain ⟨c, hcdef⟩ : ∃ c, c = Nat.count (fun i => ¬ ZeroBlock b w i) t := ⟨_, rfl⟩
            rw [← hcdef] at hc hct i₃ i₄ ⊢
            obtain ⟨e₁, e₂, e₃, e₄⟩ := hπ t c (by omega) (by omega)
            have hother (p : ℕ) (hp : p < n) (hpt : p ≠ t) (hpc : p ≠ c) (o : Fin 4) :
                (s ∘ π t c) (b p o) = s (b p o) := by
              rw [Function.comp_apply, e₄ _ (fun o' h => ?_) fun o' h => ?_]
              · exact hpt (hb p hp t (by omega) _ _ h).1
              · exact hpc (hb p hp c (by omega) _ _ h).1
            refine ⟨fun i hi => ?_, fun p hp hpn o => ?_, fun p hp h => ?_, fun p hp hpt o => ?_⟩
            · rw [Function.comp_apply, e₄ _ (fun o => (hbf t (by omega) i hi o).symm)
                fun o => (hbf c (by omega) i hi o).symm]
              exact i₁ i hi
            · rw [hother p hpn (by omega) (by omega)]
              exact i₂ p (by omega) hpn o
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h' | rfl
              · exact i₃ p h' fun o => by rw [← h o, hother p (by omega) (by omega) (by omega)]
              · exact h0 (hzt.mp fun o => by rw [← h o, Function.comp_apply, e₃])
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hpt with h' | rfl
              · rw [hother p (by omega) (by omega) (by omega)]
                exact i₄ p (by omega) h' o
              · rw [Function.comp_apply, e₂]
                exact i₄ c le_rfl (by omega) o
    exact (key n le_rfl).2.2.2 i hi hin

end Sorting

/-! ### The recursion -/

section Recursion
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

omit [Fintype V] in
/-- Halve a set, with an involution that exchanges the two halves. -/
theorem exists_halves {X : Finset V} {M : ℕ} (hX : #X = 2 * M) :
    ∃ (X₁ : Finset V) (τ : Equiv.Perm V), X₁ ⊆ X ∧ #X₁ = M ∧ (∀ x, τ (τ x) = x) ∧
      (∀ x ∈ X₁, τ x ∈ X) ∧ ∀ x ∈ X₁, τ x ∉ X₁ := by
  obtain ⟨X₁, h₁, hc⟩ := exists_subset_card_eq (s := X) (n := M) (by omega)
  have hc' : #(X \ X₁) = M := by
    have := card_sdiff_add_card_eq_card h₁
    omega
  let v : X₁ ≃ {x // x ∈ X \ X₁} := Finset.equivOfCardEq (hc.trans hc'.symm)
  have hv (a : X₁) : (v a : V) ∈ X ∧ (v a : V) ∉ X₁ := mem_sdiff.mp (v a).2
  obtain ⟨τ, e₁, e₂, -, -⟩ := exists_exchange (V := V) (α := X₁) (u := fun a => (a : V))
    (v := fun a => (v a : V)) <| by
      rintro (a | a) (a' | a') h
      · exact congrArg _ (Subtype.ext h)
      · exact absurd ((show (a : V) = v a' from h) ▸ a.2) (hv a').2
      · exact absurd ((show (v a : V) = a' from h) ▸ a'.2) (hv a).2
      · exact congrArg _ (v.injective (Subtype.ext h))
  refine ⟨X₁, τ, h₁, hc, e₁, fun x hx => ?_, fun x hx => ?_⟩
  · rw [e₂ ⟨x, hx⟩]
    exact (hv _).1
  · rw [e₂ ⟨x, hx⟩]
    exact (hv _).2

/-- **The code.** On `32 · 2^j` letters a product of at most `140 · 4^j` permutations of at most nine
letters each clears `12 · 2^j` fixed letters of every word of weight below `2^j`.

For the step, the code for `j` runs on both halves. The weight of one half is below `2^j`, so one half
gets its clear letters, and `exists_select` moves this fact to fixed places. After that the code is
undone on the first half. The clear letters then keep the flags for `exists_sort`, and at most a quarter
of the blocks of the first half are nonzero. -/
theorem exists_code (j : ℕ) (X : Finset V) (hX : #X = 32 * 2 ^ j) :
    ∃ (E : Equiv.Perm (Word V q)) (Y : Finset V), Y ⊆ X ∧ #Y = 12 * 2 ^ j ∧
      Circ X 9 (140 * 4 ^ j) E ∧
      ∀ w : Word V q, #{x ∈ X | w x ≠ 0} < 2 ^ j → ∀ y ∈ Y, E w y = 0 := by
  induction j generalizing X with
  | zero =>
    obtain ⟨Y, hY, hc⟩ := exists_subset_card_eq (s := X) (n := 12) (by omega)
    refine ⟨1, Y, hY, hc, .one X 9 _, fun w hw y hy => ?_⟩
    rw [pow_zero, Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff] at hw
    exact not_not.mp (hw (hY hy))
  | succ j ih =>
    obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ j := ⟨_, rfl⟩
    have hT1 : 1 ≤ T := hT ▸ Nat.one_le_two_pow
    have h4 : 4 ^ j = T * T := by rw [hT, ← mul_pow]; norm_num
    rw [← hT] at ih
    rw [pow_succ, ← hT] at hX ⊢
    obtain ⟨X₁, τ, hX₁, hX₁c, hτ, hτX, hτX₁⟩ := exists_halves (M := 32 * T) (X := X) (by omega)
    obtain ⟨E₁, Y₁, hY₁, hY₁c, hE₁, hblank⟩ := ih X₁ hX₁c
    have hloc := hE₁.localOn
    -- the same circuit on the other half
    let E₂ : Equiv.Perm (Word V q) := siteMap τ * E₁ * (siteMap τ)⁻¹
    have hτinv (x : V) : τ⁻¹ x = τ x := by rw [Equiv.Perm.inv_eq_iff_eq, hτ]
    have hE₂ : Circ (X₁.map τ.toEmbedding) 9 (140 * 4 ^ j) E₂ := hE₁.conj τ
    have hE₂τ (w : Word V q) (x : V) : E₂ w (τ x) = E₁ (w ∘ τ) x := by
      change siteMap τ (E₁ ((siteMap τ)⁻¹ w)) (τ x) = _
      rw [siteMap_apply, inv_app]
      rfl
    -- clean letters
    obtain ⟨F, y, hyY, hyinj, hF, hsel⟩ := exists_select (q := q) (m := 12 * T - 1) hτX₁ hY₁ (by omega)
    -- blocks of the first half, and flags
    haveI : Nonempty V := ⟨y 0⟩
    obtain ⟨z, hzX, hzinj, hzsurj⟩ := exists_enum X₁
    rw [hX₁c] at hzX hzinj hzsurj
    let b (i : ℕ) (o : Fin 4) : V := z (4 * i + o)
    let f (i : ℕ) : V := τ (y i)
    have hbX (i : ℕ) (hi : i < 8 * T) (o : Fin 4) : b i o ∈ X₁ := hzX _ (by omega)
    have hyX (i : ℕ) (hi : i < 8 * T) : y i ∈ X₁ := hY₁ (hyY i (by omega))
    have hbinj : ∀ i < 8 * T, ∀ i' < 8 * T, ∀ o o', b i o = b i' o' → i = i' ∧ o = o' := by
      intro i hi i' hi' o o' h
      have := hzinj _ (by omega) _ (by omega) h
      exact ⟨by omega, Fin.ext (by omega)⟩
    have hfinj : ∀ i < 8 * T, ∀ i' < 8 * T, f i = f i' → i = i' := fun i hi i' hi' h =>
      hyinj i (by omega) i' (by omega) (τ.injective h)
    have hbf : ∀ i < 8 * T, ∀ i' < 8 * T, ∀ o, b i o ≠ f i' := fun i hi i' hi' o h =>
      hτX₁ _ (hyX i' hi') (by rw [← show b i o = τ (y i') from h]; exact hbX i hi o)
    obtain ⟨Q, hQ, hsort⟩ := exists_sort (q := q) hbinj hfinj hbf (W := X)
      (fun i hi o => hX₁ (hbX i hi o)) fun i hi => hτX _ (hyX i hi)
    have hmap : X₁.map τ.toEmbedding ⊆ X := fun x hx => by
      obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
      exact hτX x' hx'
    refine ⟨Q * (E₁⁻¹ * (F * (E₂ * E₁))),
      (Ico (2 * T) (8 * T) ×ˢ (univ : Finset (Fin 4))).image fun p => b p.1 p.2, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      exact hX₁ (hbX _ (mem_Ico.mp (mem_product.mp hp).1).2 _)
    · rw [card_image_of_injOn, card_product, Nat.card_Ico, card_univ, Fintype.card_fin]
      · omega
      · intro p hp p' hp' h
        have hp := (mem_Ico.mp (mem_product.mp hp).1).2
        have hp' := (mem_Ico.mp (mem_product.mp hp').1).2
        exact Prod.ext_iff.mpr (hbinj _ hp _ hp' _ _ h)
    · -- the number of gates
      have hE₁' := hE₁.mono hX₁ le_rfl
      have hE₂' := hE₂.mono hmap le_rfl
      have hF' := (hF.mono (union_subset hX₁ hmap) le_rfl).mono_size (show 4 ≤ 9 by norm_num)
      refine (hQ.mul (hE₁'.inv.mul (hF'.mul (hE₂'.mul hE₁')))).mono subset_rfl ?_
      rw [hY₁c, hX₁c, pow_succ, h4]
      nlinarith
    · intro w hw x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      obtain ⟨hp₁, hp₂⟩ := mem_Ico.mp (mem_product.mp hp).1
      -- the state after the code on both halves
      have s₁ (x : V) (hx : x ∈ X₁) : E₂ (E₁ w) x = E₁ w x := hE₂.localOn.off _ _ fun h => by
        obtain ⟨x', hx', h⟩ := mem_map.mp h
        exact hτX₁ x' hx' (show τ x' ∈ X₁ from h ▸ hx)
      have s₂ (x : V) (hx : x ∈ X₁) : E₂ (E₁ w) (τ x) = E₁ (w ∘ τ) x := by
        rw [hE₂τ]
        exact hloc.dep _ _ (fun x' hx' => hloc.off w _ (hτX₁ x' hx')) x hx
      -- one of the halves is light
      have hsum : #{x ∈ X₁ | w x ≠ 0} + #{x ∈ X₁ | (w ∘ τ) x ≠ 0} ≤ #{x ∈ X | w x ≠ 0} := by
        rw [← card_map τ.toEmbedding (s := {x ∈ X₁ | (w ∘ τ) x ≠ 0}), ← card_union_of_disjoint]
        · refine card_le_card (union_subset (filter_subset_filter _ hX₁) fun x hx => ?_)
          obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
          exact mem_filter.mpr ⟨hτX x' (mem_filter.mp hx').1, (mem_filter.mp hx').2⟩
        · refine disjoint_left.mpr fun x hx hx' => ?_
          obtain ⟨x', hx'', rfl⟩ := mem_map.mp hx'
          exact hτX₁ x' (mem_filter.mp hx'').1 (mem_filter.mp hx).1
      have halt : (∀ x ∈ Y₁, E₂ (E₁ w) x = 0) ∨ ∀ x ∈ Y₁, E₂ (E₁ w) (τ x) = 0 := by
        rcases lt_or_ge #{x ∈ X₁ | w x ≠ 0} T with h | h
        · exact .inl fun x hx => (s₁ x (hY₁ hx)).trans (hblank w h x hx)
        · refine .inr fun x hx => (s₂ x (hY₁ hx)).trans (hblank (w ∘ τ) (by omega) x hx)
      obtain ⟨h₁, h₂⟩ := hsel _ halt
      -- the first half is now one of the two halves of `w`
      have s₃ : (∀ x ∈ X₁, E₁⁻¹ (F (E₂ (E₁ w))) x = w x) ∨
          ∀ x ∈ X₁, E₁⁻¹ (F (E₂ (E₁ w))) x = (w ∘ τ) x := by
        refine h₁.imp (fun h x hx => ?_) fun h x hx => ?_
        · rw [hloc.inv.dep _ (E₁ w) (fun x hx => (h x hx).trans (s₁ x hx)) x hx, inv_app]
        · rw [hloc.inv.dep _ (E₁ (w ∘ τ)) (fun x hx => (h x hx).trans (s₂ x hx)) x hx, inv_app]
      have hweight : #{x ∈ X₁ | E₁⁻¹ (F (E₂ (E₁ w))) x ≠ 0} < 2 * T := by
        rcases s₃ with h | h <;> rw [filter_congr fun x hx => by rw [h x hx]] <;> omega
      refine hsort (E₁⁻¹ (F (E₂ (E₁ w)))) (fun i hi => ?_) p.1 (le_trans ?_ hp₁) hp₂ p.2
      · rw [hloc.inv.off _ _ (hτX₁ _ (hyX i hi))]
        exact h₂ i (by omega)
      · -- a nonzero block has a nonzero letter
        classical
        rw [Nat.count_eq_card_filter_range]
        refine le_trans ?_ hweight.le
        have hex (i : ℕ) : ∃ o, ¬ ZeroBlock b (E₁⁻¹ (F (E₂ (E₁ w)))) i →
            E₁⁻¹ (F (E₂ (E₁ w))) (b i o) ≠ 0 := by
          by_cases h : ZeroBlock b (E₁⁻¹ (F (E₂ (E₁ w)))) i
          · exact ⟨0, fun h' => absurd h h'⟩
          · obtain ⟨o, ho⟩ := not_forall.mp h
            exact ⟨o, fun _ => ho⟩
        choose o ho using hex
        refine card_le_card_of_injOn (fun i => b i (o i)) (fun i hi => ?_) fun i hi i' hi' h => ?_
        · obtain ⟨hi, hi'⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨hbX i (mem_range.mp hi) _, ho i hi'⟩
        · exact (hbinj i (mem_range.mp (mem_filter.mp hi).1) i' (mem_range.mp (mem_filter.mp hi').1)
            _ _ h).1

end Recursion

/-! ### The unitary of a permutation of the words -/

section WordOp
variable {V : Type*} [Fintype V] {q : ℕ}

/-- The unitary that sends the basis word `|w⟩` to `|e w⟩`. -/
def wordOp (e : Equiv.Perm (Word V q)) : Op V q := fun w w' => if w = e w' then 1 else 0

variable {e e' : Equiv.Perm (Word V q)} {S : Finset V}

theorem wordOp_apply (e : Equiv.Perm (Word V q)) (w w' : Word V q) :
    wordOp e w w' = if w = e w' then 1 else 0 := rfl

theorem wordOp_conjTranspose (e : Equiv.Perm (Word V q)) : (wordOp e)ᴴ = wordOp e⁻¹ := by
  ext w w'
  rw [conjTranspose_apply, wordOp_apply, wordOp_apply, apply_ite star, star_one, star_zero]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [h, inv_app]
  · rw [h, app_inv]

theorem permOp_eq_wordOp (π : Equiv.Perm V) : (permOp π : Op V q) = wordOp (siteMap π) := by
  ext w w'
  rw [permOp_apply, wordOp_apply]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro rfl
    funext x
    rw [siteMap_apply, Function.comp_apply, app_inv]
  · rintro rfl
    funext x
    rw [Function.comp_apply, siteMap_apply, inv_app]

theorem supportedOn_wordOp (h : LocalOn S e) : SupportedOn S (wordOp e) where
  zero i j hij := by
    rw [wordOp_apply, if_neg]
    rintro rfl
    exact hij fun x hx => h.off j x hx
  same i j i' j' h₁ h₂ h₃ h₄ := by
    have key (i j : Word V q) (hij : AgreeOff S i j) : i = e j ↔ AgreeOn S i (e j) := by
      refine ⟨fun h _ _ => by rw [h], fun h' => funext fun x => ?_⟩
      by_cases hx : x ∈ S
      · exact h' x hx
      · rw [hij x hx, h.off j x hx]
    have hd := h.dep j j' h₄
    rw [wordOp_apply, wordOp_apply]
    refine if_congr ?_ rfl rfl
    rw [key i j h₁, key i' j' h₂]
    exact ⟨fun h x hx => by rw [← h₃ x hx, h x hx, hd x hx],
      fun h x hx => by rw [h₃ x hx, h x hx, hd x hx]⟩

/-- The converse of `supportedOn_wordOp`. -/
theorem localOn_of_supportedOn (h : SupportedOn S (wordOp e)) : LocalOn S e := by
  classical
  have h1 (w : Word V q) : wordOp e (e w) w = 1 := if_pos rfl
  have hoff (w : Word V q) : AgreeOff S (e w) w := by
    by_contra hn
    have := h.zero _ _ hn
    rw [h1] at this
    exact one_ne_zero this
  refine ⟨hoff, fun w w' hw x hx => ?_⟩
  -- the letters of `e w` on `S` and those of `w'` elsewhere
  let v : Word V q := fun x => if x ∈ S then e w x else w' x
  have hv := h.same (e w) w v w' (hoff w) (fun x hx => if_neg hx) (fun x hx => (if_pos hx).symm) hw
  rw [h1, wordOp_apply] at hv
  have hv' : v = e w' := by
    by_contra hn
    rw [if_neg hn] at hv
    exact one_ne_zero hv
  rw [← hv']
  exact (if_pos hx).symm

theorem wordOp_one : wordOp (1 : Equiv.Perm (Word V q)) = 1 := by
  ext w w'
  rw [wordOp_apply, one_apply, Equiv.Perm.one_apply]

variable [DecidableEq V]

theorem wordOp_mulVec (e : Equiv.Perm (Word V q)) (ψ : Word V q → ℂ) (w : Word V q) :
    (wordOp e *ᵥ ψ) w = ψ (e⁻¹ w) := by
  rw [mulVec, dotProduct, sum_eq_single (e⁻¹ w)]
  · rw [wordOp_apply, app_inv, if_pos rfl, one_mul]
  · intro w' _ h
    rw [wordOp_apply, if_neg, zero_mul]
    rintro rfl
    exact h (inv_app e w').symm
  · exact fun h => absurd (mem_univ _) h

theorem wordOp_mul (e e' : Equiv.Perm (Word V q)) : wordOp (e * e') = wordOp e * wordOp e' := by
  ext w w'
  have : (wordOp e * wordOp e') w w' = (wordOp e *ᵥ fun v => wordOp e' v w') w := rfl
  rw [this, wordOp_mulVec, wordOp_apply, wordOp_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [h, Equiv.Perm.mul_apply, inv_app]
  · rw [Equiv.Perm.mul_apply, ← h, app_inv]

theorem wordOp_list_prod (l : List (Equiv.Perm (Word V q))) :
    wordOp l.prod = (l.map wordOp).prod := by
  induction l with
  | nil => simp [wordOp_one]
  | cons e l ih => rw [List.prod_cons, wordOp_mul, ih, List.map_cons, List.prod_cons]

theorem wordOp_unitary (e : Equiv.Perm (Word V q)) : wordOp e ∈ unitary (Op V q) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, wordOp_conjTranspose, ← wordOp_mul, ← wordOp_mul,
    inv_mul_cancel, mul_inv_cancel, wordOp_one]
  exact ⟨rfl, rfl⟩

/-- The image of a vector supported on words with the property `P` is supported on the words `e w`
with `w` in `P`. -/
theorem wordOp_mulVec_ne_zero {ψ : Word V q → ℂ} {v : Word V q} (h : (wordOp e *ᵥ ψ) v ≠ 0) :
    ∃ w, ψ w ≠ 0 ∧ v = e w :=
  ⟨e⁻¹ v, by rwa [wordOp_mulVec] at h, (app_inv e v).symm⟩

end WordOp

/-! ### Permutations of a region with prescribed values -/

/-- Two injective families in `Λ` are related by a permutation that fixes all sites off `Λ`. -/
theorem exists_perm {ι V : Type*} {Λ : Finset V} {u v : ι → V} (hu : Function.Injective u)
    (hv : Function.Injective v) (hu' : ∀ i, u i ∈ Λ) (hv' : ∀ i, v i ∈ Λ) :
    ∃ π : Equiv.Perm V, (∀ i, π (u i) = v i) ∧ ∀ x, x ∉ Λ → π x = x := by
  classical
  let u' : ι → Λ := fun i => ⟨u i, hu' i⟩
  let v' : ι → Λ := fun i => ⟨v i, hv' i⟩
  have hui : Function.Injective u' := fun i j h => hu (congrArg Subtype.val h)
  have hvi : Function.Injective v' := fun i j h => hv (congrArg Subtype.val h)
  let e : {x // x ∈ Set.range u'} ≃ {x // x ∈ Set.range v'} :=
    (Equiv.ofInjective u' hui).symm.trans (Equiv.ofInjective v' hvi)
  let σ : Equiv.Perm Λ := e.extendSubtype
  have hσ (i : ι) : σ (u' i) = v' i := by
    have h : u' i ∈ Set.range u' := ⟨i, rfl⟩
    rw [Equiv.extendSubtype_apply_of_mem e _ h]
    have : (⟨u' i, h⟩ : {x // x ∈ Set.range u'}) = Equiv.ofInjective u' hui i := rfl
    rw [this, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  refine ⟨Equiv.Perm.ofSubtype σ, fun i => ?_, fun x hx => Equiv.Perm.ofSubtype_apply_of_not_mem σ hx⟩
  have := Equiv.Perm.ofSubtype_apply_coe σ (u' i)
  rw [hσ] at this
  exact this

/-! ### Depth on a box -/

section Depth
variable {L q : ℕ} [NeZero L] {a b : ZMod L} {N : ℕ} {e : Equiv.Perm (Word (Site L) q)}

/-- A permutation of the letters at no more than nine sites: route them to a `3 × 3` box, use exact
synthesis there, and route them back. -/
theorem depthOn_gate (h3 : 3 ≤ N) (hN : N ≤ L) {S : Finset (Site L)} (hS : S ⊆ box a b N N)
    (hc : #S ≤ 9) (h : LocalOn S e) :
    DepthOn (box a b N N) (8 * N + (144 * q ^ 2) ^ 9) (wordOp e) := by
  have hbox : box a b 3 3 ⊆ box a b N N := fun x hx => by
    obtain ⟨i, hi, j, hj, h⟩ := mem_box.mp hx
    exact mem_box.mpr ⟨i, by omega, j, by omega, h⟩
  obtain ⟨g⟩ : Nonempty (S ↪ box a b 3 3) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_coe, Fintype.card_coe, card_box (by omega) (by omega)]
    exact hc
  obtain ⟨π, hπ, hoff⟩ := exists_perm (Λ := box a b N N) (u := fun x : S => (x : Site L))
    (v := fun x => (g x : Site L)) Subtype.val_injective (Subtype.val_injective.comp g.injective)
    (fun x => hS x.2) fun x => hbox (g x).2
  have hroute := depthOn_permOp_box (q := q) hN hN hoff
  have hu := Unitary.mem_iff.mp (permOp_unitary (q := q) π)
  rw [star_eq_conjTranspose] at hu
  have hs : SupportedOn (box a b 3 3) (permOp π * wordOp e * (permOp π)ᴴ) := by
    refine CircAux.mono (permOp_conj_supportedOn (supportedOn_wordOp h) π) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    rw [Equiv.coe_toEmbedding, hπ ⟨y, hy⟩]
    exact (g ⟨y, hy⟩).2
  have hd := depthOn_of_supportedOn_box (by omega) (by omega) (by norm_num) (by norm_num)
    (mul_mem (mul_mem (permOp_unitary π) (wordOp_unitary e)) (Unitary.star_mem (permOp_unitary π))) hs
  have e₁ : wordOp e = (permOp π)ᴴ * (permOp π * wordOp e * (permOp π)ᴴ) * permOp π := by
    simp only [Matrix.mul_assoc]
    rw [hu.1, Matrix.mul_one, ← Matrix.mul_assoc, hu.1, Matrix.one_mul]
  rw [e₁]
  refine ((hroute.conjTranspose.mul (hd.mono_region hbox)).mul hroute).mono_depth ?_
  norm_num
  omega

/-- The depth of a circuit of local permutations. -/
theorem Circ.depthOn {n : ℕ} (h3 : 3 ≤ N) (hN : N ≤ L) (h : Circ (box a b N N) 9 n e) :
    DepthOn (box a b N N) (n * (8 * N + (144 * q ^ 2) ^ 9)) (wordOp e) := by
  obtain ⟨l, hl, hg, rfl⟩ := h
  rw [wordOp_list_prod]
  refine (DepthOn.list_prod (d := 8 * N + (144 * q ^ 2) ^ 9) fun U hU => ?_).mono_depth ?_
  · obtain ⟨g, hgl, rfl⟩ := List.mem_map.mp hU
    obtain ⟨S, hS, hc, h⟩ := hg g hgl
    exact depthOn_gate h3 hN hS hc h
  · rw [List.length_map]
    exact Nat.mul_le_mul_right _ hl

end Depth

/-! ### Cells of a box -/

section Cells
variable {L : ℕ} {a b : ZMod L} {s M N : ℕ}

/-- The site with coordinates `t` in the cell `r` of side `s`. -/
def cellPt (a b : ZMod L) (s : ℕ) (r : Fin M × Fin M) (t : Fin s × Fin s) : Site L :=
  (a + ((r.1 * s + t.1 : ℕ) : ZMod L), b + ((r.2 * s + t.2 : ℕ) : ZMod L))

/-- The cell `r` of side `s` in a box with corner `(a, b)`. -/
def cell (a b : ZMod L) (s : ℕ) (r : Fin M × Fin M) : Finset (Site L) :=
  box (a + ((r.1 * s : ℕ) : ZMod L)) (b + ((r.2 * s : ℕ) : ZMod L)) s s

theorem mem_cell {r : Fin M × Fin M} {x : Site L} :
    x ∈ cell a b s r ↔ ∃ t, cellPt a b s r t = x := by
  rw [cell, mem_box]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), ?_⟩
    simp only [cellPt, Nat.cast_add, add_assoc]
  · rintro ⟨t, rfl⟩
    refine ⟨t.1, t.1.2, t.2, t.2.2, ?_⟩
    simp only [cellPt, Nat.cast_add, add_assoc]

theorem cellPt_mem (r : Fin M × Fin M) (t : Fin s × Fin s) : cellPt a b s r t ∈ cell a b s r :=
  mem_cell.mpr ⟨t, rfl⟩

theorem cell_coord_lt (r : Fin M) (t : Fin s) : (r : ℕ) * s + t < M * s := by
  have h₁ : ((r : ℕ) + 1) * s ≤ M * s := Nat.mul_le_mul_right s r.2
  rw [add_mul, one_mul] at h₁
  omega

theorem cell_coord_inj {r r' : Fin M} {t t' : Fin s} (h : (r : ℕ) * s + t = r' * s + t') :
    r = r' ∧ t = t' := by
  have hs : 0 < s := (Nat.zero_le _).trans_lt t.2
  have h₁ : ((r : ℕ) * s + t) / s = r := by
    rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt t.2, add_zero]
  have h₂ : ((r' : ℕ) * s + t') / s = r' := by
    rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt t'.2, add_zero]
  have h₃ : (r : ℕ) = r' := by rw [← h₁, h, h₂]
  rw [h₃] at h
  exact ⟨Fin.ext h₃, Fin.ext (Nat.add_left_cancel h)⟩

theorem cellPt_inj (h : M * s ≤ L) {r r' : Fin M × Fin M} {t t' : Fin s × Fin s}
    (e : cellPt a b s r t = cellPt a b s r' t') : r = r' ∧ t = t' := by
  have h₁ := CircAux.natCast_inj_of_lt ((cell_coord_lt r.1 t.1).trans_le h)
    ((cell_coord_lt r'.1 t'.1).trans_le h) (add_left_cancel (congrArg Prod.fst e))
  have h₂ := CircAux.natCast_inj_of_lt ((cell_coord_lt r.2 t.2).trans_le h)
    ((cell_coord_lt r'.2 t'.2).trans_le h) (add_left_cancel (congrArg Prod.snd e))
  obtain ⟨e₁, e₂⟩ := cell_coord_inj h₁
  obtain ⟨e₃, e₄⟩ := cell_coord_inj h₂
  exact ⟨Prod.ext e₁ e₃, Prod.ext e₂ e₄⟩

theorem cell_subset (h : M * s ≤ N) (r : Fin M × Fin M) : cell a b s r ⊆ box a b N N := by
  intro x hx
  obtain ⟨t, rfl⟩ := mem_cell.mp hx
  exact mem_box.mpr ⟨_, (cell_coord_lt r.1 t.1).trans_le h, _, (cell_coord_lt r.2 t.2).trans_le h, rfl⟩

theorem cell_disjoint (h : M * s ≤ L) {r r' : Fin M × Fin M} (hr : r ≠ r') :
    Disjoint (cell a b s r) (cell a b s r') := by
  refine disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨t, rfl⟩ := mem_cell.mp hx
  obtain ⟨t', e⟩ := mem_cell.mp hx'
  exact hr (cellPt_inj h e).1.symm

theorem cells_pairwise (h : M * s ≤ L) :
    (univ : Finset (Fin M × Fin M)).toList.Pairwise fun r r' =>
      Disjoint (cell a b s r) (cell a b s r') :=
  (nodup_toList _).imp fun hr => cell_disjoint h hr

theorem side_le (h : M * s ≤ L) (r : Fin M × Fin M) : s ≤ L :=
  (Nat.le_mul_of_pos_left s ((Nat.zero_le _).trans_lt r.1.2)).trans h

theorem card_cell (h : M * s ≤ L) (r : Fin M × Fin M) : #(cell a b s r) = s * s :=
  card_box (side_le h r) (side_le h r)

/-- The numbers of sites of a set in the cells add up to at most its number of sites in the box. -/
theorem sum_cell_le (hN : M * s ≤ N) (h : M * s ≤ L) (P : Site L → Prop) [DecidablePred P]
    (A : Finset (Fin M × Fin M)) :
    ∑ r ∈ A, #{x ∈ cell a b s r | P x} ≤ #{x ∈ box a b N N | P x} := by
  rw [← card_biUnion fun r _ r' _ hr => disjoint_filter_filter (cell_disjoint h hr)]
  exact card_le_card (biUnion_subset.mpr fun r _ => filter_subset_filter _ (cell_subset hN r))

end Cells

/-! ### Permutations on disjoint regions -/

theorem parallel_apply {V ι : Type*} {q : ℕ} {l : List ι} {D : ι → Finset V}
    {E : ι → Equiv.Perm (Word V q)} (hd : l.Pairwise fun r r' => Disjoint (D r) (D r'))
    (hE : ∀ r ∈ l, LocalOn (D r) (E r)) (w : Word V q) :
    (∀ r ∈ l, ∀ x ∈ D r, (l.map E).prod w x = E r w x) ∧
      ∀ x, (∀ r ∈ l, x ∉ D r) → (l.map E).prod w x = w x := by
  induction l with
  | nil => exact ⟨fun r hr => absurd hr List.not_mem_nil, fun x _ => rfl⟩
  | cons r₀ l ih =>
    rw [List.pairwise_cons] at hd
    obtain ⟨h₁, h₂⟩ := ih hd.2 fun r hr => hE r (List.mem_cons_of_mem _ hr)
    have h₀ := hE r₀ List.mem_cons_self
    rw [List.map_cons, List.prod_cons]
    refine ⟨fun r hr x hx => ?_, fun x hx => ?_⟩
    · rw [Equiv.Perm.mul_apply]
      by_cases hx₀ : x ∈ D r₀
      · have hr₀ : r = r₀ := by
          rcases List.mem_cons.mp hr with h | h
          · exact h
          · exact absurd hx (disjoint_left.mp (hd.1 r h) hx₀)
        rw [hr₀]
        exact h₀.dep _ _ (fun y hy => h₂ y fun r hr => disjoint_left.mp (hd.1 r hr) hy) x hx₀
      · rw [h₀.off _ _ hx₀]
        rcases List.mem_cons.mp hr with rfl | h
        · exact absurd hx hx₀
        · exact h₁ r h x hx
    · rw [Equiv.Perm.mul_apply, h₀.off _ _ (hx r₀ List.mem_cons_self)]
      exact h₂ x fun r hr => hx r (List.mem_cons_of_mem _ hr)

/-! ### Linear depth on the mesh -/

section Levels
variable {q : ℕ} [NeZero q]

/-- A circuit of depth `d` inside a box of side `N` that permutes the words and clears at least `κ N²`
fixed letters of every word with fewer than `α N²` nonzero letters in the box. -/
def HasCode (q : ℕ) [NeZero q] (α κ : ℝ) {L : ℕ} [NeZero L] (a b : ZMod L) (N d : ℕ) : Prop :=
  ∃ (E : Equiv.Perm (Word (Site L) q)) (Y : Finset (Site L)), Y ⊆ box a b N N ∧
    κ * (N : ℝ) ^ 2 ≤ #Y ∧ DepthOn (box a b N N) d (wordOp E) ∧
    ∀ w : Word (Site L) q, (#{x ∈ box a b N N | w x ≠ 0} : ℝ) < α * (N : ℝ) ^ 2 → ∀ y ∈ Y, E w y = 0

/-- The code of `exists_code` on a box, with a depth that is polynomial in the side. -/
theorem hasCode_base {L : ℕ} [NeZero L] (a b : ZMod L) {N : ℕ} (hN : N ≤ L) :
    HasCode q (1 / 64) (3 / 16) a b N ((8 + (144 * q ^ 2) ^ 9) * N ^ 8) := by
  have hcard : #(box a b N N) = N * N := card_box hN hN
  rcases Nat.lt_or_ge N 6 with h6 | h6
  · -- a word of weight below one is zero
    refine ⟨1, box a b N N, subset_rfl, ?_, by rw [wordOp_one]; exact .one _ _,
      fun w hw y hy => ?_⟩
    · rw [hcard]
      push_cast
      nlinarith [sq_nonneg (N : ℝ)]
    · have h₁ : (N : ℝ) ≤ 6 := by exact_mod_cast h6.le
      have h₂ : (#{x ∈ box a b N N | w x ≠ 0} : ℝ) < 1 := by
        refine hw.trans_le ?_
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have h₃ : #{x ∈ box a b N N | w x ≠ 0} = 0 := by
        have : #{x ∈ box a b N N | w x ≠ 0} < 1 := by exact_mod_cast h₂
        omega
      rw [card_eq_zero, filter_eq_empty_iff] at h₃
      exact not_not.mp (h₃ hy)
  · obtain ⟨j, h₁, h₂⟩ : ∃ j, 32 * 2 ^ j ≤ N * N ∧ N * N < 64 * 2 ^ j := by
      have h36 : 36 ≤ N * N := Nat.mul_le_mul h6 h6
      refine ⟨Nat.log 2 (N * N / 32), ?_, ?_⟩
      · have := Nat.pow_log_le_self 2 (x := N * N / 32) (by omega)
        omega
      · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (N * N / 32)
        rw [Nat.pow_succ] at this
        omega
    obtain ⟨X, hX, hXc⟩ := exists_subset_card_eq (s := box a b N N) (n := 32 * 2 ^ j) (by omega)
    obtain ⟨E, Y, hY, hYc, hE, hblank⟩ := exists_code (q := q) j X hXc
    have hE' := hE.mono hX le_rfl
    refine ⟨E, Y, hY.trans hX, ?_, (hE'.depthOn (by omega) hN).mono_depth ?_,
      fun w hw => hblank w ?_⟩
    · have h₂' : (N : ℝ) * N < 64 * 2 ^ j := by exact_mod_cast h₂
      rw [hYc]
      push_cast
      nlinarith
    · obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ j := ⟨_, rfl⟩
      have h4 : 4 ^ j = T * T := by rw [hT, ← mul_pow]; norm_num
      rw [← hT] at h₁
      rw [h4]
      generalize (144 * q ^ 2) ^ 9 = K
      have h₃ : 140 * (T * T) ≤ N ^ 4 := by
        have := Nat.mul_le_mul h₁ h₁
        calc 140 * (T * T) ≤ 32 * T * (32 * T) := by nlinarith
          _ ≤ N * N * (N * N) := this
          _ = N ^ 4 := by ring
      calc 140 * (T * T) * (8 * N + K) ≤ N ^ 4 * ((8 + K) * N) := by
            refine Nat.mul_le_mul h₃ ?_
            rw [add_mul]
            have : K * 1 ≤ K * N := Nat.mul_le_mul_left K (by omega)
            omega
        _ = (8 + K) * N ^ 5 := by ring
        _ ≤ (8 + K) * N ^ 8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
    · have h₂' : (N : ℝ) * N < 64 * 2 ^ j := by exact_mod_cast h₂
      have h₃ : (#{x ∈ box a b N N | w x ≠ 0} : ℝ) < 2 ^ j := by nlinarith
      have h₄ : #{x ∈ X | w x ≠ 0} ≤ #{x ∈ box a b N N | w x ≠ 0} :=
        card_le_card (filter_subset_filter _ hX)
      have h₅ : #{x ∈ box a b N N | w x ≠ 0} < 2 ^ j := by exact_mod_cast h₃
      omega

/-- **Two levels**, Eqs. (541)–(542). Codes of depth `C N^{2p}` give codes of depth `C' N^p`. The code
runs on cells of side about `√N`. The cleared letters of all cells are then regrouped, one letter from
every cell, and the code runs again. -/
theorem hasCode_square {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) {p C : ℕ} (hp : 1 ≤ p)
    (h : ∀ (L : ℕ) [NeZero L] (a b : ZMod L) (N : ℕ), N ≤ L → HasCode q α κ a b N (C * N ^ (2 * p)))
    (L : ℕ) [NeZero L] (a b : ZMod L) (N : ℕ) (hN : N ≤ L) :
    HasCode q (α ^ 2 / 16) (κ ^ 2 / 16) a b N ((2 * C + 4) * N ^ p) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt N := ⟨_, rfl⟩
  have hsN : s * s ≤ N := hs ▸ Nat.sqrt_le N
  have hsL : s * s ≤ L := hsN.trans hN
  have hNs : N ≤ 4 * (s * s) := by
    have : N < (s + 1) * (s + 1) := hs ▸ Nat.lt_succ_sqrt N
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      omega
    · nlinarith
  have hNs' : (N : ℝ) ^ 2 ≤ 16 * ((s : ℝ) ^ 2 * (s : ℝ) ^ 2) := by
    have h₁ : (N : ℝ) ≤ 4 * (s * s) := by exact_mod_cast hNs
    have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg N) h₁ 2
    refine h₂.trans_eq (by ring)
  have hs1 (r : Fin s × Fin s) : s ≤ L := side_le hsL r
  -- one code for every cell
  choose E Y hYsub hYcard hEdepth hEblank using fun r : Fin s × Fin s =>
    h L (a + ((r.1 * s : ℕ) : ZMod L)) (b + ((r.2 * s : ℕ) : ZMod L)) s (hs1 r)
  change ∀ r, Y r ⊆ cell a b s r at hYsub
  change ∀ r, DepthOn (cell a b s r) _ _ at hEdepth
  have hEloc (r : Fin s × Fin s) : LocalOn (cell a b s r) (E r) :=
    localOn_of_supportedOn (hEdepth r).supportedOn
  let P : Equiv.Perm (Word (Site L) q) := ((univ : Finset (Fin s × Fin s)).toList.map E).prod
  have hP (w : Word (Site L) q) (r : Fin s × Fin s) (x : Site L) (hx : x ∈ cell a b s r) :
      P w x = E r w x :=
    (parallel_apply (cells_pairwise hsL) (fun r _ => hEloc r) w).1 r (mem_toList.mpr (mem_univ r)) x hx
  have hPdepth : DepthOn (box a b N N) (C * N ^ p) (wordOp P) := by
    have := DepthOn.parallel (Λ := box a b N N) (d := C * s ^ (2 * p))
      (l := (univ : Finset (Fin s × Fin s)).toList.map fun r => (cell a b s r, wordOp (E r)))
      (List.pairwise_map.mpr (cells_pairwise hsL)) (fun g hg => ?_) fun g hg => ?_
    · rw [List.map_map] at this
      rw [wordOp_list_prod, List.map_map]
      refine this.mono_depth (Nat.mul_le_mul_left C ?_)
      rw [pow_mul, pow_two]
      exact Nat.pow_le_pow_left hsN p
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hg
      exact cell_subset hsN r
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hg
      exact hEdepth r
  -- the number of cleared letters that are used in every cell
  obtain ⟨k, hk⟩ : ∃ k, k = ⌈κ * (s : ℝ) ^ 2⌉₊ := ⟨_, rfl⟩
  have hkY (r : Fin s × Fin s) : k ≤ #(Y r) := hk ▸ Nat.ceil_le.mpr (hYcard r)
  have hks : k ≤ s * s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [hk, h0]
      simp
    · have := (hkY (⟨0, h0⟩, ⟨0, h0⟩)).trans (card_le_card (hYsub _))
      rwa [card_cell hsL] at this
  have hy (r : Fin s × Fin s) : Nonempty (Fin k ↪ Y r) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_coe]; exact hkY r)
  let y (r : Fin s × Fin s) : Fin k ↪ Y r := (hy r).some
  have hyc (r : Fin s × Fin s) (t : Fin k) : (y r t : Site L) ∈ cell a b s r := hYsub r (y r t).2
  obtain ⟨g⟩ : Nonempty (Fin k ↪ Fin s × Fin s) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hks)
  -- letter `t` of the cell `r` goes to the place `r` in the cell `g t`
  obtain ⟨π, hπ, hoff⟩ := exists_perm (ι := (Fin s × Fin s) × Fin k) (Λ := box a b N N)
    (u := fun p => (y p.1 p.2 : Site L)) (v := fun p => cellPt a b s (g p.2) p.1)
    (fun p p' e => by
      have e₁ : p.1 = p'.1 := by
        by_contra hne
        exact disjoint_left.mp (cell_disjoint hsL hne) (hyc p.1 p.2)
          (by rw [show (y p.1 p.2 : Site L) = y p'.1 p'.2 from e]; exact hyc p'.1 p'.2)
      obtain ⟨r, t⟩ := p
      obtain ⟨r', t'⟩ := p'
      obtain rfl : r = r' := e₁
      exact Prod.ext rfl ((y r).injective (Subtype.ext e)))
    (fun p p' e => by
      obtain ⟨e₁, e₂⟩ := cellPt_inj hsL e
      exact Prod.ext e₂ (g.injective e₁))
    (fun p => cell_subset hsN _ (hyc p.1 p.2)) fun p => cell_subset hsN _ (cellPt_mem _ _)
  have hπdepth : DepthOn (box a b N N) (4 * N ^ p) (wordOp (siteMap (q := q) π)) := by
    rw [← permOp_eq_wordOp]
    refine (depthOn_permOp_box hN hN hoff).mono_depth ?_
    have : N ^ 1 ≤ N ^ p := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0]
        simp
      · exact Nat.pow_le_pow_right h0 hp
    rw [pow_one] at this
    omega
  have hdepth : DepthOn (box a b N N) ((2 * C + 4) * N ^ p) (wordOp (P * (siteMap π * P))) := by
    rw [wordOp_mul, wordOp_mul]
    refine (hPdepth.mul (hπdepth.mul hPdepth)).mono_depth (le_of_eq ?_)
    ring
  refine ⟨P * (siteMap π * P), univ.biUnion fun t => Y (g t), ?_, ?_, hdepth, ?_⟩
  · exact biUnion_subset.mpr fun t _ => (hYsub _).trans (cell_subset hsN _)
  · rw [card_biUnion fun t _ t' _ ht => disjoint_of_subset_left (hYsub _) (disjoint_of_subset_right
      (hYsub _) (cell_disjoint hsL fun e => ht (g.injective e)))]
    have h₁ : κ * (s : ℝ) ^ 2 ≤ k := hk ▸ Nat.le_ceil _
    have h₂ : (0 : ℝ) ≤ κ * (s : ℝ) ^ 2 := by positivity
    have h₃ : (k : ℝ) * (κ * (s : ℝ) ^ 2) ≤ ∑ t : Fin k, (#(Y (g t)) : ℝ) := by
      have := card_nsmul_le_sum (univ : Finset (Fin k)) (fun t => (#(Y (g t)) : ℝ))
        (κ * (s : ℝ) ^ 2) fun t _ => hYcard _
      simpa using this
    push_cast
    refine le_trans ?_ h₃
    calc κ ^ 2 / 16 * (N : ℝ) ^ 2 ≤ κ ^ 2 / 16 * (16 * ((s : ℝ) ^ 2 * (s : ℝ) ^ 2)) := by gcongr
      _ = κ * (s : ℝ) ^ 2 * (κ * (s : ℝ) ^ 2) := by ring
      _ ≤ k * (κ * (s : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h₁ h₂
  · intro w hw x hx
    obtain ⟨t, -, hx⟩ := mem_biUnion.mp hx
    by_contra hne
    -- the cell `g t` is heavy after the first level
    set w₂ : Word (Site L) q := siteMap π (P w) with hw₂
    have hne' : E (g t) w₂ x ≠ 0 := by
      rw [← hP w₂ (g t) x (hYsub _ hx)]
      exact hne
    have hheavy : α * (s : ℝ) ^ 2 ≤ #{x ∈ cell a b s (g t) | w₂ x ≠ 0} := by
      by_contra hlt
      exact hne' (hEblank (g t) w₂ (not_le.mp hlt) x hx)
    let A : Finset (Fin s × Fin s) := {r | w₂ (cellPt a b s (g t) r) ≠ 0}
    have hA : #{x ∈ cell a b s (g t) | w₂ x ≠ 0} ≤ #A := by
      refine (card_le_card fun x hx => ?_).trans (card_image_le (f := cellPt a b s (g t)))
      obtain ⟨hx, hx'⟩ := mem_filter.mp hx
      obtain ⟨r, rfl⟩ := mem_cell.mp hx
      exact mem_image_of_mem _ ((mem_filter_univ r).mpr hx')
    -- so many cells were heavy at the beginning
    have hcell (r : Fin s × Fin s) (hr : r ∈ A) :
        α * (s : ℝ) ^ 2 ≤ #{x ∈ cell a b s r | w x ≠ 0} := by
      have h₁ := (mem_filter_univ r).mp hr
      have h₂ : w₂ (cellPt a b s (g t) r) = E r w (y r t) := by
        rw [hw₂, siteMap_apply, ← hπ (r, t), inv_app]
        exact hP w r _ (hyc r t)
      rw [h₂] at h₁
      by_contra hlt
      exact h₁ (hEblank r w (not_le.mp hlt) _ (y r t).2)
    have hsum : (#A : ℝ) * (α * (s : ℝ) ^ 2) ≤ #{x ∈ box a b N N | w x ≠ 0} := by
      have h₁ := card_nsmul_le_sum A (fun r => (#{x ∈ cell a b s r | w x ≠ 0} : ℝ)) _ hcell
      rw [nsmul_eq_mul] at h₁
      refine h₁.trans ?_
      exact_mod_cast sum_cell_le hsN hsL (fun x => w x ≠ 0) A
    have h₀ : (0 : ℝ) ≤ α * (s : ℝ) ^ 2 := by positivity
    have h₁ : α * (s : ℝ) ^ 2 ≤ #A := hheavy.trans (by exact_mod_cast hA)
    have h₂ : α ^ 2 / 16 * (N : ℝ) ^ 2 ≤ #{x ∈ box a b N N | w x ≠ 0} := by
      calc α ^ 2 / 16 * (N : ℝ) ^ 2 ≤ α ^ 2 / 16 * (16 * ((s : ℝ) ^ 2 * (s : ℝ) ^ 2)) := by gcongr
        _ = α * (s : ℝ) ^ 2 * (α * (s : ℝ) ^ 2) := by ring
        _ ≤ #A * (α * (s : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h₁ h₀
        _ ≤ _ := hsum
    exact absurd hw (not_lt.mpr h₂)

end Levels

/-- Codes of linear depth on every box. The two densities do not depend on `q`. -/
theorem exists_hasCode : ∃ α κ : ℝ, 0 < α ∧ 0 < κ ∧ ∀ (q : ℕ) [NeZero q], ∃ C : ℕ,
    ∀ (L : ℕ) [NeZero L] (a b : ZMod L) (N : ℕ), N ≤ L → HasCode q α κ a b N (C * N) := by
  refine ⟨(((1 / 64) ^ 2 / 16) ^ 2 / 16) ^ 2 / 16, (((3 / 16) ^ 2 / 16) ^ 2 / 16) ^ 2 / 16, by positivity,
    by positivity, fun q _ => ⟨2 * (2 * (2 * (8 + (144 * q ^ 2) ^ 9) + 4) + 4) + 4, ?_⟩⟩
  intro L _ a b N hN
  have h₁ := hasCode_square (q := q) (α := 1 / 64) (κ := 3 / 16) (p := 4) (by norm_num) (by norm_num)
    (by norm_num) fun L _ a b N hN => hasCode_base a b hN
  have h₂ := hasCode_square (q := q) (p := 2) (by positivity) (by positivity) (by norm_num) h₁
  have h₃ := hasCode_square (q := q) (p := 1) (by positivity) (by positivity) le_rfl h₂ L a b N hN
  rwa [pow_one] at h₃

/-! ### Slices of a vector along a region -/

section Slices
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {R B : Finset V}

/-- The slice of `ψ` along `R` at the exterior word `i`, as a vector on the words of `R`. -/
def slice (R : Finset V) (ψ : Word V q → ℂ) (i : Word V q) : (R → Fin q) → ℂ :=
  fun u => ψ (Function.updateFinset i R u)

/-- All slices of `ψ` along `R` lie in `S`. -/
def Slices (R : Finset V) (S : Submodule ℂ ((R → Fin q) → ℂ)) (ψ : Word V q → ℂ) : Prop :=
  ∀ i, slice R ψ i ∈ S

variable {S S' : Submodule ℂ ((R → Fin q) → ℂ)} {ψ : Word V q → ℂ}

omit [Fintype V] in
theorem Slices.mono (h : Slices R S ψ) (hS : S ≤ S') : Slices R S' ψ := fun i => hS (h i)

omit [Fintype V] in
theorem slice_self (ψ : Word V q → ℂ) (i : Word V q) : slice R ψ i (R.restrict i) = ψ i := by
  rw [slice, Function.updateFinset_restrict]

/-- An operator on `R` acts on every slice. -/
theorem Slices.embed (h : Slices R S ψ) (M : Matrix (R → Fin q) (R → Fin q) ℂ) :
    Slices R (S.map M.mulVecLin) (GibbsDepth.embed R M *ᵥ ψ) := by
  intro i
  refine Submodule.mem_map.mpr ⟨slice R ψ i, h i, funext fun u => ?_⟩
  rw [mulVecLin_apply, slice, mulVec, mulVec, dotProduct, dotProduct,
    sum_agreeOff (Z := R) (Function.updateFinset i R u) _ fun k hk => by
      rw [embed_apply, if_neg hk, zero_mul]]
  refine sum_congr rfl fun w _ => ?_
  rw [embed_apply, if_pos (agreeOff_updateFinset _ w), Function.restrict_updateFinset,
    Function.restrict_updateFinset, slice, ← (agreeOff_updateFinset i u).updateFinset_eq w]

/-- The sites of `B` as a set of sites of `R`. -/
def inside (R B : Finset V) : Finset R := {x | (x : V) ∈ B}

omit [Fintype V] in
theorem mem_inside {x : R} : x ∈ inside R B ↔ (x : V) ∈ B := by simp [inside]

omit [Fintype V] in
theorem card_inside_le (R B : Finset V) : #(inside R B) ≤ #(B ∩ R) := by
  refine card_le_card_of_injOn Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn
  exact mem_inter.mpr ⟨mem_inside.mp hx, x.2⟩

/-- The span of all vectors `N v` with `v ∈ S` and `N` supported on the sites of `B`. -/
def spread (B : Finset V) (S : Submodule ℂ ((R → Fin q) → ℂ)) : Submodule ℂ ((R → Fin q) → ℂ) :=
  Submodule.span ℂ {f | ∃ N : Op R q, SupportedOn (inside R B) N ∧ ∃ v ∈ S, N *ᵥ v = f}

omit [Fintype V] in
theorem mem_spread {N : Op R q} (hN : SupportedOn (inside R B) N) {v : (R → Fin q) → ℂ} (hv : v ∈ S) :
    N *ᵥ v ∈ spread B S := Submodule.subset_span ⟨N, hN, v, hv, rfl⟩

/-- An operator that acts on the sites of `B` and on any sites off `R` keeps the slices in the
span for `B`. -/
theorem Slices.act (h : Slices R S ψ) {A : Op V q} (hA : SupportedOn (Rᶜ ∪ B) A) :
    Slices R (spread B S) (A *ᵥ ψ) := by
  intro i
  -- the operator between the exterior words of `i` and `c`
  let N (c : (Rᶜ : Finset V) → Fin q) : Op R q := fun u v =>
    A (Function.updateFinset i R u) (split R (v, c))
  have hon (u : R → Fin q) (x : R) : Function.updateFinset i R u x = u x := by
    simp [Function.updateFinset, x.2]
  have hoff (u : R → Fin q) {x : V} (hx : x ∉ R) : Function.updateFinset i R u x = i x := by
    simp [Function.updateFinset, hx]
  have hN (c : (Rᶜ : Finset V) → Fin q) : SupportedOn (inside R B) (N c) := by
    have hagree (u v : R → Fin q) (huv : AgreeOff (inside R B) u v) :
        ∀ x, x ∉ Rᶜ ∪ B → Function.updateFinset i R u x = split R (v, c) x := by
      intro x hx
      rw [mem_union, not_or, mem_compl, not_not] at hx
      rw [hon u ⟨x, hx.1⟩, split_apply_mem hx.1]
      exact huv ⟨x, hx.1⟩ fun h => hx.2 (mem_inside.mp h)
    constructor
    · intro u v huv
      refine hA.zero _ _ fun h => huv fun x hx => ?_
      have := h x (by
        rw [mem_union, not_or, mem_compl, not_not]
        exact ⟨x.2, fun h => hx (mem_inside.mpr h)⟩)
      rwa [hon, split_apply_mem x.2] at this
    · intro u v u' v' h₁ h₂ h₃ h₄
      refine hA.same _ _ _ _ (hagree u v h₁) (hagree u' v' h₂) (fun x hx => ?_) fun x hx => ?_
      · by_cases hxR : x ∈ R
        · have hxB : x ∈ B := (mem_union.mp hx).resolve_left fun h => mem_compl.mp h hxR
          rw [hon u ⟨x, hxR⟩, hon u' ⟨x, hxR⟩]
          exact h₃ ⟨x, hxR⟩ (mem_inside.mpr hxB)
        · rw [hoff u hxR, hoff u' hxR]
      · by_cases hxR : x ∈ R
        · have hxB : x ∈ B := (mem_union.mp hx).resolve_left fun h => mem_compl.mp h hxR
          rw [split_apply_mem hxR, split_apply_mem hxR]
          exact h₄ ⟨x, hxR⟩ (mem_inside.mpr hxB)
        · rw [split_apply_notMem hxR, split_apply_notMem hxR]
  have e : slice R (A *ᵥ ψ) i = ∑ c, N c *ᵥ slice R ψ (split R (R.restrict i, c)) := by
    funext u
    rw [Finset.sum_apply]
    simp only [slice, mulVec, dotProduct]
    rw [← (split R).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun v _ => ?_
    rw [updateFinset_split]
  rw [e]
  exact Submodule.sum_mem _ fun c _ => mem_spread (hN c) (h _)

theorem finrank_sup_le {ι E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (s : Finset ι)
    (S : ι → Submodule ℂ E) (K : ℕ) (h : ∀ i ∈ s, finrank ℂ (S i) ≤ K) :
    finrank ℂ ↥(s.sup S) ≤ #s * K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sup_insert, card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add ?_ ?_)
    · exact h i (mem_insert_self i s)
    · exact ih fun j hj => h j (mem_insert_of_mem hj)

omit [Fintype V] in
/-- There are `q^{2|B|}` matrix units on the sites of `B`. -/
theorem finrank_spread_le [NeZero q] (B : Finset V) (S : Submodule ℂ ((R → Fin q) → ℂ)) :
    finrank ℂ (spread B S) ≤ q ^ (2 * #(B ∩ R)) * finrank ℂ S := by
  let U : (inside R B → Fin q) × (inside R B → Fin q) → Op R q := fun p =>
    GibbsDepth.embed (inside R B) (Matrix.single p.1 p.2 1)
  have hle : spread B S ≤ univ.sup fun p => S.map (U p).mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨N, hN, v, hv, rfl⟩
    obtain ⟨M, rfl⟩ := hN.exists_embed
    have e : GibbsDepth.embed (inside R B) M *ᵥ v =
        ∑ p : (inside R B → Fin q) × (inside R B → Fin q), M p.1 p.2 • (U p *ᵥ v) := by
      conv_lhs => rw [matrix_eq_sum_single M]
      rw [map_sum, Fintype.sum_prod_type, sum_mulVec]
      refine sum_congr rfl fun α _ => ?_
      rw [map_sum, sum_mulVec]
      refine sum_congr rfl fun β _ => ?_
      rw [← smul_mulVec, ← map_smul, smul_single, smul_eq_mul, mul_one]
    rw [e]
    refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
    exact (le_sup (f := fun p => S.map (U p).mulVecLin) (mem_univ p)) (Submodule.mem_map_of_mem hv)
  refine (Submodule.finrank_mono hle).trans ((finrank_sup_le _ _ (finrank ℂ S) fun p _ =>
    Submodule.finrank_map_le _ _).trans (Nat.mul_le_mul_right _ ?_))
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_add,
    ← two_mul]
  exact Nat.pow_le_pow_right (NeZero.pos q) (Nat.mul_le_mul_left 2 (card_inside_le R B))

end Slices

section Products
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {R B : Finset V}
  {S : Submodule ℂ ((R → Fin q) → ℂ)} {ψ : Word V q → ℂ}

omit [NeZero q] in
/-- An operator off `R` does not change the span of the slices along `R`. -/
theorem Slices.off (h : Slices R S ψ) {A : Op V q} (hA : SupportedOn Rᶜ A) : Slices R S (A *ᵥ ψ) := by
  refine (h.act (B := ∅) (hA.mono subset_union_left)).mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨N, hN, v, hv, rfl⟩
  have h0 : inside R (∅ : Finset V) = ∅ := by
    ext x
    simp [inside]
  rw [h0] at hN
  rw [hN.eq_smul_one, smul_mulVec, one_mulVec]
  exact S.smul_mem _ hv

/-! ### The span of the slices of a product of gates, Eq. (543) -/

/-- The number of sites of `R` in the supports of the gates that also act off `R`. -/
def crossing (R : Finset V) (l : List (Gate V q)) : ℕ :=
  (l.map fun g => if g.supp ⊆ R then 0 else #(g.supp ∩ R)).sum

/-- If the slices of `ψ` lie in `S`, those of `gprod l ψ` lie in a space that depends only on `S` and
the gates. A gate inside `R` keeps the dimension, and a gate that acts on `k` sites of `R` and on sites
off `R` multiplies it by at most `q^{2k}`. -/
theorem exists_slices_gprod (l : List (Gate V q)) (S : Submodule ℂ ((R → Fin q) → ℂ)) :
    ∃ S' : Submodule ℂ ((R → Fin q) → ℂ), finrank ℂ S' ≤ q ^ (2 * crossing R l) * finrank ℂ S ∧
      ∀ ψ, Slices R S ψ → Slices R S' (gprod l *ᵥ ψ) := by
  induction l with
  | nil => exact ⟨S, by simp [crossing], fun ψ h => by simpa [gprod] using h⟩
  | cons g l ih =>
    obtain ⟨S₁, h₁, h₂⟩ := ih
    have e (ψ : Word V q → ℂ) : gprod (g :: l) *ᵥ ψ = g.op *ᵥ (gprod l *ᵥ ψ) := by
      rw [mulVec_mulVec]
      rfl
    by_cases hg : g.supp ⊆ R
    · obtain ⟨M, hM⟩ := (g.supp_op.mono hg).exists_embed
      refine ⟨S₁.map M.mulVecLin, (Submodule.finrank_map_le _ _).trans ?_, fun ψ h => ?_⟩
      · rwa [crossing, List.map_cons, List.sum_cons, if_pos hg, zero_add]
      · rw [e, ← hM]
        exact (h₂ ψ h).embed M
    · refine ⟨spread g.supp S₁, (finrank_spread_le _ _).trans ?_, fun ψ h => ?_⟩
      · rw [crossing, List.map_cons, List.sum_cons, if_neg hg, mul_add, pow_add, mul_assoc]
        exact Nat.mul_le_mul_left _ h₁
      · rw [e]
        exact (h₂ ψ h).act (g.supp_op.mono subset_union_right)

/-- The same for one operator that acts on at most `t` sites of `R` and on any sites off `R`. One space
works for all such operators. -/
theorem exists_slices_error (S : Submodule ℂ ((R → Fin q) → ℂ)) {t : ℕ} (ht : t ≤ #R) :
    ∃ S' : Submodule ℂ ((R → Fin q) → ℂ), finrank ℂ S' ≤ (#R).choose t * (q ^ (2 * t) * finrank ℂ S) ∧
      ∀ ψ, Slices R S ψ → ∀ (T : Finset V) (A : Op V q), SupportedOn (Rᶜ ∪ T) A → #(T ∩ R) ≤ t →
        Slices R S' (A *ᵥ ψ) := by
  refine ⟨(R.powersetCard t).sup fun B => spread B S, ?_, fun ψ h T A hA hT => ?_⟩
  · refine (finrank_sup_le _ _ (q ^ (2 * t) * finrank ℂ S) fun B hB => ?_).trans ?_
    · obtain ⟨hBR, hBt⟩ := mem_powersetCard.mp hB
      have := finrank_spread_le B S
      rwa [inter_eq_left.mpr hBR, hBt] at this
    · rw [card_powersetCard]
  · obtain ⟨B, hTB, hBR, hBt⟩ := exists_subsuperset_card_eq (inter_subset_right (s₁ := T) (s₂ := R)) hT ht
    refine (h.act (B := B) (hA.mono fun x hx => ?_)).mono
      (le_sup (f := fun B => spread B S) (mem_powersetCard.mpr ⟨hBR, hBt⟩))
    by_cases hxR : x ∈ R
    · refine mem_union_right _ (hTB (mem_inter.mpr ⟨?_, hxR⟩))
      exact (mem_union.mp hx).resolve_left fun h => mem_compl.mp h hxR
    · exact mem_union_left _ (mem_compl.mpr hxR)

/-! ### A unitary into the blank sector -/

/-- The vectors that are supported on words with the letter zero on `B`. -/
def blank (B : Finset V) : Submodule ℂ ((R → Fin q) → ℂ) where
  carrier := {f | ∀ u, f u ≠ 0 → ∀ x : R, (x : V) ∈ B → u x = 0}
  zero_mem' := fun u h => absurd rfl h
  add_mem' := fun {f f'} hf hf' u h => by
    by_cases h0 : f u = 0
    · refine hf' u fun h' => h ?_
      rw [Pi.add_apply, h0, h', add_zero]
    · exact hf u h0
  smul_mem' := fun c f hf u h => hf u fun h' => h (by rw [Pi.smul_apply, h', smul_zero])

omit [Fintype V] [DecidableEq V] in
theorem mem_blank {f : (R → Fin q) → ℂ} :
    f ∈ blank B ↔ ∀ u, f u ≠ 0 → ∀ x : R, (x : V) ∈ B → u x = 0 := Iff.rfl

omit [Fintype V] in
theorem Slices.blank_apply (h : Slices R (blank B) ψ) (hB : B ⊆ R) {v : Word V q} (hv : ψ v ≠ 0) :
    ∀ x ∈ B, v x = 0 := fun x hx =>
  mem_blank.mp (h v) (R.restrict v) (by rwa [slice_self]) ⟨x, hB hx⟩ hx

omit [Fintype V] in
/-- There are `q^{|R| - |B|}` words on `R` that vanish on `B`. -/
theorem card_blank_words (hB : B ⊆ R) :
    #{u : R → Fin q | ∀ x : R, (x : V) ∈ B → u x = 0} = q ^ (#R - #B) := by
  have e : ({u : R → Fin q | ∀ x : R, (x : V) ∈ B → u x = 0} : Finset (R → Fin q)) =
      Fintype.piFinset fun x : R => if (x : V) ∈ B then {0} else univ := by
    ext u
    rw [mem_filter_univ, Fintype.mem_piFinset]
    refine forall_congr' fun x => ?_
    split_ifs with h
    · simp [h]
    · simp [h]
  have hc : #{x : R | (x : V) ∉ B} = #R - #B := by
    rw [← card_sdiff_of_subset hB, ← card_map (Function.Embedding.subtype (· ∈ R))]
    congr 1
    ext x
    simp [and_comm]
  rw [e, Fintype.card_piFinset, ← hc, ← prod_const, prod_filter]
  refine prod_congr rfl fun x _ => ?_
  by_cases h : (x : V) ∈ B
  · rw [if_pos h, if_neg (not_not.mpr h), card_singleton]
  · rw [if_neg h, if_pos h, card_univ, Fintype.card_fin]

/-- A subspace of dimension at most `|T|` is mapped into the span of the basis vectors in `T` by a
unitary. -/
theorem exists_unitary_into {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Submodule ℂ (ι → ℂ))
    (T : Finset ι) (h : finrank ℂ S ≤ #T) :
    ∃ U ∈ unitary (Matrix ι ι ℂ), ∀ v ∈ S, ∀ i, (U *ᵥ v) i ≠ 0 → i ∈ T := by
  let e := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  let S₂ : Submodule ℂ (EuclideanSpace ℂ ι) := S.map e.symm.toLinearMap
  have hd : finrank ℂ S₂ = finrank ℂ S := LinearEquiv.finrank_map_eq e.symm S
  let b := stdOrthonormalBasis ℂ S₂
  obtain ⟨g⟩ : Nonempty (Fin (finrank ℂ S₂) ↪ T) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rwa [Fintype.card_fin, Fintype.card_coe, hd]
  let X : Matrix ι (Fin (finrank ℂ S₂)) ℂ := fun i k => (b k : EuclideanSpace ℂ ι) i
  let Y : Matrix ι (Fin (finrank ℂ S₂)) ℂ := fun i k => if i = g k then 1 else 0
  have hX : Xᴴ * X = 1 := by
    ext k l
    have hb := orthonormal_iff_ite.mp b.orthonormal k l
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hb
    rw [mul_apply, one_apply, ← hb]
    refine sum_congr rfl fun i _ => ?_
    rw [conjTranspose_apply, mul_comm]
    rfl
  have hY : Yᴴ * Y = 1 := by
    ext k l
    rw [mul_apply, one_apply, sum_eq_single (g k : ι)]
    · simp only [Y, conjTranspose_apply, if_true, star_one, one_mul]
      exact if_congr (by rw [Subtype.coe_inj, g.injective.eq_iff]) rfl rfl
    · intro i _ hi
      simp [Y, hi]
    · exact fun h => absurd (mem_univ _) h
  obtain ⟨U, hU, hUX⟩ := exists_unitary_of_gram_eq (hX.trans hY.symm)
  refine ⟨U, hU, fun v hv i hi => ?_⟩
  have hv₂ : e.symm v ∈ S₂ := Submodule.mem_map_of_mem hv
  have hvX : v = X *ᵥ fun k => b.repr ⟨e.symm v, hv₂⟩ k := by
    have h1 := congrArg (fun z : S₂ => e (z : EuclideanSpace ℂ ι)) (b.sum_repr ⟨e.symm v, hv₂⟩)
    dsimp only at h1
    rw [LinearEquiv.apply_symm_apply] at h1
    refine h1.symm.trans (funext fun i => ?_)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mulVec, dotProduct]
    exact sum_congr rfl fun k _ => mul_comm _ _
  rw [hvX, mulVec_mulVec, hUX, mulVec, dotProduct] at hi
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hi
  have : i = g k := by
    by_contra hne
    exact hk (by simp [Y, hne])
  rw [this]
  exact (g k).2

end Products

/-! ### Gates that cross the boundary of a cell -/

section Strip
variable {L q : ℕ} [NeZero L]

/-- The sites of a box of side `s` at distance at most `r` from its complement. -/
theorem card_strip_le (a b : ZMod L) (s r : ℕ) :
    #{x ∈ box a b s s | ∃ y ∉ box a b s s, Site.dist x y ≤ r} ≤ 4 * s * r := by
  let W : Finset (ℕ × ℕ) := (range r ×ˢ range s ∪ Ico (s - r) s ×ˢ range s) ∪
    (range s ×ˢ range r ∪ range s ×ˢ Ico (s - r) s)
  have hW : #W ≤ 4 * s * r := by
    refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) (card_union_le _ _)).trans ?_)
    simp only [card_product, card_range, Nat.card_Ico]
    have h : s - (s - r) ≤ r := by omega
    calc r * s + (s - (s - r)) * s + (s * r + s * (s - (s - r))) ≤ r * s + r * s + (s * r + s * r) := by
          gcongr
      _ = 4 * s * r := by ring
  refine (card_le_card (t := W.image fun p => (a + (p.1 : ZMod L), b + (p.2 : ZMod L))) fun x hx => ?_).trans
    (card_image_le.trans hW)
  obtain ⟨hx, y, hy, hxy⟩ := mem_filter.mp hx
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_box.mp hx
  refine mem_image.mpr ⟨(i, j), ?_, rfl⟩
  by_contra hcon
  simp only [W, mem_union, mem_product, mem_range, mem_Ico, not_or, not_and] at hcon
  -- a site that is not in the strip has all its neighbors in the box
  have key (c : ZMod L) (i : ℕ) (z : ZMod L) (h : cyc (c + (i : ZMod L) - z) ≤ r) (h₁ : r ≤ i)
      (h₂ : i + r < s) : ∃ i' < s, c + (i' : ZMod L) = z := by
    rw [cyc_sub_comm, cyc] at h
    refine ⟨((i : ℤ) + (z - (c + (i : ZMod L))).valMinAbs).toNat, by omega, ?_⟩
    have e : ((((i : ℤ) + (z - (c + (i : ZMod L))).valMinAbs).toNat : ℤ) : ZMod L) =
        i + (z - (c + (i : ZMod L))) := by
      rw [Int.toNat_of_nonneg (by omega), Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast]
    rw [Int.cast_natCast] at e
    rw [e]
    ring
  have h₁ := (Site.cyc_fst_le _ _).trans hxy
  have h₂ := (Site.cyc_snd_le _ _).trans hxy
  obtain ⟨i', hi', e₁⟩ := key a i y.1 h₁ (by omega) (by omega)
  obtain ⟨j', hj', e₂⟩ := key b j y.2 h₂ (by omega) (by omega)
  exact hy (mem_box.mpr ⟨i', hi', j', hj', Prod.ext e₁ e₂⟩)

/-- The gates of one layer that cross the boundary touch only sites of the strip. -/
theorem crossing_layer_le {R : Finset (Site L)} {l : List (Gate (Site L) q)} {r : ℕ}
    (hl : DisjointLayer l) (hr : ∀ g ∈ l, DiamLE g.supp r) :
    crossing R l ≤ #{x ∈ R | ∃ y ∉ R, Site.dist x y ≤ r} := by
  classical
  suffices crossing R l ≤ #{x ∈ {x ∈ R | ∃ y ∉ R, Site.dist x y ≤ r} | ∃ g ∈ l, x ∈ g.supp} from
    this.trans (card_filter_le _ _)
  induction l with
  | nil => simp [crossing]
  | cons g l ih =>
    rw [DisjointLayer, List.pairwise_cons] at hl
    have ih := ih hl.2 fun g' hg' => hr g' (List.mem_cons_of_mem _ hg')
    set P : Finset (Site L) := {x ∈ R | ∃ y ∉ R, Site.dist x y ≤ r} with hP
    have h₁ : (if g.supp ⊆ R then 0 else #(g.supp ∩ R)) ≤ #{x ∈ P | x ∈ g.supp} := by
      split_ifs with h
      · exact Nat.zero_le _
      · obtain ⟨y, hy, hyR⟩ := not_subset.mp h
        refine card_le_card fun x hx => ?_
        obtain ⟨hx, hxR⟩ := mem_inter.mp hx
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxR, y, hyR, hr g List.mem_cons_self x hx y hy⟩, hx⟩
    rw [crossing, List.map_cons, List.sum_cons]
    refine (Nat.add_le_add h₁ ih).trans ?_
    rw [← card_union_of_disjoint]
    · refine card_le_card (union_subset (fun x hx => ?_) fun x hx => ?_)
      · obtain ⟨hx, hx'⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx, g, List.mem_cons_self, hx'⟩
      · obtain ⟨hx, g', hg', hx'⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx, g', List.mem_cons_of_mem _ hg', hx'⟩
    · refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨g', hg', h'⟩ := (mem_filter.mp hx').2
      exact disjoint_left.mp (hl.1 g' hg') (mem_filter.mp hx).2 h'

theorem crossing_flatten_le {a b : ZMod L} {s D : ℕ} {ls : List (List (Gate (Site L) q))}
    (h : TotalDiamLE Gate.supp ls D) : crossing (box a b s s) ls.flatten ≤ 4 * s * D := by
  obtain ⟨d, h, hd⟩ := h
  refine le_trans ?_ (Nat.mul_le_mul_left (4 * s) hd)
  clear hd
  induction h with
  | nil => simp [crossing]
  | @cons l r ls d hl _ ih =>
    rw [List.sum_cons, mul_add, List.flatten_cons, crossing, List.map_append, List.sum_append]
    exact Nat.add_le_add ((crossing_layer_le hl.1 hl.2).trans (card_strip_le a b s r)) ih

end Strip

/-! ### The dimension count, Eq. (543) -/

theorem choose_le_two_pow (t : ℕ) : (64 * t).choose t ≤ 2 ^ (10 * t) := by
  have h₁ : 16 ^ (63 * t) * (64 * t).choose t ≤ 17 ^ (64 * t) := by
    have h : 17 ^ (64 * t) = ∑ m ∈ range (64 * t + 1), 16 ^ m * (64 * t).choose m := by
      simpa using add_pow (16 : ℕ) 1 (64 * t)
    rw [h, ← Nat.choose_symm (show t ≤ 64 * t by omega), show 64 * t - t = 63 * t by omega]
    exact single_le_sum (f := fun m => 16 ^ m * (64 * t).choose m) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega))
  have h₂ : (17 : ℕ) ^ (64 * t) ≤ 16 ^ (63 * t) * 2 ^ (10 * t) := by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) t
  exact Nat.le_of_mul_le_mul_left (h₁.trans h₂) (by positivity)

section Cell
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {R B : Finset V}

/-- **One cell.** The input has fixed letters on `R`. A unitary on `R` moves the span of all outputs
into the sector with half of the letters blank, also after an operator that acts on at most `1/64` of
the sites of `R` and on any sites off `R`. -/
theorem exists_cell_unitary (hq : 2 ≤ q) {t : ℕ} (hR : #R = 64 * t) (hB : B ⊆ R) (hBc : #B = 32 * t)
    {l : List (Gate V q)} (hl : crossing R l ≤ 4 * t) (w : Word V q) :
    ∃ (U : Op V q) (S : Submodule ℂ ((R → Fin q) → ℂ)), U ∈ unitary (Op V q) ∧ SupportedOn R U ∧
      (∀ φ : Word V q → ℂ, (∀ v, φ v ≠ 0 → AgreeOn R v w) → ∀ (T : Finset V) (A : Op V q),
        SupportedOn (Rᶜ ∪ T) A → #(T ∩ R) ≤ t → Slices R S (A *ᵥ (gprod l *ᵥ φ))) ∧
      ∀ ψ, Slices R S ψ → Slices R (blank B) (U *ᵥ ψ) := by
  let S₀ : Submodule ℂ ((R → Fin q) → ℂ) := Submodule.span ℂ {Pi.single (R.restrict w) 1}
  have h₀ : finrank ℂ S₀ ≤ 1 := by
    have := finrank_span_le_card (R := ℂ) ({Pi.single (R.restrict w) 1} : Set ((R → Fin q) → ℂ))
    simpa using this
  obtain ⟨S₁, h₁, hS₁⟩ := exists_slices_gprod l S₀
  obtain ⟨S₂, h₂, hS₂⟩ := exists_slices_error S₁ (t := t) (by omega)
  have hdim : finrank ℂ S₂ ≤ #{u : R → Fin q | ∀ x : R, (x : V) ∈ B → u x = 0} := by
    rw [card_blank_words hB, hR, hBc]
    have e₁ : finrank ℂ S₁ ≤ q ^ (8 * t) := by
      refine h₁.trans ((Nat.mul_le_mul_left _ h₀).trans ?_)
      rw [mul_one]
      exact Nat.pow_le_pow_right (NeZero.pos q) (by omega)
    calc finrank ℂ S₂ ≤ (64 * t).choose t * (q ^ (2 * t) * finrank ℂ S₁) := by rwa [hR] at h₂
      _ ≤ q ^ (10 * t) * (q ^ (2 * t) * q ^ (8 * t)) :=
          Nat.mul_le_mul ((choose_le_two_pow t).trans (Nat.pow_le_pow_left hq _)) (Nat.mul_le_mul_left _ e₁)
      _ = q ^ (20 * t) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ q ^ (64 * t - 32 * t) := Nat.pow_le_pow_right (NeZero.pos q) (by omega)
  obtain ⟨M, hM, hMS⟩ := exists_unitary_into S₂ _ hdim
  refine ⟨GibbsDepth.embed R M, S₂, embed_mem_unitary_iff.mpr hM, supportedOn_embed R M,
    fun φ hφ T A hA hT => hS₂ _ (hS₁ φ fun i => ?_) T A hA hT, fun ψ hψ => (hψ.embed M).mono ?_⟩
  · -- the slices of the input
    refine Submodule.mem_span_singleton.mpr ⟨slice R φ i (R.restrict w), funext fun u => ?_⟩
    rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [h]
    · by_contra hne
      refine h ?_
      have := agreeOn_iff_restrict.mp (hφ _ (Ne.symm hne))
      rwa [Function.restrict_updateFinset] at this
  · rintro _ ⟨v, hv, rfl⟩
    exact fun u hu => (mem_filter_univ u).mp (hMS v hv u hu)

end Cell

/-- A product of operators on disjoint regions acts on the slices along one region through its own
factor. -/
theorem slices_parallel {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {l : List ι}
    {D : ι → Finset V} {U : ι → Op V q} (hd : l.Pairwise fun r r' => Disjoint (D r) (D r'))
    (hU : ∀ r ∈ l, SupportedOn (D r) (U r)) {r : ι} (hr : r ∈ l)
    {S S' : Submodule ℂ ((D r → Fin q) → ℂ)}
    (h : ∀ ψ, Slices (D r) S ψ → Slices (D r) S' (U r *ᵥ ψ)) {ψ : Word V q → ℂ}
    (hψ : Slices (D r) S ψ) : Slices (D r) S' ((l.map U).prod *ᵥ ψ) := by
  induction l with
  | nil => exact absurd hr List.not_mem_nil
  | cons r₀ l ih =>
    rw [List.pairwise_cons] at hd
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec]
    have hU' (r' : ι) (hr' : r' ∈ l) := hU r' (List.mem_cons_of_mem _ hr')
    rcases List.mem_cons.mp hr with rfl | hr
    · refine h _ (hψ.off (SupportedOn.list_prod fun A hA => ?_))
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hA
      exact (hU' r' hr').compl_of_disjoint (hd.1 r' hr').symm
    · exact (ih hd.2 hU' hr).off ((hU r₀ List.mem_cons_self).compl_of_disjoint (hd.1 r hr))

/-- Blank letters can be moved to prescribed sites of the box. -/
theorem exists_prescribed {L q : ℕ} [NeZero L] [NeZero q] {a b : ZMod L} {N d : ℕ} (hN : N ≤ L)
    {U : Op (Site L) q} (hU : DepthOn (box a b N N) d U) {Y Y' : Finset (Site L)}
    (hY : Y ⊆ box a b N N) (hY' : Y' ⊆ box a b N N) (h : #Y' ≤ #Y) :
    ∃ U' : Op (Site L) q, DepthOn (box a b N N) (d + 4 * N) U' ∧ ∀ ψ : Word (Site L) q → ℂ,
      (∀ v, (U *ᵥ ψ) v ≠ 0 → ∀ y ∈ Y, v y = 0) → ∀ v, (U' *ᵥ ψ) v ≠ 0 → ∀ y ∈ Y', v y = 0 := by
  obtain ⟨g⟩ : Nonempty (Y' ↪ Y) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_coe, Fintype.card_coe])
  obtain ⟨π, hπ, hoff⟩ := exists_perm (Λ := box a b N N) (u := fun y : Y' => (g y : Site L))
    (v := fun y => (y : Site L)) (Subtype.val_injective.comp g.injective) Subtype.val_injective
    (fun y => hY (g y).2) fun y => hY' y.2
  refine ⟨permOp π * U, ((depthOn_permOp_box hN hN hoff).mul hU).mono_depth (by omega),
    fun ψ hψ v hv y hy => ?_⟩
  rw [← mulVec_mulVec, permOp_mulVec] at hv
  have := hψ _ hv (g ⟨y, hy⟩) (g ⟨y, hy⟩).2
  rwa [Function.comp_apply, hπ ⟨y, hy⟩] at this

end BlankSites

open BlankSites

/-! ### The two lemmas -/

/-- **Lemma 40 (blank sites from low Hamming weight).** There are `α, κ > 0` and for every `q` a constant
`C` such that on every box of side `N` a circuit `U` of depth `C N` inside the box makes at least `κ N²`
fixed letters zero on every basis word with at most `α N²` nonzero letters in the box, whatever its
letters outside. The same holds for every vector in the span of these words. -/
theorem blank_sites : ∃ α κ : ℝ, 0 < α ∧ 0 < κ ∧ ∀ (q : ℕ) [NeZero q], ∃ C : ℕ,
    ∀ (L : ℕ) [NeZero L] (a b : ZMod L) (N : ℕ), N ≤ L →
      ∃ (U : Op (Site L) q) (Y : Finset (Site L)), DepthOn (box a b N N) (C * N) U ∧
        Y ⊆ box a b N N ∧ κ * (N : ℝ) ^ 2 ≤ #Y ∧
        ∀ ψ : Word (Site L) q → ℂ,
          (∀ w, ψ w ≠ 0 → (#{x ∈ box a b N N | w x ≠ 0} : ℝ) ≤ α * (N : ℝ) ^ 2) →
          ∀ v, (U *ᵥ ψ) v ≠ 0 → ∀ y ∈ Y, v y = 0 := by
  obtain ⟨α, κ, hα, hκ, h⟩ := BlankSites.exists_hasCode
  refine ⟨α / 2, κ, by positivity, hκ, fun q _ => ?_⟩
  obtain ⟨C, hC⟩ := h q
  refine ⟨C, fun L _ a b N hN => ?_⟩
  obtain ⟨E, Y, hY, hYc, hd, hE⟩ := hC L a b N hN
  refine ⟨BlankSites.wordOp E, Y, hd, hY, hYc, fun ψ hψ v hv y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := BlankSites.wordOp_mulVec_ne_zero hv
  refine hE w ((hψ w hw).trans_lt ?_) y hy
  have hN0 : 0 < N := by
    obtain ⟨i, hi, -⟩ := mem_box.mp (hY hy)
    omega
  have : (0 : ℝ) < α * (N : ℝ) ^ 2 := by positivity
  linarith

/-- Lemma 40 with prescribed sites: the circuit clears any given set of at most `κ N²` sites. -/
theorem blank_sites_prescribed : ∃ α κ : ℝ, 0 < α ∧ 0 < κ ∧ ∀ (q : ℕ) [NeZero q], ∃ C : ℕ,
    ∀ (L : ℕ) [NeZero L] (a b : ZMod L) (N : ℕ), N ≤ L →
      ∀ Y ⊆ box a b N N, (#Y : ℝ) ≤ κ * (N : ℝ) ^ 2 →
        ∃ U : Op (Site L) q, DepthOn (box a b N N) (C * N) U ∧
          ∀ ψ : Word (Site L) q → ℂ,
            (∀ w, ψ w ≠ 0 → (#{x ∈ box a b N N | w x ≠ 0} : ℝ) ≤ α * (N : ℝ) ^ 2) →
            ∀ v, (U *ᵥ ψ) v ≠ 0 → ∀ y ∈ Y, v y = 0 := by
  obtain ⟨α, κ, hα, hκ, h⟩ := blank_sites
  refine ⟨α, κ, hα, hκ, fun q _ => ?_⟩
  obtain ⟨C, hC⟩ := h q
  refine ⟨C + 4, fun L _ a b N hN Y hY hYc => ?_⟩
  obtain ⟨U, Y₀, hU, hY₀, hY₀c, hψ⟩ := hC L a b N hN
  obtain ⟨U', hU', h'⟩ := BlankSites.exists_prescribed hN hU hY₀ hY (by exact_mod_cast hYc.trans hY₀c)
  exact ⟨U', hU'.mono_depth (by rw [add_mul]), fun ψ hw => h' ψ (hψ ψ hw)⟩

/-- **Lemma 41 (exact workspace for a short preparation).** There are `κ, c > 0` and for every `q` a
constant `C` with the following property. Let `ls` be layers of invertible gates with total diameter at
most `D`, and fix the letters `w` on a box of side `N ≥ C (1 + D)`. Then a circuit `U` inside the box of
depth `C^{(1+D)²} + C N` makes at least `κ N²` fixed letters of the box zero in every vector `U O G φ`. Here
`G` is the product of the gates, `φ` has the letters `w` in the box and is arbitrary outside, and `O` is a
finite sum of operators, each of which acts on at most `c N²` sites of the box and on any sites outside. -/
theorem short_preparation_workspace : ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∀ (q : ℕ) [NeZero q], ∃ C : ℕ,
    ∀ (L : ℕ) [NeZero L] (a b : ZMod L) (N D : ℕ), N ≤ L → C * (1 + D) ≤ N →
      ∀ ls : List (List (Gate (Site L) q)), TotalDiamLE Gate.supp ls D → ∀ w : Word (Site L) q,
        ∃ (U : Op (Site L) q) (Y : Finset (Site L)),
          DepthOn (box a b N N) (C ^ (1 + D) ^ 2 + C * N) U ∧
          Y ⊆ box a b N N ∧ κ * (N : ℝ) ^ 2 ≤ #Y ∧
          ∀ (φ : Word (Site L) q → ℂ) (O : Op (Site L) q),
            (∀ v, φ v ≠ 0 → AgreeOn (box a b N N) v w) →
            O ∈ Submodule.span ℂ {A : Op (Site L) q | ∃ T ⊆ box a b N N,
              (#T : ℝ) ≤ c * (N : ℝ) ^ 2 ∧ SupportedOn ((box a b N N)ᶜ ∪ T) A} →
            ∀ v, (U *ᵥ (O *ᵥ (gprod ls.flatten *ᵥ φ))) v ≠ 0 → ∀ y ∈ Y, v y = 0 := by
  classical
  obtain ⟨α, κ, hα, hκ, h40⟩ := blank_sites
  refine ⟨min (κ / 64) 1, α / 2048, by positivity, by positivity, fun q _ => ?_⟩
  obtain ⟨C₀, hC₀⟩ := h40 q
  rcases Nat.lt_or_ge q 2 with hq | hq
  · -- for `q = 1` every letter is zero
    have hq1 : q = 1 := by
      have := NeZero.pos q
      omega
    subst hq1
    refine ⟨1, fun L _ a b N D hN _ ls _ w => ⟨1, box a b N N, .one _ _, subset_rfl, ?_,
      fun _ _ _ _ v _ y _ => Subsingleton.elim _ _⟩⟩
    rw [card_box hN hN]
    push_cast
    nlinarith [min_le_right (κ / 64) 1, sq_nonneg (N : ℝ)]
  obtain ⟨m, hm⟩ : ∃ m, m = 4096 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = (144 * q ^ 2) ^ m := ⟨_, rfl⟩
  have hK1 : 64 ≤ K := by
    have h1 : 144 ≤ 144 * q ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    calc 64 ≤ 144 * q ^ 2 := by omega
      _ ≤ K := hK ▸ Nat.le_self_pow (by omega) _
  refine ⟨K + (C₀ + 4), fun L _ a b N D hN hND ls hls w => ?_⟩
  -- the cells
  obtain ⟨t, ht⟩ : ∃ t, t = 64 * (1 + D) ^ 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 64 * (1 + D) := ⟨_, rfl⟩
  have hss : s * s = 64 * t := by rw [hs, ht]; ring
  have ht0 : 0 < t := by rw [ht]; positivity
  have hs0 : 0 < s := by omega
  have hsN : s ≤ N := by
    refine le_trans ?_ hND
    rw [hs]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨M, hM⟩ : ∃ M, M = N / s := ⟨_, rfl⟩
  have hMN : M * s ≤ N := hM ▸ Nat.div_mul_le_self N s
  have hML : M * s ≤ L := hMN.trans hN
  have hM1 : 1 ≤ M := hM ▸ (Nat.one_le_div_iff hs0).mpr hsN
  have hNM : N ≤ 2 * (M * s) := by
    have h1 : N < (M + 1) * s := by
      rw [hM]
      have := Nat.lt_div_mul_add hs0 (a := N)
      rw [add_mul, one_mul]
      exact this
    have h2 : 1 * s ≤ M * s := Nat.mul_le_mul_right s hM1
    rw [add_mul] at h1
    omega
  have hRc (r : Fin M × Fin M) : #(cell a b s r) = 64 * t := (card_cell hML r).trans hss
  have hBex (r : Fin M × Fin M) : ∃ B ⊆ cell a b s r, #B = 32 * t :=
    exists_subset_card_eq (by rw [hRc]; omega)
  choose B hBR hBc using hBex
  have hcross (r : Fin M × Fin M) : crossing (cell a b s r) ls.flatten ≤ 4 * t := by
    refine (crossing_flatten_le hls).trans ?_
    rw [hs, ht]
    nlinarith
  choose U S hUu hUs hUS hUB using fun r => exists_cell_unitary hq (hRc r) (hBR r) (hBc r) (hcross r) w
  let W : Op (Site L) q := ((univ : Finset (Fin M × Fin M)).toList.map U).prod
  have hWdepth : DepthOn (box a b N N) (K ^ (1 + D) ^ 2) W := by
    have h1 := DepthOn.parallel (Λ := box a b N N) (d := (144 * q ^ 2) ^ (s * s))
      (l := (univ : Finset (Fin M × Fin M)).toList.map fun r => (cell a b s r, U r))
      (List.pairwise_map.mpr (cells_pairwise hML)) (fun g hg => ?_) fun g hg => ?_
    · rw [List.map_map] at h1
      refine h1.mono_depth (le_of_eq ?_)
      rw [hK, ← pow_mul, hss, ht, hm]
      congr 1
      ring
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hg
      exact cell_subset hMN r
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hg
      have hsL := side_le hML r
      exact depthOn_of_supportedOn_box hsL hsL hs0 hs0 (hUu r) (hUs r)
  -- the blank letters of all cells
  let G : Finset (Site L) := univ.biUnion B
  have hGc : #G = M * M * (32 * t) := by
    rw [card_biUnion fun r _ r' _ hr => disjoint_of_subset_left (hBR r) (disjoint_of_subset_right (hBR r')
      (cell_disjoint hML hr)), sum_congr rfl fun r _ => hBc r, sum_const, card_univ, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul]
  have hGΛ : G ⊆ box a b N N := biUnion_subset.mpr fun r _ => (hBR r).trans (cell_subset hMN r)
  -- a smaller box receives some of them
  obtain ⟨N', hN'⟩ : ∃ N', N' = N / 4 := ⟨_, rfl⟩
  have hN'N : N' ≤ N := by omega
  have hNN' : N ≤ 8 * N' := by
    have : 64 ≤ N := by
      refine le_trans ?_ hsN
      omega
    omega
  have hbox' : box a b N' N' ⊆ box a b N N := fun x hx => by
    obtain ⟨i, hi, j, hj, h⟩ := mem_box.mp hx
    exact mem_box.mpr ⟨i, by omega, j, by omega, h⟩
  obtain ⟨g⟩ : Nonempty (box a b N' N' ↪ G) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_coe, Fintype.card_coe, card_box (by omega) (by omega), hGc]
    have h1 : 4 * N' ≤ 2 * (M * s) := by omega
    have h2 := Nat.mul_le_mul h1 h1
    have h3 : 2 * (M * s) * (2 * (M * s)) = 4 * (M * M * (64 * t)) := by rw [← hss]; ring
    nlinarith
  obtain ⟨π, hπ, hoff⟩ := exists_perm (Λ := box a b N N) (u := fun x : box a b N' N' => (g x : Site L))
    (v := fun x => (x : Site L)) (Subtype.val_injective.comp g.injective) Subtype.val_injective
    (fun x => hGΛ (g x).2) fun x => hbox' x.2
  have hπ' (x : Site L) (hx : x ∈ box a b N' N') : π⁻¹ x ∈ G := by
    have : π⁻¹ x = g ⟨x, hx⟩ := by rw [Equiv.Perm.inv_eq_iff_eq, hπ]
    rw [this]
    exact (g ⟨x, hx⟩).2
  obtain ⟨U₀, Y, hU₀, hY, hYc, hblank⟩ := hC₀ L a b N' (hN'N.trans hN)
  have hNr : (N : ℝ) ≤ 8 * N' := by exact_mod_cast hNN'
  have hNr2 : (N : ℝ) ^ 2 ≤ 64 * (N' : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg N) hNr 2
    linarith
  refine ⟨U₀ * (permOp π * W), Y, ?_, hY.trans hbox', ?_, fun φ O hφ hO v hv => ?_⟩
  · refine ((hU₀.mono_region hbox').mul ((depthOn_permOp_box hN hN hoff).mul hWdepth)).mono_depth ?_
    have h1 : K ^ (1 + D) ^ 2 ≤ (K + (C₀ + 4)) ^ (1 + D) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
    have h2 : C₀ * N' ≤ C₀ * N := Nat.mul_le_mul_left _ hN'N
    have h3 : (K + (C₀ + 4)) * N = K * N + (C₀ * N + 4 * N) := by ring
    omega
  · refine le_trans ?_ hYc
    calc min (κ / 64) 1 * (N : ℝ) ^ 2 ≤ κ / 64 * (64 * (N' : ℝ) ^ 2) :=
          mul_le_mul (min_le_left _ _) hNr2 (sq_nonneg _) (by positivity)
      _ = κ * (N' : ℝ) ^ 2 := by ring
  · -- reduce to one term of the sum
    set ψ₀ := gprod ls.flatten *ᵥ φ with hψ₀
    suffices key : ∀ A : Op (Site L) q, (∃ T ⊆ box a b N N, (#T : ℝ) ≤ α / 2048 * (N : ℝ) ^ 2 ∧
        SupportedOn ((box a b N N)ᶜ ∪ T) A) →
        ∀ v, ((U₀ * (permOp π * W)) *ᵥ (A *ᵥ ψ₀)) v ≠ 0 → ∀ y ∈ Y, v y = 0 by
      revert v
      refine Submodule.span_induction (p := fun O _ => ∀ v, ((U₀ * (permOp π * W)) *ᵥ (O *ᵥ ψ₀)) v ≠ 0 →
        ∀ y ∈ Y, v y = 0) (fun A hA => key A hA) (fun v hv => ?_) (fun A A' _ _ hA hA' v hv => ?_)
        (fun z A _ hA v hv => ?_) hO
      · rw [zero_mulVec, mulVec_zero] at hv
        exact absurd rfl hv
      · rw [add_mulVec, mulVec_add, Pi.add_apply] at hv
        by_cases h0 : ((U₀ * (permOp π * W)) *ᵥ (A *ᵥ ψ₀)) v = 0
        · refine hA' v fun h' => hv ?_
          rw [h0, h', add_zero]
        · exact hA v h0
      · rw [smul_mulVec, mulVec_smul, Pi.smul_apply] at hv
        exact hA v fun h' => hv (by rw [h', smul_zero])
    rintro A ⟨T, hT, hTc, hA⟩ v hv
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hv
    refine hblank _ (fun v₁ hv₁ => ?_) v hv
    rw [permOp_eq_wordOp] at hv₁
    obtain ⟨v₀, hv₀, rfl⟩ := wordOp_mulVec_ne_zero hv₁
    -- cells with few sites of `T` have blank letters
    have hgood (r : Fin M × Fin M) (hr : #(T ∩ cell a b s r) ≤ t) : ∀ x ∈ B r, v₀ x = 0 := by
      have h1 : Slices (cell a b s r) (S r) (A *ᵥ ψ₀) :=
        hUS r φ (fun v h x hx => hφ v h x (cell_subset hMN r hx)) T A
          (hA.mono (union_subset_union_left (compl_subset_compl.mpr (cell_subset hMN r)))) hr
      have h2 := slices_parallel (cells_pairwise hML) (fun r _ => hUs r) (mem_toList.mpr (mem_univ r))
        (hUB r) h1
      exact h2.blank_apply (hBR r) hv₀
    -- there are few other cells
    let bad : Finset (Fin M × Fin M) := {r | t < #(T ∩ cell a b s r)}
    have hbad : #bad * t ≤ #T := by
      calc #bad * t ≤ ∑ r ∈ bad, #(T ∩ cell a b s r) := by
            rw [← smul_eq_mul]
            exact card_nsmul_le_sum _ _ _ fun r hr => ((mem_filter_univ r).mp hr).le
        _ = #(bad.biUnion fun r => T ∩ cell a b s r) := (card_biUnion fun r _ r' _ hr =>
            disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right
              (cell_disjoint hML hr))).symm
        _ ≤ #T := card_le_card (biUnion_subset.mpr fun r _ => inter_subset_left)
    have hweight : #{x ∈ box a b N' N' | siteMap π v₀ x ≠ 0} ≤ #bad * (32 * t) := by
      calc #{x ∈ box a b N' N' | siteMap π v₀ x ≠ 0} ≤ #(bad.biUnion B) := by
            refine card_le_card_of_injOn (fun x => π⁻¹ x) (fun x hx => ?_) (π⁻¹).injective.injOn
            obtain ⟨hx, hx'⟩ := mem_filter.mp hx
            obtain ⟨r, -, hr⟩ := mem_biUnion.mp (hπ' x hx)
            refine mem_biUnion.mpr ⟨r, (mem_filter_univ r).mpr ?_, hr⟩
            by_contra h
            exact hx' (hgood r (not_lt.mp h) _ hr)
        _ ≤ ∑ r ∈ bad, #(B r) := card_biUnion_le
        _ = #bad * (32 * t) := by rw [sum_congr rfl fun r _ => hBc r, sum_const, smul_eq_mul]
    have h1 : (#{x ∈ box a b N' N' | siteMap π v₀ x ≠ 0} : ℝ) ≤ 32 * #T := by
      have : #{x ∈ box a b N' N' | siteMap π v₀ x ≠ 0} ≤ 32 * #T := by nlinarith
      exact_mod_cast this
    calc (#{x ∈ box a b N' N' | siteMap π v₀ x ≠ 0} : ℝ) ≤ 32 * #T := h1
      _ ≤ 32 * (α / 2048 * (64 * (N' : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (hTc.trans ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left hNr2 (by positivity)
      _ = α * (N' : ℝ) ^ 2 := by ring

/-- Lemma 41 with prescribed sites: the circuit clears any given set of at most `κ N²` sites. -/
theorem short_preparation_workspace_prescribed : ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∀ (q : ℕ) [NeZero q],
    ∃ C : ℕ, ∀ (L : ℕ) [NeZero L] (a b : ZMod L) (N D : ℕ), N ≤ L → C * (1 + D) ≤ N →
      ∀ ls : List (List (Gate (Site L) q)), TotalDiamLE Gate.supp ls D → ∀ w : Word (Site L) q,
        ∀ Y ⊆ box a b N N, (#Y : ℝ) ≤ κ * (N : ℝ) ^ 2 →
          ∃ U : Op (Site L) q, DepthOn (box a b N N) (C ^ (1 + D) ^ 2 + C * N) U ∧
            ∀ (φ : Word (Site L) q → ℂ) (O : Op (Site L) q),
              (∀ v, φ v ≠ 0 → AgreeOn (box a b N N) v w) →
              O ∈ Submodule.span ℂ {A : Op (Site L) q | ∃ T ⊆ box a b N N,
                (#T : ℝ) ≤ c * (N : ℝ) ^ 2 ∧ SupportedOn ((box a b N N)ᶜ ∪ T) A} →
              ∀ v, (U *ᵥ (O *ᵥ (gprod ls.flatten *ᵥ φ))) v ≠ 0 → ∀ y ∈ Y, v y = 0 := by
  obtain ⟨κ, c, hκ, hc, h⟩ := short_preparation_workspace
  refine ⟨κ, c, hκ, hc, fun q _ => ?_⟩
  obtain ⟨C, hC⟩ := h q
  refine ⟨C + 4, fun L _ a b N D hN hND ls hls w Y hY hYc => ?_⟩
  obtain ⟨U, Y₀, hU, hY₀, hY₀c, hψ⟩ := hC L a b N D hN
    ((Nat.mul_le_mul_right _ (Nat.le_add_right C 4)).trans hND) ls hls w
  obtain ⟨U', hU', h'⟩ := BlankSites.exists_prescribed hN hU hY₀ hY (by exact_mod_cast hYc.trans hY₀c)
  refine ⟨U', hU'.mono_depth ?_, fun φ O hφ hO => h' _ (hψ φ O hφ hO)⟩
  have h1 : C ^ (1 + D) ^ 2 ≤ (C + 4) ^ (1 + D) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  rw [add_mul C 4 N]
  omega

/-- Lemma 41 with the depth in the form of the paper, `exp(C (1 + D)²) + C N`. -/
theorem short_preparation_workspace_exp : ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∀ (q : ℕ) [NeZero q], ∃ C : ℕ,
    ∀ (L : ℕ) [NeZero L] (a b : ZMod L) (N D : ℕ), N ≤ L → C * (1 + D) ≤ N →
      ∀ ls : List (List (Gate (Site L) q)), TotalDiamLE Gate.supp ls D → ∀ w : Word (Site L) q,
        ∃ (U : Op (Site L) q) (Y : Finset (Site L)),
          DepthOn (box a b N N) (⌈Real.exp (C * (1 + D) ^ 2)⌉₊ + C * N) U ∧
          Y ⊆ box a b N N ∧ κ * (N : ℝ) ^ 2 ≤ #Y ∧
          ∀ (φ : Word (Site L) q → ℂ) (O : Op (Site L) q),
            (∀ v, φ v ≠ 0 → AgreeOn (box a b N N) v w) →
            O ∈ Submodule.span ℂ {A : Op (Site L) q | ∃ T ⊆ box a b N N,
              (#T : ℝ) ≤ c * (N : ℝ) ^ 2 ∧ SupportedOn ((box a b N N)ᶜ ∪ T) A} →
            ∀ v, (U *ᵥ (O *ᵥ (gprod ls.flatten *ᵥ φ))) v ≠ 0 → ∀ y ∈ Y, v y = 0 := by
  obtain ⟨κ, c, hκ, hc, h⟩ := short_preparation_workspace
  refine ⟨κ, c, hκ, hc, fun q _ => ?_⟩
  obtain ⟨C, hC⟩ := h q
  refine ⟨C, fun L _ a b N D hN hND ls hls w => ?_⟩
  obtain ⟨U, Y, hU, hY, hYc, hψ⟩ := hC L a b N D hN hND ls hls w
  refine ⟨U, Y, hU.mono_depth (Nat.add_le_add_right ?_ _), hY, hYc, hψ⟩
  have h1 : ((C ^ (1 + D) ^ 2 : ℕ) : ℝ) ≤ Real.exp (C * (1 + D) ^ 2) := by
    have e : Real.exp (C * (1 + D) ^ 2) = Real.exp C ^ (1 + D) ^ 2 := by
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [e]
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg C) (by linarith [Real.add_one_le_exp (C : ℝ)]) _
  exact_mod_cast h1.trans (Nat.le_ceil _)

end GibbsDepth
