import GibbsDepth.Circuits
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Nat.Count

/-!
# Fixed permutations of the sites

`permOp π` moves the letter at `x` to the site `π x`. On basis words
`permOp π |w⟩ = |w ∘ π⁻¹⟩`, so its entry at `(w, w')` is one if `w' = w ∘ π` and zero
otherwise. With this convention `permOp (π * σ) = permOp π * permOp σ`, and conjugation by
`permOp π` moves the support of an operator from `Z` to `π(Z)`.

`depthOn_permOp_box` routes an arbitrary permutation of an `n₁ × n₂` box of sites in depth
`2 (n₁ + n₂)` inside the box, as in Section 21.1. The proof has three phases, rows, columns
and rows. The intermediate columns come from an edge coloring of a regular bipartite
multigraph, by repeated use of Hall's theorem. Each line is sorted by odd-even
transpositions, in at most as many layers as the line has sites.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-! ### Permutation operators -/

section PermOp
variable {V : Type*} [Fintype V] {q : ℕ}

/-- The operator that moves the letter at `x` to the site `π x`, for all `x` at once. -/
def permOp (π : Equiv.Perm V) : Op V q := fun w w' => if w ∘ π = w' then 1 else 0

theorem permOp_apply (π : Equiv.Perm V) (w w' : Word V q) :
    permOp π w w' = if w ∘ π = w' then 1 else 0 := rfl

@[simp] theorem permOp_one : permOp (1 : Equiv.Perm V) = (1 : Op V q) := by
  ext w w'
  rw [permOp_apply, one_apply]
  rfl

theorem permOp_conjTranspose (π : Equiv.Perm V) : (permOp π : Op V q)ᴴ = permOp π⁻¹ := by
  ext w w'
  rw [conjTranspose_apply, permOp_apply, permOp_apply, apply_ite star, star_one, star_zero]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro rfl; funext x; simp
  · rintro rfl; funext x; simp

variable [DecidableEq V]

theorem permOp_mul_apply (π : Equiv.Perm V) (A : Op V q) (w w' : Word V q) :
    (permOp π * A : Op V q) w w' = A (w ∘ π) w' := by
  simp [mul_apply, permOp_apply]

theorem permOp_mul (π σ : Equiv.Perm V) :
    (permOp (π * σ) : Op V q) = permOp π * permOp σ := by
  ext w w'
  rw [permOp_mul_apply]
  rfl

theorem permOp_list_prod (l : List (Equiv.Perm V)) :
    (permOp l.prod : Op V q) = (l.map permOp).prod := by
  induction l with
  | nil => simp
  | cons π l ih => rw [List.prod_cons, permOp_mul, ih, List.map_cons, List.prod_cons]

theorem permOp_unitary (π : Equiv.Perm V) : (permOp π : Op V q) ∈ unitary (Op V q) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, permOp_conjTranspose, ← permOp_mul, ← permOp_mul]
  simp

theorem permOp_mulVec (π : Equiv.Perm V) (v : Word V q → ℂ) (w : Word V q) :
    (permOp π *ᵥ v) w = v (w ∘ π) := by
  simp [mulVec, dotProduct, permOp_apply]

/-- The action on basis words. -/
theorem permOp_mulVec_single (π : Equiv.Perm V) (w : Word V q) :
    (permOp π : Op V q) *ᵥ Pi.single w 1 = Pi.single (w ∘ π.symm) 1 := by
  funext w'
  rw [permOp_mulVec, Pi.single_apply, Pi.single_apply]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro rfl; funext x; simp
  · rintro rfl; funext x; simp

/-- Conjugation by a permutation of the sites relabels the basis words. -/
theorem permOp_conj_apply (π : Equiv.Perm V) (A : Op V q) (w w' : Word V q) :
    (permOp π * A * (permOp π)ᴴ : Op V q) w w' = A (w ∘ π) (w' ∘ π) := by
  rw [← conjTranspose_conjTranspose (permOp π * A), ← conjTranspose_mul, conjTranspose_apply,
    permOp_mul_apply, conjTranspose_apply, permOp_mul_apply, star_star]

/-- Conjugation by a permutation of the sites moves the support from `Z` to `π(Z)`. -/
theorem permOp_conj_supportedOn {Z : Finset V} {A : Op V q} (h : SupportedOn Z A)
    (π : Equiv.Perm V) :
    SupportedOn (Z.map π.toEmbedding) (permOp π * A * (permOp π)ᴴ) where
  zero i j hij := by
    rw [permOp_conj_apply]
    refine h.zero _ _ fun e => hij fun x hx => ?_
    have := e (π.symm x) fun hx' => hx (by simpa [mem_map_equiv] using hx')
    simpa using this
  same i j i' j' h₁ h₂ h₃ h₄ := by
    rw [permOp_conj_apply, permOp_conj_apply]
    exact h.same _ _ _ _ (fun x hx => h₁ _ (by simpa using hx))
      (fun x hx => h₂ _ (by simpa using hx)) (fun x hx => h₃ _ (by simpa using hx))
      fun x hx => h₄ _ (by simpa using hx)

theorem permOp_conj_wordState (π : Equiv.Perm V) (w : Word V q) :
    permOp π * wordState w * (permOp π)ᴴ = wordState (w ∘ π.symm) := by
  have h (v : Word V q) : w = v ∘ π ↔ w ∘ π.symm = v := by
    constructor
    · rintro rfl; funext x; simp
    · rintro rfl; funext x; simp
  ext i j
  rw [permOp_conj_apply, wordState, wordState, single_apply, single_apply]
  exact if_congr (and_congr (h i) (h j)) rfl rfl

/-- A permutation that fixes every site off `Z` gives an operator supported on `Z`. -/
theorem permOp_supportedOn {Z : Finset V} {π : Equiv.Perm V} (h : ∀ x, x ∉ Z → π x = x) :
    SupportedOn Z (permOp π : Op V q) where
  zero i j hij := by
    rw [permOp_apply, if_neg]
    rintro rfl
    exact hij fun x hx => by rw [Function.comp_apply, h x hx]
  same i j i' j' h₁ h₂ h₃ h₄ := by
    have hm (x : V) (hx : x ∈ Z) : π x ∈ Z := by
      by_contra hn
      exact hn (by rwa [π.injective (h _ hn)])
    rw [permOp_apply, permOp_apply]
    refine if_congr ⟨fun e => funext fun x => ?_, fun e => funext fun x => ?_⟩ rfl rfl
    · by_cases hx : x ∈ Z
      · rw [Function.comp_apply, ← h₃ _ (hm x hx), ← h₄ x hx, ← e, Function.comp_apply]
      · rw [Function.comp_apply, h x hx, h₂ x hx]
    · by_cases hx : x ∈ Z
      · rw [Function.comp_apply, h₃ _ (hm x hx), h₄ x hx, ← e, Function.comp_apply]
      · rw [Function.comp_apply, h x hx, h₁ x hx]

end PermOp

/-! ### One layer of swaps -/

section Swaps
variable {L q : ℕ} [NeZero L] {Λ : Finset (Site L)}

/-- An involution that moves each site by at most one step is a layer of disjoint swaps. -/
theorem isLayerOn_permOp {π : Equiv.Perm (Site L)} (hinv : ∀ x, π (π x) = x)
    (hstep : ∀ x, π x ≠ x → x ∈ Λ ∧ Site.dist x (π x) = 1) :
    IsLayerOn Λ (permOp π : Op (Site L) q) := by
  suffices ∃ gates : List (Finset (Site L) × Op (Site L) q),
      gates.Pairwise (fun g h => Disjoint g.1 h.1) ∧
      (∀ g ∈ gates, (∀ x ∈ g.1, π x ≠ x) ∧ Elementary g.1 ∧ SupportedOn g.1 g.2 ∧
        g.2 ∈ unitary (Op (Site L) q)) ∧ permOp π = (gates.map Prod.snd).prod by
    obtain ⟨gates, hp, hg, hU⟩ := this
    exact ⟨gates, hp, fun g hm => ⟨fun x hx => (hstep x ((hg g hm).1 x hx)).1, (hg g hm).2⟩, hU⟩
  induction hn : #{x | π x ≠ x} using Nat.strong_induction_on generalizing π with
  | h n ih =>
    by_cases h1 : ∀ x, π x = x
    · have : π = 1 := Equiv.ext h1
      exact ⟨[], List.Pairwise.nil, by simp, by simp [this]⟩
    push Not at h1
    obtain ⟨x, hx⟩ := h1
    let σ : Equiv.Perm (Site L) := Equiv.swap x (π x) * π
    have hσx : σ x = x := by simp [σ]
    have hσy : σ (π x) = π x := by simp [σ, hinv]
    have hσ (z : Site L) (h₁ : z ≠ x) (h₂ : z ≠ π x) : σ z = π z := by
      refine Equiv.swap_apply_of_ne_of_ne (fun e => h₂ ?_) fun e => h₁ (π.injective e)
      rw [← e, hinv]
    have hσm (z : Site L) (hz : σ z ≠ z) : z ≠ x ∧ z ≠ π x ∧ σ z = π z := by
      have h₁ : z ≠ x := fun e => hz (by rw [e, hσx])
      have h₂ : z ≠ π x := fun e => hz (by rw [e, hσy])
      exact ⟨h₁, h₂, hσ z h₁ h₂⟩
    have hlt : #{z | σ z ≠ z} < n := by
      rw [← hn]
      refine card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
      · rw [mem_filter_univ] at hz ⊢
        rwa [← (hσm z hz).2.2]
      · have := h ((mem_filter_univ _).mpr hx)
        rw [mem_filter_univ] at this
        exact this hσx
    have hσinv (z : Site L) : σ (σ z) = z := by
      by_cases hz : σ z = z
      · rw [hz, hz]
      · obtain ⟨h₁, h₂, h₃⟩ := hσm z hz
        rw [h₃, hσ _ (fun e => h₂ (by rw [← e, hinv])) (fun e => h₁ (π.injective e)), hinv]
    obtain ⟨gates, hp, hg, hU⟩ := ih _ hlt hσinv (fun z hz => by
      obtain ⟨_, _, h₃⟩ := hσm z hz
      rw [h₃] at hz ⊢
      exact hstep z hz) rfl
    refine ⟨({x, π x}, permOp (Equiv.swap x (π x))) :: gates, ?_, ?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨fun g hm => disjoint_left.mpr fun z hz hz' => ?_, hp⟩
      obtain ⟨h₁, h₂, -⟩ := hσm z ((hg g hm).1 z hz')
      rcases mem_insert.mp hz with e | e
      · exact h₁ e
      · exact h₂ (mem_singleton.mp e)
    · intro g hm
      rcases List.mem_cons.mp hm with rfl | hm
      · refine ⟨fun z hz => ?_, .inr ⟨x, π x, (hstep x hx).2, rfl⟩,
          permOp_supportedOn fun z hz => ?_, permOp_unitary _⟩
        · rcases mem_insert.mp hz with rfl | hz
          · exact hx
          · rw [mem_singleton.mp hz, hinv]; exact hx.symm
        · rw [mem_insert, mem_singleton, not_or] at hz
          exact Equiv.swap_apply_of_ne_of_ne hz.1 hz.2
      · obtain ⟨h₁, h₂⟩ := hg g hm
        refine ⟨fun z hz => ?_, h₂⟩
        obtain ⟨_, _, h₃⟩ := hσm z (h₁ z hz)
        rw [← h₃]
        exact h₁ z hz
    · rw [List.map_cons, List.prod_cons, ← hU, ← permOp_mul]
      simp [σ, ← mul_assoc]

/-- A product of such involutions is routed in as many layers as there are factors. -/
theorem depthOn_permOp_prod {l : List (Equiv.Perm (Site L))}
    (h : ∀ π ∈ l, IsLayerOn Λ (permOp π : Op (Site L) q)) :
    DepthOn Λ l.length (permOp l.prod : Op (Site L) q) := by
  refine ⟨l.map permOp, by simp, fun W hW => ?_, permOp_list_prod l⟩
  obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hW
  exact h π hπ

/-- The swap of two neighboring sites is one gate. -/
theorem depthOn_swap {x y : Site L} (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : Site.dist x y = 1) :
    DepthOn Λ 1 (permOp (Equiv.swap x y) : Op (Site L) q) := by
  refine .gate (.inr ⟨x, y, hxy, rfl⟩) ?_ (permOp_supportedOn fun z hz => ?_) (permOp_unitary _)
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hx
    · rwa [mem_singleton.mp hz]
  · rw [mem_insert, mem_singleton, not_or] at hz
    exact Equiv.swap_apply_of_ne_of_ne hz.1 hz.2

end Swaps

/-! ### Odd-even transposition sort on a line -/

namespace Route

section Line

/-- Layer `t` compares the entries at `i` and `i + 1` for `i ≡ t` modulo two, and swaps them if
they are out of order. This is the position to which the entry at `i` moves. -/
def move (t : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i % 2 = t % 2 then (if a (i + 1) < a i then i + 1 else i)
  else (if a i < a (i - 1) then i - 1 else i)

variable {t k m n i : ℕ} {a : ℕ → ℕ}

theorem move_first (h : i % 2 = t % 2) : move t a i = if a (i + 1) < a i then i + 1 else i :=
  if_pos h

theorem move_second (h : i % 2 = t % 2) :
    move t a (i + 1) = if a (i + 1) < a i then i else i + 1 := by
  rw [move, if_neg (by omega), Nat.add_sub_cancel]

theorem move_zero (h : 0 % 2 ≠ t % 2) : move t a 0 = 0 := by
  rw [move, if_neg h]; simp

theorem move_cases (t i : ℕ) :
    i % 2 = t % 2 ∨ (i = 0 ∧ 0 % 2 ≠ t % 2) ∨ ∃ j, i = j + 1 ∧ j % 2 = t % 2 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · omega
  · by_cases h : i % 2 = t % 2
    · exact .inl h
    · exact .inr (.inr ⟨i - 1, by omega, by omega⟩)

theorem move_move (t : ℕ) (a : ℕ → ℕ) : Function.Involutive (move t a) := by
  intro i
  rcases move_cases t i with h | ⟨rfl, h⟩ | ⟨j, rfl, h⟩
  · rw [move_first h]
    split_ifs with h'
    · rw [move_second h, if_pos h']
    · rw [move_first h, if_neg h']
  · rw [move_zero h, move_zero h]
  · rw [move_second h]
    split_ifs with h'
    · rw [move_first h, if_pos h']
    · rw [move_second h, if_neg h']

theorem move_near (t : ℕ) (a : ℕ → ℕ) (i : ℕ) : move t a i ≤ i + 1 ∧ i ≤ move t a i + 1 := by
  unfold move
  split_ifs <;> omega

/-- The number of the first `m` entries that are smaller than `k`. -/
def low (a : ℕ → ℕ) (k m : ℕ) : ℕ := Nat.count (fun i => a i < k) m

theorem low_succ : low a k (m + 1) = low a k m + if a m < k then 1 else 0 := Nat.count_succ _ _

/-- A layer does not change the count at the ends of its pairs. -/
theorem low_even (h : m % 2 = t % 2) : low (a ∘ move t a) k m = low a k m := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one =>
    rw [low_succ, low_succ, Function.comp_apply, move_zero (by omega)]
    rfl
  | more m ih _ =>
    have hm : m % 2 = t % 2 := by omega
    rw [low_succ, low_succ, low_succ, low_succ, ih hm, Function.comp_apply, Function.comp_apply,
      move_first hm, move_second hm]
    split_ifs <;> omega

/-- In the middle of a pair the smaller entry comes first. -/
theorem low_odd (h : m % 2 = t % 2) :
    low (a ∘ move t a) k (m + 1) = min (low a k m + 1) (low a k (m + 2)) := by
  rw [low_succ, low_even h, low_succ, low_succ, Function.comp_apply, move_first h]
  split_ifs <;> omega

/-- The entries after `t` layers. -/
def state (σ : Equiv.Perm ℕ) : ℕ → Equiv.Perm ℕ
  | 0 => σ
  | t + 1 => state σ t * (move_move t (state σ t)).toPerm

variable {σ : Equiv.Perm ℕ}

theorem state_succ (t : ℕ) : ⇑(state σ (t + 1)) = state σ t ∘ move t (state σ t) := rfl

theorem fixed_lt (hσ : ∀ i, n ≤ i → σ i = i) (hi : i < n) : σ i < n := by
  by_contra h
  have := σ.injective (hσ (σ i) (by omega))
  omega

theorem move_fixed (hσ : ∀ i, n ≤ i → σ i = i) (t : ℕ) (hi : n ≤ i) : move t σ i = i := by
  unfold move
  rw [hσ i hi, hσ (i + 1) (by omega), if_neg (show ¬ i + 1 < i by omega)]
  have : ¬ i < σ (i - 1) := by
    rcases Nat.lt_or_ge (i - 1) n with h | h
    · have := fixed_lt hσ h
      omega
    · rw [hσ _ h]; omega
  rw [if_neg this, ite_self]

theorem state_fixed (hσ : ∀ i, n ≤ i → σ i = i) (t : ℕ) : ∀ i, n ≤ i → state σ t i = i := by
  induction t with
  | zero => exact hσ
  | succ t ih =>
    intro i hi
    rw [state_succ, Function.comp_apply, move_fixed ih t hi, ih i hi]

/-- Before the sort at most `n - k` of the first `m ≤ n` entries are `k` or larger. -/
theorem low_start (hσ : ∀ i, n ≤ i → σ i = i) (k m : ℕ) :
    m ≤ low σ k m + (max m n - k) := by
  have h₁ : #{i ∈ range m | σ i < k} + #{i ∈ range m | ¬ σ i < k} = m := by
    rw [card_filter_add_card_filter_not, card_range]
  have h₂ : #{i ∈ range m | ¬ σ i < k} ≤ #(Ico k (max m n)) := by
    refine card_le_card_of_injOn σ (fun i hi => ?_) σ.injective.injOn
    rw [mem_coe, mem_filter, mem_range] at hi
    rw [mem_coe, mem_Ico]
    refine ⟨by omega, ?_⟩
    rcases Nat.lt_or_ge i n with h | h
    · have := fixed_lt hσ h
      omega
    · rw [hσ i h]; omega
  rw [Nat.card_Ico] at h₂
  rw [low, Nat.count_eq_card_filter_range]
  omega

/-- After `t` layers many of the first `m` entries are smaller than `k`. The number `M` is odd
and equals `n - k` or `n - k + 1`. -/
theorem low_state (hσ : ∀ i, n ≤ i → σ i = i) {M : ℕ} (hM : M % 2 = 1) (h₁ : n - k ≤ M)
    (t : ℕ) (m : ℕ) : min (min m k) ((m + t + 1 - M) / 2) ≤ low (state σ t) k m := by
  induction t generalizing m with
  | zero =>
    have := low_start hσ k m
    rw [state]
    omega
  | succ t ih =>
    rw [state_succ]
    rcases move_cases t m with h | ⟨rfl, h⟩ | ⟨j, rfl, h⟩
    · rw [low_even h]
      have := ih m
      omega
    · simp
    · rw [low_odd h]
      have := ih j
      have := ih (j + 2)
      omega

theorem low_full (h : m ≤ low a k m) (hi : i < m) : a i < k := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hle : low a k m ≤ m := Nat.count_le _
    rw [low_succ] at h
    split_ifs at h with h'
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih (by omega) hi
      · exact h'
    · omega

/-- `n` layers sort `n` entries. -/
theorem state_sorted (hσ : ∀ i, n ≤ i → σ i = i) : state σ n = 1 := by
  have hle (i : ℕ) : state σ n i ≤ i := by
    rcases Nat.lt_or_ge i n with hi | hi
    · obtain ⟨M, hM, h₁, h₂⟩ : ∃ M, M % 2 = 1 ∧ n - (i + 1) ≤ M ∧ M ≤ n - (i + 1) + 1 := by
        rcases Nat.mod_two_eq_zero_or_one (n - (i + 1)) with h | h
        · exact ⟨n - (i + 1) + 1, by omega, by omega, le_rfl⟩
        · exact ⟨n - (i + 1), h, le_rfl, by omega⟩
      have := low_state (k := i + 1) hσ hM h₁ n (i + 1)
      have h : state σ n i < i + 1 := low_full (m := i + 1) (by omega) (Nat.lt_succ_self i)
      omega
    · exact (state_fixed hσ n i hi).le
  ext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases (hle i).lt_or_eq with h | h
    · have h' : state σ n i = i := (state σ n).injective (ih _ h)
      omega
    · exact h

/-- Every permutation of a line of `n` sites is a product of `n` involutions that move every
site by at most one step. -/
theorem exists_matchings (σ : Equiv.Perm (Fin n)) :
    ∃ ρ : ℕ → Equiv.Perm (Fin n),
      (∀ t i, ρ t (ρ t i) = i ∧ (ρ t i : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ ρ t i + 1) ∧
      σ = ((List.range n).map ρ).prod := by
  let σ' : Equiv.Perm ℕ := σ⁻¹.extendDomain Fin.equivSubtype
  have hσ' : ∀ i, n ≤ i → σ' i = i := fun i hi =>
    Equiv.Perm.extendDomain_apply_not_subtype _ _ (by omega)
  have hval (i : Fin n) : σ' i = (σ⁻¹ i : Fin n) :=
    Equiv.Perm.extendDomain_apply_image σ⁻¹ Fin.equivSubtype i
  have hlt (t : ℕ) (i : Fin n) : move t (state σ' t) i < n :=
    fixed_lt (σ := (move_move t (state σ' t)).toPerm)
      (fun i hi => move_fixed (state_fixed hσ' t) t hi) i.2
  let ρ (t : ℕ) : Equiv.Perm (Fin n) := Function.Involutive.toPerm
    (fun i => ⟨move t (state σ' t) i, hlt t i⟩) fun i => Fin.ext (move_move t _ i)
  have hρ (t : ℕ) (i : Fin n) : (ρ t i : ℕ) = move t (state σ' t) i := rfl
  have hprod (t : ℕ) (i : Fin n) :
      state σ' t i = (σ⁻¹ (((List.range t).map ρ).prod i) : Fin n) := by
    induction t generalizing i with
    | zero => simpa [state] using hval i
    | succ t ih =>
      rw [state_succ, Function.comp_apply, ← hρ, ih, List.range_succ]
      simp
  refine ⟨ρ, fun t i => ⟨Fin.ext (move_move t _ i), move_near t _ i⟩, ?_⟩
  ext i
  have h := hprod n i
  rw [state_sorted hσ', Equiv.Perm.one_apply] at h
  have h' : σ⁻¹ (((List.range n).map ρ).prod i) = i := Fin.ext h.symm
  rw [Equiv.Perm.inv_eq_iff_eq] at h'
  rw [h']

end Line

/-! ### Edge colorings by Hall's theorem -/

section Coloring
variable {E R : Type*} [Fintype R] [DecidableEq R]

/-- In a nonempty regular bipartite multigraph some set of edges meets every vertex on both
sides exactly once. The edge set is `A`, the ends of `x` are `s x` and `d x`. -/
theorem exists_perfect_matching {n : ℕ} (hn : 0 < n) {A : Finset E} {s d : E → R}
    (hs : ∀ r, #{x ∈ A | s x = r} = n) (hd : ∀ r, #{x ∈ A | d x = r} = n) :
    ∃ e : R → E, (∀ r, e r ∈ A) ∧ (∀ r, s (e r) = r) ∧ Function.Bijective fun r => d (e r) := by
  let t (r : R) : Finset R := {x ∈ A | s x = r}.image d
  have hall : ∀ S : Finset R, #S ≤ #(S.biUnion t) := by
    intro S
    have h₁ : #{x ∈ A | s x ∈ S} = #S * n := by
      rw [← sum_card_fiberwise_eq_card_filter, sum_congr rfl fun r _ => hs r, sum_const,
        smul_eq_mul]
    have h₂ : #{x ∈ A | d x ∈ S.biUnion t} = #(S.biUnion t) * n := by
      rw [← sum_card_fiberwise_eq_card_filter, sum_congr rfl fun r _ => hd r, sum_const,
        smul_eq_mul]
    have h₃ : #{x ∈ A | s x ∈ S} ≤ #{x ∈ A | d x ∈ S.biUnion t} := by
      refine card_le_card fun x hx => ?_
      rw [mem_filter] at hx ⊢
      refine ⟨hx.1, mem_biUnion.mpr ⟨s x, hx.2, mem_image.mpr ⟨x, ?_, rfl⟩⟩⟩
      exact mem_filter.mpr ⟨hx.1, rfl⟩
    rw [h₁, h₂] at h₃
    exact Nat.le_of_mul_le_mul_right h₃ hn
  obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have h (r : R) : ∃ x, x ∈ A ∧ s x = r ∧ d x = f r := by
    obtain ⟨x, hx, hxf⟩ := mem_image.mp (hft r)
    exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2, hxf⟩
  choose e he₁ he₂ he₃ using h
  refine ⟨e, he₁, he₂, ?_⟩
  rw [show (fun r => d (e r)) = f from funext he₃]
  exact Finite.injective_iff_bijective.mp hf

/-- An `n`-regular bipartite multigraph has an edge coloring with `n` colors. -/
theorem exists_coloring [DecidableEq E] {s d : E → R} (n : ℕ) (A : Finset E)
    (hs : ∀ r, #{x ∈ A | s x = r} = n) (hd : ∀ r, #{x ∈ A | d x = r} = n) :
    ∃ c : E → ℕ, (∀ x ∈ A, c x < n) ∧
      (∀ x ∈ A, ∀ y ∈ A, c x = c y → s x = s y → x = y) ∧
      ∀ x ∈ A, ∀ y ∈ A, c x = c y → d x = d y → x = y := by
  induction n generalizing A with
  | zero =>
    have : A = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have := card_eq_zero.mp (hs (s x))
      exact notMem_empty x (this ▸ mem_filter.mpr ⟨hx, rfl⟩)
    subst this
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨e, he, hes, hed⟩ := exists_perfect_matching n.succ_pos hs hd
    -- remove the matching and color the rest
    let A' : Finset E := {x ∈ A | x ≠ e (s x)}
    have hs' (r : R) : #{x ∈ A' | s x = r} = n := by
      have : {x ∈ A' | s x = r} = {x ∈ A | s x = r}.erase (e r) := by
        ext x
        simp only [A', mem_filter, mem_erase]
        constructor
        · rintro ⟨⟨h₁, h₂⟩, rfl⟩; exact ⟨h₂, h₁, rfl⟩
        · rintro ⟨h₂, h₁, rfl⟩; exact ⟨⟨h₁, h₂⟩, rfl⟩
      rw [this, card_erase_of_mem (mem_filter.mpr ⟨he r, hes r⟩), hs, Nat.add_sub_cancel]
    have hd' (r : R) : #{x ∈ A' | d x = r} = n := by
      obtain ⟨u, rfl⟩ := hed.2 r
      have : {x ∈ A' | d x = d (e u)} = {x ∈ A | d x = d (e u)}.erase (e u) := by
        ext x
        simp only [A', mem_filter, mem_erase]
        constructor
        · rintro ⟨⟨h₁, h₂⟩, h₃⟩
          exact ⟨fun h => h₂ (by rw [h, hes]), h₁, h₃⟩
        · rintro ⟨h₂, h₁, h₃⟩
          refine ⟨⟨h₁, fun h => h₂ ?_⟩, h₃⟩
          have : s x = u := hed.1 (by dsimp only; rw [← h, h₃])
          rw [h, this]
      have hu : e u ∈ {x ∈ A | d x = d (e u)} := mem_filter.mpr ⟨he u, rfl⟩
      rw [this, card_erase_of_mem hu, hd, Nat.add_sub_cancel]
    obtain ⟨c, hc, hcs, hcd⟩ := ih A' hs' hd'
    have hA' {x : E} (hx : x ∈ A) (h : x ≠ e (s x)) : x ∈ A' := mem_filter.mpr ⟨hx, h⟩
    refine ⟨fun x => if x = e (s x) then n else c x, fun x hx => ?_, fun x hx y hy => ?_,
      fun x hx y hy => ?_⟩
    · dsimp only
      split_ifs with h
      · exact n.lt_succ_self
      · exact (hc x (hA' hx h)).trans n.lt_succ_self
    · dsimp only
      split_ifs with h h' h'
      · intro _ e; rw [h, h', e]
      · intro e; exact absurd e.symm (hc y (hA' hy h')).ne
      · intro e; exact absurd e (hc x (hA' hx h)).ne
      · exact hcs x (hA' hx h) y (hA' hy h')
    · dsimp only
      split_ifs with h h' h'
      · intro _ e
        have : s x = s y := hed.1 (by dsimp only; rw [← h, ← h', e])
        rw [h, h', this]
      · intro e; exact absurd e.symm (hc y (hA' hy h')).ne
      · intro e; exact absurd e (hc x (hA' hx h)).ne
      · exact hcd x (hA' hx h) y (hA' hy h')

end Coloring

/-! ### Rows, columns, rows -/

section Phases
variable (A B : Type*)

/-- Permute every row `{a} × B` by its own permutation. -/
def rowHom : (A → Equiv.Perm B) →* Equiv.Perm (A × B) where
  toFun σ := ⟨fun x => (x.1, σ x.1 x.2), fun x => (x.1, (σ x.1).symm x.2),
    fun x => by simp, fun x => by simp⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Permute every column `A × {b}` by its own permutation. -/
def colHom : (B → Equiv.Perm A) →* Equiv.Perm (A × B) where
  toFun σ := ⟨fun x => (σ x.2 x.1, x.2), fun x => ((σ x.2).symm x.1, x.2),
    fun x => by simp, fun x => by simp⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable {A B}

theorem rowHom_apply (σ : A → Equiv.Perm B) (x : A × B) : rowHom A B σ x = (x.1, σ x.1 x.2) := rfl

theorem colHom_apply (σ : B → Equiv.Perm A) (x : A × B) : colHom A B σ x = (σ x.2 x.1, x.2) := rfl

theorem exists_rowHom {μ : Equiv.Perm (A × B)} (h : ∀ x, (μ x).1 = x.1) :
    ∃ σ, μ = rowHom A B σ := by
  have h' (x : A × B) : (μ.symm x).1 = x.1 := by rw [← h (μ.symm x), μ.apply_symm_apply]
  refine ⟨fun a => ⟨fun b => (μ (a, b)).2, fun b => (μ.symm (a, b)).2, fun b => ?_,
    fun b => ?_⟩, ?_⟩
  · have : (a, (μ (a, b)).2) = μ (a, b) := Prod.ext (h (a, b)).symm rfl
    dsimp only
    rw [this, μ.symm_apply_apply]
  · have : (a, (μ.symm (a, b)).2) = μ.symm (a, b) := Prod.ext (h' (a, b)).symm rfl
    dsimp only
    rw [this, μ.apply_symm_apply]
  · ext x
    · exact h x
    · rfl

theorem exists_colHom {μ : Equiv.Perm (A × B)} (h : ∀ x, (μ x).2 = x.2) :
    ∃ σ, μ = colHom A B σ := by
  have h' (x : A × B) : (μ.symm x).2 = x.2 := by rw [← h (μ.symm x), μ.apply_symm_apply]
  refine ⟨fun b => ⟨fun a => (μ (a, b)).1, fun a => (μ.symm (a, b)).1, fun a => ?_,
    fun a => ?_⟩, ?_⟩
  · have : ((μ (a, b)).1, b) = μ (a, b) := Prod.ext rfl (h (a, b)).symm
    dsimp only
    rw [this, μ.symm_apply_apply]
  · have : ((μ.symm (a, b)).1, b) = μ.symm (a, b) := Prod.ext rfl (h' (a, b)).symm
    dsimp only
    rw [this, μ.apply_symm_apply]
  · ext x
    · rfl
    · exact h x

/-- Every permutation of a rectangle is a permutation within rows, followed by one within
columns, followed by one within rows. -/
theorem three_phases [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (π : Equiv.Perm (A × B)) :
    ∃ (σ₁ σ₃ : A → Equiv.Perm B) (σ₂ : B → Equiv.Perm A),
      π = rowHom A B σ₃ * colHom A B σ₂ * rowHom A B σ₁ := by
  have row (a : A) : #{x : A × B | x.1 = a} = Fintype.card B := by
    have : ({x : A × B | x.1 = a} : Finset (A × B)) =
        univ.map ⟨Prod.mk a, Prod.mk_right_injective a⟩ := by
      ext ⟨a', b⟩
      simp [eq_comm]
    rw [this, card_map, card_univ]
  have row' (a : A) : #{x : A × B | (π x).1 = a} = Fintype.card B := by
    rw [← row a]
    exact card_equiv π fun x => by simp
  -- color the entry `x` of source row `x.1` and destination row `(π x).1` by a column
  obtain ⟨c, hc, hcs, hcd⟩ := exists_coloring (Fintype.card B) (univ : Finset (A × B)) row row'
  let col (x : A × B) : B := (Fintype.equivFin B).symm ⟨c x, hc x (mem_univ x)⟩
  have hcol {x y : A × B} (h : col x = col y) : c x = c y :=
    congrArg Fin.val ((Fintype.equivFin B).symm.injective h)
  let ρ₁ : Equiv.Perm (A × B) := Equiv.ofBijective (fun x => (x.1, col x))
    (Finite.injective_iff_bijective.mp fun x y h =>
      hcs x (mem_univ x) y (mem_univ y) (hcol (congrArg Prod.snd h)) (Prod.ext_iff.mp h).1)
  have h₁ (x : A × B) : ρ₁ x = (x.1, col x) := rfl
  let ρ₂₁ : Equiv.Perm (A × B) := Equiv.ofBijective (fun x => ((π x).1, col x))
    (Finite.injective_iff_bijective.mp fun x y h =>
      hcd x (mem_univ x) y (mem_univ y) (hcol (congrArg Prod.snd h)) (Prod.ext_iff.mp h).1)
  have h₂₁ (x : A × B) : ρ₂₁ x = ((π x).1, col x) := rfl
  obtain ⟨σ₁, e₁⟩ := exists_rowHom (μ := ρ₁) fun x => rfl
  obtain ⟨σ₂, e₂⟩ := exists_colHom (μ := ρ₂₁ * ρ₁⁻¹) fun x => by
    obtain ⟨y, rfl⟩ := ρ₁.surjective x
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, h₂₁, h₁]
  obtain ⟨σ₃, e₃⟩ := exists_rowHom (μ := π * ρ₂₁⁻¹) fun x => by
    obtain ⟨y, rfl⟩ := ρ₂₁.surjective x
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, h₂₁]
  refine ⟨σ₁, σ₃, σ₂, ?_⟩
  rw [← e₁, ← e₂, ← e₃]
  group

end Phases

end Route

/-! ### Boxes -/

namespace CircAux
variable {L : ℕ}

theorem cyc_zero : cyc (0 : ZMod L) = 0 := by simp [cyc]

theorem cyc_neg (a : ZMod L) : cyc (-a) = cyc a := ZMod.natAbs_valMinAbs_neg a

theorem cyc_one (hL : 2 ≤ L) : cyc (1 : ZMod L) = 1 := by
  have := ZMod.valMinAbs_natCast_of_le_half (n := L) (a := 1) (by omega)
  rw [Nat.cast_one] at this
  rw [cyc, this]
  rfl

/-- Consecutive points of a line in the torus are neighbors. -/
theorem cyc_step (b : ZMod L) {j j' : ℕ} (hj : j < L) (hj' : j' < L) (hne : j ≠ j')
    (h : j' ≤ j + 1) (h' : j ≤ j' + 1) : cyc (b + (j : ZMod L) - (b + (j' : ZMod L))) = 1 := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · obtain rfl : j' = j + 1 := by omega
    rw [show b + (j : ZMod L) - (b + ((j + 1 : ℕ) : ZMod L)) = -1 by push_cast; ring, cyc_neg]
    exact cyc_one (by omega)
  · obtain rfl : j = j' + 1 := by omega
    rw [show b + ((j' + 1 : ℕ) : ZMod L) - (b + (j' : ZMod L)) = 1 by push_cast; ring]
    exact cyc_one (by omega)

theorem natCast_inj_of_lt {i i' : ℕ} (hi : i < L) (hi' : i' < L)
    (h : (i : ZMod L) = (i' : ZMod L)) : i = i' := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h

theorem dist_comm (x y : Site L) : Site.dist x y = Site.dist y x := by
  rw [Site.dist, Site.dist, ← neg_sub y.1, ← neg_sub y.2, cyc_neg, cyc_neg]

theorem dist_self (x : Site L) : Site.dist x x = 0 := by
  rw [Site.dist, sub_self, sub_self, cyc_zero]

end CircAux

section Box
open CircAux Route
variable {L q : ℕ}

/-- The box of the sites `(a + i, b + j)` with `i < n₁` and `j < n₂`. -/
def box (a b : ZMod L) (n₁ n₂ : ℕ) : Finset (Site L) :=
  (range n₁ ×ˢ range n₂).image fun p => (a + (p.1 : ZMod L), b + (p.2 : ZMod L))

variable {a b : ZMod L} {n₁ n₂ : ℕ}

theorem mem_box {x : Site L} :
    x ∈ box a b n₁ n₂ ↔ ∃ i < n₁, ∃ j < n₂, (a + (i : ZMod L), b + (j : ZMod L)) = x := by
  simp only [box, mem_image, mem_product, mem_range, Prod.exists]
  exact ⟨fun ⟨i, j, ⟨hi, hj⟩, h⟩ => ⟨i, hi, j, hj, h⟩, fun ⟨i, hi, j, hj, h⟩ => ⟨i, j, ⟨hi, hj⟩, h⟩⟩

/-- Coordinates on a box that is no larger than the torus. -/
def boxEquiv (a b : ZMod L) (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) :
    Fin n₁ × Fin n₂ ≃ {x // x ∈ box a b n₁ n₂} :=
  Equiv.ofBijective
    (fun p => ⟨(a + ((p.1 : ℕ) : ZMod L), b + ((p.2 : ℕ) : ZMod L)),
      mem_box.mpr ⟨p.1, p.1.2, p.2, p.2.2, rfl⟩⟩) <| by
    constructor
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have h := Prod.ext_iff.mp (Subtype.ext_iff.mp h)
      have e₁ := natCast_inj_of_lt (i.2.trans_le h₁) (i'.2.trans_le h₁) (add_left_cancel h.1)
      have e₂ := natCast_inj_of_lt (j.2.trans_le h₂) (j'.2.trans_le h₂) (add_left_cancel h.2)
      exact Prod.ext (Fin.ext e₁) (Fin.ext e₂)
    · rintro ⟨x, hx⟩
      obtain ⟨i, hi, j, hj, rfl⟩ := mem_box.mp hx
      exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩

theorem boxEquiv_apply (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) (p : Fin n₁ × Fin n₂) :
    (boxEquiv a b h₁ h₂ p : Site L) = (a + ((p.1 : ℕ) : ZMod L), b + ((p.2 : ℕ) : ZMod L)) := rfl

theorem card_box (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) : #(box a b n₁ n₂) = n₁ * n₂ := by
  have := Fintype.card_congr (boxEquiv a b h₁ h₂)
  simpa using this.symm

/-- A permutation of the coordinates as a permutation of the sites that fixes the complement
of the box. -/
def boxPerm (a b : ZMod L) (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) :
    Equiv.Perm (Fin n₁ × Fin n₂) →* Equiv.Perm (Site L) :=
  Equiv.Perm.extendDomainHom (boxEquiv a b h₁ h₂)

theorem boxPerm_apply (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) (μ : Equiv.Perm (Fin n₁ × Fin n₂))
    (p : Fin n₁ × Fin n₂) :
    boxPerm a b h₁ h₂ μ (boxEquiv a b h₁ h₂ p) = boxEquiv a b h₁ h₂ (μ p) :=
  Equiv.Perm.extendDomain_apply_image μ (boxEquiv a b h₁ h₂) p

theorem boxPerm_off (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) (μ : Equiv.Perm (Fin n₁ × Fin n₂))
    {x : Site L} (hx : x ∉ box a b n₁ n₂) : boxPerm a b h₁ h₂ μ x = x :=
  Equiv.Perm.extendDomain_apply_not_subtype μ (boxEquiv a b h₁ h₂) hx

/-- Every permutation of the sites that fixes the complement of the box comes from the
coordinates. -/
theorem exists_boxPerm (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) {π : Equiv.Perm (Site L)}
    (hπ : ∀ x, x ∉ box a b n₁ n₂ → π x = x) : ∃ μ, π = boxPerm a b h₁ h₂ μ := by
  have hmem (x : Site L) : π x ∈ box a b n₁ n₂ ↔ x ∈ box a b n₁ n₂ := by
    constructor
    · intro h
      by_contra hx
      exact hx (hπ x hx ▸ h)
    · intro h
      by_contra hx
      exact hx (by rwa [π.injective (hπ _ hx)])
  let e := boxEquiv a b h₁ h₂
  refine ⟨(e.trans (π.subtypePerm hmem)).trans e.symm, Equiv.ext fun x => ?_⟩
  by_cases hx : x ∈ box a b n₁ n₂
  · obtain ⟨p, hp⟩ := e.surjective ⟨x, hx⟩
    have hp' : (e p : Site L) = x := congrArg Subtype.val hp
    rw [← hp', boxPerm_apply]
    simp [e]
  · rw [hπ x hx, boxPerm_off h₁ h₂ _ hx]

variable [NeZero L]

/-- An involution of the coordinates that moves every point by at most one step is one layer. -/
theorem isLayerOn_boxPerm (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) {μ : Equiv.Perm (Fin n₁ × Fin n₂)}
    (hinv : ∀ p, μ (μ p) = p)
    (hstep : ∀ p, μ p ≠ p →
      Site.dist (boxEquiv a b h₁ h₂ p : Site L) (boxEquiv a b h₁ h₂ (μ p)) = 1) :
    IsLayerOn (box a b n₁ n₂) (permOp (boxPerm a b h₁ h₂ μ) : Op (Site L) q) := by
  refine isLayerOn_permOp (fun x => ?_) fun x hx => ?_
  · have : μ * μ = 1 := Equiv.ext hinv
    rw [← Equiv.Perm.mul_apply, ← map_mul, this, map_one, Equiv.Perm.one_apply]
  · have hb : x ∈ box a b n₁ n₂ := by
      by_contra h
      exact hx (boxPerm_off h₁ h₂ μ h)
    refine ⟨hb, ?_⟩
    obtain ⟨p, hp⟩ := (boxEquiv a b h₁ h₂).surjective ⟨x, hb⟩
    obtain rfl : (boxEquiv a b h₁ h₂ p : Site L) = x := congrArg Subtype.val hp
    rw [boxPerm_apply] at hx ⊢
    exact hstep p fun h => hx (by rw [h])

/-- All rows of a box are permuted at the same time, in as many layers as a row has sites. -/
theorem depthOn_rows (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) (σ : Fin n₁ → Equiv.Perm (Fin n₂)) :
    DepthOn (box a b n₁ n₂) n₂
      (permOp (boxPerm a b h₁ h₂ (rowHom _ _ σ)) : Op (Site L) q) := by
  choose ρ hρ hσ using fun i => Route.exists_matchings (σ i)
  have e : σ = ((List.range n₂).map fun t i => ρ i t).prod := by
    funext i
    rw [Pi.list_prod_apply, List.map_map]
    exact hσ i
  have := depthOn_permOp_prod (q := q) (Λ := box a b n₁ n₂)
    (l := (List.range n₂).map fun t => boxPerm a b h₁ h₂ (rowHom _ _ fun i => ρ i t)) ?_
  · rw [e, map_list_prod, map_list_prod, List.map_map, List.map_map]
    simpa using this
  · intro π hπ
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hπ
    refine isLayerOn_boxPerm h₁ h₂ (fun p => ?_) fun p hp => ?_
    · rw [rowHom_apply, rowHom_apply]
      exact Prod.ext rfl (hρ p.1 t p.2).1
    · rw [rowHom_apply] at hp ⊢
      rw [boxEquiv_apply, boxEquiv_apply, Site.dist, sub_self, cyc_zero, zero_add]
      refine cyc_step b (p.2.2.trans_le h₂) ((ρ p.1 t p.2).2.trans_le h₂) (fun h => hp ?_)
        (hρ p.1 t p.2).2.1 (hρ p.1 t p.2).2.2
      exact Prod.ext rfl (Fin.ext h.symm)

/-- All columns of a box are permuted at the same time, in as many layers as a column has
sites. -/
theorem depthOn_cols (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) (σ : Fin n₂ → Equiv.Perm (Fin n₁)) :
    DepthOn (box a b n₁ n₂) n₁
      (permOp (boxPerm a b h₁ h₂ (colHom _ _ σ)) : Op (Site L) q) := by
  choose ρ hρ hσ using fun i => Route.exists_matchings (σ i)
  have e : σ = ((List.range n₁).map fun t i => ρ i t).prod := by
    funext i
    rw [Pi.list_prod_apply, List.map_map]
    exact hσ i
  have := depthOn_permOp_prod (q := q) (Λ := box a b n₁ n₂)
    (l := (List.range n₁).map fun t => boxPerm a b h₁ h₂ (colHom _ _ fun i => ρ i t)) ?_
  · rw [e, map_list_prod, map_list_prod, List.map_map, List.map_map]
    simpa using this
  · intro π hπ
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hπ
    refine isLayerOn_boxPerm h₁ h₂ (fun p => ?_) fun p hp => ?_
    · rw [colHom_apply, colHom_apply]
      exact Prod.ext (hρ p.2 t p.1).1 rfl
    · rw [colHom_apply] at hp ⊢
      rw [boxEquiv_apply, boxEquiv_apply, Site.dist, sub_self, cyc_zero, add_zero]
      refine cyc_step a (p.1.2.trans_le h₁) ((ρ p.2 t p.1).2.trans_le h₁) (fun h => hp ?_)
        (hρ p.2 t p.1).2.1 (hρ p.2 t p.1).2.2
      exact Prod.ext (Fin.ext h.symm) rfl

/-- **Routing in coordinates.** A permutation of an `n₁ × n₂` box is routed inside the box in
`n₁ + 2 n₂` layers. -/
theorem depthOn_boxPerm (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) (μ : Equiv.Perm (Fin n₁ × Fin n₂)) :
    DepthOn (box a b n₁ n₂) (n₁ + 2 * n₂) (permOp (boxPerm a b h₁ h₂ μ) : Op (Site L) q) := by
  obtain ⟨σ₁, σ₃, σ₂, rfl⟩ := three_phases μ
  rw [map_mul, map_mul, permOp_mul, permOp_mul]
  exact (((depthOn_rows h₁ h₂ σ₃).mul (depthOn_cols h₁ h₂ σ₂)).mul
    (depthOn_rows h₁ h₂ σ₁)).mono_depth (by omega)

/-- **Routing.** Let `π` permute the sites of an `n₁ × n₂` box and fix all other sites. Then
`permOp π` is a circuit of depth at most `2 (n₁ + n₂)` whose gates all lie in the box. -/
theorem depthOn_permOp_box (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) {π : Equiv.Perm (Site L)}
    (hπ : ∀ x, x ∉ box a b n₁ n₂ → π x = x) :
    DepthOn (box a b n₁ n₂) (2 * (n₁ + n₂)) (permOp π : Op (Site L) q) := by
  obtain ⟨μ, rfl⟩ := exists_boxPerm h₁ h₂ hπ
  exact (depthOn_boxPerm h₁ h₂ μ).mono_depth (by omega)

/-- The same statement for a permutation of the set of sites of the box. -/
theorem depthOn_permOp_ofSubtype (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L)
    (π : Equiv.Perm {x // x ∈ box a b n₁ n₂}) :
    DepthOn (box a b n₁ n₂) (2 * (n₁ + n₂))
      (permOp (Equiv.Perm.ofSubtype π) : Op (Site L) q) :=
  depthOn_permOp_box h₁ h₂ fun _ hx => Equiv.Perm.ofSubtype_apply_of_not_mem π hx

/-- The whole torus is a box. -/
theorem box_eq_univ : box (0 : ZMod L) 0 L L = univ := by
  refine eq_univ_of_forall fun x => mem_box.mpr
    ⟨x.1.val, ZMod.val_lt x.1, x.2.val, ZMod.val_lt x.2, ?_⟩
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, zero_add, zero_add]

/-- Every permutation of the sites of the torus is routed in depth `3 L`. -/
theorem hasDepth_permOp (π : Equiv.Perm (Site L)) :
    HasDepth (3 * L) (permOp π : Op (Site L) q) := by
  obtain ⟨μ, rfl⟩ := exists_boxPerm (a := 0) (b := 0) le_rfl le_rfl (π := π) fun x hx =>
    absurd (by rw [box_eq_univ]; exact mem_univ x) hx
  exact ((depthOn_boxPerm le_rfl le_rfl μ).mono_depth (by omega)).hasDepth

end Box

end GibbsDepth
